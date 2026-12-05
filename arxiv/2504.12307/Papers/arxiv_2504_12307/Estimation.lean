module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Gauthami, V M Chacko, "On a new PGDUS
   transformed model using Inverse Weibull distribution", arXiv:2504.12307 (v1),
   https://arxiv.org/abs/2504.12307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.StressStrength
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2504_12307.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Maximum Likelihood and Maximum Product of Spacings Estimation

Formalizes Section 3 of Gauthami and Chacko (`arXiv:2504.12307v1`) for `PGDUS-IW(λ, θ, γ)`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): ML likelihood,
closed-form `γ̂^{MLE}`, strict concavity and unique global maximization on `(0, ∞)`, score
derivatives wrt `λ` and `θ`, MPS spacings, expanded log-PS forms, strict concavity and unique
`γ̂^{MPSE}` via `PaperLib.Statistics.Survival.StressStrength`, score differentiability wrt `λ`
and `θ`, and a concrete `n = 1` non-vacuity witness.

## Source correspondence (`main.tex`, `arXiv:2504.12307v1`, Sec. 3)

* Eq. `(3.1)`–`(3.2)` (`main.tex:305–321`): `pgdusIWLikelihood`, `pgdusIWLikelihood_eq`,
  `pgdusIWLogLikelihood`, `pgdusIWLogLikelihood_eq_log_likelihood`, `pgdusIWGamMLE`,
  `pgdusIWGamMLE_pos`, `hasDerivAt_pgdusIWLogLikelihood_gam`,
  `strictConcaveOn_pgdusIWLogLikelihood_gam`, `isMaxOn_pgdusIWGamMLE`,
  `existsUnique_isMaxOn_pgdusIWLogLikelihood_gam`, `hasDerivAt_pgdusIWLogLikelihood_lam`,
  `hasDerivAt_pgdusIWLogLikelihood_theta`.
* Eqs. `(3.3)`–`(3.5)` (`main.tex:322–355`): `pgdusIWSpacing`, `sum_pgdusIWSpacing_eq_one`,
  `pgdusIWProductOfSpacings`, `pgdusIWProductOfSpacings_le_inv_succ`,
  `pgdusIWLogProductOfSpacings_eq_sum`, `pgdusIWLogProductOfSpacings_eq_expanded`,
  `strictConcaveOn_pgdusIWLogProductOfSpacings_gam`, `pgdusIWGamMPSE`,
  `existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam`,
  `deriv_pgdusIWLogProductOfSpacings_pgdusIWGamMPSE_eq_zero`,
  `differentiableAt_pgdusIWLogProductOfSpacings_lam`,
  `differentiableAt_pgdusIWLogProductOfSpacings_theta`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2504_12307

private lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one)

private lemma finset_prod_rpow_of_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (r : ℝ) : (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)).le
        (Finset.prod_nonneg fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).le),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Core exponentiated transform and unit-interval observations -/

/-- Core exponentiated survival transform `exp (exp (-(t / θ) ^ (-λ))) - 1`. -/
def pgdusIWCore (lam θ t : ℝ) : ℝ := Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1

/-- Function-level unfolding of `pgdusIWCore`. -/
theorem pgdusIWCore_def (lam θ : ℝ) :
    pgdusIWCore lam θ = fun t ↦ Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1 := by rfl

/-- Pointwise evaluation of `pgdusIWCore`. -/
@[simp] theorem pgdusIWCore_apply (lam θ t : ℝ) :
    pgdusIWCore lam θ t = Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1 := by rfl

/-- `pgdusIWCore lam θ t` is strictly positive everywhere. -/
theorem pgdusIWCore_pos (lam θ t : ℝ) : 0 < pgdusIWCore lam θ t := by
  rw [pgdusIWCore_apply, sub_pos, Real.one_lt_exp_iff]; exact Real.exp_pos _

/-- For `θ > 0` and `t > 0`, `pgdusIWCore lam θ t < exp 1 - 1`. -/
theorem pgdusIWCore_lt (lam : ℝ) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    pgdusIWCore lam θ t < Real.exp 1 - 1 := by
  rw [pgdusIWCore_apply]; refine sub_lt_sub_right (Real.exp_lt_exp.mpr ?_) 1
  rw [Real.exp_lt_one_iff, Left.neg_neg_iff]; exact Real.rpow_pos_of_pos (div_pos ht hθ) _

/-- For `θ > 0` and `t > 0`, `Real.log (pgdusIWCore lam θ t) < Real.log (Real.exp 1 - 1)`. -/
theorem log_pgdusIWCore_lt (lam : ℝ) {θ t : ℝ} (hθ : 0 < θ) (ht : 0 < t) :
    Real.log (pgdusIWCore lam θ t) < Real.log (Real.exp 1 - 1) :=
  Real.log_lt_log (pgdusIWCore_pos lam θ t) (pgdusIWCore_lt lam hθ ht)

/-- For `lam > 0` and `θ > 0`, `pgdusIWCore lam θ` is strictly increasing on `(0, ∞)`. -/
theorem pgdusIWCore_strictMono_t {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    pgdusIWCore lam θ t₁ < pgdusIWCore lam θ t₂ := by
  have hd₁ : 0 < t₁ / θ := div_pos ht₁ hθ
  have hd₂ : 0 < t₂ / θ := div_pos (ht₁.trans hlt) hθ
  rw [pgdusIWCore_apply, pgdusIWCore_apply]
  refine sub_lt_sub_right (Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (neg_lt_neg ?_))) 1
  rw [Real.rpow_neg hd₁.le, Real.rpow_neg hd₂.le,
    inv_lt_inv₀ (Real.rpow_pos_of_pos hd₂ _) (Real.rpow_pos_of_pos hd₁ _)]
  exact Real.rpow_lt_rpow hd₁.le (div_lt_div_of_pos_right hlt hθ) hlam

/-- Unit-interval DUS observation `(exp (exp (-(t i / θ) ^ (-λ))) - 1) / (exp 1 - 1)`. -/
def pgdusIWUnitObs (lam θ : ℝ) {n : ℕ} (t : Fin n → ℝ) (i : Fin n) : ℝ :=
  (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1)

/-- Function-level unfolding of `pgdusIWUnitObs`. -/
theorem pgdusIWUnitObs_def (lam θ : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    pgdusIWUnitObs lam θ t = fun i ↦
      (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1) := by rfl

/-- Pointwise evaluation of `pgdusIWUnitObs`. -/
@[simp] theorem pgdusIWUnitObs_apply (lam θ : ℝ) {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    pgdusIWUnitObs lam θ t i =
      (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1) := by rfl

/-- Identification of `pgdusIWUnitObs` with `ProbabilityTheory.dusDistortion`. -/
theorem pgdusIWUnitObs_eq_dusDistortion (lam θ : ℝ) {n : ℕ} (t : Fin n → ℝ) (i : Fin n) :
    pgdusIWUnitObs lam θ t i = dusDistortion (Real.exp (-(t i / θ) ^ (-lam))) := by
  rw [pgdusIWUnitObs_apply, dusDistortion_apply]

/-- Each `pgdusIWUnitObs lam θ t i` lies in `(0, 1)` when `θ > 0` and all `t i > 0`. -/
theorem pgdusIWUnitObs_mem_Ioo (lam : ℝ) {θ : ℝ} (hθ : 0 < θ) {n : ℕ} {t : Fin n → ℝ}
    (ht : ∀ i, 0 < t i) (i : Fin n) : pgdusIWUnitObs lam θ t i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [pgdusIWUnitObs_apply, ← pgdusIWCore_apply]
  exact ⟨div_pos (pgdusIWCore_pos lam θ (t i)) exp_one_sub_one_pos,
    (div_lt_one exp_one_sub_one_pos).mpr (pgdusIWCore_lt lam hθ (ht i))⟩

/-- Strict monotonicity of `pgdusIWUnitObs lam θ t` for positive strictly increasing `t`. -/
theorem strictMono_pgdusIWUnitObs {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {n : ℕ}
    {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ i, 0 < t i) :
    StrictMono (pgdusIWUnitObs lam θ t) := fun i j hij ↦ by
  rw [pgdusIWUnitObs_apply, pgdusIWUnitObs_apply, ← pgdusIWCore_apply, ← pgdusIWCore_apply]
  exact div_lt_div_of_pos_right
    (pgdusIWCore_strictMono_t hlam hθ (ht_pos i) (ht_mono hij)) exp_one_sub_one_pos

/-! ### Maximum likelihood estimation -/

/-- Likelihood function of an i.i.d. sample `t : Fin n → ℝ` from `PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWLikelihood {n : ℕ} (lam θ γ : ℝ) (t : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, pgdusIWPDFReal lam θ γ (t i)

/-- Function-level unfolding of `pgdusIWLikelihood`. -/
theorem pgdusIWLikelihood_def {n : ℕ} (lam θ γ : ℝ) :
    pgdusIWLikelihood (n := n) lam θ γ = fun t ↦ ∏ i : Fin n, pgdusIWPDFReal lam θ γ (t i) := by
  rfl

/-- Pointwise evaluation of `pgdusIWLikelihood`. -/
@[simp] theorem pgdusIWLikelihood_apply {n : ℕ} (lam θ γ : ℝ) (t : Fin n → ℝ) :
    pgdusIWLikelihood lam θ γ t = ∏ i : Fin n, pgdusIWPDFReal lam θ γ (t i) := by rfl

/-- Positivity of `pgdusIWLikelihood` on positive parameters and positive observations. -/
theorem pgdusIWLikelihood_pos {n : ℕ} {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) : 0 < pgdusIWLikelihood lam θ γ t := by
  rw [pgdusIWLikelihood_apply]; refine Finset.prod_pos fun i _ ↦ ?_
  rw [pgdusIWPDFReal_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht i, hlam, hθ, hγ⟩ h),
    ← pgdusIWCore_apply]
  positivity [exp_one_sub_one_pos, ht i, pgdusIWCore_pos lam θ (t i)]

/-- Closed-form product representation of the `PGDUS-IW` likelihood function. -/
theorem pgdusIWLikelihood_eq {n : ℕ} {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    pgdusIWLikelihood lam θ γ t =
      (γ ^ n * lam ^ n * θ ^ (lam * (n : ℝ)) / (Real.exp 1 - 1) ^ (γ * (n : ℝ))) *
        (∏ i : Fin n, t i) ^ (-(lam + 1)) * Real.exp (-∑ i : Fin n, (t i / θ) ^ (-lam)) *
        Real.exp (∑ i : Fin n, Real.exp (-(t i / θ) ^ (-lam))) *
        (∏ i : Fin n, (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) ^ (γ - 1) := by
  rw [pgdusIWLikelihood_apply]
  have hterm : ∀ i : Fin n, pgdusIWPDFReal lam θ γ (t i) =
      (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ γ) * t i ^ (-(lam + 1)) *
        Real.exp (-(t i / θ) ^ (-lam)) * Real.exp (Real.exp (-(t i / θ) ^ (-lam))) *
        (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) ^ (γ - 1) := fun i ↦ by
    rw [pgdusIWPDFReal_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht i, hlam, hθ, hγ⟩ h)]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hconst : (γ * lam * θ ^ lam / (Real.exp 1 - 1) ^ γ) ^ n =
      γ ^ n * lam ^ n * θ ^ (lam * (n : ℝ)) / (Real.exp 1 - 1) ^ (γ * (n : ℝ)) := by
    rw [div_pow, mul_pow, mul_pow, ← Real.rpow_natCast (θ ^ lam),
      ← Real.rpow_natCast ((Real.exp 1 - 1) ^ γ), ← Real.rpow_mul hθ.le,
      ← Real.rpow_mul exp_one_sub_one_pos.le]
  rw [hconst, ← finset_prod_rpow_of_pos Finset.univ t (fun i _ ↦ ht i) _,
    ← finset_prod_rpow_of_pos Finset.univ (fun i ↦ Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)
      (fun i _ ↦ by rw [← pgdusIWCore_apply]; exact pgdusIWCore_pos lam θ (t i)) _,
    ← Real.exp_sum, Finset.sum_neg_distrib, ← Real.exp_sum]

/-- Log-likelihood function of an i.i.d. sample `t : Fin n → ℝ` from `PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWLogLikelihood {n : ℕ} (lam θ γ : ℝ) (t : Fin n → ℝ) : ℝ :=
  (n : ℝ) * Real.log γ + (n : ℝ) * (Real.log lam + lam * Real.log θ) -
    (n : ℝ) * γ * Real.log (Real.exp 1 - 1) - (lam + 1) * ∑ i : Fin n, Real.log (t i) -
    ∑ i : Fin n, (t i / θ) ^ (-lam) + ∑ i : Fin n, Real.exp (-(t i / θ) ^ (-lam)) +
    (γ - 1) * ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)

/-- Function-level unfolding of `pgdusIWLogLikelihood`. -/
theorem pgdusIWLogLikelihood_def {n : ℕ} (lam θ γ : ℝ) :
    pgdusIWLogLikelihood (n := n) lam θ γ = fun t ↦
      (n : ℝ) * Real.log γ + (n : ℝ) * (Real.log lam + lam * Real.log θ) -
        (n : ℝ) * γ * Real.log (Real.exp 1 - 1) - (lam + 1) * ∑ i : Fin n, Real.log (t i) -
        ∑ i : Fin n, (t i / θ) ^ (-lam) + ∑ i : Fin n, Real.exp (-(t i / θ) ^ (-lam)) +
        (γ - 1) * ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) := by rfl

/-- Pointwise evaluation of `pgdusIWLogLikelihood`. -/
@[simp] theorem pgdusIWLogLikelihood_apply {n : ℕ} (lam θ γ : ℝ) (t : Fin n → ℝ) :
    pgdusIWLogLikelihood lam θ γ t =
      (n : ℝ) * Real.log γ + (n : ℝ) * (Real.log lam + lam * Real.log θ) -
        (n : ℝ) * γ * Real.log (Real.exp 1 - 1) - (lam + 1) * ∑ i : Fin n, Real.log (t i) -
        ∑ i : Fin n, (t i / θ) ^ (-lam) + ∑ i : Fin n, Real.exp (-(t i / θ) ^ (-lam)) +
        (γ - 1) * ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) := by rfl

/-- Exact agreement between `pgdusIWLogLikelihood` and `Real.log (pgdusIWLikelihood ...)`. -/
theorem pgdusIWLogLikelihood_eq_log_likelihood {n : ℕ} {lam θ γ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ : 0 < γ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    pgdusIWLogLikelihood lam θ γ t = Real.log (pgdusIWLikelihood lam θ γ t) := by
  rw [pgdusIWLikelihood_eq hlam hθ hγ ht, pgdusIWLogLikelihood_apply]
  have hp : 0 < ∏ i : Fin n, t i := Finset.prod_pos fun i _ ↦ ht i
  have hc : 0 < ∏ i : Fin n, (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) :=
    Finset.prod_pos fun i _ ↦ by rw [← pgdusIWCore_apply]; exact pgdusIWCore_pos lam θ (t i)
  rw [Real.log_mul, Real.log_mul, Real.log_mul, Real.log_mul, Real.log_div, Real.log_mul,
    Real.log_mul, Real.log_pow, Real.log_pow, Real.log_rpow hθ, Real.log_rpow exp_one_sub_one_pos,
    Real.log_rpow hp, Real.log_exp, Real.log_exp, Real.log_rpow hc,
    Real.log_prod (fun i _ ↦ (ht i).ne'),
    Real.log_prod (fun i _ ↦ by rw [← pgdusIWCore_apply]; exact (pgdusIWCore_pos lam θ (t i)).ne')]
  · ring
  all_goals positivity [exp_one_sub_one_pos, hp, hc]

/-- Closed-form MLE `γ̂^{MLE}` of the outer shape parameter `γ` given `λ` and `θ`. -/
def pgdusIWGamMLE {n : ℕ} (lam θ : ℝ) (t : Fin n → ℝ) : ℝ :=
  (n : ℝ) / ((n : ℝ) * Real.log (Real.exp 1 - 1) -
    ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1))

/-- Function-level unfolding of `pgdusIWGamMLE`. -/
theorem pgdusIWGamMLE_def {n : ℕ} (lam θ : ℝ) :
    pgdusIWGamMLE (n := n) lam θ = fun t ↦
      (n : ℝ) / ((n : ℝ) * Real.log (Real.exp 1 - 1) -
        ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) := by rfl

/-- Pointwise evaluation of `pgdusIWGamMLE`. -/
@[simp] theorem pgdusIWGamMLE_apply {n : ℕ} (lam θ : ℝ) (t : Fin n → ℝ) :
    pgdusIWGamMLE lam θ t =
      (n : ℝ) / ((n : ℝ) * Real.log (Real.exp 1 - 1) -
        ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) := by rfl

/-- Strict positivity of the denominator in `pgdusIWGamMLE` for nonempty positive samples. -/
theorem sum_log_pgdusIWCore_lt {n : ℕ} (hn : 0 < n) (lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1) <
      (n : ℝ) * Real.log (Real.exp 1 - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  calc ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)
      < ∑ _i : Fin n, Real.log (Real.exp 1 - 1) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
          by rw [← pgdusIWCore_apply]; exact log_pgdusIWCore_lt lam hθ (ht i)
    _ = (n : ℝ) * Real.log (Real.exp 1 - 1) := by simp

/-- Strict positivity of `pgdusIWGamMLE lam θ t` for nonempty positive samples when `θ > 0`. -/
theorem pgdusIWGamMLE_pos {n : ℕ} (hn : 0 < n) (lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) : 0 < pgdusIWGamMLE lam θ t := by
  rw [pgdusIWGamMLE_apply]
  exact div_pos (Nat.cast_pos.mpr hn) (sub_pos.mpr (sum_log_pgdusIWCore_lt hn lam hθ ht))

/-- Derivative of the `PGDUS-IW` log-likelihood with respect to `γ > 0`. -/
theorem hasDerivAt_pgdusIWLogLikelihood_gam {n : ℕ} (lam θ : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (t : Fin n → ℝ) :
    HasDerivAt (fun x ↦ pgdusIWLogLikelihood lam θ x t)
      ((n : ℝ) / γ - (n : ℝ) * Real.log (Real.exp 1 - 1) +
        ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) γ := by
  let S : ℝ := ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)
  let C : ℝ := (n : ℝ) * (Real.log lam + lam * Real.log θ) -
    (lam + 1) * ∑ i : Fin n, Real.log (t i) -
    ∑ i : Fin n, (t i / θ) ^ (-lam) + ∑ i : Fin n, Real.exp (-(t i / θ) ^ (-lam)) - S
  have htot := (((Real.hasDerivAt_log hγ.ne').const_mul (n : ℝ)).add
    ((hasDerivAt_id γ).mul_const (S - (n : ℝ) * Real.log (Real.exp 1 - 1)))).add_const C
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [div_eq_mul_inv]; dsimp only [S]; ring
  · dsimp only [Pi.add_apply, id_eq, C, S]; rw [pgdusIWLogLikelihood_apply]; ring

/-- Derivative of `γ ↦ Real.log (pgdusIWLikelihood lam θ γ t)` at `γ > 0`. -/
theorem hasDerivAt_log_pgdusIWLikelihood_gam {n : ℕ} {lam θ γ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ : 0 < γ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    HasDerivAt (fun x ↦ Real.log (pgdusIWLikelihood lam θ x t))
      ((n : ℝ) / γ - (n : ℝ) * Real.log (Real.exp 1 - 1) +
        ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) γ := by
  refine (hasDerivAt_pgdusIWLogLikelihood_gam lam θ hγ t).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hγ] with x (hx : 0 < x)
  exact (pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hx ht).symm

/-- Strict concavity of `γ ↦ pgdusIWLogLikelihood lam θ γ t` on `(0, ∞)` for `n > 0`. -/
theorem strictConcaveOn_pgdusIWLogLikelihood_gam {n : ℕ} (hn : 0 < n) (lam θ : ℝ)
    (t : Fin n → ℝ) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun γ ↦ pgdusIWLogLikelihood lam θ γ t) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi (0 : ℝ)) (fun γ hγ ↦
    (hasDerivAt_pgdusIWLogLikelihood_gam lam θ hγ t).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioi]; intro γ₁ (hγ₁ : 0 < γ₁) γ₂ (hγ₂ : 0 < γ₂) hlt
  rw [(hasDerivAt_pgdusIWLogLikelihood_gam lam θ hγ₁ t).deriv,
    (hasDerivAt_pgdusIWLogLikelihood_gam lam θ hγ₂ t).deriv]
  linarith [div_lt_div_of_pos_left (Nat.cast_pos.mpr hn) hγ₁ hlt]

private lemma pgdusIWLogLikelihood_lt_gamMLE_of_ne {n : ℕ} (hn : 0 < n) (lam : ℝ) {θ : ℝ}
    (hθ : 0 < θ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) {γ : ℝ} (hγ : 0 < γ)
    (hne : γ ≠ pgdusIWGamMLE lam θ t) :
    pgdusIWLogLikelihood lam θ γ t < pgdusIWLogLikelihood lam θ (pgdusIWGamMLE lam θ t) t := by
  set γ₀ : ℝ := pgdusIWGamMLE lam θ t
  set D : ℝ := (n : ℝ) * Real.log (Real.exp 1 - 1) -
    ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)
  have hD : 0 < D := sub_pos.mpr (sum_log_pgdusIWCore_lt hn lam hθ ht)
  have hγ₀ : 0 < γ₀ := pgdusIWGamMLE_pos hn lam hθ ht
  have hD_eq : D * γ₀ = (n : ℝ) := by
    dsimp only [γ₀]; rw [pgdusIWGamMLE_apply]; exact mul_div_cancel₀ _ hD.ne'
  have hdiff : pgdusIWLogLikelihood lam θ γ t - pgdusIWLogLikelihood lam θ γ₀ t =
      (n : ℝ) * (Real.log (γ / γ₀) - (γ / γ₀ - 1)) := by
    rw [pgdusIWLogLikelihood_apply, pgdusIWLogLikelihood_apply, Real.log_div hγ.ne' hγ₀.ne']
    have hlin : (n : ℝ) * (γ / γ₀ - 1) = D * (γ - γ₀) := by
      calc (n : ℝ) * (γ / γ₀ - 1) = (D * γ₀) * (γ / γ₀ - 1) := by rw [hD_eq]
        _ = D * (γ - γ₀) := by field_simp [hγ₀.ne']
    rw [mul_sub, hlin]; dsimp only [D]; ring
  have hlog_lt := Real.log_lt_sub_one_of_pos (div_pos hγ hγ₀)
    fun h ↦ hne ((div_eq_one_iff_eq hγ₀.ne').mp h)
  linarith [hdiff, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn) (sub_neg.mpr hlog_lt)]

/-- `pgdusIWGamMLE lam θ t` globally maximizes `γ ↦ pgdusIWLogLikelihood lam θ γ t` on `(0, ∞)`. -/
theorem isMaxOn_pgdusIWGamMLE {n : ℕ} (hn : 0 < n) (lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    IsMaxOn (fun γ ↦ pgdusIWLogLikelihood lam θ γ t) (Set.Ioi (0 : ℝ))
      (pgdusIWGamMLE lam θ t) := by
  intro γ (hγ : 0 < γ)
  change pgdusIWLogLikelihood lam θ γ t ≤ pgdusIWLogLikelihood lam θ (pgdusIWGamMLE lam θ t) t
  by_cases heq : γ = pgdusIWGamMLE lam θ t
  · rw [heq]
  · exact (pgdusIWLogLikelihood_lt_gamMLE_of_ne hn lam hθ ht hγ heq).le

/-- Existence and uniqueness of the global maximizer of `pgdusIWLogLikelihood` in `γ > 0`. -/
theorem existsUnique_isMaxOn_pgdusIWLogLikelihood_gam {n : ℕ} (hn : 0 < n) (lam : ℝ) {θ : ℝ}
    (hθ : 0 < θ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    ∃! γ ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun γ ↦ pgdusIWLogLikelihood lam θ γ t) (Set.Ioi (0 : ℝ)) γ := by
  refine ⟨pgdusIWGamMLE lam θ t, ⟨pgdusIWGamMLE_pos hn lam hθ ht,
    isMaxOn_pgdusIWGamMLE hn lam hθ ht⟩, fun γ ⟨hγ, hmax⟩ ↦ by_contra fun hne ↦ ?_⟩
  have hlt := pgdusIWLogLikelihood_lt_gamMLE_of_ne hn lam hθ ht hγ hne
  have hle := hmax (pgdusIWGamMLE_pos hn lam hθ ht)
  change pgdusIWLogLikelihood lam θ (pgdusIWGamMLE lam θ t) t ≤ _ at hle; linarith

/-- Vanishing of the log-likelihood score derivative in `γ` at `pgdusIWGamMLE lam θ t`. -/
theorem deriv_pgdusIWLogLikelihood_pgdusIWGamMLE_eq_zero {n : ℕ} (hn : 0 < n) (lam : ℝ)
    {θ : ℝ} (hθ : 0 < θ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    deriv (fun γ ↦ pgdusIWLogLikelihood lam θ γ t) (pgdusIWGamMLE lam θ t) = 0 :=
  ((isMaxOn_pgdusIWGamMLE hn lam hθ ht).isLocalMax
    (isOpen_Ioi.mem_nhds (pgdusIWGamMLE_pos hn lam hθ ht))).deriv_eq_zero

/-- `pgdusIWGamMLE lam θ t` globally maximizes `γ ↦ pgdusIWLikelihood lam θ γ t` on `(0, ∞)`. -/
theorem isMaxOn_pgdusIWLikelihood_pgdusIWGamMLE {n : ℕ} (hn : 0 < n) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    IsMaxOn (fun γ ↦ pgdusIWLikelihood lam θ γ t) (Set.Ioi (0 : ℝ))
      (pgdusIWGamMLE lam θ t) := by
  intro γ (hγ : 0 < γ)
  change pgdusIWLikelihood lam θ γ t ≤ pgdusIWLikelihood lam θ (pgdusIWGamMLE lam θ t) t
  rw [← Real.log_le_log_iff (pgdusIWLikelihood_pos hlam hθ hγ ht)
    (pgdusIWLikelihood_pos hlam hθ (pgdusIWGamMLE_pos hn lam hθ ht) ht),
    ← pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hγ ht,
    ← pgdusIWLogLikelihood_eq_log_likelihood hlam hθ (pgdusIWGamMLE_pos hn lam hθ ht) ht]
  exact isMaxOn_pgdusIWGamMLE hn lam hθ ht hγ

/-- Existence and uniqueness of the global maximizer of `pgdusIWLikelihood` in `γ > 0`. -/
theorem existsUnique_isMaxOn_pgdusIWLikelihood_gam {n : ℕ} (hn : 0 < n) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    ∃! γ ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun γ ↦ pgdusIWLikelihood lam θ γ t) (Set.Ioi (0 : ℝ)) γ := by
  refine ⟨pgdusIWGamMLE lam θ t, ⟨pgdusIWGamMLE_pos hn lam hθ ht,
    isMaxOn_pgdusIWLikelihood_pgdusIWGamMLE hn hlam hθ ht⟩, fun γ ⟨hγ, hmax⟩ ↦ ?_⟩
  have hlog : IsMaxOn (fun x ↦ pgdusIWLogLikelihood lam θ x t) (Set.Ioi (0 : ℝ)) γ := by
    intro x (hx : 0 < x)
    change pgdusIWLogLikelihood lam θ x t ≤ pgdusIWLogLikelihood lam θ γ t
    rw [pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hx ht,
      pgdusIWLogLikelihood_eq_log_likelihood hlam hθ hγ ht]
    exact Real.log_le_log (pgdusIWLikelihood_pos hlam hθ hx ht) (hmax hx)
  obtain ⟨_, _, huniq⟩ := existsUnique_isMaxOn_pgdusIWLogLikelihood_gam hn lam hθ ht
  exact (huniq γ ⟨hγ, hlog⟩).trans (huniq (pgdusIWGamMLE lam θ t)
    ⟨pgdusIWGamMLE_pos hn lam hθ ht, isMaxOn_pgdusIWGamMLE hn lam hθ ht⟩).symm

private lemma hasDerivAt_log_exp_exp_sub_one {u : ℝ → ℝ} {a d : ℝ} (hu : HasDerivAt u d a) :
    HasDerivAt (fun x ↦ Real.log (Real.exp (Real.exp (-u x)) - 1))
      (-(Real.exp (Real.exp (-u a)) * Real.exp (-u a) * d /
        (Real.exp (Real.exp (-u a)) - 1))) a := by
  have hne : Real.exp (Real.exp (-u a)) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos _))).ne'
  exact (((hu.neg.exp).exp.sub_const 1).log hne).congr_deriv (by simp only [Pi.neg_apply]; ring)

/-- Explicit partial derivative of `pgdusIWLogLikelihood` with respect to `λ > 0`. -/
theorem hasDerivAt_pgdusIWLogLikelihood_lam {n : ℕ} {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (γ : ℝ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    HasDerivAt (fun x ↦ pgdusIWLogLikelihood x θ γ t)
      ((n : ℝ) / lam + (n : ℝ) * Real.log θ - ∑ i : Fin n, Real.log (t i) +
        ∑ i : Fin n, (t i / θ) ^ (-lam) * Real.log (t i / θ) +
        ∑ i : Fin n, Real.exp (-(t i / θ) ^ (-lam)) * (t i / θ) ^ (-lam) *
          Real.log (t i / θ) +
        (γ - 1) * ∑ i : Fin n,
          Real.exp (Real.exp (-(t i / θ) ^ (-lam))) * Real.exp (-(t i / θ) ^ (-lam)) *
            (t i / θ) ^ (-lam) * Real.log (t i / θ) /
            (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) lam := by
  have hpow : ∀ i : Fin n, HasDerivAt (fun x : ℝ ↦ (t i / θ) ^ (-x))
      (-((t i / θ) ^ (-lam) * Real.log (t i / θ))) lam := fun i ↦ by
    have hpos := div_pos (ht i) hθ
    rw [show (fun x : ℝ ↦ (t i / θ) ^ (-x)) = fun x ↦ Real.exp (Real.log (t i / θ) * (-x)) from
      funext fun x ↦ Real.rpow_def_of_pos hpos (-x)]
    refine ((hasDerivAt_id lam).neg.const_mul (Real.log (t i / θ))).exp.congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, ← Real.rpow_def_of_pos hpos (-lam)]; ring
  have hexp : ∀ i : Fin n, HasDerivAt (fun x : ℝ ↦ Real.exp (-(t i / θ) ^ (-x)))
      (Real.exp (-(t i / θ) ^ (-lam)) * (t i / θ) ^ (-lam) * Real.log (t i / θ)) lam :=
    fun i ↦ (hpow i).neg.exp.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hcore : HasDerivAt
      (fun x ↦ ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / θ) ^ (-x))) - 1))
      (∑ i : Fin n, Real.exp (Real.exp (-(t i / θ) ^ (-lam))) *
        Real.exp (-(t i / θ) ^ (-lam)) * (t i / θ) ^ (-lam) * Real.log (t i / θ) /
        (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) lam :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_log_exp_exp_sub_one (hpow i)).congr_deriv (by ring)
  have h1 := ((Real.hasDerivAt_log hlam.ne').add
    ((hasDerivAt_id lam).mul_const (Real.log θ))).const_mul (n : ℝ)
  have h2 := ((hasDerivAt_id lam).add_const 1).mul_const (∑ i : Fin n, Real.log (t i))
  have htot := (((((h1.const_add ((n : ℝ) * Real.log γ)).sub_const
    ((n : ℝ) * γ * Real.log (Real.exp 1 - 1))).sub h2).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hpow i)).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hexp i)).add (hcore.const_mul (γ - 1))
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  · rw [Finset.sum_neg_distrib, div_eq_mul_inv]; ring
  · dsimp only [Pi.add_apply, Pi.sub_apply, id_eq]; rw [pgdusIWLogLikelihood_apply]

/-- Differentiability of the `PGDUS-IW` log-likelihood with respect to `λ > 0`. -/
theorem differentiableAt_pgdusIWLogLikelihood_lam {n : ℕ} {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (γ : ℝ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    DifferentiableAt ℝ (fun x ↦ pgdusIWLogLikelihood x θ γ t) lam :=
  (hasDerivAt_pgdusIWLogLikelihood_lam hlam hθ γ ht).differentiableAt

/-- Explicit partial derivative of `pgdusIWLogLikelihood` with respect to `θ > 0`. -/
theorem hasDerivAt_pgdusIWLogLikelihood_theta {n : ℕ} (lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (γ : ℝ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    HasDerivAt (fun x ↦ pgdusIWLogLikelihood lam x γ t)
      ((n : ℝ) * lam / θ - (lam / θ) * ∑ i : Fin n, (t i / θ) ^ (-lam) -
        (lam / θ) * ∑ i : Fin n, Real.exp (-(t i / θ) ^ (-lam)) * (t i / θ) ^ (-lam) -
        (γ - 1) * (lam / θ) * ∑ i : Fin n,
          Real.exp (Real.exp (-(t i / θ) ^ (-lam))) * Real.exp (-(t i / θ) ^ (-lam)) *
            (t i / θ) ^ (-lam) / (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) θ := by
  have hpow : ∀ i : Fin n, HasDerivAt (fun x : ℝ ↦ (t i / x) ^ (-lam))
      ((lam / θ) * (t i / θ) ^ (-lam)) θ := fun i ↦ by
    have hdiv_pos := div_pos (ht i) hθ
    have hbase : HasDerivAt (fun x : ℝ ↦ t i / x) (-(t i) / θ ^ 2) θ :=
      ((hasDerivAt_const θ (t i)).div (hasDerivAt_id θ) hθ.ne').congr_deriv (by simp)
    refine (hbase.rpow_const (p := -lam) (Or.inl hdiv_pos.ne')).congr_deriv ?_
    rw [Real.rpow_sub hdiv_pos (-lam) 1, Real.rpow_one]; field_simp [(ht i).ne', hθ.ne']
  have hexp : ∀ i : Fin n, HasDerivAt (fun x : ℝ ↦ Real.exp (-(t i / x) ^ (-lam)))
      (-((lam / θ) * (Real.exp (-(t i / θ) ^ (-lam)) * (t i / θ) ^ (-lam)))) θ :=
    fun i ↦ (hpow i).neg.exp.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hcore : HasDerivAt
      (fun x ↦ ∑ i : Fin n, Real.log (Real.exp (Real.exp (-(t i / x) ^ (-lam))) - 1))
      (-(lam / θ) * ∑ i : Fin n, Real.exp (Real.exp (-(t i / θ) ^ (-lam))) *
        Real.exp (-(t i / θ) ^ (-lam)) * (t i / θ) ^ (-lam) /
        (Real.exp (Real.exp (-(t i / θ) ^ (-lam))) - 1)) θ := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hasDerivAt_log_exp_exp_sub_one (hpow i)).congr_deriv (by ring)
  have h1 := (((Real.hasDerivAt_log hθ.ne').const_mul lam).const_add (Real.log lam)).const_mul
    (n : ℝ)
  have htot := (((((h1.const_add ((n : ℝ) * Real.log γ)).sub_const
    ((n : ℝ) * γ * Real.log (Real.exp 1 - 1))).sub_const
    ((lam + 1) * ∑ i : Fin n, Real.log (t i))).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hpow i)).add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hexp i)).add (hcore.const_mul (γ - 1))
  refine (htot.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  · simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum, div_eq_mul_inv]; ring
  · dsimp only [Pi.add_apply, Pi.sub_apply]; rw [pgdusIWLogLikelihood_apply]

/-- Differentiability of the `PGDUS-IW` log-likelihood with respect to `θ > 0`. -/
theorem differentiableAt_pgdusIWLogLikelihood_theta {n : ℕ} (lam : ℝ) {θ : ℝ} (hθ : 0 < θ)
    (γ : ℝ) {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) :
    DifferentiableAt ℝ (fun x ↦ pgdusIWLogLikelihood lam x γ t) θ :=
  (hasDerivAt_pgdusIWLogLikelihood_theta lam hθ γ ht).differentiableAt

/-! ### Maximum product of spacings estimation -/

/-- Probability spacings `S_i` for an ordered sample `t : Fin n → ℝ` under `PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWSpacing (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  cdfSpacing (pgdusIWCDF lam θ γ) n t i

/-- Function-level unfolding of `pgdusIWSpacing`. -/
theorem pgdusIWSpacing_def (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    pgdusIWSpacing lam θ γ t = cdfSpacing (pgdusIWCDF lam θ γ) n t := by rfl

/-- Pointwise evaluation of `pgdusIWSpacing`. -/
@[simp] theorem pgdusIWSpacing_apply (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) (i : Fin (n + 1)) :
    pgdusIWSpacing lam θ γ t i = cdfSpacing (pgdusIWCDF lam θ γ) n t i := by rfl

/-- Empty-sample spacing evaluates to `1`. -/
theorem pgdusIWSpacing_zero_sample (lam θ γ : ℝ) (t : Fin 0 → ℝ) (i : Fin 1) :
    pgdusIWSpacing lam θ γ t i = 1 := cdfSpacing_zero_sample (pgdusIWCDF lam θ γ) t i

/-- First spacing `S_0 = F(t_0)` for `n > 0`. -/
theorem pgdusIWSpacing_zero (lam θ γ : ℝ) {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) :
    pgdusIWSpacing lam θ γ t ⟨0, Nat.succ_pos n⟩ = pgdusIWCDF lam θ γ (t ⟨0, hn⟩) :=
  cdfSpacing_zero hn t

/-- Final spacing `S_n = 1 - F(t_{n-1})` for `n > 0`. -/
theorem pgdusIWSpacing_last (lam θ γ : ℝ) {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) :
    pgdusIWSpacing lam θ γ t ⟨n, Nat.lt_succ_self n⟩ =
      1 - pgdusIWCDF lam θ γ (t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := cdfSpacing_last hn t

/-- Interior spacing `S_i = F(t_i) - F(t_{i-1})` for `0 < i < n`. -/
theorem pgdusIWSpacing_interior (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) {i : ℕ} (hi0 : 0 < i)
    (hin : i < n) : pgdusIWSpacing lam θ γ t ⟨i, Nat.lt_succ_of_lt hin⟩ =
      pgdusIWCDF lam θ γ (t ⟨i, hin⟩) -
        pgdusIWCDF lam θ γ (t ⟨i - 1, (Nat.sub_lt hi0 zero_lt_one).trans hin⟩) :=
  cdfSpacing_interior t hi0 hin

/-- The `n + 1` probability spacings of `PGDUS-IW(λ, θ, γ)` sum to `1`. -/
theorem sum_pgdusIWSpacing_eq_one (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    ∑ i : Fin (n + 1), pgdusIWSpacing lam θ γ t i = 1 :=
  sum_cdfSpacing_eq_one (pgdusIWCDF lam θ γ) n t

/-- Identification of `pgdusIWCDF lam θ γ (t i)` with `(pgdusIWUnitObs lam θ t i) ^ γ`. -/
theorem pgdusIWCDF_eq_unitObs_rpow {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) (hγ : 0 < γ)
    {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (i : Fin n) :
    pgdusIWCDF lam θ γ (t i) = (pgdusIWUnitObs lam θ t i) ^ γ := by
  rw [pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht i, hlam, hθ, hγ⟩ h),
    pgdusIWUnitObs_apply]

/-- Bridge identifying `PGDUS-IW` spacings with power-family spacings on `pgdusIWUnitObs`. -/
theorem pgdusIWSpacing_eq_cdfSpacing_pow {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) {n : ℕ} {t : Fin n → ℝ} (ht : ∀ j, 0 < t j) (i : Fin (n + 1)) :
    pgdusIWSpacing lam θ γ t i = cdfSpacing (fun u ↦ u ^ γ) n (pgdusIWUnitObs lam θ t) i := by
  rw [pgdusIWSpacing_apply, cdfSpacing_apply, cdfSpacing_apply]
  split_ifs <;> simp only [pgdusIWCDF_eq_unitObs_rpow hlam hθ hγ ht]

/-- Strict positivity of every `PGDUS-IW` spacing for a strictly increasing positive sample. -/
theorem pgdusIWSpacing_pos_of_strictMono {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) {n : ℕ} {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j)
    (i : Fin (n + 1)) : 0 < pgdusIWSpacing lam θ γ t i := by
  rw [pgdusIWSpacing_eq_cdfSpacing_pow hlam hθ hγ ht_pos i]
  refine cdfSpacing_pos_of_strictMono (strictMono_pgdusIWUnitObs hlam hθ ht_mono ht_pos)
    (fun j ↦ ?_) (fun a ha _ _ hab ↦ ?_) i
  · have hm := pgdusIWUnitObs_mem_Ioo lam hθ ht_pos j
    exact ⟨Real.rpow_pos_of_pos hm.1 γ, Real.rpow_lt_one hm.1.le hm.2 hγ⟩
  · rcases ha with ⟨j, rfl⟩
    exact Real.rpow_lt_rpow (pgdusIWUnitObs_mem_Ioo lam hθ ht_pos j).1.le hab hγ

/-- Geometric-mean product of spacings `PS(λ, θ, γ)` for `PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWProductOfSpacings (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  productOfSpacings (pgdusIWCDF lam θ γ) n t

/-- Function-level unfolding of `pgdusIWProductOfSpacings`. -/
theorem pgdusIWProductOfSpacings_def (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    pgdusIWProductOfSpacings lam θ γ t = productOfSpacings (pgdusIWCDF lam θ γ) n t := by rfl

/-- Pointwise evaluation of `pgdusIWProductOfSpacings`. -/
@[simp] theorem pgdusIWProductOfSpacings_apply (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    pgdusIWProductOfSpacings lam θ γ t = productOfSpacings (pgdusIWCDF lam θ γ) n t := by rfl

/-- Positivity of `pgdusIWProductOfSpacings` on strictly increasing positive samples. -/
theorem pgdusIWProductOfSpacings_pos_of_strictMono {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) {n : ℕ} {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    0 < pgdusIWProductOfSpacings lam θ γ t := by
  rw [pgdusIWProductOfSpacings_apply, productOfSpacings_apply]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦
    pgdusIWSpacing_pos_of_strictMono hlam hθ hγ ht_mono ht_pos i) _

/-- AM--GM upper bound `pgdusIWProductOfSpacings lam θ γ t ≤ (n + 1)⁻¹`. -/
theorem pgdusIWProductOfSpacings_le_inv_succ {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) {n : ℕ} {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    pgdusIWProductOfSpacings lam θ γ t ≤ ((n + 1 : ℝ))⁻¹ :=
  productOfSpacings_le_inv_succ fun i ↦
    (pgdusIWSpacing_pos_of_strictMono hlam hθ hγ ht_mono ht_pos i).le

/-- Average log-product-of-spacings objective `ln PS(λ, θ, γ)` for `PGDUS-IW(λ, θ, γ)`. -/
def pgdusIWLogProductOfSpacings (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  logProductOfSpacings (pgdusIWCDF lam θ γ) n t

/-- Function-level unfolding of `pgdusIWLogProductOfSpacings`. -/
theorem pgdusIWLogProductOfSpacings_def (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    pgdusIWLogProductOfSpacings lam θ γ t =
      logProductOfSpacings (pgdusIWCDF lam θ γ) n t := by rfl

/-- Pointwise evaluation of `pgdusIWLogProductOfSpacings`. -/
@[simp] theorem pgdusIWLogProductOfSpacings_apply (lam θ γ : ℝ) {n : ℕ} (t : Fin n → ℝ) :
    pgdusIWLogProductOfSpacings lam θ γ t =
      logProductOfSpacings (pgdusIWCDF lam θ γ) n t := by rfl

/-- Logarithm identity `ln PS = Real.log (PS)` on strictly increasing positive samples. -/
theorem pgdusIWLogProductOfSpacings_eq_log_productOfSpacings {lam θ γ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ} {t : Fin n → ℝ} (ht_mono : StrictMono t)
    (ht_pos : ∀ j, 0 < t j) :
    pgdusIWLogProductOfSpacings lam θ γ t = Real.log (pgdusIWProductOfSpacings lam θ γ t) :=
  logProductOfSpacings_eq_log_productOfSpacings fun i ↦
    pgdusIWSpacing_pos_of_strictMono hlam hθ hγ ht_mono ht_pos i

/-- Logarithmic AM--GM upper bound `ln PS ≤ -Real.log (n + 1)`. -/
theorem pgdusIWLogProductOfSpacings_le_neg_log_succ {lam θ γ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) {n : ℕ} {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    pgdusIWLogProductOfSpacings lam θ γ t ≤ -Real.log (n + 1) :=
  logProductOfSpacings_le_neg_log_succ fun i ↦
    pgdusIWSpacing_pos_of_strictMono hlam hθ hγ ht_mono ht_pos i

/-- Bridge identifying `pgdusIWLogProductOfSpacings` with the power-family objective. -/
theorem pgdusIWLogProductOfSpacings_eq_logProductOfSpacings_pow {lam θ γ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ} {t : Fin n → ℝ} (ht : ∀ j, 0 < t j) :
    pgdusIWLogProductOfSpacings lam θ γ t =
      logProductOfSpacings (fun u ↦ u ^ γ) n (pgdusIWUnitObs lam θ t) := by
  rw [pgdusIWLogProductOfSpacings_apply, logProductOfSpacings_apply, logProductOfSpacings_apply]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pgdusIWSpacing_apply, pgdusIWSpacing_eq_cdfSpacing_pow hlam hθ hγ ht i]

/-- Decomposition of `pgdusIWLogProductOfSpacings` into tail and interior spacings for `n > 0`. -/
theorem pgdusIWLogProductOfSpacings_eq_sum (lam θ γ : ℝ) {n : ℕ} (hn : 0 < n)
    (t : Fin n → ℝ) :
    pgdusIWLogProductOfSpacings lam θ γ t =
      ((n + 1 : ℝ))⁻¹ * (Real.log (pgdusIWCDF lam θ γ (t ⟨0, hn⟩)) +
        Real.log (1 - pgdusIWCDF lam θ γ (t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) +
        ∑ i : Fin (n - 1), Real.log
          (pgdusIWCDF lam θ γ (t ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
            pgdusIWCDF lam θ γ (t ⟨(i : ℕ), i.isLt.trans (Nat.sub_lt hn zero_lt_one)⟩))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pgdusIWLogProductOfSpacings_apply, logProductOfSpacings_apply,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have h0 : cdfSpacing (pgdusIWCDF lam θ γ) (m + 1) t (Fin.castSucc 0) =
      pgdusIWCDF lam θ γ (t ⟨0, hn⟩) := by simp [Fin.castSucc]
  have hlast : cdfSpacing (pgdusIWCDF lam θ γ) (m + 1) t (Fin.last (m + 1)) =
      1 - pgdusIWCDF lam θ γ (t ⟨m, Nat.lt_succ_self m⟩) := by simp [Fin.last]
  have hint : ∀ i : Fin m, cdfSpacing (pgdusIWCDF lam θ γ) (m + 1) t i.succ.castSucc =
      pgdusIWCDF lam θ γ (t ⟨(i : ℕ) + 1, Nat.succ_lt_succ i.isLt⟩) -
        pgdusIWCDF lam θ γ (t ⟨(i : ℕ), Nat.lt_succ_of_lt i.isLt⟩) := fun i ↦ by
    simpa [Fin.castSucc, Fin.succ] using cdfSpacing_interior (F := pgdusIWCDF lam θ γ) t
      (Nat.succ_pos (i : ℕ)) (Nat.succ_lt_succ i.isLt)
  simp only [Nat.succ_sub_one]; rw [h0, hlast]; simp_rw [hint]; ring

/-- Expanded closed form of `pgdusIWLogProductOfSpacings` for `n > 0` on strictly increasing
positive samples. -/
theorem pgdusIWLogProductOfSpacings_eq_expanded {lam θ γ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ : 0 < γ) {n : ℕ} (hn : 0 < n) {t : Fin n → ℝ}
    (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    pgdusIWLogProductOfSpacings lam θ γ t = ((n + 1 : ℝ))⁻¹ *
      (γ * Real.log (Real.exp (Real.exp (-(t ⟨0, hn⟩ / θ) ^ (-lam))) - 1) +
        Real.log ((Real.exp 1 - 1) ^ γ - (Real.exp (Real.exp
          (-(t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ / θ) ^ (-lam))) - 1) ^ γ) +
        ∑ i : Fin (n - 1), Real.log ((Real.exp (Real.exp
            (-(t ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩ / θ) ^ (-lam))) - 1) ^ γ -
          (Real.exp (Real.exp (-(t ⟨(i : ℕ), i.isLt.trans (Nat.sub_lt hn zero_lt_one)⟩ /
            θ) ^ (-lam))) - 1) ^ γ) -
        (n + 1 : ℝ) * γ * Real.log (Real.exp 1 - 1)) := by
  rw [pgdusIWLogProductOfSpacings_eq_sum lam θ γ hn t]; congr 1
  set E : ℝ := Real.exp 1 - 1
  have hE : 0 < E := exp_one_sub_one_pos
  have hc : ∀ j, 0 < pgdusIWCore lam θ (t j) := fun j ↦ pgdusIWCore_pos lam θ (t j)
  have hcdf : ∀ j, pgdusIWCDF lam θ γ (t j) = pgdusIWCore lam θ (t j) ^ γ / E ^ γ := fun j ↦ by
    rw [pgdusIWCDF_eq_unitObs_rpow hlam hθ hγ ht_pos j, pgdusIWUnitObs_apply, ← pgdusIWCore_apply,
      Real.div_rpow (hc j).le hE.le]
  have h0 : Real.log (pgdusIWCDF lam θ γ (t ⟨0, hn⟩)) =
      γ * Real.log (pgdusIWCore lam θ (t ⟨0, hn⟩)) - γ * Real.log E := by
    rw [hcdf, Real.log_div (Real.rpow_pos_of_pos (hc _) γ).ne'
      (Real.rpow_pos_of_pos hE γ).ne', Real.log_rpow (hc _), Real.log_rpow hE]
  have hl : Real.log (1 - pgdusIWCDF lam θ γ (t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)) =
      Real.log (E ^ γ - pgdusIWCore lam θ (t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ γ) -
        γ * Real.log E := by
    have hlp : 0 < E ^ γ - pgdusIWCore lam θ (t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) ^ γ :=
      sub_pos.mpr (Real.rpow_lt_rpow (hc _).le (pgdusIWCore_lt lam hθ (ht_pos _)) hγ)
    rw [hcdf, one_sub_div (Real.rpow_pos_of_pos hE γ).ne',
      Real.log_div hlp.ne' (Real.rpow_pos_of_pos hE γ).ne', Real.log_rpow hE]
  have hi : ∀ i : Fin (n - 1),
      Real.log (pgdusIWCDF lam θ γ (t ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
          pgdusIWCDF lam θ γ (t ⟨(i : ℕ), i.isLt.trans (Nat.sub_lt hn zero_lt_one)⟩)) =
        Real.log (pgdusIWCore lam θ (t ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩) ^ γ -
          pgdusIWCore lam θ (t ⟨(i : ℕ), i.isLt.trans (Nat.sub_lt hn zero_lt_one)⟩) ^ γ) -
          γ * Real.log E := fun i ↦ by
    let j₁ : Fin n := ⟨(i : ℕ) + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    let j₀ : Fin n := ⟨(i : ℕ), i.isLt.trans (Nat.sub_lt hn zero_lt_one)⟩
    have hd : 0 < pgdusIWCore lam θ (t j₁) ^ γ - pgdusIWCore lam θ (t j₀) ^ γ :=
      sub_pos.mpr (Real.rpow_lt_rpow (hc j₀).le (pgdusIWCore_strictMono_t hlam hθ (ht_pos j₀)
        (ht_mono (Fin.mk_lt_mk.mpr (Nat.lt_add_one (i : ℕ))))) hγ)
    rw [hcdf j₁, hcdf j₀, ← sub_div, Real.log_div hd.ne' (Real.rpow_pos_of_pos hE γ).ne',
      Real.log_rpow hE]
  rw [h0, hl]; simp_rw [hi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pgdusIWCore_apply, Nat.cast_sub (Nat.succ_le_of_lt hn),
    Nat.cast_one]; ring

/-- Strict concavity of `γ ↦ pgdusIWLogProductOfSpacings lam θ γ t` on `(0, ∞)`. -/
theorem strictConcaveOn_pgdusIWLogProductOfSpacings_gam {n : ℕ} (hn : 0 < n) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t : Fin n → ℝ} (ht_mono : StrictMono t)
    (ht_pos : ∀ j, 0 < t j) :
    StrictConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) := by
  refine (strictConcaveOn_logProductOfSpacings_pow hn
    (strictMono_pgdusIWUnitObs hlam hθ ht_mono ht_pos)
    (fun j ↦ pgdusIWUnitObs_mem_Ioo lam hθ ht_pos j)).congr ?_
  intro γ (hγ : 0 < γ)
  exact (pgdusIWLogProductOfSpacings_eq_logProductOfSpacings_pow hlam hθ hγ ht_pos).symm

/-- Existence and uniqueness of the global maximizer of `pgdusIWLogProductOfSpacings` in `γ`. -/
theorem existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam {n : ℕ} (hn : 0 < n)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t : Fin n → ℝ} (ht_mono : StrictMono t)
    (ht_pos : ∀ j, 0 < t j) :
    ∃! γ ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ)) γ := by
  have heq : ∀ γ ∈ Set.Ioi (0 : ℝ), pgdusIWLogProductOfSpacings lam θ γ t =
      logProductOfSpacings (fun u ↦ u ^ γ) n (pgdusIWUnitObs lam θ t) :=
    fun γ (hγ : 0 < γ) ↦ pgdusIWLogProductOfSpacings_eq_logProductOfSpacings_pow hlam hθ hγ ht_pos
  obtain ⟨γ₀, ⟨hγ₀, hmax₀⟩, huniq⟩ := existsUnique_isMaxOn_logProductOfSpacings_pow hn
    (strictMono_pgdusIWUnitObs hlam hθ ht_mono ht_pos)
    (fun j ↦ pgdusIWUnitObs_mem_Ioo lam hθ ht_pos j)
  refine ⟨γ₀, ⟨hγ₀, fun γ hγ ↦ ?_⟩, fun γ ⟨hγ, hmax⟩ ↦ huniq γ ⟨hγ, fun x hx ↦ ?_⟩⟩
  · change pgdusIWLogProductOfSpacings lam θ γ t ≤ pgdusIWLogProductOfSpacings lam θ γ₀ t
    rw [heq γ hγ, heq γ₀ hγ₀]; exact hmax₀ hγ
  · change logProductOfSpacings (fun u ↦ u ^ x) n _ ≤ logProductOfSpacings (fun u ↦ u ^ γ) n _
    rw [← heq x hx, ← heq γ hγ]; exact hmax hx

/-- MPSE `γ̂^{MPSE}` of `γ` given `λ` and `θ`, totalized to `0` if no positive maximizer exists. -/
def pgdusIWGamMPSE {n : ℕ} (lam θ : ℝ) (t : Fin n → ℝ) : ℝ :=
  @dite ℝ (∃ γ ∈ Set.Ioi (0 : ℝ),
      IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ)) γ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- Function-level unfolding of `pgdusIWGamMPSE`. -/
theorem pgdusIWGamMPSE_def {n : ℕ} (lam θ : ℝ) :
    pgdusIWGamMPSE (n := n) lam θ = fun t ↦
      @dite ℝ (∃ γ ∈ Set.Ioi (0 : ℝ),
          IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ)) γ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Pointwise evaluation of `pgdusIWGamMPSE`. -/
theorem pgdusIWGamMPSE_apply {n : ℕ} (lam θ : ℝ) (t : Fin n → ℝ) :
    pgdusIWGamMPSE lam θ t =
      @dite ℝ (∃ γ ∈ Set.Ioi (0 : ℝ),
          IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ)) γ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := by rfl

/-- Specification of `pgdusIWGamMPSE` on nonempty strictly increasing positive samples. -/
theorem pgdusIWGamMPSE_spec {n : ℕ} (hn : 0 < n) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    pgdusIWGamMPSE lam θ t ∈ Set.Ioi (0 : ℝ) ∧
      IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ))
        (pgdusIWGamMPSE lam θ t) := by
  have hex := (existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam
    hn hlam hθ ht_mono ht_pos).exists
  rw [pgdusIWGamMPSE_apply, @dite_eq_left _ (Classical.propDecidable _) hex]
  exact Classical.choose_spec hex

/-- Strict positivity of `pgdusIWGamMPSE lam θ t`. -/
theorem pgdusIWGamMPSE_pos {n : ℕ} (hn : 0 < n) {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    0 < pgdusIWGamMPSE lam θ t :=
  (pgdusIWGamMPSE_spec hn hlam hθ ht_mono ht_pos).1

/-- `pgdusIWGamMPSE lam θ t` globally maximizes `pgdusIWLogProductOfSpacings` on `(0, ∞)`. -/
theorem isMaxOn_pgdusIWGamMPSE {n : ℕ} (hn : 0 < n) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j) :
    IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ))
      (pgdusIWGamMPSE lam θ t) :=
  (pgdusIWGamMPSE_spec hn hlam hθ ht_mono ht_pos).2

/-- Uniqueness of the positive MPSE maximizer `pgdusIWGamMPSE lam θ t`. -/
theorem eq_pgdusIWGamMPSE_of_isMaxOn {n : ℕ} (hn : 0 < n) {lam θ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) {t : Fin n → ℝ} (ht_mono : StrictMono t) (ht_pos : ∀ j, 0 < t j)
    {γ : ℝ} (hγ : γ ∈ Set.Ioi (0 : ℝ))
    (hmax : IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ)) γ) :
    γ = pgdusIWGamMPSE lam θ t := by
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isMaxOn_pgdusIWLogProductOfSpacings_gam hn hlam hθ ht_mono ht_pos
  exact (huniq γ ⟨hγ, hmax⟩).trans
    (huniq (pgdusIWGamMPSE lam θ t) (pgdusIWGamMPSE_spec hn hlam hθ ht_mono ht_pos)).symm

/-- `pgdusIWGamMPSE lam θ t` globally maximizes `pgdusIWProductOfSpacings` on `(0, ∞)`. -/
theorem isMaxOn_pgdusIWProductOfSpacings_pgdusIWGamMPSE {n : ℕ} (hn : 0 < n) {lam θ : ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ) {t : Fin n → ℝ} (ht_mono : StrictMono t)
    (ht_pos : ∀ j, 0 < t j) :
    IsMaxOn (fun γ ↦ pgdusIWProductOfSpacings lam θ γ t) (Set.Ioi (0 : ℝ))
      (pgdusIWGamMPSE lam θ t) := by
  intro γ (hγ : 0 < γ)
  change pgdusIWProductOfSpacings lam θ γ t ≤
    pgdusIWProductOfSpacings lam θ (pgdusIWGamMPSE lam θ t) t
  have hγ₀ := pgdusIWGamMPSE_pos hn hlam hθ ht_mono ht_pos
  rw [← Real.log_le_log_iff (pgdusIWProductOfSpacings_pos_of_strictMono hlam hθ hγ ht_mono ht_pos)
    (pgdusIWProductOfSpacings_pos_of_strictMono hlam hθ hγ₀ ht_mono ht_pos),
    ← pgdusIWLogProductOfSpacings_eq_log_productOfSpacings hlam hθ hγ ht_mono ht_pos,
    ← pgdusIWLogProductOfSpacings_eq_log_productOfSpacings hlam hθ hγ₀ ht_mono ht_pos]
  exact isMaxOn_pgdusIWGamMPSE hn hlam hθ ht_mono ht_pos hγ

/-- Vanishing of the log-PS score derivative in `γ` at `pgdusIWGamMPSE lam θ t`. -/
theorem deriv_pgdusIWLogProductOfSpacings_pgdusIWGamMPSE_eq_zero {n : ℕ} (hn : 0 < n)
    {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {t : Fin n → ℝ} (ht_mono : StrictMono t)
    (ht_pos : ∀ j, 0 < t j) :
    deriv (fun γ ↦ pgdusIWLogProductOfSpacings lam θ γ t) (pgdusIWGamMPSE lam θ t) = 0 :=
  ((isMaxOn_pgdusIWGamMPSE hn hlam hθ ht_mono ht_pos).isLocalMax
    (isOpen_Ioi.mem_nhds (pgdusIWGamMPSE_pos hn hlam hθ ht_mono ht_pos))).deriv_eq_zero

private lemma differentiableAt_pgdusIWCDF_lam {lam θ γ t : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) (ht : 0 < t) : DifferentiableAt ℝ (fun x ↦ pgdusIWCDF x θ γ t) lam := by
  have heq : (fun x : ℝ ↦ pgdusIWCDF x θ γ t) =ᶠ[𝓝 lam] fun x ↦
      ((Real.exp (Real.exp (-Real.exp (Real.log (t / θ) * (-x)))) - 1) / (Real.exp 1 - 1)) ^ γ := by
    filter_upwards [Ioi_mem_nhds hlam] with x (hx : 0 < x)
    rw [pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht, hx, hθ, hγ⟩ h),
      Real.rpow_def_of_pos (div_pos ht hθ) (-x)]
  have hne : (Real.exp (Real.exp (-Real.exp (Real.log (t / θ) * (-lam)))) - 1) /
      (Real.exp 1 - 1) ≠ 0 := by
    rw [← Real.rpow_def_of_pos (div_pos ht hθ) (-lam), ← pgdusIWCore_apply]
    exact (div_pos (pgdusIWCore_pos lam θ t) exp_one_sub_one_pos).ne'
  exact ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ ↦ (Real.exp (Real.exp
    (-Real.exp (Real.log (t / θ) * (-x)))) - 1) / (Real.exp 1 - 1)) lam).rpow_const
    (Or.inl hne)).congr_of_eventuallyEq heq

private lemma differentiableAt_pgdusIWCDF_theta {lam θ γ t : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) (ht : 0 < t) : DifferentiableAt ℝ (fun x ↦ pgdusIWCDF lam x γ t) θ := by
  have heq : (fun x : ℝ ↦ pgdusIWCDF lam x γ t) =ᶠ[𝓝 θ] fun x ↦
      ((Real.exp (Real.exp (-(t / x) ^ (-lam))) - 1) / (Real.exp 1 - 1)) ^ γ := by
    filter_upwards [Ioi_mem_nhds hθ] with x (hx : 0 < x)
    rw [pgdusIWCDF_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht, hlam, hx, hγ⟩ h)]
  have hpow : DifferentiableAt ℝ (fun x : ℝ ↦ (t / x) ^ (-lam)) θ :=
    ((differentiableAt_const t).div differentiableAt_id hθ.ne').rpow_const
      (Or.inl (div_pos ht hθ).ne')
  have hne : (Real.exp (Real.exp (-(t / θ) ^ (-lam))) - 1) / (Real.exp 1 - 1) ≠ 0 := by
    rw [← pgdusIWCore_apply]; exact (div_pos (pgdusIWCore_pos lam θ t) exp_one_sub_one_pos).ne'
  exact ((((hpow.neg.exp).exp.sub_const 1).div_const _).rpow_const
    (Or.inl hne)).congr_of_eventuallyEq heq

private lemma differentiableAt_cdfSpacing {F : ℝ → ℝ → ℝ} {n : ℕ} {t : Fin n → ℝ} {a : ℝ}
    (hF : ∀ j : Fin n, DifferentiableAt ℝ (fun x ↦ F x (t j)) a) (i : Fin (n + 1)) :
    DifferentiableAt ℝ (fun x ↦ cdfSpacing (F x) n t i) a := by
  by_cases h0 : (i : ℕ) = 0
  · by_cases hn0 : 0 < n
    · convert hF ⟨0, hn0⟩ using 1; ext x; simp [cdfSpacing_apply, h0, hn0]
    · exact (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp [cdfSpacing_apply, h0, hn0])
  · by_cases hn : (i : ℕ) = n
    · have hn0 : 0 < n := Nat.pos_of_ne_zero (hn ▸ h0)
      convert (hF ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩).const_sub 1 using 1
      ext x; simp [cdfSpacing_apply, hn, hn0.ne']
    · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero h0
      have hilt : (i : ℕ) < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hn
      convert (hF ⟨(i : ℕ), hilt⟩).sub
        (hF ⟨(i : ℕ) - 1, (Nat.sub_lt hipos zero_lt_one).trans hilt⟩) using 1
      ext x; simp [cdfSpacing_apply, h0, hn]

/-- Differentiability of `pgdusIWLogProductOfSpacings` with respect to `λ > 0`. -/
theorem differentiableAt_pgdusIWLogProductOfSpacings_lam {n : ℕ} {lam θ γ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ : 0 < γ) {t : Fin n → ℝ} (ht_mono : StrictMono t)
    (ht_pos : ∀ j, 0 < t j) :
    DifferentiableAt ℝ (fun x ↦ pgdusIWLogProductOfSpacings x θ γ t) lam := by
  simp_rw [pgdusIWLogProductOfSpacings_apply, logProductOfSpacings_apply]
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_) _
  exact (differentiableAt_cdfSpacing (fun j ↦ differentiableAt_pgdusIWCDF_lam hlam hθ hγ (ht_pos j))
    i).log (pgdusIWSpacing_pos_of_strictMono hlam hθ hγ ht_mono ht_pos i).ne'

/-- Differentiability of `pgdusIWLogProductOfSpacings` with respect to `θ > 0`. -/
theorem differentiableAt_pgdusIWLogProductOfSpacings_theta {n : ℕ} {lam θ γ : ℝ} (hlam : 0 < lam)
    (hθ : 0 < θ) (hγ : 0 < γ) {t : Fin n → ℝ} (ht_mono : StrictMono t)
    (ht_pos : ∀ j, 0 < t j) :
    DifferentiableAt ℝ (fun x ↦ pgdusIWLogProductOfSpacings lam x γ t) θ := by
  simp_rw [pgdusIWLogProductOfSpacings_apply, logProductOfSpacings_apply]
  refine DifferentiableAt.const_mul (DifferentiableAt.fun_sum fun i _ ↦ ?_) _
  exact (differentiableAt_cdfSpacing
    (fun j ↦ differentiableAt_pgdusIWCDF_theta hlam hθ hγ (ht_pos j)) i).log
    (pgdusIWSpacing_pos_of_strictMono hlam hθ hγ ht_mono ht_pos i).ne'

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity witness for a single unit observation at `λ = 1`, `θ = 1`: both
`pgdusIWGamMLE` and `pgdusIWGamMPSE` are strictly positive unique global maximizers on `(0, ∞)`. -/
theorem existsUnique_isMaxOn_pgdusIW_one_sample :
    let t₁ : Fin 1 → ℝ := fun _ ↦ 1
    0 < pgdusIWGamMLE 1 1 t₁ ∧
      IsMaxOn (fun γ ↦ pgdusIWLogLikelihood 1 1 γ t₁) (Set.Ioi (0 : ℝ))
        (pgdusIWGamMLE 1 1 t₁) ∧
      (∀ γ ∈ Set.Ioi (0 : ℝ), IsMaxOn (fun γ ↦ pgdusIWLogLikelihood 1 1 γ t₁)
        (Set.Ioi (0 : ℝ)) γ → γ = pgdusIWGamMLE 1 1 t₁) ∧
      deriv (fun γ ↦ pgdusIWLogLikelihood 1 1 γ t₁) (pgdusIWGamMLE 1 1 t₁) = 0 ∧
      0 < pgdusIWGamMPSE 1 1 t₁ ∧
      IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings 1 1 γ t₁) (Set.Ioi (0 : ℝ))
        (pgdusIWGamMPSE 1 1 t₁) ∧
      (∀ γ ∈ Set.Ioi (0 : ℝ), IsMaxOn (fun γ ↦ pgdusIWLogProductOfSpacings 1 1 γ t₁)
        (Set.Ioi (0 : ℝ)) γ → γ = pgdusIWGamMPSE 1 1 t₁) ∧
      deriv (fun γ ↦ pgdusIWLogProductOfSpacings 1 1 γ t₁) (pgdusIWGamMPSE 1 1 t₁) = 0 := by
  let t₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hm : StrictMono t₁ := fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne
  have hp : ∀ j : Fin 1, 0 < t₁ j := fun _ ↦ zero_lt_one
  obtain ⟨_, _, hmle⟩ := existsUnique_isMaxOn_pgdusIWLogLikelihood_gam zero_lt_one 1 zero_lt_one hp
  exact ⟨pgdusIWGamMLE_pos zero_lt_one 1 zero_lt_one hp,
    isMaxOn_pgdusIWGamMLE zero_lt_one 1 zero_lt_one hp, fun γ hγ hmax ↦ (hmle γ ⟨hγ, hmax⟩).trans
      (hmle _ ⟨pgdusIWGamMLE_pos zero_lt_one 1 zero_lt_one hp,
        isMaxOn_pgdusIWGamMLE zero_lt_one 1 zero_lt_one hp⟩).symm,
    deriv_pgdusIWLogLikelihood_pgdusIWGamMLE_eq_zero zero_lt_one 1 zero_lt_one hp,
    pgdusIWGamMPSE_pos zero_lt_one zero_lt_one zero_lt_one hm hp,
    isMaxOn_pgdusIWGamMPSE zero_lt_one zero_lt_one zero_lt_one hm hp,
    fun γ hγ hmax ↦ eq_pgdusIWGamMPSE_of_isMaxOn zero_lt_one zero_lt_one zero_lt_one hm hp hγ hmax,
    deriv_pgdusIWLogProductOfSpacings_pgdusIWGamMPSE_eq_zero
      zero_lt_one zero_lt_one zero_lt_one hm hp⟩

end Papers.arxiv_2504_12307
