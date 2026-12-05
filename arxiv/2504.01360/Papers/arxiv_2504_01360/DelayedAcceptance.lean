module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiliang Deng, Haiyang Liu, Xiaofei Guan,
   Zhiyuan Wang, Xiaomei Yang, "A persistent-homology-based Bayesian prior for potential
   coefficient reconstruction in an elliptic PDE", arXiv:2504.01360,
   https://arxiv.org/abs/2504.01360, DOI: https://doi.org/10.1007/s11222-026-10890-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# Two-Stage Delayed-Acceptance Preconditioned Crank–Nicolson MCMC (`arXiv:2504.01360`, Section 5)

Formalization of the positive delayed-acceptance pCN theory in Section 5 (*Delayed Acceptance
Metropolis–Hastings Algorithm*, `sn-article.tex`, lines 1266–1325)
on arbitrary state spaces and second-countable real Banach spaces, built on
`PaperLib.Probability.MonteCarlo.DelayedAcceptance` and
`PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson`.

## Main declarations

* `Papers.«arxiv-2504.01360».splitPotential`, `Papers.«arxiv-2504.01360».splitPotential_add_mul`,
  `Papers.«arxiv-2504.01360».daStageOneAccept`, `Papers.«arxiv-2504.01360».daStageTwoAccept`,
  `Papers.«arxiv-2504.01360».daTargetAccept`,
  `Papers.«arxiv-2504.01360».ennreal_ofReal_daStageOneAccept_eq_gibbsAcceptProb`,
  `Papers.«arxiv-2504.01360».ennreal_ofReal_daStageOneAccept_eq_mhAcceptProb`,
  `Papers.«arxiv-2504.01360».ennreal_ofReal_daStageTwoAccept_eq_delayedAcceptanceProb`.
* `Papers.«arxiv-2504.01360».daStageOneAccept_mul_daStageTwoAccept_le_standardMH`,
  `Papers.«arxiv-2504.01360».daStageOneAccept_mul_daStageTwoAccept_eq_standardMH_iff`,
  `Papers.«arxiv-2504.01360».daStageOneAccept_mul_daStageTwoAccept_antitone`,
  `Papers.«arxiv-2504.01360».daStageOneAccept_antitone_of_le`.
* `Papers.«arxiv-2504.01360».daPcnKernel`, `Papers.«arxiv-2504.01360».daPcnChainKernel`,
  `Papers.«arxiv-2504.01360».isMarkovKernel_daPcnKernel`,
  `Papers.«arxiv-2504.01360».daPcnKernel_apply_of_notMem`,
  `Papers.«arxiv-2504.01360».isReversible_daPcnKernel_gibbsPosterior`,
  `Papers.«arxiv-2504.01360».invariant_daPcnKernel_gibbsPosterior`,
  `Papers.«arxiv-2504.01360».daPcnKernel_zero`,
  `Papers.«arxiv-2504.01360».invariant_daPcnChainKernel_gibbsPosterior`,
  `Papers.«arxiv-2504.01360».measurePreserving_shift_markovChainLaw_daPcn`.

## Source correspondence

* `sn-article.tex`, Section 5 (lines 1266–1325):
  * `\label{evn25}`: `splitPotential`, `splitPotential_add_mul`.
  * `\label{prob26}`: `daStageOneAccept`, `ennreal_ofReal_daStageOneAccept_eq_gibbsAcceptProb`,
    `ennreal_ofReal_daStageOneAccept_eq_mhAcceptProb`.
  * Eq. (27): `daStageTwoAccept`, `ennreal_ofReal_daStageTwoAccept_eq_gibbsAcceptProb`,
    `ennreal_ofReal_daStageTwoAccept_eq_delayedAcceptanceProb`.
  * Repaired Eq. (28) & $a$-monotonicity: `daTargetAccept`,
    `daStageOneAccept_mul_daStageTwoAccept_le_standardMH`,
    `daStageOneAccept_mul_daStageTwoAccept_eq_standardMH_iff`,
    `daStageOneAccept_mul_daStageTwoAccept_antitone`, `daStageOneAccept_antitone_of_le`.
  * $a = 0$ reduction: `daPcnKernel_zero`, `daPcnChainKernel_zero_eq`.
  * Algorithm 1 `\label{alg3}` (MH self-stay transition kernel & finite-step chain):
    `daPcnKernel`, `daPcnChainKernel`, `isMarkovKernel_daPcnKernel`,
    `isReversible_daPcnKernel_gibbsPosterior`, `invariant_daPcnKernel_gibbsPosterior`,
    `invariant_daPcnChainKernel_gibbsPosterior`,
    `measurePreserving_shift_markovChainLaw_daPcn`.

## Source notes

* See `Papers.«arxiv-2504.01360».DelayedAcceptanceErrata` and
  `README.md#formalization-notes` for formal disproofs and continuum/two-point witnesses of
  Notes 2–4 (Eq. (28) equality claim, $a$-independence claim, and Algorithm 1 Step 4
  rejection-resampling).
-/

public section

namespace Papers.arxiv_2504_01360

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### 1. Factorized Potential and Two-Stage Acceptance Probabilities -/

section FactorizedPotential

variable {Θ : Type*}

/-- Split residual potential $\varphi_a(q) = \Phi(q) + (1 - a) R(q)$ in
$\Phi(q) + R(q) = \varphi_a(q) + a R(q)$. -/
def splitPotential (Φ R : Θ → ℝ) (a : ℝ) (q : Θ) : ℝ := Φ q + (1 - a) * R q

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».splitPotential`. -/
theorem splitPotential_def (Φ R : Θ → ℝ) (a : ℝ) :
    splitPotential Φ R a = fun q ↦ Φ q + (1 - a) * R q := by rfl

@[simp, grind =] theorem splitPotential_apply (Φ R : Θ → ℝ) (a : ℝ) (q : Θ) :
    splitPotential Φ R a q = Φ q + (1 - a) * R q := by rfl

/-- Exact additive potential splitting $\Phi(q) + R(q) = \varphi_a(q) + a R(q)$. -/
theorem splitPotential_add_mul (Φ R : Θ → ℝ) (a : ℝ) (q : Θ) :
    Φ q + R q = splitPotential Φ R a q + a * R q := by simp only [splitPotential_apply]; ring

/-- Stage-1 pre-screening acceptance probability
$\upsilon_1(q, q') = \min\bigl(1, \exp(-a (R(q') - R(q)))\bigr)$. -/
noncomputable def daStageOneAccept (R : Θ → ℝ) (a : ℝ) (q q' : Θ) : ℝ :=
  min 1 (Real.exp (-a * (R q' - R q)))

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».daStageOneAccept`. -/
theorem daStageOneAccept_def (R : Θ → ℝ) (a : ℝ) :
    daStageOneAccept R a = fun q q' ↦ min 1 (Real.exp (-a * (R q' - R q))) := by rfl

@[simp, grind =] theorem daStageOneAccept_apply (R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    daStageOneAccept R a q q' = min 1 (Real.exp (-a * (R q' - R q))) := by rfl

/-- Nonnegativity of `Papers.«arxiv-2504.01360».daStageOneAccept`. -/
theorem daStageOneAccept_nonneg (R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    0 ≤ daStageOneAccept R a q q' := le_min zero_le_one (Real.exp_nonneg _)

/-- Unit upper bound for `Papers.«arxiv-2504.01360».daStageOneAccept`. -/
theorem daStageOneAccept_le_one (R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    daStageOneAccept R a q q' ≤ 1 := min_le_left 1 _

theorem daStageOneAccept_zero (R : Θ → ℝ) (q q' : Θ) :
    daStageOneAccept R 0 q q' = 1 := by simp [daStageOneAccept_apply]

theorem daStageOneAccept_self (R : Θ → ℝ) (a : ℝ) (q : Θ) :
    daStageOneAccept R a q q = 1 := by simp [daStageOneAccept_apply]

@[fun_prop] theorem measurable_uncurry_daStageOneAccept [MeasurableSpace Θ] {R : Θ → ℝ}
    (hR : Measurable R) (a : ℝ) : Measurable (Function.uncurry (daStageOneAccept R a)) := by
  change Measurable (fun p : Θ × Θ ↦ min 1 (Real.exp (-a * (R p.2 - R p.1)))); fun_prop

@[fun_prop] theorem measurable_daStageOneAccept_right [MeasurableSpace Θ] {R : Θ → ℝ}
    (hR : Measurable R) (a : ℝ) (q : Θ) : Measurable (daStageOneAccept R a q) :=
  (measurable_uncurry_daStageOneAccept hR a).of_uncurry_left

/-- Stage-1 acceptance lifted to `[0, \infty]` equals `gibbsAcceptProb (fun x ↦ a * R x)`. -/
theorem ennreal_ofReal_daStageOneAccept_eq_gibbsAcceptProb (R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    ENNReal.ofReal (daStageOneAccept R a q q') = gibbsAcceptProb (fun x ↦ a * R x) q q' := by
  rw [daStageOneAccept_apply, gibbsAcceptProb_apply]; congr 3; ring

/-- Stage-1 acceptance lifted to `[0, \infty]` equals `targetRatioAcceptProb` for $\exp(-a R)$. -/
theorem ennreal_ofReal_daStageOneAccept_eq_targetRatioAcceptProb (R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    ENNReal.ofReal (daStageOneAccept R a q q') =
      targetRatioAcceptProb (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x))) q q' := by
  rw [ennreal_ofReal_daStageOneAccept_eq_gibbsAcceptProb,
    gibbsAcceptProb_eq_targetRatioAcceptProb]
  simp only [neg_mul]

/-- Stage-1 acceptance lifted to `[0, \infty]` equals `mhAcceptProb` for $\exp(-a R)$ under any
symmetric positive finite proposal density $P$. -/
theorem ennreal_ofReal_daStageOneAccept_eq_mhAcceptProb {R : Θ → ℝ} {P : Θ → Θ → ℝ≥0∞}
    (a : ℝ) {q q' : Θ} (hsymm : P q q' = P q' q) (hP₀ : 0 < P q q') (hP_top : P q q' ≠ ⊤) :
    ENNReal.ofReal (daStageOneAccept R a q q') =
      mhAcceptProb (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x))) P q q' := by
  rw [ennreal_ofReal_daStageOneAccept_eq_targetRatioAcceptProb,
    mhAcceptProb_eq_targetRatioAcceptProb_of_symm hsymm hP₀ hP_top]

/-- Unit-proposal specialization of `ennreal_ofReal_daStageOneAccept_eq_mhAcceptProb`. -/
theorem ennreal_ofReal_daStageOneAccept_eq_mhAcceptProb_one (R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    ENNReal.ofReal (daStageOneAccept R a q q') =
      mhAcceptProb (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x))) (fun _ _ ↦ 1) q q' :=
  ennreal_ofReal_daStageOneAccept_eq_mhAcceptProb a rfl zero_lt_one ENNReal.one_ne_top

/-- Stage-2 correction acceptance probability
$\upsilon_2(q, q') = \min\bigl(1, \exp(-\varphi_a(q') + \varphi_a(q))\bigr)$. -/
noncomputable def daStageTwoAccept (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) : ℝ :=
  min 1 (Real.exp (-(Φ q' + (1 - a) * R q') + (Φ q + (1 - a) * R q)))

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».daStageTwoAccept`. -/
theorem daStageTwoAccept_def (Φ R : Θ → ℝ) (a : ℝ) :
    daStageTwoAccept Φ R a =
      fun q q' ↦ min 1 (Real.exp (-(Φ q' + (1 - a) * R q') + (Φ q + (1 - a) * R q))) := by rfl

@[simp, grind =] theorem daStageTwoAccept_apply (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    daStageTwoAccept Φ R a q q' =
      min 1 (Real.exp (-(Φ q' + (1 - a) * R q') + (Φ q + (1 - a) * R q))) := by rfl

/-- Stage-2 acceptance expressed in terms of `Papers.«arxiv-2504.01360».splitPotential`. -/
theorem daStageTwoAccept_eq_splitPotential (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    daStageTwoAccept Φ R a q q' =
      min 1 (Real.exp (-splitPotential Φ R a q' + splitPotential Φ R a q)) := by
  simp [daStageTwoAccept_apply, splitPotential_apply]

/-- Nonnegativity of `Papers.«arxiv-2504.01360».daStageTwoAccept`. -/
theorem daStageTwoAccept_nonneg (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    0 ≤ daStageTwoAccept Φ R a q q' := le_min zero_le_one (Real.exp_nonneg _)

/-- Unit upper bound for `Papers.«arxiv-2504.01360».daStageTwoAccept`. -/
theorem daStageTwoAccept_le_one (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    daStageTwoAccept Φ R a q q' ≤ 1 := min_le_left 1 _

@[fun_prop] theorem measurable_uncurry_daStageTwoAccept [MeasurableSpace Θ] {Φ R : Θ → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) :
    Measurable (Function.uncurry (daStageTwoAccept Φ R a)) := by
  change Measurable
    (fun p : Θ × Θ ↦ min 1 (Real.exp (-(Φ p.2 + (1 - a) * R p.2) + (Φ p.1 + (1 - a) * R p.1))))
  fun_prop

@[fun_prop] theorem measurable_daStageTwoAccept_right [MeasurableSpace Θ] {Φ R : Θ → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) (q : Θ) :
    Measurable (daStageTwoAccept Φ R a q) :=
  (measurable_uncurry_daStageTwoAccept hΦ hR a).of_uncurry_left

/-- Standard single-stage Metropolis–Hastings acceptance probability
$\upsilon(q, q') = \min\bigl(1, \exp(-(\Phi(q') + R(q')) + (\Phi(q) + R(q)))\bigr)$. -/
noncomputable def daTargetAccept (Φ R : Θ → ℝ) (q q' : Θ) : ℝ :=
  min 1 (Real.exp (-(Φ q' + R q') + (Φ q + R q)))

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».daTargetAccept`. -/
theorem daTargetAccept_def (Φ R : Θ → ℝ) :
    daTargetAccept Φ R = fun q q' ↦ min 1 (Real.exp (-(Φ q' + R q') + (Φ q + R q))) := by rfl

@[simp, grind =] theorem daTargetAccept_apply (Φ R : Θ → ℝ) (q q' : Θ) :
    daTargetAccept Φ R q q' = min 1 (Real.exp (-(Φ q' + R q') + (Φ q + R q))) := by rfl

theorem daStageTwoAccept_zero (Φ R : Θ → ℝ) (q q' : Θ) :
    daStageTwoAccept Φ R 0 q q' = daTargetAccept Φ R q q' := by
  simp [daStageTwoAccept_apply, daTargetAccept_apply]

/-- Standard MH acceptance lifted to `[0, \infty]` equals
`gibbsAcceptProb (fun x ↦ Φ x + R x)`. -/
theorem ennreal_ofReal_daTargetAccept_eq_gibbsAcceptProb (Φ R : Θ → ℝ) (q q' : Θ) :
    ENNReal.ofReal (daTargetAccept Φ R q q') = gibbsAcceptProb (fun x ↦ Φ x + R x) q q' := by
  rw [daTargetAccept_apply, gibbsAcceptProb_apply]; congr 3; ring

/-- Stage-2 acceptance lifted to `[0, \infty]` equals `gibbsAcceptProb (splitPotential Φ R a)`. -/
theorem ennreal_ofReal_daStageTwoAccept_eq_gibbsAcceptProb (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    ENNReal.ofReal (daStageTwoAccept Φ R a q q') =
      gibbsAcceptProb (splitPotential Φ R a) q q' := by
  rw [daStageTwoAccept_eq_splitPotential, gibbsAcceptProb_apply]; congr 3; ring

/-- Exact Christen–Fox identification: `ENNReal.ofReal (daStageTwoAccept Φ R a q q')` equals
`delayedAcceptanceProb (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x)))
(fun x ↦ ENNReal.ofReal (Real.exp (-(Φ x + R x)))) q q'`. -/
theorem ennreal_ofReal_daStageTwoAccept_eq_delayedAcceptanceProb (Φ R : Θ → ℝ) (a : ℝ)
    (q q' : Θ) :
    ENNReal.ofReal (daStageTwoAccept Φ R a q q') =
      delayedAcceptanceProb (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x)))
        (fun x ↦ ENNReal.ofReal (Real.exp (-(Φ x + R x)))) q q' := by
  have hpos : 0 < Real.exp (-(Φ q + R q)) * Real.exp (-a * R q') :=
    mul_pos (Real.exp_pos _) (Real.exp_pos _)
  have hne : ENNReal.ofReal (Real.exp (-(Φ q + R q))) *
      ENNReal.ofReal (Real.exp (-a * R q')) ≠ 0 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; exact ENNReal.ofReal_ne_zero_iff.mpr hpos
  rw [@delayedAcceptanceProb_of_mul_ne_zero _
    (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x)))
    (fun x ↦ ENNReal.ofReal (Real.exp (-(Φ x + R x)))) q q' hne,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub, daStageTwoAccept_apply]
  congr 3; ring

end FactorizedPotential

/-! ### 2. Repaired Acceptance Bounds and Antitonicity -/

section AcceptanceBounds

variable {Θ : Type*}

private lemma min_one_exp_neg_eq_exp_neg_max (u : ℝ) :
    min 1 (Real.exp (-u)) = Real.exp (-max 0 u) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_left hu, neg_zero, Real.exp_zero,
      min_eq_left (Real.one_le_exp (neg_nonneg.mpr hu))]
  · rw [max_eq_right hu, min_eq_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))]

private lemma max_zero_add_eq_iff (x y : ℝ) :
    max 0 (x + y) = max 0 x + max 0 y ↔ (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simp [hx, hy, add_nonneg hx hy]
  · simp only [max_eq_right hx, max_eq_left hy, add_zero]
    rcases le_total 0 (x + y) with hxy | hxy <;> simp only [max_eq_right hxy, max_eq_left hxy]
    · exact ⟨fun _ ↦ Or.inl ⟨hx, by linarith⟩, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩
    · exact ⟨fun _ ↦ Or.inr ⟨by linarith, hy⟩, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩
  · simp only [max_eq_left hx, max_eq_right hy, zero_add]
    rcases le_total 0 (x + y) with hxy | hxy <;> simp only [max_eq_right hxy, max_eq_left hxy]
    · exact ⟨fun _ ↦ Or.inl ⟨by linarith, hy⟩, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩
    · exact ⟨fun _ ↦ Or.inr ⟨hx, by linarith⟩, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩
  · simp [hx, hy, add_nonpos hx hy]

private lemma daProduct_eq_exp_neg_sum_max (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    daStageOneAccept R a q q' * daStageTwoAccept Φ R a q q' =
      Real.exp (-(max 0 (a * (R q' - R q)) +
        max 0 ((Φ q' + (1 - a) * R q') - (Φ q + (1 - a) * R q)))) := by
  rw [daStageOneAccept_apply, daStageTwoAccept_apply,
    show -a * (R q' - R q) = -(a * (R q' - R q)) by ring,
    show -(Φ q' + (1 - a) * R q') + (Φ q + (1 - a) * R q) =
      -((Φ q' + (1 - a) * R q') - (Φ q + (1 - a) * R q)) by ring,
    min_one_exp_neg_eq_exp_neg_max, min_one_exp_neg_eq_exp_neg_max, ← Real.exp_add, neg_add]

/-- **Repaired Eq. (28) upper bound**: $\upsilon_1(q, q')\,\upsilon_2(q, q') \le \upsilon(q, q')$
unconditionally. -/
theorem daStageOneAccept_mul_daStageTwoAccept_le_standardMH (Φ R : Θ → ℝ) (a : ℝ) (q q' : Θ) :
    daStageOneAccept R a q q' * daStageTwoAccept Φ R a q q' ≤
      min 1 (Real.exp (-(Φ q' + R q') + (Φ q + R q))) := by
  have hsum : a * (R q' - R q) + ((Φ q' + (1 - a) * R q') - (Φ q + (1 - a) * R q)) =
      (Φ q' + R q') - (Φ q + R q) := by ring
  rw [daProduct_eq_exp_neg_sum_max,
    show -(Φ q' + R q') + (Φ q + R q) = -((Φ q' + R q') - (Φ q + R q)) by ring,
    min_one_exp_neg_eq_exp_neg_max, Real.exp_le_exp, neg_le_neg_iff, ← hsum]
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- **Exact equality criterion for Eq. (28)**: $\upsilon_1(q, q')\,\upsilon_2(q, q') =
\upsilon(q, q')$ iff $a(R(q') - R(q))$ and $\varphi_a(q') - \varphi_a(q)$ share the same sign. -/
theorem daStageOneAccept_mul_daStageTwoAccept_eq_standardMH_iff (Φ R : Θ → ℝ) (a : ℝ)
    (q q' : Θ) :
    daStageOneAccept R a q q' * daStageTwoAccept Φ R a q q' =
        min 1 (Real.exp (-(Φ q' + R q') + (Φ q + R q))) ↔
      (0 ≤ a * (R q' - R q) ∧ 0 ≤ (Φ q' + (1 - a) * R q') - (Φ q + (1 - a) * R q)) ∨
        (a * (R q' - R q) ≤ 0 ∧ (Φ q' + (1 - a) * R q') - (Φ q + (1 - a) * R q) ≤ 0) := by
  have hsum : a * (R q' - R q) + ((Φ q' + (1 - a) * R q') - (Φ q + (1 - a) * R q)) =
      (Φ q' + R q') - (Φ q + R q) := by ring
  rw [daProduct_eq_exp_neg_sum_max,
    show -(Φ q' + R q') + (Φ q + R q) = -((Φ q' + R q') - (Φ q + R q)) by ring,
    min_one_exp_neg_eq_exp_neg_max, Real.exp_eq_exp, neg_inj, ← hsum, eq_comm]
  exact max_zero_add_eq_iff _ _

/-- **Antitonicity in $a \ge 0$**: $\upsilon_1 \cdot \upsilon_2$ is antitone in $a \ge 0$. -/
theorem daStageOneAccept_mul_daStageTwoAccept_antitone (Φ R : Θ → ℝ) (q q' : Θ)
    {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) :
    daStageOneAccept R a₂ q q' * daStageTwoAccept Φ R a₂ q q' ≤
      daStageOneAccept R a₁ q q' * daStageTwoAccept Φ R a₁ q q' := by
  let r : ℝ := R q' - R q; let v : ℝ := (Φ q' + R q') - (Φ q + R q)
  have hφ : ∀ a : ℝ, (Φ q' + (1 - a) * R q') - (Φ q + (1 - a) * R q) = v - a * r := fun a ↦ by
    dsimp [v, r]; ring
  rw [daProduct_eq_exp_neg_sum_max, daProduct_eq_exp_neg_sum_max, Real.exp_le_exp, neg_le_neg_iff]
  simp only [hφ]
  rcases le_total 0 r with hr | hr
  · have hle : a₁ * r ≤ a₂ * r := mul_le_mul_of_nonneg_right ha hr
    rw [max_eq_right (mul_nonneg ha₁ hr), max_eq_right (mul_nonneg (ha₁.trans ha) hr)]
    rcases le_total 0 (v - a₁ * r) with hv₁ | hv₁ <;>
      rcases le_total 0 (v - a₂ * r) with hv₂ | hv₂ <;>
      simp only [max_eq_right, max_eq_left, hv₁, hv₂] <;> linarith
  · have hle : a₂ * r ≤ a₁ * r := mul_le_mul_of_nonpos_right ha hr
    rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha₁ hr),
      max_eq_left (mul_nonpos_of_nonneg_of_nonpos (ha₁.trans ha) hr), zero_add, zero_add]
    exact max_le_max le_rfl (sub_le_sub_left hle v)

/-- **Stage-1 screening antitonicity**: when $R(q) \le R(q')$, $\upsilon_1(q, q')$ is antitone in
$a \in \mathbb{R}$. -/
theorem daStageOneAccept_antitone_of_le (R : Θ → ℝ) {q q' : Θ} (hR : R q ≤ R q')
    {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) : daStageOneAccept R a₂ q q' ≤ daStageOneAccept R a₁ q q' := by
  rw [daStageOneAccept_apply, daStageOneAccept_apply]
  refine min_le_min le_rfl (Real.exp_le_exp.mpr ?_)
  have hr : 0 ≤ R q' - R q := sub_nonneg.mpr hR; nlinarith

end AcceptanceBounds

/-! ### 3. Two-Stage Delayed-Acceptance pCN Kernel and Finite-Step Chain (`\label{alg3}`) -/

section DAPcnKernel

section Defs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]

/-- **Two-stage Delayed-Acceptance pCN Markov kernel** (`\label{alg3}`): applies Christen–Fox
Stage-2 correction from $\exp(-a R)$ to $\exp(-(\Phi + R))$ over the Stage-1 pCN kernel
`pcnKernel μ₀ ρ 0 (fun x ↦ a * R x)`. -/
noncomputable def daPcnKernel (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) : Kernel E E :=
  delayedAcceptanceKernel (pcnKernel μ₀ ρ 0 (fun x ↦ a * R x))
    (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x)))
    (fun x ↦ ENNReal.ofReal (Real.exp (-(Φ x + R x))))

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».daPcnKernel`. -/
theorem daPcnKernel_def (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) :
    daPcnKernel μ₀ ρ Φ R a =
      delayedAcceptanceKernel (pcnKernel μ₀ ρ 0 (fun x ↦ a * R x))
        (fun x ↦ ENNReal.ofReal (Real.exp (-a * R x)))
        (fun x ↦ ENNReal.ofReal (Real.exp (-(Φ x + R x)))) := by rfl

/-- The $n$-step iterated Markov transition kernel for Algorithm 1 (`\label{alg3}`) with
Metropolis–Hastings self-stay on rejection. -/
noncomputable def daPcnChainKernel (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) (n : ℕ) :
    Kernel E E := (daPcnKernel μ₀ ρ Φ R a) ^ n

/-- Definitional unfolding of `Papers.«arxiv-2504.01360».daPcnChainKernel`. -/
theorem daPcnChainKernel_def (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) (n : ℕ) :
    daPcnChainKernel μ₀ ρ Φ R a n = (daPcnKernel μ₀ ρ Φ R a) ^ n := by rfl

@[simp] theorem daPcnChainKernel_zero (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) :
    daPcnChainKernel μ₀ ρ Φ R a 0 = Kernel.id := by
  rw [daPcnChainKernel_def, pow_zero, Kernel.one_def]

@[simp] theorem daPcnChainKernel_one (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) :
    daPcnChainKernel μ₀ ρ Φ R a 1 = daPcnKernel μ₀ ρ Φ R a := by
  rw [daPcnChainKernel_def, pow_one]

/-- Inductive composition law for `Papers.«arxiv-2504.01360».daPcnChainKernel`. -/
theorem daPcnChainKernel_succ (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) (n : ℕ) :
    daPcnChainKernel μ₀ ρ Φ R a (n + 1) =
      (daPcnChainKernel μ₀ ρ Φ R a n) ∘ₖ (daPcnKernel μ₀ ρ Φ R a) := by
  rw [daPcnChainKernel_def, daPcnChainKernel_def, pow_succ]; rfl

/-- Explicit accept–reject form of `daPcnKernel` driven by `daStageTwoAccept`. -/
theorem daPcnKernel_eq_acceptRejectKernel (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (a : ℝ) :
    daPcnKernel μ₀ ρ Φ R a =
      acceptRejectKernel (pcnKernel μ₀ ρ 0 (fun x ↦ a * R x))
        (fun q q' ↦ ENNReal.ofReal (daStageTwoAccept Φ R a q q')) := by
  rw [daPcnKernel_def, delayedAcceptanceKernel_def]; congr 1; ext q q'
  exact (ennreal_ofReal_daStageTwoAccept_eq_delayedAcceptanceProb Φ R a q q').symm

end Defs

section ZeroReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Exact $a = 0$ reduction**: `daPcnKernel μ₀ ρ Φ R 0 = pcnKernel μ₀ ρ 0 (fun q ↦ Φ q + R q)`.
-/
theorem daPcnKernel_zero (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) :
    daPcnKernel μ₀ ρ Φ R 0 = pcnKernel μ₀ ρ 0 (fun q ↦ Φ q + R q) := by
  have h1 : gibbsAcceptProb (fun x : E ↦ (0 : ℝ) * R x) = 1 := by
    ext q q'; simp [gibbsAcceptProb_apply]
  have h2 : delayedAcceptanceProb (fun x ↦ ENNReal.ofReal (Real.exp (-0 * R x)))
      (fun x ↦ ENNReal.ofReal (Real.exp (-(Φ x + R x)))) =
      gibbsAcceptProb (fun q ↦ Φ q + R q) := by
    ext q q'
    rw [← ennreal_ofReal_daStageTwoAccept_eq_delayedAcceptanceProb, daStageTwoAccept_zero,
      ennreal_ofReal_daTargetAccept_eq_gibbsAcceptProb]
  rw [daPcnKernel_def, delayedAcceptanceKernel_def, pcnKernel_def, h1, acceptRejectKernel_one, h2,
    ← pcnKernel_def]

/-- At $a = 0$, the $n$-step chain reduces to `(pcnKernel μ₀ ρ 0 (fun q ↦ Φ q + R q)) ^ n`. -/
theorem daPcnChainKernel_zero_eq (μ₀ : Measure E) (ρ : ℝ) (Φ R : E → ℝ) (n : ℕ) :
    daPcnChainKernel μ₀ ρ Φ R 0 n = (pcnKernel μ₀ ρ 0 (fun q ↦ Φ q + R q)) ^ n := by
  rw [daPcnChainKernel_def, daPcnKernel_zero]

end ZeroReduction

section Properties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Markov property of `Papers.«arxiv-2504.01360».daPcnKernel` for probability prior $\mu_0$ and
measurable $\Phi, R$. -/
theorem isMarkovKernel_daPcnKernel (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (ρ : ℝ)
    {Φ R : E → ℝ} (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) :
    IsMarkovKernel (daPcnKernel μ₀ ρ Φ R a) := by
  have : IsMarkovKernel (pcnKernel μ₀ ρ 0 (fun x ↦ a * R x)) :=
    isMarkovKernel_pcnKernel μ₀ ρ 0 (hR.const_mul a)
  rw [daPcnKernel_def]; exact isMarkovKernel_delayedAcceptanceKernel _ (by fun_prop) (by fun_prop)

/-- Markov property of `Papers.«arxiv-2504.01360».daPcnChainKernel` for every $n \in \mathbb{N}$.
-/
theorem isMarkovKernel_daPcnChainKernel (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (ρ : ℝ)
    {Φ R : E → ℝ} (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) (n : ℕ) :
    IsMarkovKernel (daPcnChainKernel μ₀ ρ Φ R a n) := by
  have : IsMarkovKernel (daPcnKernel μ₀ ρ Φ R a) := isMarkovKernel_daPcnKernel μ₀ ρ hΦ hR a
  rw [daPcnChainKernel_def]; infer_instance

/-- **Off-diagonal transition formula**: on measurable $s$ with $q \notin s$, `daPcnKernel`
integrates $\upsilon_1(q, q')\,\upsilon_2(q, q')$ against `pcnProposalKernel μ₀ ρ 0 q`. -/
theorem daPcnKernel_apply_of_notMem (μ₀ : Measure E) [IsProbabilityMeasure μ₀] (ρ : ℝ)
    {Φ R : E → ℝ} (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ)
    {q : E} {s : Set E} (hs : MeasurableSet s) (hq : q ∉ s) :
    daPcnKernel μ₀ ρ Φ R a q s =
      ∫⁻ q' in s, ENNReal.ofReal (daStageOneAccept R a q q' * daStageTwoAccept Φ R a q q')
        ∂(pcnProposalKernel μ₀ ρ 0 q) := by
  let α₁ : E → E → ℝ≥0∞ := gibbsAcceptProb (fun x ↦ a * R x)
  let α₂ : E → E → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (daStageTwoAccept Φ R a x y)
  have hα₁ : Measurable (Function.uncurry α₁) :=
    measurable_uncurry_gibbsAcceptProb (hR.const_mul a)
  have hα₂ : Measurable (Function.uncurry α₂) :=
    ENNReal.measurable_ofReal.comp (measurable_uncurry_daStageTwoAccept hΦ hR a)
  have : IsMarkovKernel (pcnKernel μ₀ ρ 0 (fun x ↦ a * R x)) :=
    isMarkovKernel_pcnKernel μ₀ ρ 0 (hR.const_mul a)
  rw [daPcnKernel_eq_acceptRejectKernel, acceptRejectKernel_apply' _ hα₂ q hs,
    indicator_of_notMem hq, zero_mul, add_zero, pcnKernel_def, acceptRejectKernel_apply _ hα₁ q,
    Measure.restrict_add, lintegral_add_measure]
  have hdirac : (acceptRejectRejectionProb (pcnProposalKernel μ₀ ρ 0) α₁ q •
      Measure.dirac q).restrict s = 0 :=
    Measure.restrict_eq_zero.mpr (by simp [Measure.dirac_apply' q hs, hq])
  rw [hdirac, lintegral_zero_measure, add_zero,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hα₁.of_uncurry_left hα₂.of_uncurry_left hs]
  refine setLIntegral_congr_fun hs fun q' _ ↦ ?_
  dsimp only [Pi.mul_apply, α₁, α₂]
  rw [← ennreal_ofReal_daStageOneAccept_eq_gibbsAcceptProb,
    ← ENNReal.ofReal_mul (daStageOneAccept_nonneg R a q q')]

/-- **Detailed balance of Delayed-Acceptance pCN** with respect to
$\mu_0.\mathrm{withDensity}(\exp(-(\Phi + R)))$ for centered Gaussian $\mu_0$ and $|\rho| \le 1$.
-/
theorem isReversible_daPcnKernel_withDensity [CompleteSpace E] {μ₀ : Measure E} [IsGaussian μ₀]
    (hmean : ∫ x, x ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) {Φ R : E → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) :
    (daPcnKernel μ₀ ρ Φ R a).IsReversible
      (μ₀.withDensity (fun q ↦ ENNReal.ofReal (Real.exp (-(Φ q + R q))))) := by
  let πHat : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-a * R x))
  have : IsMarkovKernel (pcnKernel μ₀ ρ 0 (fun x ↦ a * R x)) :=
    isMarkovKernel_pcnKernel μ₀ ρ 0 (hR.const_mul a)
  have hrev₁ : (pcnKernel μ₀ ρ 0 (fun x ↦ a * R x)).IsReversible (μ₀.withDensity πHat) := by
    have hα : gibbsAcceptProb (fun x ↦ a * R x) = targetRatioAcceptProb πHat := by
      ext x y; rw [gibbsAcceptProb_eq_targetRatioAcceptProb]; simp only [πHat, neg_mul]
    rw [pcnKernel_def, hα]
    exact isReversible_acceptRejectKernel_withDensity
      (isReversible_pcnProposalKernel_zero hmean hρ) (by fun_prop) fun _ ↦ ENNReal.ofReal_ne_top
  rw [daPcnKernel_def]
  exact isReversible_delayedAcceptanceKernel μ₀ _ (by fun_prop) (by fun_prop)
    (fun _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ ENNReal.ofReal_ne_top) hrev₁
    (ae_of_all μ₀ fun _ hq ↦ absurd hq (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)))

/-- **Stationarity of Delayed-Acceptance pCN** with respect to the unnormalized Gibbs tilt. -/
theorem invariant_daPcnKernel_withDensity [CompleteSpace E] {μ₀ : Measure E} [IsGaussian μ₀]
    (hmean : ∫ x, x ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) {Φ R : E → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) :
    (daPcnKernel μ₀ ρ Φ R a).Invariant
      (μ₀.withDensity (fun q ↦ ENNReal.ofReal (Real.exp (-(Φ q + R q))))) := by
  have : IsMarkovKernel (daPcnKernel μ₀ ρ Φ R a) := isMarkovKernel_daPcnKernel μ₀ ρ hΦ hR a
  exact (isReversible_daPcnKernel_withDensity hmean hρ hΦ hR a).invariant

/-- **Detailed balance of Delayed-Acceptance pCN** with respect to
`ProbabilityTheory.gibbsPosterior`. -/
theorem isReversible_daPcnKernel_gibbsPosterior [CompleteSpace E] {μ₀ : Measure E} [IsGaussian μ₀]
    (hmean : ∫ x, x ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) {Φ R : E → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) :
    (daPcnKernel μ₀ ρ Φ R a).IsReversible (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) := by
  rw [gibbsPosterior_eq_smul_withDensity μ₀ (Φ := fun q ↦ Φ q + R q) (hΦ.add hR)]
  exact isReversible_smul_measure (isReversible_daPcnKernel_withDensity hmean hρ hΦ hR a) _

/-- **Stationarity of `ProbabilityTheory.gibbsPosterior`** under
`Papers.«arxiv-2504.01360».daPcnKernel`. -/
theorem invariant_daPcnKernel_gibbsPosterior [CompleteSpace E] {μ₀ : Measure E} [IsGaussian μ₀]
    (hmean : ∫ x, x ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) {Φ R : E → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) :
    (daPcnKernel μ₀ ρ Φ R a).Invariant (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) := by
  have : IsMarkovKernel (daPcnKernel μ₀ ρ Φ R a) := isMarkovKernel_daPcnKernel μ₀ ρ hΦ hR a
  exact (isReversible_daPcnKernel_gibbsPosterior hmean hρ hΦ hR a).invariant

/-- **Stationarity of the $n$-step Delayed-Acceptance pCN chain** (`\label{alg3}`) with respect to
the unnormalized Gibbs tilt. -/
theorem invariant_daPcnChainKernel_withDensity [CompleteSpace E] {μ₀ : Measure E} [IsGaussian μ₀]
    (hmean : ∫ x, x ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) {Φ R : E → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) (n : ℕ) :
    (daPcnChainKernel μ₀ ρ Φ R a n).Invariant
      (μ₀.withDensity (fun q ↦ ENNReal.ofReal (Real.exp (-(Φ q + R q))))) := by
  rw [daPcnChainKernel_def]; exact (invariant_daPcnKernel_withDensity hmean hρ hΦ hR a).pow n

/-- **Stationarity of the $n$-step Delayed-Acceptance pCN chain** (`\label{alg3}`) with respect to
`ProbabilityTheory.gibbsPosterior`. -/
theorem invariant_daPcnChainKernel_gibbsPosterior [CompleteSpace E] {μ₀ : Measure E}
    [IsGaussian μ₀] (hmean : ∫ x, x ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) {Φ R : E → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R) (a : ℝ) (n : ℕ) :
    (daPcnChainKernel μ₀ ρ Φ R a n).Invariant (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) := by
  rw [daPcnChainKernel_def]; exact (invariant_daPcnKernel_gibbsPosterior hmean hρ hΦ hR a).pow n

/-- **Shift invariance of the stationary Delayed-Acceptance pCN path law** starting from
`gibbsPosterior` whenever $\exp(-(\Phi + R))$ is $\mu_0$-integrable. -/
theorem measurePreserving_shift_markovChainLaw_daPcn [CompleteSpace E] {μ₀ : Measure E}
    [IsGaussian μ₀] (hmean : ∫ x, x ∂μ₀ = 0) {ρ : ℝ} (hρ : |ρ| ≤ 1) {Φ R : E → ℝ}
    (hΦ : Measurable Φ) (hR : Measurable R)
    (hint : Integrable (fun q ↦ Real.exp (-(Φ q + R q))) μ₀) (a : ℝ) :
    MeasurePreserving (TauCeti.Probability.shift E)
      (@TauCeti.Probability.markovChainLaw E _ (gibbsPosterior μ₀ (fun q ↦ Φ q + R q))
        (daPcnKernel μ₀ ρ Φ R a) (isMarkovKernel_daPcnKernel μ₀ ρ hΦ hR a))
      (@TauCeti.Probability.markovChainLaw E _ (gibbsPosterior μ₀ (fun q ↦ Φ q + R q))
        (daPcnKernel μ₀ ρ Φ R a) (isMarkovKernel_daPcnKernel μ₀ ρ hΦ hR a)) := by
  have : IsMarkovKernel (daPcnKernel μ₀ ρ Φ R a) := isMarkovKernel_daPcnKernel μ₀ ρ hΦ hR a
  have : IsProbabilityMeasure (gibbsPosterior μ₀ (fun q ↦ Φ q + R q)) :=
    isProbabilityMeasure_gibbsPosterior hint
  exact
    (invariant_daPcnKernel_gibbsPosterior hmean hρ hΦ hR a).measurePreserving_shift_markovChainLaw

end Properties

end DAPcnKernel

end Papers.arxiv_2504_01360
