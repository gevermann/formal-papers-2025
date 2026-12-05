module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15713.LinearizedOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Time-Dependent Babenko System, Conservation Laws, Traveling-Frame Reduction, and Linearization

This module formalizes Sections 2, 2.1, 2.2, and 2.4 (`main.tex`, lines 161–349) of
`arXiv:2503.15713v1`:

* Conformal mapping identities (`derivOp_hilbertOp`, `kOp_hilbertOp`, `deriv_conformalX`):
  $\partial_u\mathcal{H} = -K$, $K\mathcal{H} = \partial_u$, and $\xi_u = 1 + K\eta$ from
  $\xi = u - \mathcal{H}\eta$.
* Time-dependent Babenko equations `timeBabenkoEq1`, `timeBabenkoEq2`, `IsTimeBabenkoSolution`,
  and the Bernoulli-gauge equivalent second equation `timeBabenkoAddEq`.
* Conservation laws (Section 2.1): conservation of mass
  `hasDerivAt_massFunctional_of_timeBabenkoEq1`, horizontal momentum
  `hasDerivAt_horizMomentum_of_timeBabenkoEq2`, exact vertical
  momentum balance `hasDerivAt_vertMomentum_eq`, equivalence `timeBabenkoAddEq_iff`,
  counterexample `vertMomentum_not_conserved_of_timeBabenko` showing vertical momentum is not
  conserved by `\eqref{time-Bab-eq}` alone without dynamic Bernoulli gauge fixing, and
  Hamiltonian energy conservation `hasDerivAt_hamiltonianEnergy_of_timeBabenkoAdd` /
  `hasDerivAt_hamiltonianEnergy_of_timeBabenko`.
* Traveling-frame reduction (`travelingFrameEq1`, `travelingFrameEq2`),
  equivalence `movingFrameEq1_travelingPotential`, `movingFrameEq2_travelingPotential`, steady
  reduction `isBabenkoSolution_iff_steady_travelingFrame`, exact Fréchet linearization
  `hasDerivAt_travelingFrameEq1` / `hasDerivAt_travelingFrameEq2`, and
  separation of variables `spectralEigenvalue_eqs_of_separable`.

## Main declarations

* `Papers.arxiv_2503_15713.deriv_conformalX`: conformal mapping derivative $\xi_u = 1 + K\eta$.
* `Papers.arxiv_2503_15713.timeBabenkoEq1`, `Papers.arxiv_2503_15713.timeBabenkoEq2`,
  `Papers.arxiv_2503_15713.IsTimeBabenkoSolution`,
  `Papers.arxiv_2503_15713.timeBabenkoAddEq`: time-dependent Babenko system and its
  Hilbert-transformed Bernoulli form.
* `Papers.arxiv_2503_15713.hasDerivAt_massFunctional_of_timeBabenkoEq1`,
  `Papers.arxiv_2503_15713.hasDerivAt_horizMomentum_of_timeBabenkoEq2`,
  `Papers.arxiv_2503_15713.hasDerivAt_vertMomentum_eq`,
  `Papers.arxiv_2503_15713.timeBabenkoAddEq_iff`,
  `Papers.arxiv_2503_15713.vertMomentum_not_conserved_of_timeBabenko`,
  `Papers.arxiv_2503_15713.hasDerivAt_hamiltonianEnergy_of_timeBabenkoAdd`,
  `Papers.arxiv_2503_15713.hasDerivAt_hamiltonianEnergy_of_timeBabenko`: conservation laws and
  gauge-fixing analysis.
* `Papers.arxiv_2503_15713.travelingFrameEq1`, `Papers.arxiv_2503_15713.travelingFrameEq2`,
  `Papers.arxiv_2503_15713.movingFrameEq1_travelingPotential`,
  `Papers.arxiv_2503_15713.movingFrameEq2_travelingPotential`,
  `Papers.arxiv_2503_15713.isBabenkoSolution_iff_steady_travelingFrame`: traveling-frame system.
* `Papers.arxiv_2503_15713.linearizedEq1`, `Papers.arxiv_2503_15713.linearizedEq2`,
  `Papers.arxiv_2503_15713.IsLinearizedSolution`,
  `Papers.arxiv_2503_15713.hasDerivAt_travelingFrameEq1`,
  `Papers.arxiv_2503_15713.hasDerivAt_travelingFrameEq2`,
  `Papers.arxiv_2503_15713.spectralEigenvalue_eqs_of_separable`: linearization and separation
  of variables.

## Source correspondence

* `main.tex` (`\label{sec-2}`, lines 161–349):
  * Lines 172–188: conformal mapping derivatives and `\eqref{time-Bab-eq}`.
  * Lines 193–230: `\eqref{conserved-mass}`–`\eqref{conserved-Ham}` and `\eqref{time-Bab-eq-add}`.
  * Lines 234–269: traveling-frame change of variables `\eqref{decomposition}` and
    `\eqref{full-single-eq}`.
  * Lines 304–343: linearized equations `\eqref{lin-Bab-eq}` and spectral problem
    `\eqref{spec-Bab-eq-aux}`.

## Formalization Notes

* `main.tex:205-224` (`arXiv:2503.15713v1`): line 205 states that
  vertical momentum $Q(\psi, \eta)$ is conserved by `\eqref{time-Bab-eq}` under the zero-mean
  constraint $M(\eta) = 0$, and line 219 infers `\eqref{time-Bab-eq-add}` by applying
  $\mathcal{H}$ with $\mathcal{H}^2 = -\mathrm{Id}$. Because `\eqref{time-Bab-eq}` is invariant
  under adding any time-dependent spatially constant gauge $\psi(u,t) \mapsto \psi(u,t) +
  \psi_0(t)$ (Remark 3, line 347), `vertMomentum_not_conserved_of_timeBabenko` shows that
  $(\eta(t), \psi(t)) = (0, t)$ satisfies `IsTimeBabenkoSolution` and `ZeroMeanConstraint` while
  $\frac{d}{dt} Q(\psi, \eta) = 1 \ne 0$. Under `timeBabenkoEq2 = 0` and `ZeroMeanConstraint`,
  `timeBabenkoAddEq_iff` proves that `\eqref{time-Bab-eq-add}` holds if and only if
  $\frac{d}{dt} Q(\psi, \eta) = 0$.
-/

public section

noncomputable section

open Filter Topology UnitAddTorus

namespace Papers.arxiv_2503_15713

/-! ### Helper Operator and Calculus Lemmas -/

private lemma toLower_toLower_te {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (u : Hper m₃) :
    PeriodicSobolev.toLower h12 (PeriodicSobolev.toLower h23 u) =
      PeriodicSobolev.toLower (h12.trans h23) u :=
  PeriodicSobolev.ext (by simp [PeriodicSobolev.val_toLower])

private lemma toLower_derivOp_te {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : Hper (m₂ + 1)) :
    PeriodicSobolev.toLower h (derivOp m₂ u) =
      derivOp m₁ (PeriodicSobolev.toLower (Nat.add_le_add_right h 1) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma inner0_constOne_hilbertOp_te (f : Hper 0) :
    inner0 (constOne 0) (hilbertOp 0 f) = 0 := by
  rw [inner0_constOne_left, torusCosCoeff_hilbertOp]
  simp

private lemma inner0_constOne_derivOp_te (f : Hper 1) :
    inner0 (constOne 0) (derivOp 0 f) = 0 := by
  rw [inner0_constOne_left, torusCosCoeff_derivOp]
  simp

private lemma inner0_constOne_mulOp0_te (f : Hper 2) (u : Hper 0) :
    inner0 (constOne 0) (mulOp0 f u) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) f) u := by
  rw [inner0_comm, inner0_mulOp0_left, mulOp0_constOne_right, inner0_comm]

private lemma inner0_derivOp_hilbertOp_te (u v : Hper 3) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 u))
      (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) v)) =
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 u))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
  rw [inner0_hilbertOp_skew, toLower_derivOp_te (Nat.zero_le 2) u, ← inner0_neg_left,
    neg_hilbertOp_derivOp, ← toLower_kOp (Nat.zero_le 2) u]

private lemma hilbertOp_sq_add_mean_te (f : Hper 0) :
    f + hilbertOp 0 (hilbertOp 0 f) = (inner0 (constOne 0) f) • constOne 0 := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic Real.two_pi_pos,
      torusCosCoeff_hilbertOp, torusSinCoeff_hilbertOp, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, torusCosCoeff_constOne]
    by_cases hk : k = 0
    · subst hk
      simp [inner0_constOne_left]
    · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      have hsq : intSgn (k 0) * intSgn (k 0) = 1 := by rw [intSgn_sq]; simp [hk0]
      simp only [hk, ↓reduceIte, mul_zero]
      calc
        torusCosCoeff f.val k + -intSgn (k 0) * (intSgn (k 0) * torusCosCoeff f.val k)
            = (1 - intSgn (k 0) * intSgn (k 0)) * torusCosCoeff f.val k := by ring
        _ = 0 := by rw [hsq]; ring
  · rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic Real.two_pi_pos,
      torusSinCoeff_hilbertOp, torusCosCoeff_hilbertOp, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_constOne, mul_zero]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
      have hsq : intSgn (k 0) * intSgn (k 0) = 1 := by rw [intSgn_sq]; simp [hk0]
      calc
        torusSinCoeff f.val k + intSgn (k 0) * (-intSgn (k 0) * torusSinCoeff f.val k)
            = (1 - intSgn (k 0) * intSgn (k 0)) * torusSinCoeff f.val k := by ring
        _ = 0 := by rw [hsq]; ring

private lemma intSgn_mul_abs_cast (n : ℤ) : intSgn n * |(n : ℝ)| = (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hsq : intSgn n * intSgn n = 1 := by rw [intSgn_sq]; simp [hn]
    calc
      intSgn n * |(n : ℝ)| = intSgn n * (intSgn n * (n : ℝ)) := by rw [intSgn_mul_cast]
      _ = (intSgn n * intSgn n) * (n : ℝ) := by ring
      _ = (n : ℝ) := by rw [hsq, one_mul]

private lemma norm_mulOp0_le_te (f : Hper 2) : ‖mulOp0 f‖ ≤ agmonConstTwoPi * ‖f‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg agmonConstTwoPi_pos.le (norm_nonneg f)) _

private def mulOp0Bilin : Hper 2 →L[ℝ] (Hper 0 →L[ℝ] Hper 0) :=
  LinearMap.mkContinuous
    { toFun := mulOp0
      map_add' := fun f₁ f₂ ↦ ContinuousLinearMap.ext fun u ↦ mulOp0_add_left f₁ f₂ u
      map_smul' := fun r f ↦ ContinuousLinearMap.ext fun u ↦ mulOp0_smul_left r f u }
    agmonConstTwoPi norm_mulOp0_le_te

private lemma hasDerivAt_mulOp0 {f : ℝ → Hper 2} {f' : Hper 2} {u : ℝ → Hper 0} {u' : Hper 0}
    {t : ℝ} (hf : HasDerivAt f f' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ mulOp0 (f s) (u s)) (mulOp0 f' (u t) + mulOp0 (f t) u') t := by
  have hB : HasDerivAt (fun s ↦ mulOp0Bilin (f s)) (mulOp0Bilin f') t :=
    mulOp0Bilin.hasFDerivAt.comp_hasDerivAt t hf
  convert hB.clm_apply hu using 1
  · rfl
  · rfl

private lemma hasDerivAt_inner0 {f g : ℝ → Hper 0} {f' g' : Hper 0} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ inner0 (f s) (g s)) (inner0 f' (g t) + inner0 (f t) g') t := by
  have hi := (HasDerivAt.inner (𝕜 := ℝ) hf hg).const_mul (2 * Real.pi)⁻¹
  convert hi using 1
  · funext s; rw [inner0_def]
  · rw [inner0_def, inner0_def]; ring

/-! ### Conformal Mapping Relations (`main.tex:172-175`) -/

/-- Operator identity $\partial_u \mathcal{H} u = -K u$ on $H^{m+1}_{\mathrm{per}}(\mathbb{T})$.
-/
theorem derivOp_hilbertOp (m : ℕ) (u : Hper (m + 1)) :
    derivOp m (hilbertOp (m + 1) u) = -kOp m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_derivOp, torusSinCoeff_hilbertOp, PeriodicSobolev.val_neg,
      torusCosCoeff_neg_periodic Real.two_pi_pos, torusCosCoeff_kOp]
    calc
      -(k 0 : ℝ) * (intSgn (k 0) * torusCosCoeff u.val k)
          = -(intSgn (k 0) * (k 0 : ℝ)) * torusCosCoeff u.val k := by ring
      _ = -(|(k 0 : ℝ)| * torusCosCoeff u.val k) := by rw [intSgn_mul_cast]; ring
  · rw [torusSinCoeff_derivOp, torusCosCoeff_hilbertOp, PeriodicSobolev.val_neg,
      torusSinCoeff_neg_periodic Real.two_pi_pos, torusSinCoeff_kOp]
    calc
      (k 0 : ℝ) * (-intSgn (k 0) * torusSinCoeff u.val k)
          = -(intSgn (k 0) * (k 0 : ℝ)) * torusSinCoeff u.val k := by ring
      _ = -(|(k 0 : ℝ)| * torusSinCoeff u.val k) := by rw [intSgn_mul_cast]; ring

/-- Operator identity $K \mathcal{H} u = \partial_u u$ on $H^{m+1}_{\mathrm{per}}(\mathbb{T})$. -/
theorem kOp_hilbertOp (m : ℕ) (u : Hper (m + 1)) :
    kOp m (hilbertOp (m + 1) u) = derivOp m u := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_kOp, torusCosCoeff_hilbertOp, torusCosCoeff_derivOp]
    calc
      |(k 0 : ℝ)| * (-intSgn (k 0) * torusSinCoeff u.val k)
          = -(intSgn (k 0) * |(k 0 : ℝ)|) * torusSinCoeff u.val k := by ring
      _ = -(k 0 : ℝ) * torusSinCoeff u.val k := by rw [intSgn_mul_abs_cast]
  · rw [torusSinCoeff_kOp, torusSinCoeff_hilbertOp, torusSinCoeff_derivOp]
    calc
      |(k 0 : ℝ)| * (intSgn (k 0) * torusCosCoeff u.val k)
          = (intSgn (k 0) * |(k 0 : ℝ)|) * torusCosCoeff u.val k := by ring
      _ = (k 0 : ℝ) * torusCosCoeff u.val k := by rw [intSgn_mul_abs_cast]

/-- Conformal mapping derivative relation $\xi_u = 1 + K\eta$ derived from
$\xi = u - \mathcal{H}\eta$ (`main.tex:172-175`). -/
theorem deriv_conformalX (η : Hper 3) :
    constOne 2 - derivOp 2 (hilbertOp 3 η) = constOne 2 + kOp 2 η := by
  rw [derivOp_hilbertOp, sub_neg_eq_add]

/-! ### Time-Dependent Babenko Equations -/

/-- First time-dependent Babenko equation (`\label{time-Bab-eq}`, `main.tex:183`):
$\eta_t(1 + K\eta) + \eta_u \mathcal{H}\eta_t + \mathcal{H}\psi_u$. -/
def timeBabenkoEq1 (η dη ψ : Hper 3) : Hper 0 :=
  mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
    mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 dη)) +
    PeriodicSobolev.toLower (Nat.zero_le 2) (hilbertOp 2 (derivOp 2 ψ))

/-- Definitional unfolding of `timeBabenkoEq1`. -/
theorem timeBabenkoEq1_def (η dη ψ : Hper 3) :
    timeBabenkoEq1 η dη ψ =
      mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
        mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 dη)) +
        PeriodicSobolev.toLower (Nat.zero_le 2) (hilbertOp 2 (derivOp 2 ψ)) := by
  unfold timeBabenkoEq1; rfl

/-- Equivalent form of the first time-dependent Babenko equation in terms of $\mathcal{M}$ and
$K$: `timeBabenkoEq1 η dη ψ = mOp η (toLower _ dη) - toLower _ (kOp 2 ψ)`. -/
theorem timeBabenkoEq1_eq_mOp_sub_kOp (η dη ψ : Hper 3) :
    timeBabenkoEq1 η dη ψ =
      mOp η (PeriodicSobolev.toLower (Nat.zero_le 3) dη) -
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ψ) := by
  rw [timeBabenkoEq1_def, mOp_apply, toLower_hilbertOp (Nat.zero_le 3) dη,
    hilbertOp_derivOp 2 ψ, map_neg, sub_eq_add_neg]

/-- Second time-dependent Babenko equation (`\label{time-Bab-eq}`, `main.tex:184-185`):
$\psi_t\eta_u - \psi_u\eta_t + \eta\eta_u + \mathcal{H}((1+K\eta)\psi_t +
\psi_u \mathcal{H}\eta_t + \eta(1+K\eta))$. -/
def timeBabenkoEq2 (η dη ψ dψ : Hper 3) : Hper 0 :=
  mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) -
    mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
    mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
      (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) +
    hilbertOp 0
      (mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) +
        mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 dη)) +
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
          (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 η)))

/-- Definitional unfolding of `timeBabenkoEq2`. -/
theorem timeBabenkoEq2_def (η dη ψ dψ : Hper 3) :
    timeBabenkoEq2 η dη ψ dψ =
      mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) -
        mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
          (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) +
        hilbertOp 0
          (mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) +
            mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 dη)) +
            mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
              (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 η))) := by
  unfold timeBabenkoEq2; rfl

/-- Solution predicate for the time-dependent Babenko system at time
`t`. -/
def IsTimeBabenkoSolution (η dη ψ dψ : ℝ → Hper 3) (t : ℝ) : Prop :=
  timeBabenkoEq1 (η t) (dη t) (ψ t) = 0 ∧ timeBabenkoEq2 (η t) (dη t) (ψ t) (dψ t) = 0

/-- Unfolding lemma for `IsTimeBabenkoSolution`. -/
@[simp]
theorem isTimeBabenkoSolution_iff (η dη ψ dψ : ℝ → Hper 3) (t : ℝ) :
    IsTimeBabenkoSolution η dη ψ dψ t ↔
      timeBabenkoEq1 (η t) (dη t) (ψ t) = 0 ∧
        timeBabenkoEq2 (η t) (dη t) (ψ t) (dψ t) = 0 := Iff.rfl

/-- Hilbert-transformed second time-dependent Babenko equation (`\label{time-Bab-eq-add}`,
`main.tex:220-224`):
$(1+K\eta)\psi_t + \psi_u \mathcal{H}\eta_t + \eta(1+K\eta) -
\mathcal{H}(\psi_t\eta_u - \psi_u\eta_t + \eta\eta_u)$. -/
def timeBabenkoAddEq (η dη ψ dψ : Hper 3) : Hper 0 :=
  mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) +
    mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 dη)) +
    mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
      (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 η)) -
    hilbertOp 0
      (mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) -
        mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
          (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)))

/-- Definitional unfolding of `timeBabenkoAddEq`. -/
theorem timeBabenkoAddEq_def (η dη ψ dψ : Hper 3) :
    timeBabenkoAddEq η dη ψ dψ =
      mulOp0 (constOne 2 + kOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) +
        mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 dη)) +
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
          (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 η)) -
        hilbertOp 0
          (mulOp0 (derivOp 2 η) (PeriodicSobolev.toLower (Nat.zero_le 3) dψ) -
            mulOp0 (derivOp 2 ψ) (PeriodicSobolev.toLower (Nat.zero_le 3) dη) +
            mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
              (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))) := by
  unfold timeBabenkoAddEq; rfl

/-! ### Conservation Laws (Section 2.1, `main.tex:193-230`) -/

private lemma hasDerivAt_massFunctional_eq {η dη : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (ψ : Hper 3) :
    HasDerivAt (fun s ↦ massFunctional (η s))
      (inner0 (constOne 0) (timeBabenkoEq1 (η t) (dη t) ψ)) t := by
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  have h1 : HasDerivAt (fun s ↦ L₃ (η s)) (L₃ (dη t)) t := L₃.hasFDerivAt.comp_hasDerivAt t hη
  have hk : HasDerivAt (fun s ↦ L₂ (η s)) (L₂ (dη t)) t := L₂.hasFDerivAt.comp_hasDerivAt t hη
  have h1' := hasDerivAt_inner0 h1 (hasDerivAt_const t (constOne 0))
  have h2' := hasDerivAt_inner0 h1 hk
  have hm : (fun s ↦ inner0 (L₃ (η s)) (constOne 0) + inner0 (L₃ (η s)) (L₂ (η s))) =
      fun s ↦ massFunctional (η s) := by
    funext s; rw [massFunctional_def, inner0_add_right]; rfl
  have hd : HasDerivAt (fun s ↦ massFunctional (η s))
      (inner0 (L₃ (dη t)) (constOne 0) +
        (inner0 (L₃ (dη t)) (L₂ (η t)) + inner0 (L₃ (η t)) (L₂ (dη t)))) t := by
    rw [← hm]
    convert h1'.add h2' using 1
    simp only [inner0_def, inner_zero_right, mul_zero, add_zero]
  have hval : inner0 (constOne 0) (timeBabenkoEq1 (η t) (dη t) ψ) =
      inner0 (L₃ (dη t)) (constOne 0) +
        (inner0 (L₃ (dη t)) (L₂ (η t)) + inner0 (L₃ (η t)) (L₂ (dη t))) := by
    rw [timeBabenkoEq1_def, inner0_add_right, inner0_add_right,
      inner0_constOne_mulOp0_te, inner0_constOne_mulOp0_te,
      toLower_hilbertOp (Nat.zero_le 3) (dη t), inner0_derivOp_hilbertOp_te]
    have hlow_c : PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)) =
        constOne 0 + L₂ (η t) := by
      rw [map_add, toLower_constOne]; rfl
    have hlow_h : inner0 (constOne 0)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (hilbertOp 2 (derivOp 2 ψ))) = 0 := by
      rw [toLower_hilbertOp, inner0_constOne_hilbertOp_te]
    have hk_eq : inner0 (L₂ (η t)) (L₃ (dη t)) = inner0 (L₃ (η t)) (L₂ (dη t)) := by
      dsimp only [L₂, L₃, ContinuousLinearMap.comp_apply]
      rw [toLower_kOp (Nat.zero_le 2) (η t), toLower_kOp (Nat.zero_le 2) (dη t),
        ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (η t),
        ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (dη t), inner0_kOp_symm]
    rw [hlow_c, hlow_h, add_zero, inner0_comm (constOne 0 + L₂ (η t)), inner0_add_right]
    dsimp only [L₂, L₃, ContinuousLinearMap.comp_apply] at hk_eq ⊢
    rw [hk_eq]
    ring
  exact hd.congr_deriv hval.symm

/-- Conservation of mass (`\label{conserved-mass}`, `main.tex:196`):
if $\eta$ solves `timeBabenkoEq1` at `t`, then $\frac{d}{dt} M(\eta) = 0$ at `t`. -/
theorem hasDerivAt_massFunctional_of_timeBabenkoEq1 {η dη ψ : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (h1 : timeBabenkoEq1 (η t) (dη t) (ψ t) = 0) :
    HasDerivAt (fun s ↦ massFunctional (η s)) 0 t := by
  have hd := hasDerivAt_massFunctional_eq hη (ψ t)
  rwa [h1, inner0_def, inner_zero_right, mul_zero] at hd

private lemma inner0_constOne_η_deriv_η (η : Hper 3) :
    inner0 (constOne 0)
      (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))) = 0 := by
  have h0 : inner0 (constOne 0) (derivOp 0 (sqHper1 η)) = 0 := inner0_constOne_derivOp_te _
  rw [derivOp_sqHper1, inner0_smul_right] at h0
  linarith

/-- Conservation of horizontal momentum (`\label{conserved-momentum}`, `main.tex:198`):
if $(\eta, \psi)$ solves `timeBabenkoEq2` at `t`, then $\frac{d}{dt} P(\psi, \eta) = 0$ at `t`.
-/
theorem hasDerivAt_horizMomentum_of_timeBabenkoEq2 {η dη ψ dψ : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (hψ : HasDerivAt ψ (dψ t) t)
    (h2 : timeBabenkoEq2 (η t) (dη t) (ψ t) (dψ t) = 0) :
    HasDerivAt (fun s ↦ horizMomentum (ψ s) (η s)) 0 t := by
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  let D₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (derivOp 2)
  have h1 : HasDerivAt (fun s ↦ L₃ (ψ s)) (L₃ (dψ t)) t := L₃.hasFDerivAt.comp_hasDerivAt t hψ
  have hdη : HasDerivAt (fun s ↦ D₂ (η s)) (D₂ (dη t)) t := D₂.hasFDerivAt.comp_hasDerivAt t hη
  have hneg : HasDerivAt (fun s ↦ horizMomentum (ψ s) (η s))
      (-(inner0 (L₃ (dψ t)) (D₂ (η t)) + inner0 (L₃ (ψ t)) (D₂ (dη t)))) t := by
    convert (hasDerivAt_inner0 h1 hdη).neg using 1
    funext s; rw [horizMomentum_def]; rfl
  have hibp : inner0 (L₃ (ψ t)) (D₂ (dη t)) = -inner0 (D₂ (ψ t)) (L₃ (dη t)) := by
    dsimp only [L₃, D₂, ContinuousLinearMap.comp_apply]
    rw [toLower_derivOp_te (Nat.zero_le 2) (dη t), toLower_derivOp_te (Nat.zero_le 2) (ψ t),
      ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (ψ t),
      ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (dη t),
      inner0_derivOp_left, neg_neg]
  have hmean : inner0 (constOne 0) (timeBabenkoEq2 (η t) (dη t) (ψ t) (dψ t)) = 0 := by
    rw [h2, inner0_def, inner_zero_right, mul_zero]
  rw [timeBabenkoEq2_def, inner0_add_right, inner0_add_right, inner0_sub_right,
    inner0_constOne_hilbertOp_te, add_zero, inner0_constOne_η_deriv_η, add_zero,
    inner0_constOne_mulOp0_te, inner0_constOne_mulOp0_te, inner0_comm] at hmean
  have hzero : -(inner0 (L₃ (dψ t)) (D₂ (η t)) + inner0 (L₃ (ψ t)) (D₂ (dη t))) = 0 := by
    rw [hibp]
    dsimp only [L₃, D₂, ContinuousLinearMap.comp_apply]
    linarith
  rwa [hzero] at hneg

/-- Exact time derivative of vertical momentum $Q(\psi, \eta) = \langle \psi, 1 + K\eta \rangle$
for any differentiable $(\eta, \psi)$:
$\frac{d}{dt} Q(\psi, \eta) = \langle 1, G \rangle - M(\eta)$, where
$G = (1 + K\eta)\psi_t + \psi_u \mathcal{H}\eta_t + \eta(1 + K\eta)$. -/
theorem hasDerivAt_vertMomentum_eq {η dη ψ dψ : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (hψ : HasDerivAt ψ (dψ t) t) :
    HasDerivAt (fun s ↦ vertMomentum (ψ s) (η s))
      (inner0 (constOne 0)
          (mulOp0 (constOne 2 + kOp 2 (η t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t)) +
            mulOp0 (derivOp 2 (ψ t))
              (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (dη t))) +
            mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
              (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)))) -
        massFunctional (η t)) t := by
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  have h1 : HasDerivAt (fun s ↦ L₃ (ψ s)) (L₃ (dψ t)) t := L₃.hasFDerivAt.comp_hasDerivAt t hψ
  have hk : HasDerivAt (fun s ↦ L₂ (η s)) (L₂ (dη t)) t := L₂.hasFDerivAt.comp_hasDerivAt t hη
  have h1' := hasDerivAt_inner0 h1 (hasDerivAt_const t (constOne 0))
  have h2' := hasDerivAt_inner0 h1 hk
  have hv : (fun s ↦ inner0 (L₃ (ψ s)) (constOne 0) + inner0 (L₃ (ψ s)) (L₂ (η s))) =
      fun s ↦ vertMomentum (ψ s) (η s) := by
    funext s; rw [vertMomentum_def, inner0_add_right]; rfl
  have hd : HasDerivAt (fun s ↦ vertMomentum (ψ s) (η s))
      (inner0 (L₃ (dψ t)) (constOne 0) +
        (inner0 (L₃ (dψ t)) (L₂ (η t)) + inner0 (L₃ (ψ t)) (L₂ (dη t)))) t := by
    rw [← hv]
    convert h1'.add h2' using 1
    simp only [inner0_def, inner_zero_right, mul_zero, add_zero]
  have hm : inner0 (constOne 0)
      (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)))) =
      massFunctional (η t) := by
    rw [inner0_constOne_mulOp0_te, toLower_toLower_te, map_add, toLower_constOne,
      massFunctional_def]
  have hψk : inner0 (constOne 0)
      (mulOp0 (derivOp 2 (ψ t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (dη t)))) =
      inner0 (L₃ (ψ t)) (L₂ (dη t)) := by
    dsimp only [L₃, L₂, ContinuousLinearMap.comp_apply]
    rw [inner0_constOne_mulOp0_te, toLower_hilbertOp, inner0_derivOp_hilbertOp_te,
      toLower_kOp (Nat.zero_le 2) (ψ t), toLower_kOp (Nat.zero_le 2) (dη t),
      ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (ψ t),
      ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (dη t), inner0_kOp_symm]
  have hlow_c : PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)) =
      constOne 0 + L₂ (η t) := by
    rw [map_add, toLower_constOne]; rfl
  have hval : inner0 (constOne 0)
      (mulOp0 (constOne 2 + kOp 2 (η t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t)) +
        mulOp0 (derivOp 2 (ψ t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (dη t))) +
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
          (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)))) -
      massFunctional (η t) =
      inner0 (L₃ (dψ t)) (constOne 0) +
        (inner0 (L₃ (dψ t)) (L₂ (η t)) + inner0 (L₃ (ψ t)) (L₂ (dη t))) := by
    rw [inner0_add_right, inner0_add_right, hm, add_sub_cancel_right, inner0_constOne_mulOp0_te,
      hlow_c, inner0_comm (constOne 0 + L₂ (η t)), inner0_add_right, hψk]
    dsimp only [L₃]; ring
  rwa [hval]

/-- Under `timeBabenkoEq2 = 0` and `ZeroMeanConstraint (η t)`, the Hilbert-transformed equation
`timeBabenkoAddEq = 0` holds if and only if vertical momentum is
stationary ($\frac{d}{dt} Q(\psi, \eta) = 0$) at `t`. -/
theorem timeBabenkoAddEq_iff {η dη ψ dψ : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (hψ : HasDerivAt ψ (dψ t) t)
    (h2 : timeBabenkoEq2 (η t) (dη t) (ψ t) (dψ t) = 0)
    (hm : ZeroMeanConstraint (η t)) :
    timeBabenkoAddEq (η t) (dη t) (ψ t) (dψ t) = 0 ↔
      HasDerivAt (fun s ↦ vertMomentum (ψ s) (η s)) 0 t := by
  let F : Hper 0 :=
    mulOp0 (derivOp 2 (η t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t)) -
      mulOp0 (derivOp 2 (ψ t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t)) +
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η t)))
  let G : Hper 0 :=
    mulOp0 (constOne 2 + kOp 2 (η t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t)) +
      mulOp0 (derivOp 2 (ψ t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (dη t))) +
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)))
  have h2FG : F + hilbertOp 0 G = 0 := by
    rw [timeBabenkoEq2_def] at h2; exact h2
  have haddFG : timeBabenkoAddEq (η t) (dη t) (ψ t) (dψ t) = G - hilbertOp 0 F := by
    rw [timeBabenkoAddEq_def]
  have hhilb : hilbertOp 0 F = -(hilbertOp 0 (hilbertOp 0 G)) := by
    have hF : F = -(hilbertOp 0 G) := eq_neg_of_add_eq_zero_left h2FG
    rw [hF, map_neg]
  have hadd_mean : timeBabenkoAddEq (η t) (dη t) (ψ t) (dψ t) =
      (inner0 (constOne 0) G) • constOne 0 := by
    rw [haddFG, hhilb, sub_neg_eq_add, hilbertOp_sq_add_mean_te]
  have hQ : HasDerivAt (fun s ↦ vertMomentum (ψ s) (η s)) (inner0 (constOne 0) G) t := by
    have hraw := hasDerivAt_vertMomentum_eq hη hψ
    rw [zeroMeanConstraint_iff] at hm
    rwa [hm, sub_zero] at hraw
  constructor
  · intro hadd0
    rw [hadd_mean, smul_eq_zero] at hadd0
    have hG0 : inner0 (constOne 0) G = 0 := hadd0.resolve_right (constOne_ne_zero 0)
    rwa [hG0] at hQ
  · intro hQ0
    have hG0 : inner0 (constOne 0) G = 0 := hQ.unique hQ0
    rw [hadd_mean, hG0, zero_smul]

/-- Counterexample refuting `main.tex:205` (`arXiv:2503.15713v1`) without dynamic Bernoulli gauge
fixing: the spatially constant potential $\psi(u, t) = t$ and trivial profile $\eta(u, t) = 0$
satisfy `ZeroMeanConstraint` and `IsTimeBabenkoSolution` for all $t \in \mathbb{R}$, yet
$\frac{d}{dt} Q(\psi, \eta) = 1 \ne 0$. -/
theorem vertMomentum_not_conserved_of_timeBabenko :
    let η : ℝ → Hper 3 := fun _ ↦ 0
    let dη : ℝ → Hper 3 := fun _ ↦ 0
    let ψ : ℝ → Hper 3 := fun t ↦ t • constOne 3
    let dψ : ℝ → Hper 3 := fun _ ↦ constOne 3
    (∀ t, HasDerivAt η (dη t) t) ∧
      (∀ t, HasDerivAt ψ (dψ t) t) ∧
      (∀ t, ZeroMeanConstraint (η t)) ∧
      (∀ t, IsTimeBabenkoSolution η dη ψ dψ t) ∧
      (∀ t, HasDerivAt (fun s ↦ vertMomentum (ψ s) (η s)) 1 t) := by
  intro η dη ψ dψ
  refine ⟨fun t ↦ hasDerivAt_const t (0 : Hper 3), ?_, ?_, ?_, ?_⟩
  · intro t
    convert (hasDerivAt_id t).smul_const (constOne 3) using 1
    · funext s; rfl
    · rw [one_smul]
  · intro t
    rw [zeroMeanConstraint_iff, massFunctional_def]
    simp only [η, map_zero, inner0_def, inner_zero_left, mul_zero]
  · intro t
    rw [isTimeBabenkoSolution_iff]
    constructor
    · rw [timeBabenkoEq1_def]
      simp only [η, dη, ψ, map_smul, derivOp_constOne, smul_zero, map_zero, add_zero]
    · rw [timeBabenkoEq2_def]
      simp only [η, dη, ψ, dψ, map_smul, derivOp_constOne, smul_zero, map_zero,
        mulOp0_constOne_right, toLower_constOne, hilbertOp_constOne, sub_zero, add_zero]
  · intro t
    have hvm : (fun s ↦ vertMomentum (ψ s) (η s)) = fun s ↦ s := by
      funext s
      rw [vertMomentum_def]
      simp only [ψ, η, map_smul, map_zero, add_zero, toLower_constOne, inner0_smul_left,
        inner0_constOne_self, mul_one]
    rw [hvm]
    exact hasDerivAt_id t

private lemma hasDerivAt_kinEnergy_eq {ψ dψ : ℝ → Hper 3} {t : ℝ}
    (hψ : HasDerivAt ψ (dψ t) t) :
    HasDerivAt
      (fun s ↦ inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (ψ s))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (ψ s))))
      (2 * inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (ψ t)))) t := by
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  let L₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  have h1 := L₃.hasFDerivAt.comp_hasDerivAt t hψ
  have h2 := L₂.hasFDerivAt.comp_hasDerivAt t hψ
  have hd := hasDerivAt_inner0 h1 h2
  have hsym : inner0 (L₃ (ψ t)) (L₂ (dψ t)) = inner0 (L₃ (dψ t)) (L₂ (ψ t)) := by
    dsimp only [L₃, L₂, ContinuousLinearMap.comp_apply]
    rw [toLower_kOp (Nat.zero_le 2) (dψ t), toLower_kOp (Nat.zero_le 2) (ψ t),
      ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (ψ t),
      ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (dψ t),
      inner0_kOp_symm, inner0_comm]
  convert hd using 1
  · rfl
  · dsimp only [L₃, L₂, ContinuousLinearMap.comp_apply, Function.comp_apply] at hsym ⊢
    linarith

private lemma hasDerivAt_potEnergy_eq {η dη : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) :
    HasDerivAt
      (fun s ↦ inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 (η s)))
        (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η s))))
      (2 * inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))
          (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
            (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)))) -
        2 * inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))
          (hilbertOp 0 (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) (η t))
            (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η t)))))) t := by
  let L₂ : Hper 3 →L[ℝ] Hper 2 := PeriodicSobolev.toLower (Nat.le_succ 2)
  let L₃ : Hper 3 →L[ℝ] Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3)
  let K₂ : Hper 3 →L[ℝ] Hper 0 := (PeriodicSobolev.toLower (Nat.zero_le 2)).comp (kOp 2)
  have hη2 : HasDerivAt (fun s ↦ L₂ (η s)) (L₂ (dη t)) t := L₂.hasFDerivAt.comp_hasDerivAt t hη
  have hη0 : HasDerivAt (fun s ↦ L₃ (η s)) (L₃ (dη t)) t := L₃.hasFDerivAt.comp_hasDerivAt t hη
  have hsq : HasDerivAt (fun s ↦ mulOp0 (L₂ (η s)) (L₃ (η s)))
      (mulOp0 (L₂ (dη t)) (L₃ (η t)) + mulOp0 (L₂ (η t)) (L₃ (dη t))) t :=
    hasDerivAt_mulOp0 hη2 hη0
  have hk : HasDerivAt (fun s ↦ K₂ (η s)) (K₂ (dη t)) t := K₂.hasFDerivAt.comp_hasDerivAt t hη
  have h1k : HasDerivAt (fun s ↦ constOne 0 + K₂ (η s)) (K₂ (dη t)) t := hk.const_add (constOne 0)
  have hd := hasDerivAt_inner0 hsq h1k
  have hmul_comm : mulOp0 (L₂ (dη t)) (L₃ (η t)) = mulOp0 (L₂ (η t)) (L₃ (dη t)) := by
    dsimp only [L₂, L₃]
    rw [← toLower_toLower_te (Nat.zero_le 2) (Nat.le_succ 2) (η t),
      ← toLower_toLower_te (Nat.zero_le 2) (Nat.le_succ 2) (dη t), mulOp0_comm_toLower]
  have hpot1 : inner0 (mulOp0 (L₂ (η t)) (L₃ (dη t))) (constOne 0 + K₂ (η t)) =
      inner0 (L₃ (dη t))
        (mulOp0 (L₂ (η t))
          (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kOp 2 (η t)))) := by
    rw [inner0_mulOp0_left]
    dsimp only [K₂, ContinuousLinearMap.comp_apply]
    rw [← toLower_constOne (Nat.zero_le 2), ← map_add]
  have hpot2 : inner0 (mulOp0 (L₂ (η t)) (L₃ (η t))) (K₂ (dη t)) =
      -(2 : ℝ) * inner0 (L₃ (dη t))
        (hilbertOp 0
          (mulOp0 (L₂ (η t)) (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η t))))) := by
    dsimp only [L₂, L₃, K₂, ContinuousLinearMap.comp_apply]
    rw [← toLower_sqHper1 (η t), toLower_kOp (Nat.zero_le 2) (dη t),
      ← toLower_toLower_te (Nat.zero_le 1) (by omega : 1 ≤ 3) (dη t),
      inner0_kOp_symm, ← neg_hilbertOp_derivOp, derivOp_sqHper1, map_smul, inner0_neg_left,
      inner0_smul_left, inner0_comm]
    ring
  convert hd using 1
  · funext s; rw [toLower_sqHper1]; rfl
  · rw [hmul_comm, inner0_add_left, hpot1, hpot2]; ring

private lemma hasDerivAt_hamiltonianEnergy_eq {η dη ψ dψ : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (hψ : HasDerivAt ψ (dψ t) t) :
    HasDerivAt (fun s ↦ hamiltonianEnergy (ψ s) (η s))
      (inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))
          (timeBabenkoAddEq (η t) (dη t) (ψ t) (dψ t)) -
        inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t))
          (timeBabenkoEq1 (η t) (dη t) (ψ t))) t := by
  have hd := ((hasDerivAt_kinEnergy_eq hψ).add (hasDerivAt_potEnergy_eq hη)).const_mul (1 / 2 : ℝ)
  have hcancel1 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))
      (mulOp0 (constOne 2 + kOp 2 (η t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t))) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t))
        (mulOp0 (constOne 2 + kOp 2 (η t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))) := by
    rw [inner0_comm, inner0_mulOp0_left]
  have hcancel2 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))
      (hilbertOp 0 (mulOp0 (derivOp 2 (η t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t)))) =
      -inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t))
        (mulOp0 (derivOp 2 (η t))
          (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (dη t)))) := by
    rw [inner0_hilbertOp_skew, inner0_comm (hilbertOp 0 _), inner0_mulOp0_left,
      toLower_hilbertOp (Nat.zero_le 3) (dη t)]
  have hcancel3 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))
      (mulOp0 (derivOp 2 (ψ t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (dη t)))) =
      -inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t))
        (hilbertOp 0
          (mulOp0 (derivOp 2 (ψ t)) (PeriodicSobolev.toLower (Nat.zero_le 3) (dη t)))) := by
    rw [inner0_comm, inner0_mulOp0_left, inner0_comm, toLower_hilbertOp (Nat.zero_le 3) (dη t),
      inner0_hilbertOp_skew, inner0_comm]
  have hψu' : inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t))
      (PeriodicSobolev.toLower (Nat.zero_le 2) (hilbertOp 2 (derivOp 2 (ψ t)))) =
      -inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dψ t))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (ψ t))) := by
    rw [hilbertOp_derivOp, map_neg, inner0_neg_right]
  convert hd using 1
  · funext s; rw [hamiltonianEnergy_def]; rfl
  · rw [timeBabenkoAddEq_def, timeBabenkoEq1_def]
    simp only [map_add, map_sub, inner0_sub_right, inner0_add_right]
    rw [hcancel1, hcancel2, hcancel3, hψu']
    ring

/-- Conservation of Hamiltonian energy (`\label{conserved-Ham}`, `main.tex:228`) under
`timeBabenkoEq1 = 0` and `timeBabenkoAddEq = 0`. -/
theorem hasDerivAt_hamiltonianEnergy_of_timeBabenkoAdd {η dη ψ dψ : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (hψ : HasDerivAt ψ (dψ t) t)
    (h1 : timeBabenkoEq1 (η t) (dη t) (ψ t) = 0)
    (hadd : timeBabenkoAddEq (η t) (dη t) (ψ t) (dψ t) = 0) :
    HasDerivAt (fun s ↦ hamiltonianEnergy (ψ s) (η s)) 0 t := by
  have hd := hasDerivAt_hamiltonianEnergy_eq hη hψ
  rwa [hadd, h1, inner0_def, inner0_def, inner_zero_right, inner_zero_right, mul_zero,
    sub_zero] at hd

/-- Conservation of Hamiltonian energy for a solution of
`IsTimeBabenkoSolution` satisfying `ZeroMeanConstraint` and stationary vertical momentum
($\frac{d}{dt} Q(\psi, \eta) = 0$). -/
theorem hasDerivAt_hamiltonianEnergy_of_timeBabenko {η dη ψ dψ : ℝ → Hper 3} {t : ℝ}
    (hη : HasDerivAt η (dη t) t) (hψ : HasDerivAt ψ (dψ t) t)
    (hsol : IsTimeBabenkoSolution η dη ψ dψ t) (hm : ZeroMeanConstraint (η t))
    (hq : HasDerivAt (fun s ↦ vertMomentum (ψ s) (η s)) 0 t) :
    HasDerivAt (fun s ↦ hamiltonianEnergy (ψ s) (η s)) 0 t := by
  rw [isTimeBabenkoSolution_iff] at hsol
  exact hasDerivAt_hamiltonianEnergy_of_timeBabenkoAdd hη hψ hsol.1
    ((timeBabenkoAddEq_iff hη hψ hsol.2 hm).2 hq)

/-! ### Traveling-Frame Reduction (`\label{full-single-eq}`, `main.tex:234-269`) -/

/-- First equation in the traveling-frame variables $(\eta, \zeta)$ (`\label{full-single-eq}`,
`main.tex:264`): $\mathcal{M}\eta_t - K\zeta$. -/
def travelingFrameEq1 (η dη ζ : Hper 3) : Hper 0 :=
  mOp η (PeriodicSobolev.toLower (Nat.zero_le 3) dη) -
    PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ζ)

/-- Definitional unfolding of `travelingFrameEq1`. -/
theorem travelingFrameEq1_def (η dη ζ : Hper 3) :
    travelingFrameEq1 η dη ζ =
      mOp η (PeriodicSobolev.toLower (Nat.zero_le 3) dη) -
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ζ) := by
  unfold travelingFrameEq1; rfl

/-- Second equation in the traveling-frame variables $(\eta, \zeta)$ (`\label{full-single-eq}`,
`main.tex:265`):
$\mathcal{M}^*\zeta_t + \zeta_u\mathcal{H}\eta_t + \mathcal{H}(\zeta_u\eta_t) -
2c\mathcal{H}\eta_t - ((c^2 K - 1)\eta - \eta K\eta - \frac{1}{2} K\eta^2)$. -/
def travelingFrameEq2 (c : ℝ) (η dη ζ dζ : Hper 3) : Hper 0 :=
  mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 3) dζ) +
    mulOp0 (derivOp 2 ζ) (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) dη)) +
    hilbertOp 0 (mulOp0 (derivOp 2 ζ) (PeriodicSobolev.toLower (Nat.zero_le 3) dη)) -
    (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) dη) -
    babenkoResidual c η

/-- Definitional unfolding of `travelingFrameEq2`. -/
theorem travelingFrameEq2_def (c : ℝ) (η dη ζ dζ : Hper 3) :
    travelingFrameEq2 c η dη ζ dζ =
      mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 3) dζ) +
        mulOp0 (derivOp 2 ζ) (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) dη)) +
        hilbertOp 0 (mulOp0 (derivOp 2 ζ) (PeriodicSobolev.toLower (Nat.zero_le 3) dη)) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) dη) -
        babenkoResidual c η := by
  unfold travelingFrameEq2; rfl

/-- Moving-frame first equation under $\psi = -c\mathcal{H}\eta + \zeta$ (`\label{decomposition}`,
`main.tex:238,251,264`) equals `travelingFrameEq1 η dη ζ`. -/
theorem movingFrameEq1_travelingPotential (c : ℝ) (η dη ζ : Hper 3) :
    timeBabenkoEq1 η dη (travelingPotential c η ζ) -
        c • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) =
      travelingFrameEq1 η dη ζ := by
  rw [timeBabenkoEq1_eq_mOp_sub_kOp, travelingPotential_def, map_add, map_smul, kOp_hilbertOp,
    map_add, map_smul, travelingFrameEq1_def]
  module

/-- Moving-frame second equation (`\label{time-Bab-eq-add}` with $-c\psi_u$) under
$\psi = -c\mathcal{H}\eta + \zeta$, $\psi_t = -c\mathcal{H}\eta_t + \zeta_t$, and
`travelingFrameEq1 η dη ζ = 0` reduces to `travelingFrameEq2 c η dη ζ dζ`
(`main.tex:239-266`). -/
theorem movingFrameEq2_travelingPotential {c : ℝ} {η dη ζ dζ : Hper 3}
    (h1 : travelingFrameEq1 η dη ζ = 0) :
    timeBabenkoAddEq η dη (travelingPotential c η ζ) (travelingPotential c dη dζ) -
        c • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (travelingPotential c η ζ)) =
      travelingFrameEq2 c η dη ζ dζ := by
  let dη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3) dη
  let Hdη0 : Hper 0 := hilbertOp 0 dη0
  let dζ0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3) dζ
  let η2 : Hper 2 := PeriodicSobolev.toLower (Nat.le_succ 2) η
  let η0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 3) η
  let kη2 : Hper 2 := kOp 2 η
  let kη0 : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) kη2
  let dη2 : Hper 2 := derivOp 2 η
  let dζ2 : Hper 2 := derivOp 2 ζ
  let dζ0' : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) dζ2
  have hψu : derivOp 2 (travelingPotential c η ζ) = c • kη2 + dζ2 := by
    rw [travelingPotential_def, map_add, map_smul, derivOp_hilbertOp]
    module
  have hψt0 : PeriodicSobolev.toLower (Nat.zero_le 3) (travelingPotential c dη dζ) =
      (-c) • Hdη0 + dζ0 := by
    rw [travelingPotential_def, map_add, map_smul, toLower_hilbertOp]
  have hHdη : PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 dη) = Hdη0 :=
    toLower_hilbertOp (Nat.zero_le 3) dη
  have h1' : mulOp0 kη2 dη0 + mulOp0 dη2 Hdη0 + dη0 =
      PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ζ) := by
    rw [travelingFrameEq1_def, mOp_apply, mulOp0_add_left, mulOp0_constOne_left] at h1
    have ht := sub_eq_zero.1 h1
    change dη0 + mulOp0 kη2 dη0 + mulOp0 dη2 Hdη0 =
      PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ζ) at ht
    rw [← ht]; abel
  have hhilb1 : hilbertOp 0 (mulOp0 kη2 dη0 + mulOp0 dη2 Hdη0) + Hdη0 = dζ0' := by
    have hkζ : PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ζ) = -hilbertOp 0 dζ0' := by
      have hk : kOp 2 ζ = -(hilbertOp 2 (derivOp 2 ζ)) := by
        rw [hilbertOp_derivOp, neg_neg]
      rw [hk, map_neg, toLower_hilbertOp]
    have hsum : mulOp0 kη2 dη0 + mulOp0 dη2 Hdη0 = -hilbertOp 0 dζ0' - dη0 := by
      rw [← hkζ, ← h1']
      abel
    have hzm : inner0 (constOne 0) dζ0' = 0 := by
      dsimp only [dζ0', dζ2]
      rw [toLower_derivOp_te (Nat.zero_le 2) ζ]
      exact inner0_constOne_derivOp_te _
    have hsq : hilbertOp 0 (hilbertOp 0 dζ0') = -dζ0' := hilbertOp_sq_of_zeroMean dζ0' hzm
    rw [hsum, map_sub, map_neg, hsq]
    dsimp only [Hdη0]
    abel
  have hmul_c1 : mulOp0 (constOne 2 + kη2) Hdη0 = Hdη0 + mulOp0 kη2 Hdη0 := by
    rw [mulOp0_add_left, mulOp0_constOne_left]
  have hmul_c : mulOp0 (c • kη2 + dζ2) Hdη0 = c • mulOp0 kη2 Hdη0 + mulOp0 dζ2 Hdη0 := by
    rw [mulOp0_add_left, mulOp0_smul_left]
  have hmul_k_dη : mulOp0 (c • kη2 + dζ2) dη0 = c • mulOp0 kη2 dη0 + mulOp0 dζ2 dη0 := by
    rw [mulOp0_add_left, mulOp0_smul_left]
  have hmul_dη_Hdη : mulOp0 dη2 ((-c) • Hdη0 + dζ0) =
      -(c • mulOp0 dη2 Hdη0) + mulOp0 dη2 dζ0 := by
    rw [map_add, map_smul, neg_smul]
  have hηηu : hilbertOp 0 (mulOp0 η2 (PeriodicSobolev.toLower (Nat.zero_le 2) dη2)) =
      -((1 / 2 : ℝ) • kOp 0 (sqHper1 η)) := by
    have hs := congrArg (hilbertOp 0) (derivOp_sqHper1 η)
    rw [hilbertOp_derivOp, map_smul] at hs
    have hhs := congrArg ((1 / 2 : ℝ) • ·) hs.symm
    have hhalf : ((1 / 2 : ℝ) * 2) = 1 := by norm_num
    rw [smul_smul, hhalf, one_smul] at hhs
    rw [hhs, smul_neg]
  have hη_mul : mulOp0 η2 (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kη2)) =
      η0 + mulOp0 η2 kη0 := by
    rw [map_add, toLower_constOne, map_add, mulOp0_constOne_right, toLower_toLower_te]
  have hfirst : mulOp0 (constOne 2 + kη2) ((-c) • Hdη0 + dζ0) =
      -(c • Hdη0) - c • mulOp0 kη2 Hdη0 + mulOp0 (constOne 2 + kη2) dζ0 := by
    rw [map_add, map_smul, neg_smul, hmul_c1]
    module
  have hhilb_part : hilbertOp 0 (mulOp0 dη2 ((-c) • Hdη0 + dζ0) - mulOp0 (c • kη2 + dζ2) dη0 +
        mulOp0 η2 (PeriodicSobolev.toLower (Nat.zero_le 2) dη2)) =
      -(c • hilbertOp 0 (mulOp0 dη2 Hdη0)) + hilbertOp 0 (mulOp0 dη2 dζ0) -
        (c • hilbertOp 0 (mulOp0 kη2 dη0) + hilbertOp 0 (mulOp0 dζ2 dη0)) -
        (1 / 2 : ℝ) • kOp 0 (sqHper1 η) := by
    rw [hmul_dη_Hdη, hmul_k_dη, map_add, map_sub, map_add, map_add, map_neg, map_smul, map_smul,
      hηηu, ← sub_eq_add_neg]
  have hψu_low : c • PeriodicSobolev.toLower (Nat.zero_le 2) (c • kη2 + dζ2) =
      (c ^ 2) • kη0 + c • dζ0' := by
    rw [map_add, map_smul, smul_add, smul_smul, sq]
  rw [timeBabenkoAddEq_def, hψu, hψt0, hHdη]
  change mulOp0 (constOne 2 + kη2) ((-c) • Hdη0 + dζ0) + mulOp0 (c • kη2 + dζ2) Hdη0 +
      mulOp0 η2 (PeriodicSobolev.toLower (Nat.zero_le 2) (constOne 2 + kη2)) -
      hilbertOp 0 (mulOp0 dη2 ((-c) • Hdη0 + dζ0) - mulOp0 (c • kη2 + dζ2) dη0 +
        mulOp0 η2 (PeriodicSobolev.toLower (Nat.zero_le 2) dη2)) -
      c • PeriodicSobolev.toLower (Nat.zero_le 2) (c • kη2 + dζ2) =
    travelingFrameEq2 c η dη ζ dζ
  rw [hfirst, hmul_c, hη_mul, hhilb_part, hψu_low, travelingFrameEq2_def, mAdjOp_apply,
    babenkoResidual_def]
  have hHsum : c • hilbertOp 0 (mulOp0 kη2 dη0) + c • hilbertOp 0 (mulOp0 dη2 Hdη0) -
      c • dζ0' = -(c • Hdη0) := by
    have hsub := congrArg (c • ·) hhilb1
    rw [smul_add, map_add, smul_add] at hsub
    rw [← hsub]
    module
  have h2c : (2 * c) • Hdη0 = c • Hdη0 + c • Hdη0 := by module
  have hdiff : -(c • Hdη0) - c • mulOp0 kη2 Hdη0 + mulOp0 (constOne 2 + kη2) dζ0 +
      (c • mulOp0 kη2 Hdη0 + mulOp0 dζ2 Hdη0) + (η0 + mulOp0 η2 kη0) -
      (-(c • hilbertOp 0 (mulOp0 dη2 Hdη0)) + hilbertOp 0 (mulOp0 dη2 dζ0) -
        (c • hilbertOp 0 (mulOp0 kη2 dη0) + hilbertOp 0 (mulOp0 dζ2 dη0)) -
        (1 / 2 : ℝ) • kOp 0 (sqHper1 η)) -
      ((c ^ 2) • kη0 + c • dζ0') =
    mulOp0 (constOne 2 + kη2) dζ0 - hilbertOp 0 (mulOp0 dη2 dζ0) + mulOp0 dζ2 Hdη0 +
      hilbertOp 0 (mulOp0 dζ2 dη0) - (c • Hdη0 + c • Hdη0) -
      ((c ^ 2) • kη0 - η0 - (1 / 2 : ℝ) • kOp 0 (sqHper1 η) - mulOp0 η2 kη0) := by
    have hgoal := congrArg (· + (mulOp0 (constOne 2 + kη2) dζ0 - hilbertOp 0 (mulOp0 dη2 dζ0) +
        mulOp0 dζ2 Hdη0 + hilbertOp 0 (mulOp0 dζ2 dη0) - c • Hdη0 -
        ((c ^ 2) • kη0 - η0 - (1 / 2 : ℝ) • kOp 0 (sqHper1 η) - mulOp0 η2 kη0))) hHsum
    have hrhs : mulOp0 (constOne 2 + kη2) dζ0 - hilbertOp 0 (mulOp0 dη2 dζ0) + mulOp0 dζ2 Hdη0 +
          hilbertOp 0 (mulOp0 dζ2 dη0) - (c • Hdη0 + c • Hdη0) -
          ((c ^ 2) • kη0 - η0 - (1 / 2 : ℝ) • kOp 0 (sqHper1 η) - mulOp0 η2 kη0) =
        -(c • Hdη0) + (mulOp0 (constOne 2 + kη2) dζ0 - hilbertOp 0 (mulOp0 dη2 dζ0) +
          mulOp0 dζ2 Hdη0 + hilbertOp 0 (mulOp0 dζ2 dη0) - c • Hdη0 -
          ((c ^ 2) • kη0 - η0 - (1 / 2 : ℝ) • kOp 0 (sqHper1 η) - mulOp0 η2 kη0)) := by
      module
    rw [hrhs, ← hgoal]
    module
  rw [h2c]
  exact hdiff

/-- Steady reduction (`\label{trav-Bab-eq}`, `main.tex:274-278`):
for time-independent perturbations ($\eta_t = 0$, $\zeta = 0$, $\zeta_t = 0$), the traveling-frame
system reduces to Babenko's stationary equation `IsBabenkoSolution c η`. -/
theorem isBabenkoSolution_iff_steady_travelingFrame (c : ℝ) (η : Hper 3) :
    (travelingFrameEq1 η 0 0 = 0 ∧ travelingFrameEq2 c η 0 0 0 = 0) ↔
      IsBabenkoSolution c η := by
  rw [travelingFrameEq1_def, travelingFrameEq2_def, isBabenkoSolution_iff]
  simp only [map_zero, sub_zero, zero_add, smul_zero, zero_sub, neg_eq_zero, true_and]

/-! ### Linearization and Separation of Variables
-/

/-- First linearized evolution equation (`\label{lin-Bab-eq}`, `main.tex:306`):
$\mathcal{M} v_t - K w$. -/
def linearizedEq1 (η vt w : Hper 3) : Hper 0 :=
  mOp η (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
    PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 w)

/-- Definitional unfolding of `linearizedEq1`. -/
theorem linearizedEq1_def (η vt w : Hper 3) :
    linearizedEq1 η vt w =
      mOp η (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 w) := by
  unfold linearizedEq1; rfl

/-- Second linearized evolution equation (`\label{lin-Bab-eq}`, `main.tex:307`):
$\mathcal{M}^* w_t - 2c\mathcal{H} v_t - \mathcal{L} v$. -/
def linearizedEq2 (c : ℝ) (η v vt wt : Hper 3) : Hper 0 :=
  mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 3) wt) -
    (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
    lOp c η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)

/-- Definitional unfolding of `linearizedEq2`. -/
theorem linearizedEq2_def (c : ℝ) (η v vt wt : Hper 3) :
    linearizedEq2 c η v vt wt =
      mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 3) wt) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
        lOp c η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v) := by
  unfold linearizedEq2; rfl

/-- Solution predicate for the linearized system around `η₀` at time `t`.
-/
def IsLinearizedSolution (c : ℝ) (η₀ : Hper 3) (v vt w wt : ℝ → Hper 3) (t : ℝ) : Prop :=
  linearizedEq1 η₀ (vt t) (w t) = 0 ∧ linearizedEq2 c η₀ (v t) (vt t) (wt t) = 0

/-- Unfolding lemma for `IsLinearizedSolution`. -/
@[simp]
theorem isLinearizedSolution_iff (c : ℝ) (η₀ : Hper 3) (v vt w wt : ℝ → Hper 3) (t : ℝ) :
    IsLinearizedSolution c η₀ v vt w wt t ↔
      linearizedEq1 η₀ (vt t) (w t) = 0 ∧ linearizedEq2 c η₀ (v t) (vt t) (wt t) = 0 :=
  Iff.rfl

private lemma sqHper1_add_smul_te (η v : Hper 3) (ε : ℝ) :
    sqHper1 (η + ε • v) =
      sqHper1 η + (2 * ε) • mulOp1 η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v) +
        (ε ^ 2) • mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v) := by
  apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
  simp only [sqHper1_def, map_add, map_smul, toLower_mulOp1, toLower_toLower_te]
  have hc : mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) v)
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) =
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
        (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
    rw [← toLower_toLower_te (Nat.zero_le 2) (Nat.le_succ 2) η,
      ← toLower_toLower_te (Nat.zero_le 2) (Nat.le_succ 2) v, mulOp0_comm_toLower]
  rw [mulOp0_add_left, mulOp0_smul_left, mulOp0_add_left, mulOp0_smul_left, hc]
  module

private lemma hasDerivAt_quad_poly {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a₀ a₁ a₂ : X) :
    HasDerivAt (fun ε : ℝ ↦ a₀ + ε • a₁ + (ε ^ 2) • a₂) a₁ (0 : ℝ) := by
  have hd1 : HasDerivAt (fun ε : ℝ ↦ a₀ + ε • a₁) a₁ (0 : ℝ) := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const a₁).const_add a₀
  have hd2 : HasDerivAt (fun ε : ℝ ↦ (ε ^ 2) • a₂) (0 : X) (0 : ℝ) := by
    convert (hasDerivAt_pow 2 (0 : ℝ)).smul_const a₂ using 1
    simp
  convert hd1.add hd2 using 1
  rw [add_zero]

/-- Exact Fréchet/Gâteaux linearization of `travelingFrameEq1` around `(η₀, 0)` with
perturbation `(v, w)` (`\label{lin-Bab-eq}`, `main.tex:306`). -/
theorem hasDerivAt_travelingFrameEq1 (η₀ v vt w : Hper 3) :
    HasDerivAt (fun ε : ℝ ↦ travelingFrameEq1 (η₀ + ε • v) (ε • vt) (ε • w))
      (mOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 w)) (0 : ℝ) := by
  let a₁ : Hper 0 := mOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
    PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 w)
  let a₂ : Hper 0 :=
    mulOp0 (kOp 2 v) (PeriodicSobolev.toLower (Nat.zero_le 3) vt) +
      mulOp0 (derivOp 2 v) (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) vt))
  have hexp : ∀ ε : ℝ, travelingFrameEq1 (η₀ + ε • v) (ε • vt) (ε • w) =
      0 + ε • a₁ + (ε ^ 2) • a₂ := fun ε ↦ by
    rw [travelingFrameEq1_def, mOp_apply]
    simp only [map_add, map_smul, mulOp0_add_left, mulOp0_smul_left, a₁, a₂, mOp_apply]
    have hsq : ε * ε = ε ^ 2 := by ring
    simp only [smul_add, smul_smul, hsq]
    module
  exact (hasDerivAt_quad_poly (0 : Hper 0) a₁ a₂).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hexp)

/-- Exact Fréchet/Gâteaux linearization of `travelingFrameEq2` around `(η₀, 0)` with
perturbation `(v, w)` (`\label{lin-Bab-eq}`, `main.tex:307`). -/
theorem hasDerivAt_travelingFrameEq2 (c : ℝ) (η₀ v vt w wt : Hper 3) :
    HasDerivAt (fun ε : ℝ ↦ travelingFrameEq2 c (η₀ + ε • v) (ε • vt) (ε • w) (ε • wt))
      (mAdjOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) wt) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
        lOp c η₀ (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)) (0 : ℝ) := by
  let a₀ : Hper 0 := -babenkoResidual c η₀
  let a₁ : Hper 0 :=
    mAdjOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) wt) -
      (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) vt) -
      lOp c η₀ (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)
  let a₂ : Hper 0 :=
    mulOp0 (kOp 2 v) (PeriodicSobolev.toLower (Nat.zero_le 3) wt) -
      hilbertOp 0 (mulOp0 (derivOp 2 v) (PeriodicSobolev.toLower (Nat.zero_le 3) wt)) +
      mulOp0 (derivOp 2 w) (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) vt)) +
      hilbertOp 0 (mulOp0 (derivOp 2 w) (PeriodicSobolev.toLower (Nat.zero_le 3) vt)) +
      (1 / 2 : ℝ) • kOp 0 (mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)) +
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) v)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 v))
  have hexp : ∀ ε : ℝ, travelingFrameEq2 c (η₀ + ε • v) (ε • vt) (ε • w) (ε • wt) =
      a₀ + ε • a₁ + (ε ^ 2) • a₂ := fun ε ↦ by
    rw [travelingFrameEq2_def, mAdjOp_apply, babenkoResidual_def, sqHper1_add_smul_te]
    simp only [map_add, map_smul, mulOp0_add_left, mulOp0_smul_left, mulOp0_constOne_left,
      a₀, a₁, a₂, mAdjOp_apply, lOp_apply, babenkoResidual_def, toLower_toLower_te,
      toLower_kOp (Nat.zero_le 2) v]
    have hcomm : mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) v)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η₀)) =
        mulOp0 (kOp 2 η₀) (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
      rw [← toLower_toLower_te (Nat.zero_le 2) (Nat.le_succ 2) v, mulOp0_comm_toLower]
    rw [hcomm]
    simp only [smul_add, smul_sub, smul_smul]
    have hhalf : (1 / 2 : ℝ) * (2 * ε) = ε := by ring
    have hsq : ε * ε = ε ^ 2 := by ring
    rw [hhalf, hsq]
    module
  exact (hasDerivAt_quad_poly a₀ a₁ a₂).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hexp)

/-- Linearization of the traveling-frame system around a Babenko solution `IsBabenkoSolution c η₀`
(`main.tex:304-311`): the base point `(η₀, 0)` solves `travelingFrameEq1 = 0` and
`travelingFrameEq2 = 0`, and the Fréchet derivatives at `ε = 0` match `linearizedEq1` and
`linearizedEq2`. -/
theorem travelingFrame_linearization_of_isBabenkoSolution {c : ℝ} {η₀ : Hper 3}
    (hη₀ : IsBabenkoSolution c η₀) (v vt w wt : Hper 3) :
    travelingFrameEq1 η₀ 0 0 = 0 ∧
      travelingFrameEq2 c η₀ 0 0 0 = 0 ∧
      HasDerivAt (fun ε : ℝ ↦ travelingFrameEq1 (η₀ + ε • v) (ε • vt) (ε • w))
        (linearizedEq1 η₀ vt w) (0 : ℝ) ∧
      HasDerivAt (fun ε : ℝ ↦ travelingFrameEq2 c (η₀ + ε • v) (ε • vt) (ε • w) (ε • wt))
        (linearizedEq2 c η₀ v vt wt) (0 : ℝ) := by
  have hst := (isBabenkoSolution_iff_steady_travelingFrame c η₀).2 hη₀
  exact ⟨hst.1, hst.2, hasDerivAt_travelingFrameEq1 η₀ v vt w,
    hasDerivAt_travelingFrameEq2 c η₀ v vt w wt⟩

private lemma hasDerivAt_exp_smul (lam : ℝ) (u₀ : Hper 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s) • u₀) ((lam * Real.exp (lam * t)) • u₀) t := by
  have hm : HasDerivAt (fun s : ℝ ↦ lam * s) lam t := by
    convert (hasDerivAt_id t).mul_const lam using 1
    · funext s; simp only [id_eq, mul_comm]
    · ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * t) * lam) t :=
    (Real.hasDerivAt_exp (lam * t)).comp t hm
  convert hexp.smul_const u₀ using 1
  rw [mul_comm lam (Real.exp (lam * t))]

/-- Separation of variables (`\label{spec-Bab-eq-aux}`, `main.tex:335-343`):
if $v(t) = e^{\lambda t} v_0$, $w(t) = e^{\lambda t} w_0$ with $(v_0, w_0) \ne (0, 0)$ satisfies
the linearized system `\eqref{lin-Bab-eq}` at some time `t`, then `(toLower _ v₀, toLower _ w₀)`
satisfies the real co-periodic spectral eigenvalue equations `kOp 0 w₁ = lam • mOp η₀ v₁` and
`lOp c η₀ v₁ = lam • (mAdjOp η₀ w₁ - (2 * c) • hilbertOp 0 v₁)` with `(v₁, w₁) ≠ (0, 0)`. -/
theorem spectralEigenvalue_eqs_of_separable {c : ℝ} {η₀ : Hper 3} {lam : ℝ}
    {v₀ w₀ : Hper 3} (hne : v₀ ≠ 0 ∨ w₀ ≠ 0) {vt wt : ℝ → Hper 3} {t : ℝ}
    (hv : HasDerivAt (fun s ↦ Real.exp (lam * s) • v₀) (vt t) t)
    (hw : HasDerivAt (fun s ↦ Real.exp (lam * s) • w₀) (wt t) t)
    (h1 : linearizedEq1 η₀ (vt t) (Real.exp (lam * t) • w₀) = 0)
    (h2 : linearizedEq2 c η₀ (Real.exp (lam * t) • v₀) (vt t) (wt t) = 0) :
    let v₁ : Hper 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3) v₀
    let w₁ : Hper 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3) w₀
    (v₁ ≠ 0 ∨ w₁ ≠ 0) ∧
      kOp 0 w₁ = lam • mOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 1) v₁) ∧
      lOp c η₀ v₁ = lam •
        (mAdjOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 1) w₁) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v₁)) := by
  intro v₁ w₁
  have hvt : vt t = (lam * Real.exp (lam * t)) • v₀ := hv.unique (hasDerivAt_exp_smul lam v₀ t)
  have hwt : wt t = (lam * Real.exp (lam * t)) • w₀ := hw.unique (hasDerivAt_exp_smul lam w₀ t)
  have hexp_ne : Real.exp (lam * t) ≠ 0 := (Real.exp_pos (lam * t)).ne'
  refine ⟨?_, ?_, ?_⟩
  · rcases hne with hv0 | hw0
    · exact Or.inl fun h ↦ hv0 (PeriodicSobolev.toLower_injective (by omega : 1 ≤ 3)
        (h.trans (map_zero _).symm))
    · exact Or.inr fun h ↦ hw0 (PeriodicSobolev.toLower_injective (by omega : 1 ≤ 3)
        (h.trans (map_zero _).symm))
  · rw [linearizedEq1_def, hvt] at h1
    have h1' : Real.exp (lam * t) •
        (lam • mOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) v₀) -
          PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 w₀)) = 0 := by
      rw [← h1]
      simp only [map_smul, smul_sub, smul_smul, mul_comm lam (Real.exp (lam * t))]
    have hsub0 : lam • mOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) v₀) -
        PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 w₀) = 0 :=
      (smul_eq_zero.1 h1').resolve_left hexp_ne
    have hk : kOp 0 w₁ = PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 w₀) :=
      (toLower_kOp (Nat.zero_le 2) w₀).symm
    rw [hk]
    dsimp only [v₁]
    rw [toLower_toLower_te]
    exact (sub_eq_zero.1 hsub0).symm
  · rw [linearizedEq2_def, hvt, hwt] at h2
    have h2' : Real.exp (lam * t) •
        (lam • (mAdjOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) w₀) -
            (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) v₀)) -
          lOp c η₀ v₁) = 0 := by
      rw [← h2]
      dsimp only [v₁]
      simp only [map_smul, smul_sub, smul_smul, mul_comm lam (Real.exp (lam * t))]
      module
    have hsub0 : lam • (mAdjOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) w₀) -
          (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) v₀)) -
        lOp c η₀ v₁ = 0 :=
      (smul_eq_zero.1 h2').resolve_left hexp_ne
    dsimp only [v₁, w₁]
    rw [toLower_toLower_te, toLower_toLower_te]
    exact (sub_eq_zero.1 hsub0).symm

/-- Converse separation of variables: any `(v₀, w₀)` solving the co-periodic spectral eigenvalue
equations at `lam` generates an exponential solution `(e^{\lambda t} v_0, e^{\lambda t} w_0)`
of `IsLinearizedSolution` for all $t \in \mathbb{R}$. -/
theorem isLinearizedSolution_of_spectralEigenvalue_eqs {c : ℝ} {η₀ : Hper 3} {lam : ℝ}
    {v₀ w₀ : Hper 3}
    (hk : kOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) w₀) =
      lam • mOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) v₀))
    (hl : lOp c η₀ (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v₀) =
      lam • (mAdjOp η₀ (PeriodicSobolev.toLower (Nat.zero_le 3) w₀) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) v₀))) :
    ∀ t : ℝ, IsLinearizedSolution c η₀
      (fun s ↦ Real.exp (lam * s) • v₀)
      (fun s ↦ (lam * Real.exp (lam * s)) • v₀)
      (fun s ↦ Real.exp (lam * s) • w₀)
      (fun s ↦ (lam * Real.exp (lam * s)) • w₀) t := by
  intro t
  rw [← toLower_kOp (Nat.zero_le 2) w₀] at hk
  rw [isLinearizedSolution_iff, linearizedEq1_def, linearizedEq2_def]
  constructor
  · simp only [map_smul]
    rw [mul_comm lam (Real.exp (lam * t)), ← smul_smul, ← hk, sub_self]
  · simp only [map_smul, hl, smul_sub, smul_smul]
    have hc1 : lam * Real.exp (lam * t) = Real.exp (lam * t) * lam := by ring
    have hc2 : 2 * c * (lam * Real.exp (lam * t)) = Real.exp (lam * t) * (lam * (2 * c)) := by
      ring
    rw [hc2, hc1]
    module

end Papers.arxiv_2503_15713
