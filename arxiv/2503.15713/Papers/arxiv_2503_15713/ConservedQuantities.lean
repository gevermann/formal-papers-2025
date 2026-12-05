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

public import Papers.arxiv_2503_15713.AlgebraAndProduct

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Conserved Quantities, Traveling Frame Decomposition, and Babenko's Equation

This module formalizes the conformal-variable conserved quantities, traveling-frame potential
decomposition, Babenko's stationary traveling-wave equation, and the wave action, momentum, and
energy functionals from Section 2 of `arXiv:2503.15713v1`:

* Mass `massFunctional`, zero-mean constraint `ZeroMeanConstraint`,
  horizontal momentum `horizMomentum`, vertical momentum
  `vertMomentum`, complex momentum `complexMomentum`, and energy
  (Hamiltonian) `hamiltonianEnergy`.
* Traveling-frame decomposition `travelingPotential c η ζ = -c \mathcal{H}\eta + \zeta` and
  momentum identity
  `horizMomentum (travelingPotential c η ζ) η = c \langle K\eta, \eta \rangle -
  \langle \eta_u, \zeta \rangle`.
* Babenko's traveling-wave equation `IsBabenkoSolution c η`, the action
  functional `actionFunctional`, its Euler--Lagrange variational derivative
  `hasDerivAt_actionFunctional`, and the Legendre identity
  `waveAction c η = c * waveMomentum c η - waveEnergy c η`.

## Main declarations

* `Papers.arxiv_2503_15713.massFunctional`, `Papers.arxiv_2503_15713.ZeroMeanConstraint`:
  conformal-variable mass and zero-mean constraint.
* `Papers.arxiv_2503_15713.horizMomentum`, `Papers.arxiv_2503_15713.vertMomentum`,
  `Papers.arxiv_2503_15713.complexMomentum`, `Papers.arxiv_2503_15713.hamiltonianEnergy`:
  conserved momentum and Hamiltonian energy functionals.
* `Papers.arxiv_2503_15713.travelingPotential`,
  `Papers.arxiv_2503_15713.horizMomentum_travelingPotential`: traveling-frame velocity potential
  decomposition and momentum identity.
* `Papers.arxiv_2503_15713.babenkoResidual`, `Papers.arxiv_2503_15713.IsBabenkoSolution`,
  `Papers.arxiv_2503_15713.actionFunctional`,
  `Papers.arxiv_2503_15713.hasDerivAt_actionFunctional`: Babenko's equation and its
  variational formulation.
* `Papers.arxiv_2503_15713.waveMomentum`, `Papers.arxiv_2503_15713.waveEnergy`,
  `Papers.arxiv_2503_15713.waveAction`, `Papers.arxiv_2503_15713.waveAction_eq`: wave
  momentum, wave energy, wave action, and their Legendre relation.

## Source correspondence

* `main.tex`:
  * `\label{conserved-mass}`–`\label{conserved-Ham}`: conserved quantities $M(\eta)$,
    $P(\psi,\eta)$, $Q(\psi,\eta)$, $Q - iP$, and $H(\psi,\eta)$.
  * `\label{decomposition}` and Remark 5 (line 597): traveling-frame decomposition
    $\psi = -c\mathcal{H}\eta + \zeta$ and $P(-c\mathcal{H}\eta + \zeta, \eta) =
    c\langle K\eta, \eta\rangle - \langle \eta_u, \zeta\rangle$.
  * `\label{trav-Bab-eq}` and `\label{aug-energy}`: Babenko's equation
    $(c^2 K - 1)\eta = \frac{1}{2} K\eta^2 + \eta K\eta$ and action functional
    $\Lambda_c(\eta)$.
  * `\label{wave-momentum}`, and line 571: $\mathcal{P}(c)$,
    $\mathcal{H}(c)$, and $\mathcal{E}(c) = c\mathcal{P}(c) - \mathcal{H}(c)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open UnitAddTorus

namespace Papers.arxiv_2503_15713

private lemma toLower_toLower {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (u : Hper m₃) :
    PeriodicSobolev.toLower h12 (PeriodicSobolev.toLower h23 u) =
      PeriodicSobolev.toLower (h12.trans h23) u :=
  PeriodicSobolev.ext (by simp [PeriodicSobolev.val_toLower])

private lemma inner0_zero_right (f : Hper 0) : inner0 f 0 = 0 := by
  rw [inner0_def, inner_zero_right, mul_zero]

private lemma toLower_kOp_two_three (η : Hper 3) :
    PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) =
      kOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) :=
  toLower_kOp (Nat.zero_le 2) η

/-! ### Conserved Quantities in Conformal Variables -/

/-- Conformal-variable mass functional
$M(\eta) = \langle \eta, 1 + K\eta \rangle = \frac{1}{2\pi}\oint \eta(1 + K\eta)\,du$. -/
def massFunctional (η : Hper 3) : ℝ :=
  inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) η)
    (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))

/-- Definitional unfolding of `massFunctional`. -/
theorem massFunctional_def (η : Hper 3) :
    massFunctional η =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) η)
        (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) := rfl

/-- Zero-mean constraint $M(\eta) = 0$ in physical coordinates. -/
def ZeroMeanConstraint (η : Hper 3) : Prop :=
  massFunctional η = 0

/-- Unfolding lemma for `ZeroMeanConstraint`. -/
@[simp]
theorem zeroMeanConstraint_iff (η : Hper 3) :
    ZeroMeanConstraint η ↔ massFunctional η = 0 := Iff.rfl

/-- Horizontal momentum $P(\psi, \eta) = -\langle \psi, \eta_u \rangle$. -/
def horizMomentum (ψ η : Hper 3) : ℝ :=
  -inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) ψ)
    (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))

/-- Definitional unfolding of `horizMomentum`. -/
theorem horizMomentum_def (ψ η : Hper 3) :
    horizMomentum ψ η =
      -inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) ψ)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) := rfl

/-- Vertical momentum $Q(\psi, \eta) = \langle \psi, 1 + K\eta \rangle$. -/
def vertMomentum (ψ η : Hper 3) : ℝ :=
  inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) ψ)
    (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))

/-- Definitional unfolding of `vertMomentum`. -/
theorem vertMomentum_def (ψ η : Hper 3) :
    vertMomentum ψ η =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) ψ)
        (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) := rfl

/-- Complex conserved momentum $Q(\psi, \eta) - i P(\psi, \eta)$. -/
def complexMomentum (ψ η : Hper 3) : ℂ :=
  (vertMomentum ψ η : ℂ) - Complex.I * (horizMomentum ψ η : ℂ)

/-- Definitional unfolding of `complexMomentum`. -/
theorem complexMomentum_def (ψ η : Hper 3) :
    complexMomentum ψ η = (vertMomentum ψ η : ℂ) - Complex.I * (horizMomentum ψ η : ℂ) := rfl

/-- Pointwise square $\eta^2$ in `Hper 1` for $\eta \in H^3_{\mathrm{per}}(\mathbb{T})$. -/
def sqHper1 (η : Hper 3) : Hper 1 :=
  mulOp1 η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η)

/-- Definitional unfolding of `sqHper1`. -/
theorem sqHper1_def (η : Hper 3) :
    sqHper1 η = mulOp1 η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) := rfl

/-- `toLower` of `sqHper1 η` to `Hper 0`. -/
@[simp]
theorem toLower_sqHper1 (η : Hper 3) :
    PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 η) =
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) := by
  rw [sqHper1_def, toLower_mulOp1, toLower_toLower]

/-- Derivative of `sqHper1 η`: $\partial_u(\eta^2) = 2 \eta \eta'$. -/
theorem derivOp_sqHper1 (η : Hper 3) :
    derivOp 0 (sqHper1 η) =
      (2 : ℝ) • mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) := by
  rw [sqHper1_def, derivOp_mulOp1, toLower_toLower]
  have h2 : derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) =
      PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · simp [PeriodicSobolev.val_toLower]
    · simp [PeriodicSobolev.val_toLower]
  have h3 : PeriodicSobolev.toLower (Nat.zero_le 3) η =
      PeriodicSobolev.toLower (Nat.zero_le 2) (PeriodicSobolev.toLower (Nat.le_succ 2) η) :=
    (toLower_toLower (Nat.zero_le 2) (Nat.le_succ 2) η).symm
  rw [h2, h3, mulOp0_comm_toLower, ← two_smul ℝ]

/-- Conserved energy (Hamiltonian)
$H(\psi, \eta) = \frac{1}{2}\big(\langle \psi, K\psi \rangle +
\langle \eta^2, 1 + K\eta \rangle\big)$. -/
def hamiltonianEnergy (ψ η : Hper 3) : ℝ :=
  (1 / 2 : ℝ) *
    (inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) ψ)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ψ)) +
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 η))
        (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)))

/-- Definitional unfolding of `hamiltonianEnergy`. -/
theorem hamiltonianEnergy_def (ψ η : Hper 3) :
    hamiltonianEnergy ψ η =
      (1 / 2 : ℝ) *
        (inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) ψ)
            (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ψ)) +
          inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 η))
            (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))) := rfl

/-! ### Traveling-Frame Decomposition -/

/-- Traveling-frame velocity potential decomposition $\psi = -c\mathcal{H}\eta + \zeta$. -/
def travelingPotential (c : ℝ) (η ζ : Hper 3) : Hper 3 :=
  (-c) • hilbertOp 3 η + ζ

/-- Definitional unfolding of `travelingPotential`. -/
theorem travelingPotential_def (c : ℝ) (η ζ : Hper 3) :
    travelingPotential c η ζ = (-c) • hilbertOp 3 η + ζ := rfl

/-- Evaluation of `travelingPotential` at $\zeta = 0$. -/
@[simp]
theorem travelingPotential_zero (c : ℝ) (η : Hper 3) :
    travelingPotential c η 0 = (-c) • hilbertOp 3 η := by
  simp [travelingPotential_def]

/-- Horizontal momentum under $\psi = -c\mathcal{H}\eta + \zeta$ equals
$c \langle K\eta, \eta \rangle - \langle \eta_u, \zeta \rangle$ (Remark 5, line 597). -/
theorem horizMomentum_travelingPotential (c : ℝ) (η ζ : Hper 3) :
    horizMomentum (travelingPotential c η ζ) η =
      c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) -
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) ζ) := by
  rw [horizMomentum_def, travelingPotential_def, map_add, map_smul, inner0_add_left,
    inner0_smul_left]
  have h1 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 η))
      (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) := by
    rw [toLower_hilbertOp, inner0_comm, inner0_hilbertOp_skew]
    have hlow : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) =
        derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) := by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
      · simp [PeriodicSobolev.val_toLower]
      · simp [PeriodicSobolev.val_toLower]
    rw [hlow, ← inner0_neg_left,
      neg_hilbertOp_derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η),
      ← toLower_kOp_two_three η]
  have h2 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) ζ)
      (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) ζ) := inner0_comm _ _
  rw [h1, h2]
  ring

/-- Quadratic kinetic term $\langle -c\mathcal{H}\eta, K(-c\mathcal{H}\eta) \rangle =
c^2 \langle K\eta, \eta \rangle$. -/
theorem inner0_hilbertOp_kOp_hilbertOp (η : Hper 3) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 η))
      (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (hilbertOp 3 η))) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) := by
  rw [inner0_eq_tsum, inner0_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [PeriodicSobolev.val_toLower, torusCosCoeff_hilbertOp, torusSinCoeff_hilbertOp,
    torusCosCoeff_kOp, torusSinCoeff_kOp]
  by_cases hk : k = 0
  · subst hk; simp
  · have hk0 : k 0 ≠ 0 := fun h0 ↦ hk (by ext i; fin_cases i; exact h0)
    have hsq : intSgn (k 0) * intSgn (k 0) = 1 := by rw [intSgn_sq]; simp [hk0]
    calc
      -intSgn (k 0) * torusSinCoeff η.val k *
          (|(k 0 : ℝ)| * (-intSgn (k 0) * torusSinCoeff η.val k)) +
        intSgn (k 0) * torusCosCoeff η.val k *
          (|(k 0 : ℝ)| * (intSgn (k 0) * torusCosCoeff η.val k))
        = (intSgn (k 0) * intSgn (k 0)) *
            (|(k 0 : ℝ)| * torusCosCoeff η.val k * torusCosCoeff η.val k +
             |(k 0 : ℝ)| * torusSinCoeff η.val k * torusSinCoeff η.val k) := by ring
      _ = |(k 0 : ℝ)| * torusCosCoeff η.val k * torusCosCoeff η.val k +
            |(k 0 : ℝ)| * torusSinCoeff η.val k * torusSinCoeff η.val k := by rw [hsq, one_mul]

/-! ### Babenko's Equation, Action Functional, and Wave Invariants -/

/-- Residual of Babenko's stationary traveling-wave equation
$(c^2 K - 1)\eta - \frac{1}{2} K(\eta^2) - \eta K\eta$. -/
def babenkoResidual (c : ℝ) (η : Hper 3) : Hper 0 :=
  (c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
    PeriodicSobolev.toLower (Nat.zero_le 3) η -
    (1 / 2 : ℝ) • kOp 0 (sqHper1 η) -
    mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
      (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))

/-- Definitional unfolding of `babenkoResidual`. -/
theorem babenkoResidual_def (c : ℝ) (η : Hper 3) :
    babenkoResidual c η =
      (c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
        PeriodicSobolev.toLower (Nat.zero_le 3) η -
        (1 / 2 : ℝ) • kOp 0 (sqHper1 η) -
        mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
          (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) := rfl

/-- Predicate stating that `η : Hper 3` solves Babenko's traveling-wave equation
$(c^2 K - 1)\eta = \frac{1}{2} K\eta^2 + \eta K\eta$ at wave speed `c`. -/
def IsBabenkoSolution (c : ℝ) (η : Hper 3) : Prop :=
  babenkoResidual c η = 0

/-- Unfolding lemma for `IsBabenkoSolution`. -/
@[simp]
theorem isBabenkoSolution_iff (c : ℝ) (η : Hper 3) :
    IsBabenkoSolution c η ↔ babenkoResidual c η = 0 := Iff.rfl

/-- Action functional
$\Lambda_c(\eta) := \frac{1}{2}\langle (c^2 K - 1)\eta, \eta \rangle -
\frac{1}{2}\langle K\eta^2, \eta \rangle$. -/
def actionFunctional (c : ℝ) (η : Hper 3) : ℝ :=
  (1 / 2 : ℝ) *
    inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
      PeriodicSobolev.toLower (Nat.zero_le 3) η)
      (PeriodicSobolev.toLower (Nat.zero_le 3) η) -
  (1 / 2 : ℝ) *
    inner0 (kOp 0 (sqHper1 η)) (PeriodicSobolev.toLower (Nat.zero_le 3) η)

/-- Definitional unfolding of `actionFunctional`. -/
theorem actionFunctional_def (c : ℝ) (η : Hper 3) :
    actionFunctional c η =
      (1 / 2 : ℝ) *
        inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
          PeriodicSobolev.toLower (Nat.zero_le 3) η)
          (PeriodicSobolev.toLower (Nat.zero_le 3) η) -
      (1 / 2 : ℝ) *
        inner0 (kOp 0 (sqHper1 η)) (PeriodicSobolev.toLower (Nat.zero_le 3) η) := rfl

/-- First-variation orthogonality when `IsBabenkoSolution c η`:
`inner0 (babenkoResidual c η) v = 0` for every test function `v : Hper 0`. -/
theorem inner0_babenkoResidual_eq_zero_of_isBabenkoSolution {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η) (v : Hper 0) :
    inner0 (babenkoResidual c η) v = 0 := by
  rw [(isBabenkoSolution_iff c η).1 hη, inner0_def, inner_zero_left, mul_zero]

private lemma sqHper1_add_smul (η v : Hper 3) (τ : ℝ) :
    sqHper1 (η + τ • v) =
      sqHper1 η + (2 * τ) • mulOp1 η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v) +
        (τ ^ 2) • mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v) := by
  apply PeriodicSobolev.toLower_injective (Nat.zero_le 1)
  simp only [sqHper1_def, map_add, map_smul, toLower_mulOp1, toLower_toLower]
  have hc : mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) v)
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) =
      mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
        (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
    have hη3 : PeriodicSobolev.toLower (Nat.zero_le 3) η =
        PeriodicSobolev.toLower (Nat.zero_le 2) (PeriodicSobolev.toLower (Nat.le_succ 2) η) :=
      (toLower_toLower (Nat.zero_le 2) (Nat.le_succ 2) η).symm
    have hv3 : PeriodicSobolev.toLower (Nat.zero_le 3) v =
        PeriodicSobolev.toLower (Nat.zero_le 2) (PeriodicSobolev.toLower (Nat.le_succ 2) v) :=
      (toLower_toLower (Nat.zero_le 2) (Nat.le_succ 2) v).symm
    rw [hη3, hv3, mulOp0_comm_toLower]
  rw [mulOp0_add_left, mulOp0_smul_left, mulOp0_add_left, mulOp0_smul_left, hc]
  module

private lemma inner0_kOp_symm_three (u v : Hper 3) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 u))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v) =
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 v))
      (PeriodicSobolev.toLower (Nat.zero_le 3) u) := by
  rw [toLower_kOp_two_three u, toLower_kOp_two_three v,
    ← toLower_toLower (Nat.zero_le 1) (by omega : 1 ≤ 3) v,
    ← toLower_toLower (Nat.zero_le 1) (by omega : 1 ≤ 3) u,
    ← inner0_kOp_symm, inner0_comm]

private lemma inner0_kOp_mulOp1_symm (u v : Hper 3) :
    inner0 (kOp 0 (mulOp1 u (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
      (PeriodicSobolev.toLower (Nat.zero_le 3) u) =
    inner0 (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) u)
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 u)))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
  rw [← toLower_toLower (Nat.zero_le 1) (by omega : 1 ≤ 3) u,
    ← inner0_kOp_symm, toLower_mulOp1, toLower_toLower, inner0_mulOp0_left,
    toLower_kOp_two_three u, inner0_comm]

private lemma actionFunctional_add_smul (c : ℝ) (η v : Hper 3) (τ : ℝ) :
    actionFunctional c (η + τ • v) =
      actionFunctional c η +
        τ * inner0 (babenkoResidual c η) (PeriodicSobolev.toLower (Nat.zero_le 3) v) +
        τ ^ 2 * ((1 / 2 : ℝ) *
            inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 v) -
              PeriodicSobolev.toLower (Nat.zero_le 3) v)
              (PeriodicSobolev.toLower (Nat.zero_le 3) v) -
          inner0 (kOp 0 (mulOp1 η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
            (PeriodicSobolev.toLower (Nat.zero_le 3) v) -
          (1 / 2 : ℝ) *
            inner0 (kOp 0 (mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
              (PeriodicSobolev.toLower (Nat.zero_le 3) η)) -
        τ ^ 3 * ((1 / 2 : ℝ) *
          inner0 (kOp 0 (mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
            (PeriodicSobolev.toLower (Nat.zero_le 3) v)) := by
  have hquad : inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η + τ • v)) -
        PeriodicSobolev.toLower (Nat.zero_le 3) (η + τ • v))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (η + τ • v)) =
      inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
          PeriodicSobolev.toLower (Nat.zero_le 3) η)
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) +
      2 * τ * inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η) -
          PeriodicSobolev.toLower (Nat.zero_le 3) η)
        (PeriodicSobolev.toLower (Nat.zero_le 3) v) +
      τ ^ 2 * inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 v) -
          PeriodicSobolev.toLower (Nat.zero_le 3) v)
        (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
    simp only [map_add, map_smul, smul_add, add_sub_add_comm, inner0_add_left, inner0_add_right,
      inner0_smul_left, inner0_smul_right, inner0_sub_left, inner0_kOp_symm_three v η,
      inner0_comm (PeriodicSobolev.toLower (Nat.zero_le 3) v)
        (PeriodicSobolev.toLower (Nat.zero_le 3) η)]
    ring
  have hcub : inner0 (kOp 0 (sqHper1 (η + τ • v)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (η + τ • v)) =
      inner0 (kOp 0 (sqHper1 η)) (PeriodicSobolev.toLower (Nat.zero_le 3) η) +
      τ * (inner0 (kOp 0 (sqHper1 η)) (PeriodicSobolev.toLower (Nat.zero_le 3) v) +
        2 * inner0 (mulOp0 (PeriodicSobolev.toLower (Nat.le_succ 2) η)
          (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)))
          (PeriodicSobolev.toLower (Nat.zero_le 3) v)) +
      τ ^ 2 * (2 * inner0 (kOp 0 (mulOp1 η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
          (PeriodicSobolev.toLower (Nat.zero_le 3) v) +
        inner0 (kOp 0 (mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
          (PeriodicSobolev.toLower (Nat.zero_le 3) η)) +
      τ ^ 3 * inner0 (kOp 0 (mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) v) := by
    rw [sqHper1_add_smul]
    simp only [map_add, map_smul, inner0_add_left, inner0_add_right,
      inner0_smul_left, inner0_smul_right, inner0_kOp_mulOp1_symm]
    ring
  rw [actionFunctional_def, hquad, hcub, actionFunctional_def, babenkoResidual_def]
  simp only [inner0_sub_left, inner0_smul_left]
  ring

/-- Directional derivative of `actionFunctional c` at `η` in direction `v : Hper 3` equals
`inner0 (babenkoResidual c η) (toLower _ v)`. -/
theorem hasDerivAt_actionFunctional (c : ℝ) (η v : Hper 3) :
    HasDerivAt (fun τ : ℝ ↦ actionFunctional c (η + τ • v))
      (inner0 (babenkoResidual c η) (PeriodicSobolev.toLower (Nat.zero_le 3) v)) 0 := by
  let a0 := actionFunctional c η
  let a1 := inner0 (babenkoResidual c η) (PeriodicSobolev.toLower (Nat.zero_le 3) v)
  let a2 := (1 / 2 : ℝ) *
      inner0 ((c ^ 2) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 v) -
        PeriodicSobolev.toLower (Nat.zero_le 3) v)
        (PeriodicSobolev.toLower (Nat.zero_le 3) v) -
    inner0 (kOp 0 (mulOp1 η (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v) -
    (1 / 2 : ℝ) *
      inner0 (kOp 0 (mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) η)
  let a3 := (1 / 2 : ℝ) *
    inner0 (kOp 0 (mulOp1 v (PeriodicSobolev.toLower (by omega : 1 ≤ 3) v)))
      (PeriodicSobolev.toLower (Nat.zero_le 3) v)
  have hd1 : HasDerivAt (fun τ : ℝ ↦ a0 + τ * a1) a1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a1).const_add a0
  have hd2 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 * a2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const a2
  have hd3 : HasDerivAt (fun τ : ℝ ↦ τ ^ 3 * a3) 0 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).mul_const a3
  have hd0 : a1 + 0 - 0 = a1 := by ring
  exact (hd0 ▸ (hd1.add hd2).sub hd3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (actionFunctional_add_smul c η v))

/-- Wave momentum $\mathcal{P}(c) := P(\psi = -c\mathcal{H}\eta, \eta) =
c \langle K\eta, \eta \rangle$. -/
def waveMomentum (c : ℝ) (η : Hper 3) : ℝ :=
  c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
    (PeriodicSobolev.toLower (Nat.zero_le 3) η)

/-- Definitional unfolding of `waveMomentum`. -/
theorem waveMomentum_def (c : ℝ) (η : Hper 3) :
    waveMomentum c η =
      c * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) := rfl

/-- `waveMomentum c η` equals `horizMomentum (travelingPotential c η 0) η`. -/
theorem waveMomentum_eq_horizMomentum (c : ℝ) (η : Hper 3) :
    waveMomentum c η = horizMomentum (travelingPotential c η 0) η := by
  have hz : PeriodicSobolev.toLower (Nat.zero_le 3) (0 : Hper 3) = 0 := map_zero _
  rw [horizMomentum_travelingPotential, hz, inner0_zero_right, sub_zero, waveMomentum_def]

/-- Wave energy $\mathcal{H}(c) := H(\psi = -c\mathcal{H}\eta, \eta) =
\frac{c^2}{2}\langle K\eta, \eta \rangle + \frac{1}{2}\langle \eta^2, 1 + K\eta \rangle$. -/
def waveEnergy (c : ℝ) (η : Hper 3) : ℝ :=
  (c ^ 2 / 2) * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
    (PeriodicSobolev.toLower (Nat.zero_le 3) η) +
  (1 / 2 : ℝ) * inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 η))
    (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))

/-- Definitional unfolding of `waveEnergy`. -/
theorem waveEnergy_def (c : ℝ) (η : Hper 3) :
    waveEnergy c η =
      (c ^ 2 / 2) * inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) +
      (1 / 2 : ℝ) * inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 η))
        (constOne 0 + PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) := rfl

/-- `waveEnergy c η` equals `hamiltonianEnergy (travelingPotential c η 0) η`. -/
theorem waveEnergy_eq_hamiltonianEnergy (c : ℝ) (η : Hper 3) :
    waveEnergy c η = hamiltonianEnergy (travelingPotential c η 0) η := by
  have hs1 : PeriodicSobolev.toLower (Nat.zero_le 3) ((-c) • hilbertOp 3 η) =
      (-c) • PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 η) := map_smul _ _ _
  have hs2 : PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 ((-c) • hilbertOp 3 η)) =
      (-c) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (hilbertOp 3 η)) := by
    rw [map_smul, map_smul]
  rw [hamiltonianEnergy_def, travelingPotential_zero, hs1, hs2,
    inner0_smul_left, inner0_smul_right, inner0_hilbertOp_kOp_hilbertOp, waveEnergy_def]
  ring

/-- Wave action $\mathcal{E}(c) := \Lambda_c(\eta)$ (line 424). -/
def waveAction (c : ℝ) (η : Hper 3) : ℝ :=
  actionFunctional c η

/-- Definitional unfolding of `waveAction`. -/
theorem waveAction_def (c : ℝ) (η : Hper 3) :
    waveAction c η = actionFunctional c η := rfl

/-- Legendre relation $\mathcal{E}(c) = c \mathcal{P}(c) - \mathcal{H}(c)$ (line 571). -/
theorem waveAction_eq (c : ℝ) (η : Hper 3) :
    waveAction c η = c * waveMomentum c η - waveEnergy c η := by
  have hk_symm : inner0 (kOp 0 (sqHper1 η)) (PeriodicSobolev.toLower (Nat.zero_le 3) η) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 η))
        (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η)) := by
    rw [← toLower_toLower (Nat.zero_le 1) (by omega : 1 ≤ 3) η, toLower_kOp_two_three η,
      inner0_kOp_symm]
  have hsq_one : inner0 (PeriodicSobolev.toLower (Nat.zero_le 1) (sqHper1 η)) (constOne 0) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 3) η)
        (PeriodicSobolev.toLower (Nat.zero_le 3) η) := by
    rw [toLower_sqHper1, inner0_mulOp0_left, mulOp0_constOne_right, toLower_toLower]
  rw [waveAction_def, actionFunctional_def, waveMomentum_def, waveEnergy_def,
    inner0_sub_left, inner0_smul_left, inner0_add_right, hk_symm, hsq_one]
  ring

end Papers.arxiv_2503_15713
