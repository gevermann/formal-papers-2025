module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marlies Pirner, "A consistent non-linear
   Fokker-Planck model for a gas mixture of polyatomic molecules", arXiv:2501.04029 (v1),
   https://arxiv.org/abs/2501.04029v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PolyatomicFokkerPlanck.Entropy
public import Papers.arxiv_2501_04029.MixtureModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Species H-Theorem and Space-Homogeneous Temperature Sign Preservation

Formalization of Section 5 part 1 of Marlies Pirner,
*"A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic molecules"*,
`arXiv:2501.04029v1` (2024), covering Assumption `\label{assump}` items 1–3, Lemma
`\label{one_species}`, and the space-homogeneous temperature-relaxation ODE sign-preservation
analysis, proved under standard Lean axioms.

## Main declarations

* One-species entropy dissipation functional (`I_k`): `oneSpeciesDissipation`, its
  advection–diffusion equivalence `oneSpeciesDissipation_eq_advDiff`, exact Maxwellian
  evaluation `oneSpeciesDissipation_maxwellian_terms`, Fisher-information decomposition
  `oneSpeciesDissipation_eq_fisher`, and quadratic upper bound
  `oneSpeciesDissipation_le_sign_bound`.
* Unconditional Lemma `\label{one_species}` (requiring no sign hypothesis on initial
  temperatures): `oneSpeciesDissipation_le_zero`, `oneSpeciesDissipation_eq_zero_iff`, and
  `oneSpeciesDissipation_eq_zero_iff_of_pos`.
* Space-homogeneous temperature-relaxation ODE analysis and sign preservation:
  `integral_eta_norm_sq_mul_tempClosureRHS_totalTemp`, `ode_diffLT_hasDerivAt`, `ode_diffLT_eq`,
  `ode_diffLT_same_sign`, `ode_diffTrTt_hasDerivAt`, `ode_diffTrTt_duhamel`,
  `ode_diffTrTt_same_sign`, and `oneSpeciesDissipation_le_zero_via_sign`.

## Source correspondence and errata

* Lemma `\label{one_species}`: in the intermediate integration-by-parts display of the source
  proof, the internal-variable sums print upper index `d` instead of `l_k`, `I_{k,4}` prints
  `\Theta_k / m_k` instead of `T_k / m_k`, the square-completion prints `\Lambda_k / f_k`
  without `1 / m_k`, and `\eqref{I_k}` writes `=` instead of `\le`. The formalization states the
  exact identities and inequalities, and establishes Lemma `\label{one_species}` unconditionally
  without requiring Assumption `\label{assump}` item 3.
* Space-homogeneous ODE derivation: integrating `\eqref{kin_Temp}` and `\eqref{BGK}` against
  `|v - u_k|^2` and `|\eta|^2` yields an overall factor of `2`, divides out the density factor
  `n_k` from the left-hand side, and retains `((d + l_k) / d)` on the intra-species relaxation
  rates of `\Theta_k` and `\Lambda_k`. The prose introducing `\eqref{diffLT}` also prints
  `T_k^t - T_k^r` where Assumption `\label{assump}` item 3 and the Duhamel argument use
  `T_k^r - T_k^t`. The exponential decay, Duhamel representation, and sign-preservation
  conclusions hold with the exact coefficients.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04029

open MeasureTheory Real KineticTheory
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. One-species entropy dissipation functional and decompositions -/

section OneSpeciesFunctional

/-- One-species entropy dissipation functional `I_k` combining the four divergence-form
velocity and internal-energy Fokker–Planck entropy integrals around `M_k` and
`\widetilde{M}_k`. -/
def oneSpeciesDissipation {d l : ℕ} (m n Λ Θ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (f : PhaseSpace d l → ℝ) : ℝ :=
  let M := maxwellian d l n m u Λ Θ
  let T := totalTemp d l Λ Θ
  let M_tilde := maxwellian d l n m u T T
  (∫ z, fpVelDivOp (Λ / m) M f z * Real.log (f z)) +
    (∫ z, fpEtaDivOp (Θ / m) M f z * Real.log (f z)) +
    (∫ z, fpVelDivOp (T / m) M_tilde M z * Real.log (M z)) +
    (∫ z, fpEtaDivOp (T / m) M_tilde M z * Real.log (M z))

/-- Defining formula for `oneSpeciesDissipation`. -/
theorem oneSpeciesDissipation_def {d l : ℕ} (m n Λ Θ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    oneSpeciesDissipation (d := d) (l := l) m n Λ Θ u = fun f ↦
      (∫ z, fpVelDivOp (Λ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) +
        (∫ z, fpEtaDivOp (Θ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) +
        (∫ z, fpVelDivOp (totalTemp d l Λ Θ / m)
            (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
            (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) +
        (∫ z, fpEtaDivOp (totalTemp d l Λ Θ / m)
            (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
            (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) := by rfl

/-- Pointwise evaluation of `oneSpeciesDissipation`. -/
@[simp]
theorem oneSpeciesDissipation_apply {d l : ℕ} (m n Λ Θ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (f : PhaseSpace d l → ℝ) :
    oneSpeciesDissipation m n Λ Θ u f =
      (∫ z, fpVelDivOp (Λ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) +
        (∫ z, fpEtaDivOp (Θ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) +
        (∫ z, fpVelDivOp (totalTemp d l Λ Θ / m)
            (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
            (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) +
        (∫ z, fpEtaDivOp (totalTemp d l Λ Θ / m)
            (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
            (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) := by rfl

private lemma contDiffAt_maxwellian_vel_aux {d l : ℕ} (n m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ : ℝ) (z : PhaseSpace d l) :
    ContDiffAt ℝ 2 (fun v ↦ maxwellian d l n m u Λ Θ (v, z.2)) z.1 :=
  ((contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_id.prodMk contDiff_const)).contDiffAt

private lemma contDiffAt_maxwellian_eta_aux {d l : ℕ} (n m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ : ℝ) (z : PhaseSpace d l) :
    ContDiffAt ℝ 2 (fun η ↦ maxwellian d l n m u Λ Θ (z.1, η)) z.2 :=
  ((contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_const.prodMk contDiff_id)).contDiffAt

private lemma numberDensity_pos_of_vel {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) : 0 < numberDensity f :=
  numberDensity_pos hfv.pos
    (by simpa using hfv.fpRegular.integrable_mul 0 0 (by decide) (by decide))

/-- Advection–diffusion equivalence for `oneSpeciesDissipation`, rewriting all four
divergence-form Fokker–Planck operators into `fpVelOp` and `fpEtaOp`. -/
theorem oneSpeciesDissipation_eq_advDiff {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hn : n ≠ 0) (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d))
    {f : PhaseSpace d l → ℝ}
    (hfv : ∀ z : PhaseSpace d l, ContDiffAt ℝ 2 (fun v ↦ f (v, z.2)) z.1)
    (hfη : ∀ z : PhaseSpace d l, ContDiffAt ℝ 2 (fun η ↦ f (z.1, η)) z.2) :
    oneSpeciesDissipation m n Λ Θ u f =
      (∫ z, fpVelOp u (Λ / m) f z * Real.log (f z)) +
        (∫ z, fpEtaOp (Θ / m) f z * Real.log (f z)) +
        (∫ z, fpVelOp u (totalTemp d l Λ Θ / m) (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) +
        (∫ z, fpEtaOp (totalTemp d l Λ Θ / m) (maxwellian d l n m u Λ Θ) z *
          Real.log (maxwellian d l n m u Λ Θ z)) := by
  have hT := totalTemp_pos_of_vel hd hΛ hΘ
  rw [oneSpeciesDissipation_apply]
  have h1 : (fun z ↦ fpVelDivOp (Λ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) =
      fun z ↦ fpVelOp u (Λ / m) f z * Real.log (f z) :=
    funext fun z ↦ by rw [fpVelDivOp_maxwellian hn hm u hΛ hΘ (hfv z)]
  have h2 : (fun z ↦ fpEtaDivOp (Θ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z)) =
      fun z ↦ fpEtaOp (Θ / m) f z * Real.log (f z) :=
    funext fun z ↦ by rw [fpEtaDivOp_maxwellian hn hm u hΛ hΘ (hfη z)]
  have h3 : (fun z ↦ fpVelDivOp (totalTemp d l Λ Θ / m)
        (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
        (maxwellian d l n m u Λ Θ) z * Real.log (maxwellian d l n m u Λ Θ z)) =
      fun z ↦ fpVelOp u (totalTemp d l Λ Θ / m) (maxwellian d l n m u Λ Θ) z *
        Real.log (maxwellian d l n m u Λ Θ z) :=
    funext fun z ↦ by
      rw [fpVelDivOp_maxwellian hn hm u hT (Or.inr hT)
        (contDiffAt_maxwellian_vel_aux n m u Λ Θ z)]
  have h4 : (fun z ↦ fpEtaDivOp (totalTemp d l Λ Θ / m)
        (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
        (maxwellian d l n m u Λ Θ) z * Real.log (maxwellian d l n m u Λ Θ z)) =
      fun z ↦ fpEtaOp (totalTemp d l Λ Θ / m) (maxwellian d l n m u Λ Θ) z *
        Real.log (maxwellian d l n m u Λ Θ z) :=
    funext fun z ↦ by
      rw [fpEtaDivOp_maxwellian hn hm u hT (Or.inr hT)
        (contDiffAt_maxwellian_eta_aux n m u Λ Θ z)]
  rw [h1, h2, h3, h4]

/-- Exact evaluation of the translational Maxwellian dissipation term `I_{k,3}`:
`∫ fpVelDivOp (T / m) M_tilde M * log M = d * n * (1 - T / Λ)`. -/
theorem integral_fpVelDivOp_maxwellian_self {d l : ℕ} {m n Λ Θ T : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ z, fpVelDivOp (T / m) (maxwellian d l n m u T T) (maxwellian d l n m u Λ Θ) z *
        Real.log (maxwellian d l n m u Λ Θ z) =
      (d : ℝ) * n * (1 - T / Λ) := by
  rw [integral_fpVelDivOp_maxwellian_mul_log hn.ne' hm u hT (Or.inr hT)
      (isVelEntropyRegular_maxwellian hn hm u hΛ hΘ),
    integral_maxwellian n hm u hΛ hΘ, velFisherInfo_maxwellian hn hm u hΛ hΘ]
  field_simp [hm.ne', hΛ.ne']

/-- Exact evaluation of the internal-energy Maxwellian dissipation term `I_{k,4}`:
`∫ fpEtaDivOp (T / m) M_tilde M * log M = l * n * (1 - T / Θ)`. -/
theorem integral_fpEtaDivOp_maxwellian_self {d l : ℕ} {m n Λ Θ T : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (hT : 0 < T) (u : EuclideanSpace ℝ (Fin d)) :
    ∫ z, fpEtaDivOp (T / m) (maxwellian d l n m u T T) (maxwellian d l n m u Λ Θ) z *
        Real.log (maxwellian d l n m u Λ Θ z) =
      (l : ℝ) * n * (1 - T / Θ) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [fpEtaDivOp_zero_dim]
  · have hΘpos := hΘ.resolve_left hl
    rw [integral_fpEtaDivOp_maxwellian_mul_log hn.ne' hm u hT (Or.inr hT)
        (isEtaEntropyRegular_maxwellian hn hm u hΛ hΘ),
      integral_maxwellian n hm u hΛ hΘ, etaFisherInfo_maxwellian hn hm u hΛ hΘ]
    field_simp [hm.ne', hΘpos.ne']

/-- Combined Maxwellian dissipation terms `I_{k,3} + I_{k,4} = d n (1 - T / Λ) + l n (1 - T / Θ)`.
-/
theorem oneSpeciesDissipation_maxwellian_terms {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hn : 0 < n) (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) :
    (∫ z, fpVelDivOp (totalTemp d l Λ Θ / m)
        (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
        (maxwellian d l n m u Λ Θ) z * Real.log (maxwellian d l n m u Λ Θ z)) +
      (∫ z, fpEtaDivOp (totalTemp d l Λ Θ / m)
        (maxwellian d l n m u (totalTemp d l Λ Θ) (totalTemp d l Λ Θ))
        (maxwellian d l n m u Λ Θ) z * Real.log (maxwellian d l n m u Λ Θ z)) =
      (d : ℝ) * n * (1 - totalTemp d l Λ Θ / Λ) + (l : ℝ) * n * (1 - totalTemp d l Λ Θ / Θ) := by
  have hT := totalTemp_pos_of_vel hd hΛ hΘ
  rw [integral_fpVelDivOp_maxwellian_self hm hn hΛ hΘ hT u,
    integral_fpEtaDivOp_maxwellian_self hm hn hΛ hΘ hT u]

/-- Exact Fisher-information decomposition `I_k = I_{k,1} + I_{k,2} + I_{k,3} + I_{k,4}` obtained
by logarithmic integration by parts on all four terms. -/
theorem oneSpeciesDissipation_eq_fisher {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn : numberDensity f = n) :
    oneSpeciesDissipation m n Λ Θ u f =
      ((d : ℝ) * n - (Λ / m) * velFisherInfo f) +
        ((l : ℝ) * n - (Θ / m) * etaFisherInfo f) +
        ((d : ℝ) * n - (totalTemp d l Λ Θ / m) * velFisherInfo (maxwellian d l n m u Λ Θ)) +
        ((l : ℝ) * n - (totalTemp d l Λ Θ / m) * etaFisherInfo (maxwellian d l n m u Λ Θ)) := by
  have hn_pos : 0 < n := hn ▸ numberDensity_pos_of_vel hfv
  have hT := totalTemp_pos_of_vel hd hΛ hΘ
  have hfn : ∫ z, f z = n := by simpa [numberDensity_apply] using hn
  rw [oneSpeciesDissipation_apply,
    integral_fpVelDivOp_maxwellian_mul_log hn_pos.ne' hm u hΛ hΘ hfv,
    integral_fpEtaDivOp_maxwellian_mul_log hn_pos.ne' hm u hΛ hΘ hfη,
    integral_fpVelDivOp_maxwellian_mul_log hn_pos.ne' hm u hT (Or.inr hT)
      (isVelEntropyRegular_maxwellian hn_pos hm u hΛ hΘ),
    integral_fpEtaDivOp_maxwellian_mul_log hn_pos.ne' hm u hT (Or.inr hT)
      (isEtaEntropyRegular_maxwellian hn_pos hm u hΛ hΘ),
    hfn, integral_maxwellian n hm u hΛ hΘ]

/-- Fisher-information decomposition of `oneSpeciesDissipation` with `I_{k,3} + I_{k,4}` evaluated
explicitly in terms of `Λ`, `Θ`, and `totalTemp d l Λ Θ`. -/
theorem oneSpeciesDissipation_eq_fisher_add_maxwellian {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ}
    (hm : 0 < m) (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d))
    {f : PhaseSpace d l → ℝ} (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f)
    (hn : numberDensity f = n) :
    oneSpeciesDissipation m n Λ Θ u f =
      ((d : ℝ) * n - (Λ / m) * velFisherInfo f) +
        ((l : ℝ) * n - (Θ / m) * etaFisherInfo f) +
        ((d : ℝ) * n * (1 - totalTemp d l Λ Θ / Λ) +
          (l : ℝ) * n * (1 - totalTemp d l Λ Θ / Θ)) := by
  have hn_pos : 0 < n := hn ▸ numberDensity_pos_of_vel hfv
  have hfn : ∫ z, f z = n := by simpa [numberDensity_apply] using hn
  rw [oneSpeciesDissipation_apply,
    integral_fpVelDivOp_maxwellian_mul_log hn_pos.ne' hm u hΛ hΘ hfv,
    integral_fpEtaDivOp_maxwellian_mul_log hn_pos.ne' hm u hΛ hΘ hfη,
    hfn, add_assoc, oneSpeciesDissipation_maxwellian_terms hd hm hn_pos hΛ hΘ u]

private lemma integral_norm_sq_div_mass_local {E : Type*} [NormedAddCommGroup E] {d l : ℕ}
    {m : ℝ} (hm : 0 < m) {φ : PhaseSpace d l → E} {f : PhaseSpace d l → ℝ} {rhs : ℝ}
    (heq : ∫ z, m * ‖φ z‖ ^ 2 * f z = rhs) : ∫ z, ‖φ z‖ ^ 2 * f z = rhs / m := by
  rw [show (fun z : PhaseSpace d l ↦ m * ‖φ z‖ ^ 2 * f z) =
    fun z ↦ m * (‖φ z‖ ^ 2 * f z) from funext fun _ ↦ mul_assoc _ _ _, integral_const_mul] at heq
  simpa [hm.ne'] using congrArg (· / m) heq

/-- Translational dissipation bound `I_{k,1} ≤ d n (T^t / Λ - 1)` from completing the square in
the velocity score. -/
theorem oneSpeciesDissipation_vel_le {d l : ℕ} {m n Λ Θ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hn : numberDensity f = n) (hu : meanVelocity f = u) :
    ∫ z, fpVelDivOp (Λ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z) ≤
      (d : ℝ) * n * (transTemp m f / Λ - 1) := by
  have hn_pos : 0 < n := hn ▸ numberDensity_pos_of_vel hfv
  have hfn : ∫ z, f z = n := by simpa [numberDensity_apply] using hn
  have hTt_eq : ∫ z, m * ‖z.1 - u‖ ^ 2 * f z = (d : ℝ) * n * transTemp m f := by
    rw [← hu, ← hn, transTemp_mul_eq (hn ▸ hn_pos.ne')]
  have hnorm := integral_norm_sq_div_mass_local hm (φ := fun z : PhaseSpace d l ↦ z.1 - u) hTt_eq
  have hle := integral_fpVelOp_mul_log_le u (div_pos hΛ hm) u hfv
  rw [integral_fpVelDivOp_maxwellian_mul_log hn_pos.ne' hm u hΛ hΘ hfv,
    ← integral_fpVelOp_mul_log u (Λ / m) hfv]
  refine hle.trans_eq ?_
  rw [hnorm, hfn]; field_simp [hm.ne', hΛ.ne']

/-- Internal-energy dissipation bound `I_{k,2} ≤ l n (T^r / Θ - 1)` from completing the square in
the internal score. -/
theorem oneSpeciesDissipation_eta_le {d l : ℕ} {m n Λ Θ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfη : IsEtaEntropyRegular f) (hn : numberDensity f = n) (hη : meanInternal f = 0) :
    ∫ z, fpEtaDivOp (Θ / m) (maxwellian d l n m u Λ Θ) f z * Real.log (f z) ≤
      (l : ℝ) * n * (rotTemp m f / Θ - 1) := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp [fpEtaDivOp_zero_dim]
  · have hΘpos := hΘ.resolve_left hl
    have hf0 : Integrable f := by
      simpa using hfη.fpRegular.integrable_mul 0 0 (by decide) (by decide)
    have hn_pos : 0 < n := hn ▸ numberDensity_pos hfη.pos hf0
    have hfn : ∫ z, f z = n := by simpa [numberDensity_apply] using hn
    have hTr_eq : ∫ z, m * ‖z.2‖ ^ 2 * f z = (l : ℝ) * n * rotTemp m f := by
      rw [← hn, rotTemp_mul_eq_of_meanInternal_eq_zero (hn ▸ hn_pos.ne') hη]
    have hnorm := integral_norm_sq_div_mass_local hm (φ := fun z : PhaseSpace d l ↦ z.2) hTr_eq
    have hle := integral_fpEtaOp_mul_log_le (div_pos hΘpos hm) hfη
    rw [integral_fpEtaDivOp_maxwellian_mul_log hn_pos.ne' hm u hΛ hΘ hfη,
      ← integral_fpEtaOp_mul_log (Θ / m) hfη]
    refine hle.trans_eq ?_
    rw [hnorm, hfn]; field_simp [hm.ne', hΘpos.ne']

/-- Sign-factorized upper bound on `oneSpeciesDissipation`:
`I_k ≤ n * (d * l / (d + l)) * (T^t - T^r) * (Θ - Λ) / (Λ * Θ)` under internal-energy balance.
-/
theorem oneSpeciesDissipation_le_sign_bound {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn : numberDensity f = n)
    (hu : meanVelocity f = u) (hη : meanInternal f = 0)
    (hbal : (d : ℝ) * Λ + (l : ℝ) * Θ = (d : ℝ) * transTemp m f + (l : ℝ) * rotTemp m f) :
    oneSpeciesDissipation m n Λ Θ u f ≤
      n * (((d : ℝ) * (l : ℝ)) / ((d : ℝ) + (l : ℝ))) *
        (transTemp m f - rotTemp m f) * (Θ - Λ) / (Λ * Θ) := by
  have hn_pos : 0 < n := hn ▸ numberDensity_pos_of_vel hfv
  have h1 := oneSpeciesDissipation_vel_le hm hΛ hΘ u hfv hn hu
  have h2 := oneSpeciesDissipation_eta_le hm hΛ hΘ u hfη hn hη
  have h34 := oneSpeciesDissipation_maxwellian_terms hd hm hn_pos hΛ hΘ u
  have hsum : oneSpeciesDissipation m n Λ Θ u f ≤
      (d : ℝ) * n * (transTemp m f / Λ - 1) + (l : ℝ) * n * (rotTemp m f / Θ - 1) +
        ((d : ℝ) * n * (1 - totalTemp d l Λ Θ / Λ) +
          (l : ℝ) * n * (1 - totalTemp d l Λ Θ / Θ)) := by
    rw [oneSpeciesDissipation_apply, add_assoc, h34]; linarith
  refine hsum.trans_eq ?_
  have hdl : (d : ℝ) + (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < d + l).ne'
  rw [totalTemp_apply, hbal]
  rcases eq_or_ne l 0 with rfl | hl
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_div, mul_zero]
    field_simp [hd0, hΛ.ne']; ring
  · have hΘpos := hΘ.resolve_left hl
    field_simp [hdl, hΛ.ne', hΘpos.ne']; ring

end OneSpeciesFunctional

/-! ### 2. Unconditional one-species H-theorem and equilibrium rigidity -/

section UnconditionalOneSpeciesH

private lemma oneSpecies_core_args {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn : numberDensity f = n)
    (hu : meanVelocity f = u) (hη : meanInternal f = 0) :
    0 < n ∧ 0 < transTemp m f ∧ (l = 0 ∨ 0 < Θ ∧ 0 < rotTemp m f) ∧
      totalTemp d l Λ Θ = ((d : ℝ) * Λ + (l : ℝ) * Θ) / ((d + l : ℕ) : ℝ) ∧
      (∫ z, f z = n) ∧ (∫ z, m * ‖z.1 - u‖ ^ 2 * f z = (d : ℝ) * n * transTemp m f) ∧
      (∫ z, m * ‖z.2‖ ^ 2 * f z = (l : ℝ) * n * rotTemp m f) := by
  have hn_pos : 0 < n := hn ▸ numberDensity_pos_of_vel hfv
  have hΘr : l = 0 ∨ 0 < Θ ∧ 0 < rotTemp m f := by
    rcases eq_or_ne l 0 with rfl | hl
    · exact Or.inl rfl
    · exact Or.inr
        ⟨hΘ.resolve_left hl, rotTemp_pos (Nat.pos_of_ne_zero hl) hm hfη.pos hfη.fpRegular⟩
  refine ⟨hn_pos, transTemp_pos hd hm hfv.pos hfv.fpRegular, hΘr, ?_,
    by simpa [numberDensity_apply] using hn, ?_, ?_⟩
  · rw [totalTemp_apply, Nat.cast_add]
  · rw [← hu, ← hn, transTemp_mul_eq (hn ▸ hn_pos.ne')]
  · rw [← hn, rotTemp_mul_eq_of_meanInternal_eq_zero (hn ▸ hn_pos.ne') hη]

/-- Unconditional one-species entropy dissipation inequality `I_k ≤ 0` under internal-energy
balance, without requiring any initial sign hypothesis on `Θ - Λ` and `T^r - T^t`. -/
theorem oneSpeciesDissipation_le_zero {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn : numberDensity f = n)
    (hu : meanVelocity f = u) (hη : meanInternal f = 0)
    (hbal : (d : ℝ) * Λ + (l : ℝ) * Θ = (d : ℝ) * transTemp m f + (l : ℝ) * rotTemp m f) :
    oneSpeciesDissipation m n Λ Θ u f ≤ 0 := by
  obtain ⟨hn_pos, hTt, hΘr, hT, hfn, hTt_eq, hTr_eq⟩ :=
    oneSpecies_core_args hd hm (Λ := Λ) hΘ u hfv hfη hn hu hη
  rw [oneSpeciesDissipation_eq_advDiff hd hm hn_pos.ne' hΛ hΘ u
    (fun z ↦ hfv.fpRegular.contDiffVel z) (fun z ↦ hfη.fpRegular.contDiffEta z)]
  exact polyatomic_one_species_dissipation_le_zero hd hn_pos hm u hΛ hTt hΘr hbal hT hfv hfη
    hfn hTt_eq hTr_eq

/-- Exact equilibrium characterization for `oneSpeciesDissipation_le_zero`: the dissipation
vanishes if and only if `f = M(n, u, Λ, Θ)` and, in the polyatomic case `l ≠ 0`,
`Λ = Θ = T^t = T^r`. -/
theorem oneSpeciesDissipation_eq_zero_iff {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn : numberDensity f = n)
    (hu : meanVelocity f = u) (hη : meanInternal f = 0)
    (hbal : (d : ℝ) * Λ + (l : ℝ) * Θ = (d : ℝ) * transTemp m f + (l : ℝ) * rotTemp m f) :
    oneSpeciesDissipation m n Λ Θ u f = 0 ↔
      f = maxwellian d l n m u Λ Θ ∧
        (l = 0 ∨ Λ = Θ ∧ Λ = transTemp m f ∧ Θ = rotTemp m f) := by
  obtain ⟨hn_pos, hTt, hΘr, hT, hfn, hTt_eq, hTr_eq⟩ :=
    oneSpecies_core_args hd hm (Λ := Λ) hΘ u hfv hfη hn hu hη
  rw [oneSpeciesDissipation_eq_advDiff hd hm hn_pos.ne' hΛ hΘ u
    (fun z ↦ hfv.fpRegular.contDiffVel z) (fun z ↦ hfη.fpRegular.contDiffEta z)]
  exact polyatomic_one_species_dissipation_eq_iff hd hn_pos hm u hΛ hTt hΘr hbal hT hfv hfη
    hfn hTt_eq hTr_eq

/-- Polyatomic (`0 < l`) equilibrium characterization for `oneSpeciesDissipation_le_zero`:
`I_k = 0 ↔ f = M(n, u, Λ, Θ) ∧ Λ = Θ ∧ Λ = T^t ∧ Θ = T^r`. -/
theorem oneSpeciesDissipation_eq_zero_iff_of_pos {d l : ℕ} (hd : 0 < d) (hl : 0 < l)
    {m n Λ Θ : ℝ} (hm : 0 < m) (hΛ : 0 < Λ) (hΘ : 0 < Θ) (u : EuclideanSpace ℝ (Fin d))
    {f : PhaseSpace d l → ℝ} (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f)
    (hn : numberDensity f = n) (hu : meanVelocity f = u) (hη : meanInternal f = 0)
    (hbal : (d : ℝ) * Λ + (l : ℝ) * Θ = (d : ℝ) * transTemp m f + (l : ℝ) * rotTemp m f) :
    oneSpeciesDissipation m n Λ Θ u f = 0 ↔
      f = maxwellian d l n m u Λ Θ ∧ Λ = Θ ∧ Λ = transTemp m f ∧ Θ = rotTemp m f := by
  rw [oneSpeciesDissipation_eq_zero_iff hd hm hΛ (Or.inr hΘ) u hfv hfη hn hu hη hbal,
    or_iff_right hl.ne']

end UnconditionalOneSpeciesH

/-! ### 3. Space-homogeneous temperature-relaxation ODEs and sign preservation -/

section TemperatureODEs

/-- Rewriting `integral_eta_norm_sq_mul_tempClosureRHS` in terms of `T_k - Θ_k`, matching the
symmetric `((d + l) / d)` rate in the `Θ_k` and `Λ_k` relaxation ODEs. -/
theorem integral_eta_norm_sq_mul_tempClosureRHS_totalTemp {d l : ℕ} (hd : 0 < d)
    (c_kk c_kj Z_r n_j : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0) (hm_k : 0 < m_k)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj : ℝ} (hΛ_k : 0 < Λ_k)
    (hΘ_k : l = 0 ∨ 0 < Θ_k) (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) :
    ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 *
        tempClosureRHS c_kk c_kj Z_r n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      (2 * (l : ℝ) / m_k) *
        ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * n_k *
          (totalTemp d l Λ_k Θ_k - Θ_k) +
        c_kj * n_j * n_k * (totalTemp d l Λ_kj Θ_kj - Θ_k)) := by
  rw [integral_eta_norm_sq_mul_tempClosureRHS hd c_kk c_kj Z_r n_j hn_k hm_k u_k u_kj hΛ_k hΘ_k
      hT_kj,
    ← d_add_l_div_d_mul_totalTemp_sub (l := l) hd Λ_k Θ_k]
  ring

/-- Difference ODE for `Θ_k - Λ_k` obtained by subtracting the corrected space-homogeneous
relaxation ODEs for `Θ_k` and `Λ_k`. -/
theorem ode_diffLT_hasDerivAt {d l : ℕ} {c_kk c_kj n_k n_j Z_r : ℝ}
    {Θ_k Λ_k T_k T_kj : ℝ → ℝ} {t : ℝ}
    (hΘ : HasDerivAt Θ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k t - Θ_k t) +
        2 * c_kj * n_j * (T_kj t - Θ_k t)) t)
    (hΛ : HasDerivAt Λ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k t - Λ_k t) +
        2 * c_kj * n_j * (T_kj t - Λ_k t)) t) :
    HasDerivAt (fun s ↦ Θ_k s - Λ_k s)
      (-(2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) + c_kj * n_j)) *
        (Θ_k t - Λ_k t)) t := by
  convert hΘ.sub hΛ using 1
  ring

/-- Exact exponential solution of the space-homogeneous `Θ_k - Λ_k` relaxation ODE for `t ≥ 0`. -/
theorem ode_diffLT_eq {d l : ℕ} {c_kk c_kj n_k n_j Z_r : ℝ} {Θ_k Λ_k T_k T_kj : ℝ → ℝ}
    (hΘ : ∀ s, 0 ≤ s → HasDerivAt Θ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Θ_k s) +
        2 * c_kj * n_j * (T_kj s - Θ_k s)) s)
    (hΛ : ∀ s, 0 ≤ s → HasDerivAt Λ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Λ_k s) +
        2 * c_kj * n_j * (T_kj s - Λ_k s)) s)
    {t : ℝ} (ht : 0 ≤ t) :
    Θ_k t - Λ_k t =
      Real.exp (-(2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) + c_kj * n_j)) * t) *
        (Θ_k 0 - Λ_k 0) := by
  let r : ℝ := 2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) + c_kj * n_j)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (r * τ) * (Θ_k τ - Λ_k τ)) 0 s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hd := ode_diffLT_hasDerivAt (d := d) (l := l) (hΘ s hs.1) (hΛ s hs.1)
    have hexp : HasDerivAt (fun τ ↦ Real.exp (r * τ)) (r * Real.exp (r * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul r).exp
    convert hexp.mul hd using 1
    dsimp only [r]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  rw [intervalIntegral.integral_zero, mul_zero, Real.exp_zero, one_mul, eq_comm, sub_eq_zero]
    at hint
  calc Θ_k t - Λ_k t
      = Real.exp (-r * t) * (Real.exp (r * t) * (Θ_k t - Λ_k t)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-r * t) * (Θ_k 0 - Λ_k 0) := by rw [hint]

/-- Sign preservation of `Θ_k t - Λ_k t` along the space-homogeneous relaxation ODE for all
`t ≥ 0`. -/
theorem ode_diffLT_same_sign {d l : ℕ} {c_kk c_kj n_k n_j Z_r : ℝ} {Θ_k Λ_k T_k T_kj : ℝ → ℝ}
    (hΘ : ∀ s, 0 ≤ s → HasDerivAt Θ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Θ_k s) +
        2 * c_kj * n_j * (T_kj s - Θ_k s)) s)
    (hΛ : ∀ s, 0 ≤ s → HasDerivAt Λ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Λ_k s) +
        2 * c_kj * n_j * (T_kj s - Λ_k s)) s)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (Θ_k 0 - Λ_k 0) * (Θ_k t - Λ_k t) := by
  rw [ode_diffLT_eq (d := d) (l := l) hΘ hΛ ht,
    show (Θ_k 0 - Λ_k 0) * (Real.exp _ * (Θ_k 0 - Λ_k 0)) =
      Real.exp _ * (Θ_k 0 - Λ_k 0) ^ 2 by ring]
  positivity

/-- Difference ODE for `T_r - T_t` obtained by subtracting the corrected kinetic-temperature ODEs
under the inter-species temperature-equality assumption `Λ_kj t = Θ_kj t`. -/
theorem ode_diffTrTt_hasDerivAt {c_kk c_kj n_k n_j : ℝ}
    {Θ_k Λ_k Θ_kj Λ_kj T_r T_t : ℝ → ℝ} {t : ℝ}
    (hTr : HasDerivAt T_r
      (2 * c_kk * n_k * (Θ_k t - T_r t) + 2 * c_kj * n_j * (Θ_kj t - T_r t)) t)
    (hTt : HasDerivAt T_t
      (2 * c_kk * n_k * (Λ_k t - T_t t) + 2 * c_kj * n_j * (Λ_kj t - T_t t)) t)
    (h_eq : Λ_kj t = Θ_kj t) :
    HasDerivAt (fun s ↦ T_r s - T_t s)
      (2 * c_kk * n_k * (Θ_k t - Λ_k t) - 2 * (c_kk * n_k + c_kj * n_j) * (T_r t - T_t t)) t := by
  convert hTr.sub hTt using 1
  rw [h_eq]; ring

/-- Exact Duhamel representation for `T_r t - T_t t` driven by the exponentially decaying forcing
`Θ_k s - Λ_k s` under constant collision parameters and `Λ_kj = Θ_kj`. -/
theorem ode_diffTrTt_duhamel {d l : ℕ} {c_kk c_kj n_k n_j Z_r : ℝ}
    {Θ_k Λ_k T_k T_kj Θ_kj Λ_kj T_r T_t : ℝ → ℝ}
    (hΘ : ∀ s, 0 ≤ s → HasDerivAt Θ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Θ_k s) +
        2 * c_kj * n_j * (T_kj s - Θ_k s)) s)
    (hΛ : ∀ s, 0 ≤ s → HasDerivAt Λ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Λ_k s) +
        2 * c_kj * n_j * (T_kj s - Λ_k s)) s)
    (hTr : ∀ s, 0 ≤ s → HasDerivAt T_r
      (2 * c_kk * n_k * (Θ_k s - T_r s) + 2 * c_kj * n_j * (Θ_kj s - T_r s)) s)
    (hTt : ∀ s, 0 ≤ s → HasDerivAt T_t
      (2 * c_kk * n_k * (Λ_k s - T_t s) + 2 * c_kj * n_j * (Λ_kj s - T_t s)) s)
    (h_eq : ∀ s, 0 ≤ s → Λ_kj s = Θ_kj s) {t : ℝ} (ht : 0 ≤ t) :
    T_r t - T_t t =
      Real.exp (-(2 * (c_kk * n_k + c_kj * n_j)) * t) * (T_r 0 - T_t 0) +
        ∫ s in (0 : ℝ)..t, 2 * c_kk * n_k *
          Real.exp (-(2 * (c_kk * n_k + c_kj * n_j)) * (t - s) -
            2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) + c_kj * n_j) * s) *
          (Θ_k 0 - Λ_k 0) := by
  let a : ℝ := 2 * (c_kk * n_k + c_kj * n_j)
  let r : ℝ := 2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) + c_kj * n_j)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ Real.exp (a * τ) * (T_r τ - T_t τ))
        (2 * c_kk * n_k * Real.exp (a * s - r * s) * (Θ_k 0 - Λ_k 0)) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hd := ode_diffTrTt_hasDerivAt (hTr s hs.1) (hTt s hs.1) (h_eq s hs.1)
    have hLT := ode_diffLT_eq (d := d) (l := l) hΘ hΛ hs.1
    have hexp : HasDerivAt (fun τ ↦ Real.exp (a * τ)) (a * Real.exp (a * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul a).exp
    convert hexp.mul hd using 1
    rw [hLT, show Real.exp (a * s - r * s) = Real.exp (a * s) * Real.exp (-r * s) by
      rw [← Real.exp_add]; ring_nf]
    dsimp only [a, r]; ring
  have hcont : Continuous (fun s : ℝ ↦
      2 * c_kk * n_k * Real.exp (a * s - r * s) * (Θ_k 0 - Λ_k 0)) := by fun_prop
  have hint :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)
  rw [mul_zero, Real.exp_zero, one_mul] at hint
  have hsol : Real.exp (a * t) * (T_r t - T_t t) = (T_r 0 - T_t 0) +
      ∫ s in (0 : ℝ)..t, 2 * c_kk * n_k * Real.exp (a * s - r * s) * (Θ_k 0 - Λ_k 0) := by
    linarith
  change T_r t - T_t t = Real.exp (-a * t) * (T_r 0 - T_t 0) +
    ∫ s in (0 : ℝ)..t, 2 * c_kk * n_k * Real.exp (-a * (t - s) - r * s) * (Θ_k 0 - Λ_k 0)
  calc T_r t - T_t t
      = Real.exp (-a * t) * (Real.exp (a * t) * (T_r t - T_t t)) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ = Real.exp (-a * t) * (T_r 0 - T_t 0) +
        Real.exp (-a * t) * ∫ s in (0 : ℝ)..t,
          2 * c_kk * n_k * Real.exp (a * s - r * s) * (Θ_k 0 - Λ_k 0) := by
        rw [hsol, mul_add]
    _ = Real.exp (-a * t) * (T_r 0 - T_t 0) +
        ∫ s in (0 : ℝ)..t,
          2 * c_kk * n_k * Real.exp (-a * (t - s) - r * s) * (Θ_k 0 - Λ_k 0) := by
        congr 1
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [show Real.exp (-a * (t - s) - r * s) = Real.exp (-a * t) * Real.exp (a * s - r * s) by
          rw [← Real.exp_add]; ring_nf]
        ring

/-- Propagation of the same-sign condition `0 ≤ (Θ_k t - Λ_k t) * (T_r t - T_t t)` for all
`t ≥ 0` from the initial condition `0 ≤ (Θ_k 0 - Λ_k 0) * (T_r 0 - T_t 0)`. -/
theorem ode_diffTrTt_same_sign {d l : ℕ} {c_kk c_kj n_k n_j Z_r : ℝ}
    (hc_kk : 0 ≤ c_kk) (hn_k : 0 ≤ n_k) {Θ_k Λ_k T_k T_kj Θ_kj Λ_kj T_r T_t : ℝ → ℝ}
    (hΘ : ∀ s, 0 ≤ s → HasDerivAt Θ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Θ_k s) +
        2 * c_kj * n_j * (T_kj s - Θ_k s)) s)
    (hΛ : ∀ s, 0 ≤ s → HasDerivAt Λ_k
      (2 * (c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (T_k s - Λ_k s) +
        2 * c_kj * n_j * (T_kj s - Λ_k s)) s)
    (hTr : ∀ s, 0 ≤ s → HasDerivAt T_r
      (2 * c_kk * n_k * (Θ_k s - T_r s) + 2 * c_kj * n_j * (Θ_kj s - T_r s)) s)
    (hTt : ∀ s, 0 ≤ s → HasDerivAt T_t
      (2 * c_kk * n_k * (Λ_k s - T_t s) + 2 * c_kj * n_j * (Λ_kj s - T_t s)) s)
    (h_eq : ∀ s, 0 ≤ s → Λ_kj s = Θ_kj s)
    (h_init : 0 ≤ (Θ_k 0 - Λ_k 0) * (T_r 0 - T_t 0)) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (Θ_k t - Λ_k t) * (T_r t - T_t t) := by
  let a : ℝ := 2 * (c_kk * n_k + c_kj * n_j)
  let r : ℝ := 2 * ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) + c_kj * n_j)
  let K : ℝ := ∫ s in (0 : ℝ)..t, 2 * c_kk * n_k * Real.exp (-a * (t - s) - r * s)
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg ht fun s _ ↦ by positivity
  have hLT := ode_diffLT_eq (d := d) (l := l) hΘ hΛ ht
  have hTT := ode_diffTrTt_duhamel (d := d) (l := l) hΘ hΛ hTr hTt h_eq ht
  rw [intervalIntegral.integral_mul_const] at hTT
  rw [hLT, hTT]
  change 0 ≤ (Real.exp (-r * t) * (Θ_k 0 - Λ_k 0)) *
    (Real.exp (-a * t) * (T_r 0 - T_t 0) + K * (Θ_k 0 - Λ_k 0))
  rw [show (Real.exp (-r * t) * (Θ_k 0 - Λ_k 0)) *
      (Real.exp (-a * t) * (T_r 0 - T_t 0) + K * (Θ_k 0 - Λ_k 0)) =
      Real.exp (-r * t) * Real.exp (-a * t) * ((Θ_k 0 - Λ_k 0) * (T_r 0 - T_t 0)) +
      Real.exp (-r * t) * K * (Θ_k 0 - Λ_k 0) ^ 2 by ring]
  positivity

/-- Sign-condition proof of `oneSpeciesDissipation ≤ 0`: directly from the quadratic upper bound
`oneSpeciesDissipation_le_sign_bound` under `0 ≤ (Θ - Λ) * (T^r - T^t)`. -/
theorem oneSpeciesDissipation_le_zero_via_sign {d l : ℕ} (hd : 0 < d) {m n Λ Θ : ℝ} (hm : 0 < m)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) (u : EuclideanSpace ℝ (Fin d)) {f : PhaseSpace d l → ℝ}
    (hfv : IsVelEntropyRegular f) (hfη : IsEtaEntropyRegular f) (hn : numberDensity f = n)
    (hu : meanVelocity f = u) (hη : meanInternal f = 0)
    (hbal : (d : ℝ) * Λ + (l : ℝ) * Θ = (d : ℝ) * transTemp m f + (l : ℝ) * rotTemp m f)
    (hsign : 0 ≤ (Θ - Λ) * (rotTemp m f - transTemp m f)) :
    oneSpeciesDissipation m n Λ Θ u f ≤ 0 := by
  have hn_pos : 0 < n := hn ▸ numberDensity_pos_of_vel hfv
  refine (oneSpeciesDissipation_le_sign_bound hd hm hΛ hΘ u hfv hfη hn hu hη hbal).trans ?_
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  · have hΘpos := hΘ.resolve_left hl
    have hcoeff : 0 ≤ n * (((d : ℝ) * (l : ℝ)) / ((d : ℝ) + (l : ℝ))) / (Λ * Θ) := by positivity
    rw [show n * (((d : ℝ) * (l : ℝ)) / ((d : ℝ) + (l : ℝ))) *
        (transTemp m f - rotTemp m f) * (Θ - Λ) / (Λ * Θ) =
        -(n * (((d : ℝ) * (l : ℝ)) / ((d : ℝ) + (l : ℝ))) / (Λ * Θ) *
          ((Θ - Λ) * (rotTemp m f - transTemp m f))) by ring]
    linarith [mul_nonneg hcoeff hsign]

end TemperatureODEs

end Papers.arxiv_2501_04029

end
