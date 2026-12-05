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

public import PaperLib.Analysis.PDE.PolyatomicFokkerPlanck.Operator

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Space-Homogeneous Polyatomic Fokker–Planck Mixture Model

Formalization of Section 2 of Marlies Pirner,
*"A consistent non-linear Fokker-Planck model for a gas mixture of polyatomic molecules"*,
`arXiv:2501.04029v1` (2024), proved under standard Lean axioms.

## Main declarations

* Macroscopic moments: `numberDensity`, `meanVelocity`, `meanInternal`, `transTemp`, `rotTemp`,
  along with scaling identities (`numberDensity_smul_meanVelocity`, `transTemp_mul_eq`,
  `rotTemp_mul_eq_of_meanInternal_eq_zero`), positivity (`numberDensity_pos`, `transTemp_pos`,
  `rotTemp_pos`), and Maxwellian moment matching.
* Equilibrium temperatures and internal energy balance: `totalTemp`, `internalEnergyFromTheta`,
  `internalEnergyBalance_iff`, `totalTemp_eq_of_internalEnergyBalance`, `totalTemp_pos`.
* Coupled Fokker–Planck and temperature-closure operators: `fpCollisionTerm`, `fpCollisionRHS`,
  `tempClosureIntra`, `tempClosureInter`, `tempClosureRHS`, and their advection–diffusion
  equivalences (`fpCollisionTerm_eq_advDiff`, `tempClosureIntra_eq_advDiff`,
  `tempClosureInter_eq_advDiff`).
* Exact moment identities, intra-species self-conservation
  (`integral_fpCollisionTerm_intra_conserves`), corrected internal-temperature relaxation identity
  (`integral_eta_norm_sq_mul_tempClosureRHS`), and exact inter-species momentum/energy consistency
  (`consistency_momentum_exchange`, `consistency_total_energy_exchange`).

## Source correspondence and errata

* Section 2:
  * Remark (`\eqref{BGK}`–`\eqref{Max_equ}` equivalences): in the TeX Remark, the internal-energy
    LHS prefactors for `M_k` and `M_{kj}` misprint `\Lambda_k` / `\Lambda_{kj}` instead of
    `\Theta_k` / `\Theta_{kj}`; we formalize the true identities matching `\eqref{BGK}` and the
    RHS of the Remark.
  * Relaxation equation (`\eqref{relax}`): integrating `|\eta_{l_k}|^2` against `\eqref{kin_Temp}`
    yields an exact factor `2 * (l_k / m_k)` on the RHS
    (`integral_eta_norm_sq_mul_tempClosureRHS`), leaving a factor of `2` missing in
    `\eqref{relax}` after dividing by `l_k / m_k`.
  * Inter-species consistency: multiplying the inter-species collision terms of `\eqref{BGK}` and
    `\eqref{kin_Temp}` by `v` and `(m_k / 2)(|v|^2 + |\eta|^2)` yields identical momentum exchange
    `c_{kj} n_j n_k (u_{kj} - u_k)` and total energy exchange
    `c_{kj} n_j n_k (m_k ⟪u_k, u_{kj} - u_k⟫ + (d Λ_{kj} + l_k Θ_{kj}) - (d Λ_k + l_k Θ_k))`
    (`consistency_momentum_exchange`, `consistency_total_energy_exchange`), correcting the TeX
    index swap, extraneous `1 / 2` factor, and omitted bulk-velocity inner-product term.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04029

open MeasureTheory Real KineticTheory
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Macroscopic moments and positivity -/

section Moments

/-- Number density `n = ∫ f(v, η) dv dη` of a distribution `f` on `PhaseSpace d l`. -/
def numberDensity {d l : ℕ} (f : PhaseSpace d l → ℝ) : ℝ :=
  ∫ z, f z

/-- Defining formula for `numberDensity`. -/
theorem numberDensity_def {d l : ℕ} :
    (numberDensity : (PhaseSpace d l → ℝ) → ℝ) = fun f ↦ ∫ z, f z := by rfl

/-- Pointwise evaluation of `numberDensity`. -/
@[simp]
theorem numberDensity_apply {d l : ℕ} (f : PhaseSpace d l → ℝ) :
    numberDensity f = ∫ z, f z := by rfl

/-- Mean velocity `u = n⁻¹ ∫ f(v, η) v dv dη`. -/
def meanVelocity {d l : ℕ} (f : PhaseSpace d l → ℝ) : EuclideanSpace ℝ (Fin d) :=
  (numberDensity f)⁻¹ • ∫ z, f z • z.1

/-- Defining formula for `meanVelocity`. -/
theorem meanVelocity_def {d l : ℕ} :
    (meanVelocity : (PhaseSpace d l → ℝ) → EuclideanSpace ℝ (Fin d)) =
      fun f ↦ (numberDensity f)⁻¹ • ∫ z, f z • z.1 := by rfl

/-- Pointwise evaluation of `meanVelocity`. -/
@[simp]
theorem meanVelocity_apply {d l : ℕ} (f : PhaseSpace d l → ℝ) :
    meanVelocity f = (numberDensity f)⁻¹ • ∫ z, f z • z.1 := by rfl

/-- Mean internal variable `η̄ = n⁻¹ ∫ f(v, η) η dv dη`. -/
def meanInternal {d l : ℕ} (f : PhaseSpace d l → ℝ) : EuclideanSpace ℝ (Fin l) :=
  (numberDensity f)⁻¹ • ∫ z, f z • z.2

/-- Defining formula for `meanInternal`. -/
theorem meanInternal_def {d l : ℕ} :
    (meanInternal : (PhaseSpace d l → ℝ) → EuclideanSpace ℝ (Fin l)) =
      fun f ↦ (numberDensity f)⁻¹ • ∫ z, f z • z.2 := by rfl

/-- Pointwise evaluation of `meanInternal`. -/
@[simp]
theorem meanInternal_apply {d l : ℕ} (f : PhaseSpace d l → ℝ) :
    meanInternal f = (numberDensity f)⁻¹ • ∫ z, f z • z.2 := by rfl

/-- Translational temperature `T^t = (d n)⁻¹ ∫ m |v - u|² f(v, η) dv dη`. -/
def transTemp {d l : ℕ} (m : ℝ) (f : PhaseSpace d l → ℝ) : ℝ :=
  ((d : ℝ) * numberDensity f)⁻¹ * ∫ z, m * ‖z.1 - meanVelocity f‖ ^ 2 * f z

/-- Defining formula for `transTemp`. -/
theorem transTemp_def {d l : ℕ} (m : ℝ) :
    (transTemp (d := d) (l := l) m) =
      fun f ↦ ((d : ℝ) * numberDensity f)⁻¹ * ∫ z, m * ‖z.1 - meanVelocity f‖ ^ 2 * f z := by
  rfl

/-- Pointwise evaluation of `transTemp`. -/
@[simp]
theorem transTemp_apply {d l : ℕ} (m : ℝ) (f : PhaseSpace d l → ℝ) :
    transTemp m f =
      ((d : ℝ) * numberDensity f)⁻¹ * ∫ z, m * ‖z.1 - meanVelocity f‖ ^ 2 * f z := by rfl

/-- Internal (rotational/vibrational) temperature `T^r = (l n)⁻¹ ∫ m |η - η̄|² f(v, η) dv dη`. -/
def rotTemp {d l : ℕ} (m : ℝ) (f : PhaseSpace d l → ℝ) : ℝ :=
  ((l : ℝ) * numberDensity f)⁻¹ * ∫ z, m * ‖z.2 - meanInternal f‖ ^ 2 * f z

/-- Defining formula for `rotTemp`. -/
theorem rotTemp_def {d l : ℕ} (m : ℝ) :
    (rotTemp (d := d) (l := l) m) =
      fun f ↦ ((l : ℝ) * numberDensity f)⁻¹ * ∫ z, m * ‖z.2 - meanInternal f‖ ^ 2 * f z := by
  rfl

/-- Pointwise evaluation of `rotTemp`. -/
@[simp]
theorem rotTemp_apply {d l : ℕ} (m : ℝ) (f : PhaseSpace d l → ℝ) :
    rotTemp m f = ((l : ℝ) * numberDensity f)⁻¹ * ∫ z, m * ‖z.2 - meanInternal f‖ ^ 2 * f z := by
  rfl

/-- Scaling identity `n • u = ∫ f(v, η) • v dv dη` when `n ≠ 0`. -/
theorem numberDensity_smul_meanVelocity {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hn : numberDensity f ≠ 0) :
    numberDensity f • meanVelocity f = ∫ z, f z • z.1 := by
  rw [meanVelocity_apply, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Scaling identity `n • η̄ = ∫ f(v, η) • η dv dη` when `n ≠ 0`. -/
theorem numberDensity_smul_meanInternal {d l : ℕ} {f : PhaseSpace d l → ℝ}
    (hn : numberDensity f ≠ 0) :
    numberDensity f • meanInternal f = ∫ z, f z • z.2 := by
  rw [meanInternal_apply, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Centered translational temperature moment identity `d n T^t = ∫ m |v - u|² f dv dη`. -/
theorem transTemp_mul_eq {d l : ℕ} {m : ℝ} {f : PhaseSpace d l → ℝ}
    (hn : numberDensity f ≠ 0) :
    (d : ℝ) * numberDensity f * transTemp m f = ∫ z, m * ‖z.1 - meanVelocity f‖ ^ 2 * f z := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hz : (fun z : PhaseSpace 0 l ↦ m * ‖z.1 - meanVelocity f‖ ^ 2 * f z) = fun _ ↦ 0 :=
      funext fun z ↦ by rw [Subsingleton.elim z.1 (meanVelocity f), sub_self, norm_zero]; ring
    rw [hz, integral_zero]; simp
  · rw [transTemp_apply, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hd) hn), one_mul]

/-- Centered internal temperature moment identity `l n T^r = ∫ m |η - η̄|² f dv dη`. -/
theorem rotTemp_mul_eq {d l : ℕ} {m : ℝ} {f : PhaseSpace d l → ℝ}
    (hn : numberDensity f ≠ 0) :
    (l : ℝ) * numberDensity f * rotTemp m f = ∫ z, m * ‖z.2 - meanInternal f‖ ^ 2 * f z := by
  rcases eq_or_ne l 0 with rfl | hl
  · have hz : (fun z : PhaseSpace d 0 ↦ m * ‖z.2 - meanInternal f‖ ^ 2 * f z) = fun _ ↦ 0 :=
      funext fun z ↦ by rw [Subsingleton.elim z.2 (meanInternal f), sub_self, norm_zero]; ring
    rw [hz, integral_zero]; simp
  · rw [rotTemp_apply, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hl) hn), one_mul]

/-- Internal temperature moment identity when the mean internal variable vanishes (`η̄ = 0`):
`l n T^r = ∫ m |η|² f dv dη`. -/
theorem rotTemp_mul_eq_of_meanInternal_eq_zero {d l : ℕ} {m : ℝ} {f : PhaseSpace d l → ℝ}
    (hn : numberDensity f ≠ 0) (hη : meanInternal f = 0) :
    (l : ℝ) * numberDensity f * rotTemp m f = ∫ z, m * ‖z.2‖ ^ 2 * f z := by
  rw [rotTemp_mul_eq (m := m) hn, hη]; simp_rw [sub_zero]

/-- Strict positivity of `numberDensity` for a strictly positive integrable distribution. -/
theorem numberDensity_pos {d l : ℕ} {f : PhaseSpace d l → ℝ} (hf_pos : ∀ z, 0 < f z)
    (hf_int : Integrable f) : 0 < numberDensity f := by
  rw [numberDensity_apply,
    integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun z ↦ (hf_pos z).le) hf_int,
    show Function.support f = Set.univ from Set.eq_univ_of_forall fun z ↦ (hf_pos z).ne']
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

private lemma integrable_smul_vel_of_norm_local {d l : ℕ} {g : PhaseSpace d l → ℝ}
    (hg0 : Integrable g) (hg1 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ g z • z.1) := by
  refine hg1.norm.mono' (hg0.aestronglyMeasurable.smul continuous_fst.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z.1),
    mul_comm]

private lemma integrable_smul_eta_of_norm_local {d l : ℕ} {g : PhaseSpace d l → ℝ}
    (hg0 : Integrable g) (hg1 : Integrable (fun z : PhaseSpace d l ↦ ‖z.2‖ * g z)) :
    Integrable (fun z : PhaseSpace d l ↦ g z • z.2) := by
  refine hg1.norm.mono' (hg0.aestronglyMeasurable.smul continuous_snd.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg z.2),
    mul_comm]

private lemma integrable_vel_sub_norm_sq_mul {d l : ℕ} (m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) :
    Integrable (fun z ↦ m * ‖z.1 - u‖ ^ 2 * f z) := by
  have hf0 : Integrable f := by simpa using hf.integrable_mul 0 0 (by decide) (by decide)
  have hf2 : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ 2 * f z) := by
    simpa using hf.integrable_mul 2 0 (by decide) (by decide)
  have hsmul := integrable_smul_vel_of_norm_local hf0
    (by simpa using hf.integrable_mul 1 0 (by decide) (by decide))
  have hinn : Integrable (fun z : PhaseSpace d l ↦ 2 * ⟪u, f z • z.1⟫) :=
    (((innerSL ℝ u).integrable_comp hsmul).const_mul 2).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [innerSL_apply_apply])
  refine (((hf2.sub hinn).add (hf0.const_mul (‖u‖ ^ 2))).const_mul m).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]; ring

private lemma integrable_eta_sub_norm_sq_mul {d l : ℕ} (m : ℝ) (w : EuclideanSpace ℝ (Fin l))
    {f : PhaseSpace d l → ℝ} (hf : IsEtaFPRegular f) :
    Integrable (fun z ↦ m * ‖z.2 - w‖ ^ 2 * f z) := by
  have hf0 : Integrable f := by simpa using hf.integrable_mul 0 0 (by decide) (by decide)
  have hf2 : Integrable (fun z : PhaseSpace d l ↦ ‖z.2‖ ^ 2 * f z) := by
    simpa using hf.integrable_mul 0 2 (by decide) (by decide)
  have hsmul := integrable_smul_eta_of_norm_local hf0
    (by simpa using hf.integrable_mul 0 1 (by decide) (by decide))
  have hinn : Integrable (fun z : PhaseSpace d l ↦ 2 * ⟪w, f z • z.2⟫) :=
    (((innerSL ℝ w).integrable_comp hsmul).const_mul 2).congr
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [innerSL_apply_apply])
  refine (((hf2.sub hinn).add (hf0.const_mul (‖w‖ ^ 2))).const_mul m).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]; ring

/-- Strict positivity of `transTemp` when `0 < d`, `0 < m`, `f > 0`, and `IsVelFPRegular f`. -/
theorem transTemp_pos {d l : ℕ} {m : ℝ} {f : PhaseSpace d l → ℝ} (hd : 0 < d) (hm : 0 < m)
    (hf_pos : ∀ z, 0 < f z) (hf_reg : IsVelFPRegular f) : 0 < transTemp m f := by
  have hf0 : Integrable f := by simpa using hf_reg.integrable_mul 0 0 (by decide) (by decide)
  have hint_pos : 0 < ∫ z, m * ‖z.1 - meanVelocity f‖ ^ 2 * f z := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun z ↦
        mul_nonneg (mul_nonneg hm.le (sq_nonneg _)) (hf_pos z).le)
      (integrable_vel_sub_norm_sq_mul m (meanVelocity f) hf_reg)]
    let v0 : EuclideanSpace ℝ (Fin d) := meanVelocity f + EuclideanSpace.single ⟨0, hd⟩ 1
    let B : Set (PhaseSpace d l) := Metric.ball (v0, (0 : EuclideanSpace ℝ (Fin l))) (1 / 2)
    have hB : 0 < volume B :=
      Metric.isOpen_ball.measure_pos volume ⟨(v0, 0), Metric.mem_ball_self (by norm_num)⟩
    refine hB.trans_le (measure_mono fun z hz ↦ ?_)
    have hlt := Metric.mem_ball.mp hz
    rw [Prod.dist_eq, max_lt_iff] at hlt
    have h1 : ‖z.1 - v0‖ < 1 / 2 := by simpa [dist_eq_norm] using hlt.1
    have htri := norm_sub_le_norm_sub_add_norm_sub v0 z.1 (meanVelocity f)
    have hv0 : ‖v0 - meanVelocity f‖ = 1 := by simp [v0]
    rw [hv0, norm_sub_rev] at htri
    exact mul_ne_zero (mul_ne_zero hm.ne' (pow_ne_zero 2 (by linarith))) (hf_pos z).ne'
  rw [transTemp_apply]
  exact mul_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) (numberDensity_pos hf_pos hf0)))
    hint_pos

/-- Strict positivity of `rotTemp` when `0 < l`, `0 < m`, `f > 0`, and `IsEtaFPRegular f`. -/
theorem rotTemp_pos {d l : ℕ} {m : ℝ} {f : PhaseSpace d l → ℝ} (hl : 0 < l) (hm : 0 < m)
    (hf_pos : ∀ z, 0 < f z) (hf_reg : IsEtaFPRegular f) : 0 < rotTemp m f := by
  have hf0 : Integrable f := by simpa using hf_reg.integrable_mul 0 0 (by decide) (by decide)
  have hint_pos : 0 < ∫ z, m * ‖z.2 - meanInternal f‖ ^ 2 * f z := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun z ↦
        mul_nonneg (mul_nonneg hm.le (sq_nonneg _)) (hf_pos z).le)
      (integrable_eta_sub_norm_sq_mul m (meanInternal f) hf_reg)]
    let w0 : EuclideanSpace ℝ (Fin l) := meanInternal f + EuclideanSpace.single ⟨0, hl⟩ 1
    let B : Set (PhaseSpace d l) := Metric.ball ((0 : EuclideanSpace ℝ (Fin d)), w0) (1 / 2)
    have hB : 0 < volume B :=
      Metric.isOpen_ball.measure_pos volume ⟨(0, w0), Metric.mem_ball_self (by norm_num)⟩
    refine hB.trans_le (measure_mono fun z hz ↦ ?_)
    have hlt := Metric.mem_ball.mp hz
    rw [Prod.dist_eq, max_lt_iff] at hlt
    have h1 : ‖z.2 - w0‖ < 1 / 2 := by simpa [dist_eq_norm] using hlt.2
    have htri := norm_sub_le_norm_sub_add_norm_sub w0 z.2 (meanInternal f)
    have hw0 : ‖w0 - meanInternal f‖ = 1 := by simp [w0]
    rw [hw0, norm_sub_rev] at htri
    exact mul_ne_zero (mul_ne_zero hm.ne' (pow_ne_zero 2 (by linarith))) (hf_pos z).ne'
  rw [rotTemp_apply]
  exact mul_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hl) (numberDensity_pos hf_pos hf0)))
    hint_pos

end Moments

/-! ### 2. Temperatures, internal energy balance, and Maxwellian moments -/

section Temperatures

/-- Total equilibrium temperature `T = (d Λ + l Θ) / (d + l)`. -/
def totalTemp (d l : ℕ) (Λ Θ : ℝ) : ℝ :=
  ((d : ℝ) * Λ + (l : ℝ) * Θ) / ((d : ℝ) + (l : ℝ))

/-- Defining formula for `totalTemp`. -/
theorem totalTemp_def (d l : ℕ) :
    totalTemp d l = fun Λ Θ ↦ ((d : ℝ) * Λ + (l : ℝ) * Θ) / ((d : ℝ) + (l : ℝ)) := by rfl

/-- Evaluation of `totalTemp`. -/
@[simp]
theorem totalTemp_apply (d l : ℕ) (Λ Θ : ℝ) :
    totalTemp d l Λ Θ = ((d : ℝ) * Λ + (l : ℝ) * Θ) / ((d : ℝ) + (l : ℝ)) := by rfl

/-- Translational temperature `Λ = T^t + (l / d) (T^r - Θ)` expressed from internal energy
balance as a function of `Θ`. -/
def internalEnergyFromTheta (d l : ℕ) (T_t T_r Θ : ℝ) : ℝ :=
  T_t + ((l : ℝ) / (d : ℝ)) * (T_r - Θ)

/-- Defining formula for `internalEnergyFromTheta`. -/
theorem internalEnergyFromTheta_def (d l : ℕ) :
    internalEnergyFromTheta d l = fun T_t T_r Θ ↦ T_t + ((l : ℝ) / (d : ℝ)) * (T_r - Θ) := by rfl

/-- Evaluation of `internalEnergyFromTheta`. -/
@[simp]
theorem internalEnergyFromTheta_apply (d l : ℕ) (T_t T_r Θ : ℝ) :
    internalEnergyFromTheta d l T_t T_r Θ = T_t + ((l : ℝ) / (d : ℝ)) * (T_r - Θ) := by rfl

/-- Equivalence between the internal-energy balance equation `(d/2) n Λ = (d/2) n T^t +
(l/2) n T^r - (l/2) n Θ` and `d Λ + l Θ = d T^t + l T^r` when `n ≠ 0`. -/
theorem internalEnergyBalance_iff {d l : ℕ} {n Λ Θ T_t T_r : ℝ} (hn : n ≠ 0) :
    ((d : ℝ) / 2) * n * Λ = ((d : ℝ) / 2) * n * T_t + ((l : ℝ) / 2) * n * T_r -
        ((l : ℝ) / 2) * n * Θ ↔
      (d : ℝ) * Λ + (l : ℝ) * Θ = (d : ℝ) * T_t + (l : ℝ) * T_r := by
  constructor
  · intro h
    exact mul_left_cancel₀ (div_ne_zero hn two_ne_zero) (by linarith :
      (n / 2) * ((d : ℝ) * Λ + (l : ℝ) * Θ) = (n / 2) * ((d : ℝ) * T_t + (l : ℝ) * T_r))
  · intro h
    calc ((d : ℝ) / 2) * n * Λ
        = (n / 2) * ((d : ℝ) * Λ + (l : ℝ) * Θ) - ((l : ℝ) / 2) * n * Θ := by ring
      _ = (n / 2) * ((d : ℝ) * T_t + (l : ℝ) * T_r) - ((l : ℝ) / 2) * n * Θ := by rw [h]
      _ = ((d : ℝ) / 2) * n * T_t + ((l : ℝ) / 2) * n * T_r - ((l : ℝ) / 2) * n * Θ := by ring

/-- Solving internal-energy balance for `Λ` as `internalEnergyFromTheta d l T^t T^r Θ` when
`d ≠ 0` and `n ≠ 0`. -/
theorem eq_internalEnergyFromTheta_iff {d l : ℕ} {n Λ Θ T_t T_r : ℝ} (hd : d ≠ 0) (hn : n ≠ 0) :
    ((d : ℝ) / 2) * n * Λ = ((d : ℝ) / 2) * n * T_t + ((l : ℝ) / 2) * n * T_r -
        ((l : ℝ) / 2) * n * Θ ↔
      Λ = internalEnergyFromTheta d l T_t T_r Θ := by
  rw [internalEnergyBalance_iff hn, internalEnergyFromTheta_apply]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  constructor
  · intro h; field_simp [hd0]; linarith
  · intro h; rw [h]; field_simp [hd0]; ring

/-- Under internal-energy balance, `totalTemp d l Λ Θ` equals `(d T^t + l T^r) / (d + l)`. -/
theorem totalTemp_eq_of_internalEnergyBalance {d l : ℕ} {n Λ Θ T_t T_r : ℝ} (hn : n ≠ 0)
    (hbal : ((d : ℝ) / 2) * n * Λ = ((d : ℝ) / 2) * n * T_t + ((l : ℝ) / 2) * n * T_r -
      ((l : ℝ) / 2) * n * Θ) :
    totalTemp d l Λ Θ = totalTemp d l T_t T_r := by
  rw [totalTemp_apply, totalTemp_apply, (internalEnergyBalance_iff hn).mp hbal]

/-- Positivity of `totalTemp d l Λ Θ` for nonnegative partial temperatures with at least one
positive active degree of freedom. -/
theorem totalTemp_pos {d l : ℕ} {Λ Θ : ℝ} (hdl : 0 < d + l) (hΛ : 0 ≤ Λ) (hΘ : 0 ≤ Θ)
    (hpos : (0 < Λ ∧ 0 < d) ∨ (0 < Θ ∧ 0 < l)) : 0 < totalTemp d l Λ Θ := by
  have hnum : 0 < (d : ℝ) * Λ + (l : ℝ) * Θ := by
    rcases hpos with ⟨hΛ', hd'⟩ | ⟨hΘ', hl'⟩
    · exact add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hd') hΛ')
        (mul_nonneg (Nat.cast_nonneg l) hΘ)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg d) hΛ)
        (mul_pos (Nat.cast_pos.mpr hl') hΘ')
  rw [totalTemp_apply]; exact div_pos hnum (by exact_mod_cast hdl)

/-- Positivity of `totalTemp d l Λ Θ` when `0 < d`, `0 < Λ`, and (`l = 0` or `0 < Θ`). -/
theorem totalTemp_pos_of_vel {d l : ℕ} {Λ Θ : ℝ} (hd : 0 < d) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) : 0 < totalTemp d l Λ Θ := by
  rcases eq_or_ne l 0 with rfl | hl
  · have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simpa [totalTemp_apply, hd0] using hΛ
  · exact totalTemp_pos (by omega) hΛ.le (hΘ.resolve_left hl).le (Or.inl ⟨hΛ, hd⟩)

/-- Monoatomic specialization: `totalTemp d 0 Λ Θ = Λ` when `0 < d`. -/
theorem totalTemp_zero_internal {d : ℕ} (hd : 0 < d) (Λ Θ : ℝ) :
    totalTemp d 0 Λ Θ = Λ := by
  simp [totalTemp_apply, Nat.cast_ne_zero.mpr hd.ne']

/-- Clearing the denominator in `totalTemp d l Λ Θ` when `0 < d + l`. -/
theorem d_add_l_mul_totalTemp {d l : ℕ} (hdl : 0 < d + l) (Λ Θ : ℝ) :
    ((d : ℝ) + (l : ℝ)) * totalTemp d l Λ Θ = (d : ℝ) * Λ + (l : ℝ) * Θ := by
  rw [totalTemp_apply, mul_div_cancel₀ _ (by exact_mod_cast hdl.ne')]

/-- Algebraic identity `((d + l) / d) * (T - Θ) = Λ - Θ` when `0 < d`. -/
theorem d_add_l_div_d_mul_totalTemp_sub {d l : ℕ} (hd : 0 < d) (Λ Θ : ℝ) :
    (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (totalTemp d l Λ Θ - Θ) = Λ - Θ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hden : (d : ℝ) + (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < d + l).ne'
  rw [totalTemp_apply]; field_simp [hd0, hden]; ring

/-- Number density of a polyatomic Maxwellian `M(n, u, Λ, Θ)` equals `n`. -/
theorem numberDensity_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    numberDensity (maxwellian d l n m u Λ Θ) = n := by
  rw [numberDensity_apply, integral_maxwellian n hm u hΛ hΘ]

/-- Mean velocity of a nondegenerate polyatomic Maxwellian `M(n, u, Λ, Θ)` equals `u`. -/
theorem meanVelocity_maxwellian {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    meanVelocity (maxwellian d l n m u Λ Θ) = u := by
  rw [meanVelocity_apply, numberDensity_maxwellian n hm u hΛ hΘ,
    integral_vel_smul_maxwellian n hm u hΛ hΘ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Mean internal variable of a polyatomic Maxwellian vanishes (`η̄ = 0`). -/
theorem meanInternal_maxwellian {d l : ℕ} (n : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) (Λ : ℝ) {Θ : ℝ} (hΘ : l = 0 ∨ 0 < Θ) :
    meanInternal (maxwellian d l n m u Λ Θ) = 0 := by
  rw [meanInternal_apply, integral_eta_smul_maxwellian n hm u Λ hΘ, smul_zero]

/-- Translational temperature of a polyatomic Maxwellian `M(n, u, Λ, Θ)` equals `Λ`. -/
theorem transTemp_maxwellian {d l : ℕ} (hd : 0 < d) {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    transTemp m (maxwellian d l n m u Λ Θ) = Λ := by
  rw [transTemp_apply, numberDensity_maxwellian n hm u hΛ hΘ,
    meanVelocity_maxwellian hn hm u hΛ hΘ, integral_vel_sub_norm_sq_mul_maxwellian n hm u hΛ hΘ,
    ← mul_assoc, inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hn), one_mul]

/-- Internal temperature of a polyatomic Maxwellian `M(n, u, Λ, Θ)` equals `Θ`. -/
theorem rotTemp_maxwellian {d l : ℕ} (hl : 0 < l) {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : 0 < Θ) :
    rotTemp m (maxwellian d l n m u Λ Θ) = Θ := by
  rw [rotTemp_apply, numberDensity_maxwellian n hm u hΛ (Or.inr hΘ),
    meanInternal_maxwellian n hm u Λ (Or.inr hΘ)]
  simp_rw [sub_zero]
  rw [integral_eta_norm_sq_mul_maxwellian n hm u hΛ (Or.inr hΘ), ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hl.ne') hn), one_mul]

end Temperatures

/-! ### 3. Collision and temperature-closure operators -/

section Operators

/-- Single Fokker–Planck collision term in divergence form around target Maxwellian
`maxwellian d l nM m u Λ Θ` with collision rate `c * nOther`. -/
def fpCollisionTerm {d l : ℕ} (c nOther m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ nM : ℝ) (f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) : ℝ :=
  c * nOther * (fpVelDivOp (Λ / m) (maxwellian d l nM m u Λ Θ) f z +
    fpEtaDivOp (Θ / m) (maxwellian d l nM m u Λ Θ) f z)

/-- Defining formula for `fpCollisionTerm`. -/
theorem fpCollisionTerm_def {d l : ℕ} (c nOther m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ nM : ℝ) (f : PhaseSpace d l → ℝ) :
    fpCollisionTerm c nOther m u Λ Θ nM f = fun z ↦
      c * nOther * (fpVelDivOp (Λ / m) (maxwellian d l nM m u Λ Θ) f z +
        fpEtaDivOp (Θ / m) (maxwellian d l nM m u Λ Θ) f z) := by rfl

/-- Pointwise evaluation of `fpCollisionTerm`. -/
@[simp]
theorem fpCollisionTerm_apply {d l : ℕ} (c nOther m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ nM : ℝ) (f : PhaseSpace d l → ℝ) (z : PhaseSpace d l) :
    fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * (fpVelDivOp (Λ / m) (maxwellian d l nM m u Λ Θ) f z +
        fpEtaDivOp (Θ / m) (maxwellian d l nM m u Λ Θ) f z) := by rfl

/-- Full collision right-hand side for species `k`: intra-species term plus inter-species
term. -/
def fpCollisionRHS {d l : ℕ} (c_kk c_kj n_k n_j m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj n_kj : ℝ)
    (f_k : PhaseSpace d l → ℝ) (z : PhaseSpace d l) : ℝ :=
  fpCollisionTerm c_kk n_k m_k u_k Λ_k Θ_k n_k f_k z +
    fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z

/-- Defining formula for `fpCollisionRHS`. -/
theorem fpCollisionRHS_def {d l : ℕ} (c_kk c_kj n_k n_j m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj n_kj : ℝ)
    (f_k : PhaseSpace d l → ℝ) :
    fpCollisionRHS c_kk c_kj n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj n_kj f_k = fun z ↦
      fpCollisionTerm c_kk n_k m_k u_k Λ_k Θ_k n_k f_k z +
        fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z := by rfl

/-- Pointwise evaluation of `fpCollisionRHS`. -/
@[simp]
theorem fpCollisionRHS_apply {d l : ℕ} (c_kk c_kj n_k n_j m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj n_kj : ℝ)
    (f_k : PhaseSpace d l → ℝ) (z : PhaseSpace d l) :
    fpCollisionRHS c_kk c_kj n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj n_kj f_k z =
      fpCollisionTerm c_kk n_k m_k u_k Λ_k Θ_k n_k f_k z +
        fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z := by rfl

/-- Intra-species term of the temperature-closure operator around the species equilibrium
Maxwellian `maxwellian d l n_k m_k u_k (totalTemp d l Λ_k Θ_k) (totalTemp d l Λ_k Θ_k)`. -/
def tempClosureIntra {d l : ℕ} (c_kk n_k Z_r m_k : ℝ) (u_k : EuclideanSpace ℝ (Fin d))
    (Λ_k Θ_k : ℝ) (z : PhaseSpace d l) : ℝ :=
  let T_k := totalTemp d l Λ_k Θ_k
  let M_k := maxwellian d l n_k m_k u_k Λ_k Θ_k
  let M_tilde := maxwellian d l n_k m_k u_k T_k T_k
  ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) *
    (fpVelDivOp (T_k / m_k) M_tilde M_k z + fpEtaDivOp (T_k / m_k) M_tilde M_k z)

/-- Defining formula for `tempClosureIntra`. -/
theorem tempClosureIntra_def {d l : ℕ} (c_kk n_k Z_r m_k : ℝ)
    (u_k : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k : ℝ) :
    tempClosureIntra (d := d) (l := l) c_kk n_k Z_r m_k u_k Λ_k Θ_k = fun z : PhaseSpace d l ↦
      ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) *
        (fpVelDivOp (totalTemp d l Λ_k Θ_k / m_k)
          (maxwellian d l n_k m_k u_k (totalTemp d l Λ_k Θ_k) (totalTemp d l Λ_k Θ_k))
          (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
          fpEtaDivOp (totalTemp d l Λ_k Θ_k / m_k)
            (maxwellian d l n_k m_k u_k (totalTemp d l Λ_k Θ_k) (totalTemp d l Λ_k Θ_k))
            (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) := by rfl

/-- Pointwise evaluation of `tempClosureIntra`. -/
@[simp]
theorem tempClosureIntra_apply {d l : ℕ} (c_kk n_k Z_r m_k : ℝ)
    (u_k : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k : ℝ) (z : PhaseSpace d l) :
    tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z =
      ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) *
        (fpVelDivOp (totalTemp d l Λ_k Θ_k / m_k)
          (maxwellian d l n_k m_k u_k (totalTemp d l Λ_k Θ_k) (totalTemp d l Λ_k Θ_k))
          (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
          fpEtaDivOp (totalTemp d l Λ_k Θ_k / m_k)
            (maxwellian d l n_k m_k u_k (totalTemp d l Λ_k Θ_k) (totalTemp d l Λ_k Θ_k))
            (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) := by rfl

/-- Identification of `tempClosureIntra` as an `fpCollisionTerm` acting on `M_k`. -/
theorem tempClosureIntra_eq_fpCollisionTerm {d l : ℕ} (c_kk n_k Z_r m_k : ℝ)
    (u_k : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k : ℝ) :
    tempClosureIntra (l := l) c_kk n_k Z_r m_k u_k Λ_k Θ_k =
      fpCollisionTerm (c_kk * n_k / Z_r) (((d : ℝ) + (l : ℝ)) / (d : ℝ)) m_k u_k
        (totalTemp d l Λ_k Θ_k) (totalTemp d l Λ_k Θ_k) n_k
        (maxwellian d l n_k m_k u_k Λ_k Θ_k) :=
  funext fun _ ↦ by simp [tempClosureIntra_apply, fpCollisionTerm_apply]

/-- Inter-species term of the temperature-closure operator around the mixture equilibrium
Maxwellian `maxwellian d l n_k m_k u_kj (totalTemp d l Λ_kj Θ_kj) (totalTemp d l Λ_kj Θ_kj)`. -/
def tempClosureInter {d l : ℕ} (c_kj n_j n_k m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj : ℝ)
    (z : PhaseSpace d l) : ℝ :=
  let T_kj := totalTemp d l Λ_kj Θ_kj
  let M_k := maxwellian d l n_k m_k u_k Λ_k Θ_k
  let M_tilde := maxwellian d l n_k m_k u_kj T_kj T_kj
  c_kj * n_j * (fpVelDivOp (T_kj / m_k) M_tilde M_k z + fpEtaDivOp (T_kj / m_k) M_tilde M_k z)

/-- Defining formula for `tempClosureInter`. -/
theorem tempClosureInter_def {d l : ℕ} (c_kj n_j n_k m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj : ℝ) :
    tempClosureInter (d := d) (l := l) c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj =
      fun z : PhaseSpace d l ↦ c_kj * n_j *
        (fpVelDivOp (totalTemp d l Λ_kj Θ_kj / m_k)
          (maxwellian d l n_k m_k u_kj (totalTemp d l Λ_kj Θ_kj) (totalTemp d l Λ_kj Θ_kj))
          (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
          fpEtaDivOp (totalTemp d l Λ_kj Θ_kj / m_k)
            (maxwellian d l n_k m_k u_kj (totalTemp d l Λ_kj Θ_kj) (totalTemp d l Λ_kj Θ_kj))
            (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) := by rfl

/-- Pointwise evaluation of `tempClosureInter`. -/
@[simp]
theorem tempClosureInter_apply {d l : ℕ} (c_kj n_j n_k m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj : ℝ)
    (z : PhaseSpace d l) :
    tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      c_kj * n_j *
        (fpVelDivOp (totalTemp d l Λ_kj Θ_kj / m_k)
          (maxwellian d l n_k m_k u_kj (totalTemp d l Λ_kj Θ_kj) (totalTemp d l Λ_kj Θ_kj))
          (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
          fpEtaDivOp (totalTemp d l Λ_kj Θ_kj / m_k)
            (maxwellian d l n_k m_k u_kj (totalTemp d l Λ_kj Θ_kj) (totalTemp d l Λ_kj Θ_kj))
            (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) := by rfl

/-- Identification of `tempClosureInter` as an `fpCollisionTerm` acting on `M_k`. -/
theorem tempClosureInter_eq_fpCollisionTerm {d l : ℕ} (c_kj n_j n_k m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj : ℝ) :
    tempClosureInter (l := l) c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj =
      fpCollisionTerm c_kj n_j m_k u_kj (totalTemp d l Λ_kj Θ_kj) (totalTemp d l Λ_kj Θ_kj) n_k
        (maxwellian d l n_k m_k u_k Λ_k Θ_k) :=
  funext fun _ ↦ by simp [tempClosureInter_apply, fpCollisionTerm_apply]

/-- Full right-hand side of the temperature-closure operator for species `k`: intra-species plus
inter-species relaxation terms. -/
def tempClosureRHS {d l : ℕ} (c_kk c_kj Z_r n_k n_j m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj : ℝ)
    (z : PhaseSpace d l) : ℝ :=
  tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z +
    tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z

/-- Defining formula for `tempClosureRHS`. -/
theorem tempClosureRHS_def {d l : ℕ} (c_kk c_kj Z_r n_k n_j m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj : ℝ) :
    tempClosureRHS (d := d) (l := l) c_kk c_kj Z_r n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj =
      fun z : PhaseSpace d l ↦ tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z +
        tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z := by rfl

/-- Pointwise evaluation of `tempClosureRHS`. -/
@[simp]
theorem tempClosureRHS_apply {d l : ℕ} (c_kk c_kj Z_r n_k n_j m_k : ℝ)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) (Λ_k Θ_k Λ_kj Θ_kj : ℝ)
    (z : PhaseSpace d l) :
    tempClosureRHS c_kk c_kj Z_r n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z +
        tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z := by rfl

end Operators

/-! ### 4. Remark: divergence-form and advection–diffusion operator equivalences -/

section OperatorEquivalences

private lemma contDiffAt_maxwellian_vel {d l : ℕ} (n m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ : ℝ) (z : PhaseSpace d l) :
    ContDiffAt ℝ 2 (fun v ↦ maxwellian d l n m u Λ Θ (v, z.2)) z.1 :=
  ((contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_id.prodMk contDiff_const)).contDiffAt

private lemma contDiffAt_maxwellian_eta {d l : ℕ} (n m : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (Λ Θ : ℝ) (z : PhaseSpace d l) :
    ContDiffAt ℝ 2 (fun η ↦ maxwellian d l n m u Λ Θ (z.1, η)) z.2 :=
  ((contDiff_maxwellian d l n m u Λ Θ).comp (contDiff_const.prodMk contDiff_id)).contDiffAt

/-- Equivalence of `fpCollisionTerm` in divergence form and advection–diffusion form around
`maxwellian d l nM m u Λ Θ`. -/
theorem fpCollisionTerm_eq_advDiff {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} {z : PhaseSpace d l}
    (hfv : ContDiffAt ℝ 2 (fun v ↦ f (v, z.2)) z.1)
    (hfη : ContDiffAt ℝ 2 (fun η ↦ f (z.1, η)) z.2) :
    fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * (fpVelOp u (Λ / m) f z + fpEtaOp (Θ / m) f z) := by
  rw [fpCollisionTerm_apply, fpVelDivOp_maxwellian hnM hm u hΛ hΘ hfv,
    fpEtaDivOp_maxwellian hnM hm u hΛ hΘ hfη]

/-- Equivalence of `fpCollisionRHS` in divergence form and advection–diffusion form. -/
theorem fpCollisionRHS_eq_advDiff {d l : ℕ} (c_kk c_kj n_k n_j : ℝ) {m_k : ℝ} (hm_k : 0 < m_k)
    (u_k u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj n_kj : ℝ}
    (hn_k : n_k ≠ 0) (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k)
    (hn_kj : n_kj ≠ 0) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    {f_k : PhaseSpace d l → ℝ} {z : PhaseSpace d l}
    (hfv : ContDiffAt ℝ 2 (fun v ↦ f_k (v, z.2)) z.1)
    (hfη : ContDiffAt ℝ 2 (fun η ↦ f_k (z.1, η)) z.2) :
    fpCollisionRHS c_kk c_kj n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj n_kj f_k z =
      c_kk * n_k * (fpVelOp u_k (Λ_k / m_k) f_k z + fpEtaOp (Θ_k / m_k) f_k z) +
        c_kj * n_j * (fpVelOp u_kj (Λ_kj / m_k) f_k z + fpEtaOp (Θ_kj / m_k) f_k z) := by
  rw [fpCollisionRHS_apply,
    fpCollisionTerm_eq_advDiff c_kk n_k hm_k u_k hn_k hΛ_k hΘ_k hfv hfη,
    fpCollisionTerm_eq_advDiff c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj hfv hfη]

/-- Equivalence of `tempClosureIntra` in divergence form and advection–diffusion form around the
total equilibrium Maxwellian at temperature `totalTemp d l Λ_k Θ_k`. -/
theorem tempClosureIntra_eq_advDiff {d l : ℕ} (c_kk Z_r : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k : ℝ}
    (hT_k : 0 < totalTemp d l Λ_k Θ_k) (z : PhaseSpace d l) :
    tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z =
      ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) *
        (fpVelOp u_k (totalTemp d l Λ_k Θ_k / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
          fpEtaOp (totalTemp d l Λ_k Θ_k / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) := by
  rw [tempClosureIntra_eq_fpCollisionTerm]
  exact fpCollisionTerm_eq_advDiff (c_kk * n_k / Z_r) (((d : ℝ) + (l : ℝ)) / (d : ℝ)) hm_k u_k
    hn_k hT_k (Or.inr hT_k) (contDiffAt_maxwellian_vel n_k m_k u_k Λ_k Θ_k z)
    (contDiffAt_maxwellian_eta n_k m_k u_k Λ_k Θ_k z)

/-- Equivalence of `tempClosureInter` in divergence form and advection–diffusion form around the
mixture equilibrium Maxwellian at temperature `totalTemp d l Λ_kj Θ_kj`. -/
theorem tempClosureInter_eq_advDiff {d l : ℕ} (c_kj n_j : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj : ℝ}
    (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) (z : PhaseSpace d l) :
    tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      c_kj * n_j *
        (fpVelOp u_kj (totalTemp d l Λ_kj Θ_kj / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
          fpEtaOp (totalTemp d l Λ_kj Θ_kj / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) := by
  rw [tempClosureInter_eq_fpCollisionTerm]
  exact fpCollisionTerm_eq_advDiff c_kj n_j hm_k u_kj hn_k hT_kj (Or.inr hT_kj)
    (contDiffAt_maxwellian_vel n_k m_k u_k Λ_k Θ_k z)
    (contDiffAt_maxwellian_eta n_k m_k u_k Λ_k Θ_k z)

/-- Equivalence of `tempClosureRHS` in divergence form and advection–diffusion form. -/
theorem tempClosureRHS_eq_advDiff {d l : ℕ} (c_kk c_kj Z_r n_j : ℝ) {n_k m_k : ℝ}
    (hn_k : n_k ≠ 0) (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k Λ_kj Θ_kj : ℝ} (hT_k : 0 < totalTemp d l Λ_k Θ_k)
    (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) (z : PhaseSpace d l) :
    tempClosureRHS c_kk c_kj Z_r n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      ((c_kk * n_k / Z_r) * (((d : ℝ) + (l : ℝ)) / (d : ℝ))) *
        (fpVelOp u_k (totalTemp d l Λ_k Θ_k / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
          fpEtaOp (totalTemp d l Λ_k Θ_k / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) +
        c_kj * n_j *
          (fpVelOp u_kj (totalTemp d l Λ_kj Θ_kj / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z +
            fpEtaOp (totalTemp d l Λ_kj Θ_kj / m_k) (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) := by
  rw [tempClosureRHS_apply,
    tempClosureIntra_eq_advDiff c_kk Z_r hn_k hm_k u_k hT_k z,
    tempClosureInter_eq_advDiff c_kj n_j hn_k hm_k u_k u_kj hT_kj z]

end OperatorEquivalences

/-! ### 5. Integrability helpers, exact moments, self-conservation, `\eqref{relax}`, and
consistency -/

section MomentIdentities

private lemma integrable_of_pow_le_local {d l : ℕ} {g w : PhaseSpace d l → ℝ} (p q : ℕ)
    (hg0 : Integrable g) (hg : Integrable (fun z : PhaseSpace d l ↦ ‖z.1‖ ^ p * ‖z.2‖ ^ q * g z))
    (hw : Continuous w) (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * g z) := by
  refine hg.norm.mono' (hw.aestronglyMeasurable.mul hg0.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg z.1) p) (pow_nonneg (norm_nonneg z.2) q))]
  exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)

private lemma integrable_fpVelOp_weight_local {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsVelFPRegular f) (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ) (p q : ℕ)
    (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * fpVelOp u σ f z) := by
  have hf0 : Integrable f := by simpa using hf.integrable_mul 0 0 (by decide) (by decide)
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (fun z : PhaseSpace d l ↦
      w z * coordDerivVel (fun y ↦ (y.1 i - u i) * f y + σ * coordDerivVel f i y) i z) := by
    intro i _
    have hd0 : Integrable (coordDerivVel f i) := by
      simpa using hf.integrable_deriv i 0 0 (by decide) (by decide)
    have hd20 : Integrable (coordDerivVel (coordDerivVel f i) i) := by
      simpa using hf.integrable_deriv2 i 0 0 (by decide) (by decide)
    have h0 := integrable_of_pow_le_local p q hf0 (hf.integrable_mul p q (by omega) hq) hw hbd
    have h1 := integrable_of_pow_le_local (w := fun z ↦ w z * z.1 i) (p + 1) q hd0
      (hf.integrable_deriv i (p + 1) q (by omega) hq) (by fun_prop) fun z ↦ by
        rw [abs_mul, pow_succ, mul_right_comm (‖z.1‖ ^ p) ‖z.1‖]
        exact mul_le_mul (hbd z) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.1 i)
          (abs_nonneg _)
          (mul_nonneg (pow_nonneg (norm_nonneg _) p) (pow_nonneg (norm_nonneg _) q))
    have h2 := (integrable_of_pow_le_local p q hd0
      (hf.integrable_deriv i p q (by omega) hq) hw hbd).const_mul (-u i)
    have h3 := (integrable_of_pow_le_local p q hd20
      (hf.integrable_deriv2 i p q hp hq) hw hbd).const_mul σ
    refine (((h0.add h1).add h2).add h3).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hlin : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin d) ↦ v i - u i) z.1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.sub_const _
    have hdv : DifferentiableAt ℝ (fun v ↦ f (v, z.2)) z.1 :=
      (hf.contDiffVel z).differentiableAt (by decide)
    have hd2v : DifferentiableAt ℝ (fun v ↦ coordDerivVel f i (v, z.2)) z.1 :=
      ((((hf.contDiffVel z).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ (coordDerivVel_def f i (v, z.2)).symm)
    dsimp only [Pi.add_apply]
    rw [coordDerivVel_add i z (hlin.mul hdv) (hd2v.const_mul σ),
      coordDerivVel_mul i z hlin hdv, coordDerivVel_coord_sub u i i z,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      coordDerivVel_const_mul σ (coordDerivVel f i) i z]
    ring
  exact (integrable_finsetSum Finset.univ hterm).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [fpVelOp_def, Finset.mul_sum])

private lemma integrable_fpEtaOp_weight_local {d l : ℕ} {f w : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) (σ : ℝ) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2)
    (hw : Continuous w) (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * fpEtaOp σ f z) := by
  have hf0 : Integrable f := by simpa using hf.integrable_mul 0 0 (by decide) (by decide)
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin l)), Integrable (fun z : PhaseSpace d l ↦
      w z * coordDerivEta (fun y ↦ y.2 j * f y + σ * coordDerivEta f j y) j z) := by
    intro j _
    have hd0 : Integrable (coordDerivEta f j) := by
      simpa using hf.integrable_deriv j 0 0 (by decide) (by decide)
    have hd20 : Integrable (coordDerivEta (coordDerivEta f j) j) := by
      simpa using hf.integrable_deriv2 j 0 0 (by decide) (by decide)
    have h0 := integrable_of_pow_le_local p q hf0 (hf.integrable_mul p q hp (by omega)) hw hbd
    have h1 := integrable_of_pow_le_local (w := fun z ↦ w z * z.2 j) p (q + 1) hd0
      (hf.integrable_deriv j p (q + 1) hp (by omega)) (by fun_prop) fun z ↦ by
        rw [abs_mul, pow_succ, ← mul_assoc]
        exact mul_le_mul (hbd z) (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z.2 j)
          (abs_nonneg _)
          (mul_nonneg (pow_nonneg (norm_nonneg _) p) (pow_nonneg (norm_nonneg _) q))
    have h3 := (integrable_of_pow_le_local p q hd20
      (hf.integrable_deriv2 j p q hp hq) hw hbd).const_mul σ
    refine ((h0.add h1).add h3).congr (Filter.Eventually.of_forall fun z ↦ ?_)
    have hlin : DifferentiableAt ℝ (fun η : EuclideanSpace ℝ (Fin l) ↦ η j) z.2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    have hdη : DifferentiableAt ℝ (fun η ↦ f (z.1, η)) z.2 :=
      (hf.contDiffEta z).differentiableAt (by decide)
    have hd2η : DifferentiableAt ℝ (fun η ↦ coordDerivEta f j (z.1, η)) z.2 :=
      ((((hf.contDiffEta z).fderiv_right (m := 1) (by decide)).differentiableAt
        (by decide)).clm_apply (differentiableAt_const _)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun η ↦ (coordDerivEta_def f j (z.1, η)).symm)
    dsimp only [Pi.add_apply]
    rw [coordDerivEta_add j z (hlin.mul hdη) (hd2η.const_mul σ),
      coordDerivEta_mul j z hlin hdη, coordDerivEta_coord j j z,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul,
      coordDerivEta_const_mul σ (coordDerivEta f j) j z]
    ring
  exact (integrable_finsetSum Finset.univ hterm).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [fpEtaOp_def, Finset.mul_sum])

private lemma integrable_fpVelOp_local {d l : ℕ} (u : EuclideanSpace ℝ (Fin d)) (σ : ℝ)
    {f : PhaseSpace d l → ℝ} (hf : IsVelFPRegular f) : Integrable (fpVelOp u σ f) :=
  (integrable_fpVelOp_weight_local hf u σ 0 0 (w := fun _ ↦ 1) (by decide) (by decide)
    continuous_const (fun _ ↦ by simp)).congr (Filter.Eventually.of_forall fun _ ↦ one_mul _)

private lemma integrable_fpEtaOp_local {d l : ℕ} (σ : ℝ) {f : PhaseSpace d l → ℝ}
    (hf : IsEtaFPRegular f) : Integrable (fpEtaOp σ f) :=
  (integrable_fpEtaOp_weight_local hf σ 0 0 (w := fun _ ↦ 1) (by decide) (by decide)
    continuous_const (fun _ ↦ by simp)).congr (Filter.Eventually.of_forall fun _ ↦ one_mul _)

private lemma fpCollisionTerm_fun_eq {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    fpCollisionTerm c nOther m u Λ Θ nM f =
      fun z ↦ c * nOther * (fpVelOp u (Λ / m) f z + fpEtaOp (Θ / m) f z) :=
  funext fun z ↦ fpCollisionTerm_eq_advDiff c nOther hm u hnM hΛ hΘ
    (hfv.contDiffVel z) (hfη.contDiffEta z)

private lemma integrable_fpCollisionTerm_weight {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f w : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z ↦ w z * fpCollisionTerm c nOther m u Λ Θ nM f z) := by
  rw [fpCollisionTerm_fun_eq c nOther hm u hnM hΛ hΘ hfv hfη]
  exact (((integrable_fpVelOp_weight_local hfv u (Λ / m) p q hp hq hw hbd).add
    (integrable_fpEtaOp_weight_local hfη (Θ / m) p q hp hq hw hbd)).const_mul
    (c * nOther)).congr (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

private lemma integrable_fpCollisionTerm_vel {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    Integrable (fun z ↦ fpCollisionTerm c nOther m u Λ Θ nM f z • z.1) :=
  integrable_smul_vel_of_norm_local
    ((integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 0 0 (w := fun _ ↦ 1)
      (by decide) (by decide) continuous_const (fun _ ↦ by simp)).congr
      (Filter.Eventually.of_forall fun _ ↦ one_mul _))
    (integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 1 0
      (w := fun z ↦ ‖z.1‖) (by decide) (by decide) (by fun_prop)
      (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))

private lemma integrable_fpCollisionTerm_energy {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    Integrable (fun z ↦ ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
      fpCollisionTerm c nOther m u Λ Θ nM f z) :=
  (((integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 2 0
      (w := fun z ↦ ‖z.1‖ ^ 2) (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)).add
    (integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 0 2
      (w := fun z ↦ ‖z.2‖ ^ 2) (by decide) (by decide) (by fun_prop)
      (fun _ ↦ by simp))).const_mul (m / 2)).congr
    (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)

/-- Mass conservation for `fpCollisionTerm`: `∫ fpCollisionTerm = 0`. -/
theorem integral_fpCollisionTerm_mass {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, fpCollisionTerm c nOther m u Λ Θ nM f z = 0 := by
  rw [fpCollisionTerm_fun_eq c nOther hm u hnM hΛ hΘ hfv hfη]
  simp_rw [integral_const_mul,
    integral_add (integrable_fpVelOp_local u (Λ / m) hfv) (integrable_fpEtaOp_local (Θ / m) hfη),
    integral_fpVelOp_eq_zero u (Λ / m) hfv, integral_fpEtaOp_eq_zero (Θ / m) hfη, add_zero,
    mul_zero]

/-- Momentum exchange for `fpCollisionTerm`:
`∫ fpCollisionTerm • v = (c * nOther) • ((∫ f) • u - ∫ f • v)`. -/
theorem integral_fpCollisionTerm_vel {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, fpCollisionTerm c nOther m u Λ Θ nM f z • z.1 =
      (c * nOther) • ((∫ z, f z) • u - ∫ z, f z • z.1) := by
  rw [fpCollisionTerm_fun_eq c nOther hm u hnM hΛ hΘ hfv hfη]
  have h1 := integrable_smul_vel_of_norm_local (integrable_fpVelOp_local u (Λ / m) hfv)
    (integrable_fpVelOp_weight_local hfv u (Λ / m) 1 0 (w := fun z ↦ ‖z.1‖)
      (by decide) (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  have h2 := integrable_smul_vel_of_norm_local (integrable_fpEtaOp_local (Θ / m) hfη)
    (integrable_fpEtaOp_weight_local hfη (Θ / m) 1 0 (w := fun z ↦ ‖z.1‖)
      (by decide) (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      change (c * nOther * (fpVelOp u (Λ / m) f z + fpEtaOp (Θ / m) f z)) • z.1 =
        (c * nOther) • (fpVelOp u (Λ / m) f z • z.1 + fpEtaOp (Θ / m) f z • z.1)
      rw [mul_add, add_smul, smul_add, smul_smul, smul_smul]),
    integral_smul, integral_add h1 h2, integral_vel_smul_fpVelOp u (Λ / m) hfv,
    integral_vel_smul_fpEtaOp (Θ / m) hfη, add_zero]

/-- Centered momentum exchange for `fpCollisionTerm`:
`∫ fpCollisionTerm • v = (c * nOther * numberDensity f) • (u - meanVelocity f)`. -/
theorem integral_fpCollisionTerm_vel_centered {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) (hn : numberDensity f ≠ 0) :
    ∫ z, fpCollisionTerm c nOther m u Λ Θ nM f z • z.1 =
      (c * nOther * numberDensity f) • (u - meanVelocity f) := by
  rw [integral_fpCollisionTerm_vel c nOther hm u hnM hΛ hΘ hfv hfη, ← numberDensity_apply,
    ← numberDensity_smul_meanVelocity hn, ← smul_sub, smul_smul]

/-- Internal first-moment relaxation for `fpCollisionTerm`:
`∫ fpCollisionTerm • η = -(c * nOther) • ∫ f • η`. -/
theorem integral_fpCollisionTerm_eta {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, fpCollisionTerm c nOther m u Λ Θ nM f z • z.2 = -(c * nOther) • ∫ z, f z • z.2 := by
  rw [fpCollisionTerm_fun_eq c nOther hm u hnM hΛ hΘ hfv hfη]
  have h1 := integrable_smul_eta_of_norm_local (integrable_fpVelOp_local u (Λ / m) hfv)
    (integrable_fpVelOp_weight_local hfv u (Λ / m) 0 1 (w := fun z ↦ ‖z.2‖)
      (by decide) (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  have h2 := integrable_smul_eta_of_norm_local (integrable_fpEtaOp_local (Θ / m) hfη)
    (integrable_fpEtaOp_weight_local hfη (Θ / m) 0 1 (w := fun z ↦ ‖z.2‖)
      (by decide) (by decide) (by fun_prop) (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      change (c * nOther * (fpVelOp u (Λ / m) f z + fpEtaOp (Θ / m) f z)) • z.2 =
        (c * nOther) • (fpVelOp u (Λ / m) f z • z.2 + fpEtaOp (Θ / m) f z • z.2)
      rw [mul_add, add_smul, smul_add, smul_smul, smul_smul]),
    integral_smul, integral_add h1 h2, integral_eta_smul_fpVelOp u (Λ / m) hfv,
    integral_eta_smul_fpEtaOp (Θ / m) hfη, zero_add, smul_neg, neg_smul]

/-- Vanishing internal first moment of `fpCollisionTerm` when `meanInternal f = 0`. -/
theorem integral_fpCollisionTerm_eta_eq_zero_of_meanInternal_eq_zero {d l : ℕ} (c nOther : ℝ)
    {m : ℝ} (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0)
    (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) (hn : numberDensity f ≠ 0) (hη : meanInternal f = 0) :
    ∫ z, fpCollisionTerm c nOther m u Λ Θ nM f z • z.2 = 0 := by
  rw [integral_fpCollisionTerm_eta c nOther hm u hnM hΛ hΘ hfv hfη,
    ← numberDensity_smul_meanInternal hn, hη, smul_zero, smul_zero]

private lemma integral_fpCollisionTerm_vel_energy_aux {d l : ℕ} (c nOther : ℝ) {m : ℝ}
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpVelOp u (Λ / m) f z := by
  rw [fpCollisionTerm_fun_eq c nOther hm u hnM hΛ hΘ hfv hfη]
  have h1 : Integrable (fun z ↦ (m / 2) * ‖z.1‖ ^ 2 * fpVelOp u (Λ / m) f z) :=
    ((integrable_fpVelOp_weight_local hfv u (Λ / m) 2 0 (w := fun z ↦ ‖z.1‖ ^ 2)
      (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)).const_mul (m / 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have h2 : Integrable (fun z ↦ (m / 2) * ‖z.1‖ ^ 2 * fpEtaOp (Θ / m) f z) :=
    ((integrable_fpEtaOp_weight_local hfη (Θ / m) 2 0 (w := fun z ↦ ‖z.1‖ ^ 2)
      (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)).const_mul (m / 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have h0 : ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpEtaOp (Θ / m) f z = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _),
      integral_const_mul, integral_vel_norm_sq_mul_fpEtaOp (Θ / m) hfη, mul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ show (m / 2) * ‖z.1‖ ^ 2 *
        (c * nOther * (fpVelOp u (Λ / m) f z + fpEtaOp (Θ / m) f z)) = (c * nOther) *
        ((m / 2) * ‖z.1‖ ^ 2 * fpVelOp u (Λ / m) f z +
          (m / 2) * ‖z.1‖ ^ 2 * fpEtaOp (Θ / m) f z) from by ring),
    integral_const_mul, integral_add h1 h2, h0, add_zero]

/-- Translational kinetic-energy moment of `fpCollisionTerm`. -/
theorem integral_fpCollisionTerm_vel_energy {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * (m * ⟪u, ∫ z, f z • z.1⟫ - m * (∫ z, ‖z.1‖ ^ 2 * f z) +
        (d : ℝ) * Λ * ∫ z, f z) := by
  rw [integral_fpCollisionTerm_vel_energy_aux c nOther hm u hnM hΛ hΘ hfv hfη,
    integral_vel_norm_sq_mul_fpVelOp hm.ne' u Λ hfv]

/-- Centered translational kinetic-energy moment of `fpCollisionTerm`. -/
theorem integral_fpCollisionTerm_vel_energy_centered {d l : ℕ} (c nOther : ℝ) {m : ℝ}
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) (hn : numberDensity f ≠ 0) :
    ∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * (m * numberDensity f * ⟪meanVelocity f, u - meanVelocity f⟫ +
        (d : ℝ) * numberDensity f * (Λ - transTemp m f)) := by
  rw [integral_fpCollisionTerm_vel_energy_aux c nOther hm u hnM hΛ hΘ hfv hfη,
    integral_vel_norm_sq_mul_fpVelOp_centered (Λ := Λ) hm.ne' u (meanVelocity f) hfv
      (numberDensity_apply f).symm (numberDensity_smul_meanVelocity hn).symm
      (transTemp_mul_eq hn).symm]

/-- Internal-energy moment of `fpCollisionTerm`. -/
theorem integral_fpCollisionTerm_eta_energy {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, (m / 2) * ‖z.2‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * ((l : ℝ) * Θ * (∫ z, f z) - m * ∫ z, ‖z.2‖ ^ 2 * f z) := by
  rw [fpCollisionTerm_fun_eq c nOther hm u hnM hΛ hΘ hfv hfη]
  have h1 : Integrable (fun z ↦ (m / 2) * ‖z.2‖ ^ 2 * fpVelOp u (Λ / m) f z) :=
    ((integrable_fpVelOp_weight_local hfv u (Λ / m) 0 2 (w := fun z ↦ ‖z.2‖ ^ 2)
      (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)).const_mul (m / 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have h2 : Integrable (fun z ↦ (m / 2) * ‖z.2‖ ^ 2 * fpEtaOp (Θ / m) f z) :=
    ((integrable_fpEtaOp_weight_local hfη (Θ / m) 0 2 (w := fun z ↦ ‖z.2‖ ^ 2)
      (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)).const_mul (m / 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have h0 : ∫ z, (m / 2) * ‖z.2‖ ^ 2 * fpVelOp u (Λ / m) f z = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _),
      integral_const_mul, integral_eta_norm_sq_mul_fpVelOp u (Λ / m) hfv, mul_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ show (m / 2) * ‖z.2‖ ^ 2 *
        (c * nOther * (fpVelOp u (Λ / m) f z + fpEtaOp (Θ / m) f z)) = (c * nOther) *
        ((m / 2) * ‖z.2‖ ^ 2 * fpVelOp u (Λ / m) f z +
          (m / 2) * ‖z.2‖ ^ 2 * fpEtaOp (Θ / m) f z) from by ring),
    integral_const_mul, integral_add h1 h2, h0, zero_add,
    integral_eta_norm_sq_mul_fpEtaOp hm.ne' Θ hfη]

/-- Centered internal-energy moment of `fpCollisionTerm` when `meanInternal f = 0`. -/
theorem integral_fpCollisionTerm_eta_energy_centered {d l : ℕ} (c nOther : ℝ) {m : ℝ}
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) (hn : numberDensity f ≠ 0) (hη : meanInternal f = 0) :
    ∫ z, (m / 2) * ‖z.2‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * ((l : ℝ) * numberDensity f * (Θ - rotTemp m f)) := by
  rw [integral_fpCollisionTerm_eta_energy c nOther hm u hnM hΛ hΘ hfv hfη, ← numberDensity_apply]
  have h2 := rotTemp_mul_eq_of_meanInternal_eq_zero (m := m) hn hη
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_assoc _ _ _),
    integral_const_mul] at h2
  rw [← h2]; ring

private lemma integral_fpCollisionTerm_energy_split {d l : ℕ} (c nOther : ℝ) {m : ℝ}
    (hm : 0 < m) (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * fpCollisionTerm c nOther m u Λ Θ nM f z =
      (∫ z, (m / 2) * ‖z.1‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z) +
        ∫ z, (m / 2) * ‖z.2‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z := by
  have h1 : Integrable (fun z ↦ (m / 2) * ‖z.1‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z) :=
    ((integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 2 0
      (w := fun z ↦ ‖z.1‖ ^ 2) (by decide) (by decide) (by fun_prop)
      (fun _ ↦ by simp)).const_mul (m / 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  have h2 : Integrable (fun z ↦ (m / 2) * ‖z.2‖ ^ 2 * fpCollisionTerm c nOther m u Λ Θ nM f z) :=
    ((integrable_fpCollisionTerm_weight c nOther hm u hnM hΛ hΘ hfv hfη 0 2
      (w := fun z ↦ ‖z.2‖ ^ 2) (by decide) (by decide) (by fun_prop)
      (fun _ ↦ by simp)).const_mul (m / 2)).congr
      (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ show ((m / 2) * (‖z.1‖ ^ 2 +
        ‖z.2‖ ^ 2)) * fpCollisionTerm c nOther m u Λ Θ nM f z = (m / 2) * ‖z.1‖ ^ 2 *
        fpCollisionTerm c nOther m u Λ Θ nM f z + (m / 2) * ‖z.2‖ ^ 2 *
        fpCollisionTerm c nOther m u Λ Θ nM f z from by ring), integral_add h1 h2]

/-- Total energy moment `(m / 2) (|v|² + |η|²)` of `fpCollisionTerm`. -/
theorem integral_fpCollisionTerm_energy {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) :
    ∫ z, ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * ((m * ⟪u, ∫ z, f z • z.1⟫ - m * (∫ z, ‖z.1‖ ^ 2 * f z) +
        (d : ℝ) * Λ * ∫ z, f z) + ((l : ℝ) * Θ * (∫ z, f z) - m * ∫ z, ‖z.2‖ ^ 2 * f z)) := by
  rw [integral_fpCollisionTerm_energy_split c nOther hm u hnM hΛ hΘ hfv hfη,
    integral_fpCollisionTerm_vel_energy c nOther hm u hnM hΛ hΘ hfv hfη,
    integral_fpCollisionTerm_eta_energy c nOther hm u hnM hΛ hΘ hfv hfη]
  ring

/-- Centered total energy moment of `fpCollisionTerm` when `meanInternal f = 0`. -/
theorem integral_fpCollisionTerm_energy_centered {d l : ℕ} (c nOther : ℝ) {m : ℝ} (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ nM : ℝ} (hnM : nM ≠ 0) (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) {f : PhaseSpace d l → ℝ} (hfv : IsVelFPRegular f)
    (hfη : IsEtaFPRegular f) (hn : numberDensity f ≠ 0) (hη : meanInternal f = 0) :
    ∫ z, ((m / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) * fpCollisionTerm c nOther m u Λ Θ nM f z =
      c * nOther * numberDensity f * (m * ⟪meanVelocity f, u - meanVelocity f⟫ +
        ((d : ℝ) * Λ + (l : ℝ) * Θ) - ((d : ℝ) * transTemp m f + (l : ℝ) * rotTemp m f)) := by
  rw [integral_fpCollisionTerm_energy_split c nOther hm u hnM hΛ hΘ hfv hfη,
    integral_fpCollisionTerm_vel_energy_centered c nOther hm u hnM hΛ hΘ hfv hfη hn,
    integral_fpCollisionTerm_eta_energy_centered c nOther hm u hnM hΛ hΘ hfv hfη hn hη]
  ring

/-- Intra-species Fokker–Planck collision term conserves mass, momentum, and total energy under
the macroscopic internal-energy balance relation. -/
theorem integral_fpCollisionTerm_intra_conserves {d l : ℕ} (c_kk : ℝ) {m_k Λ_k Θ_k : ℝ}
    (hm_k : 0 < m_k) (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) {f_k : PhaseSpace d l → ℝ}
    (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k) (hn : numberDensity f_k ≠ 0)
    (hη : meanInternal f_k = 0)
    (hbal : ((d : ℝ) / 2) * numberDensity f_k * Λ_k =
      ((d : ℝ) / 2) * numberDensity f_k * transTemp m_k f_k +
        ((l : ℝ) / 2) * numberDensity f_k * rotTemp m_k f_k -
        ((l : ℝ) / 2) * numberDensity f_k * Θ_k) :
    (∫ z, fpCollisionTerm c_kk (numberDensity f_k) m_k (meanVelocity f_k) Λ_k Θ_k
        (numberDensity f_k) f_k z = 0) ∧
      (∫ z, fpCollisionTerm c_kk (numberDensity f_k) m_k (meanVelocity f_k) Λ_k Θ_k
        (numberDensity f_k) f_k z • z.1 = 0) ∧
      (∫ z, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionTerm c_kk (numberDensity f_k) m_k (meanVelocity f_k) Λ_k Θ_k
          (numberDensity f_k) f_k z = 0) := by
  refine ⟨integral_fpCollisionTerm_mass c_kk (numberDensity f_k) hm_k (meanVelocity f_k)
      hn hΛ_k hΘ_k hfv hfη, ?_, ?_⟩
  · rw [integral_fpCollisionTerm_vel_centered c_kk (numberDensity f_k) hm_k (meanVelocity f_k)
      hn hΛ_k hΘ_k hfv hfη hn, sub_self, smul_zero]
  · rw [integral_fpCollisionTerm_energy_centered c_kk (numberDensity f_k) hm_k (meanVelocity f_k)
      hn hΛ_k hΘ_k hfv hfη hn hη, sub_self, inner_zero_right, mul_zero, zero_add,
      (internalEnergyBalance_iff hn).mp hbal, sub_self, mul_zero]

private lemma d_trans_add_l_rot_maxwellian {d l : ℕ} {n m : ℝ} (hn : n ≠ 0) (hm : 0 < m)
    (u : EuclideanSpace ℝ (Fin d)) {Λ Θ : ℝ} (hΛ : 0 < Λ) (hΘ : l = 0 ∨ 0 < Θ) :
    (d : ℝ) * transTemp m (maxwellian d l n m u Λ Θ) +
        (l : ℝ) * rotTemp m (maxwellian d l n m u Λ Θ) =
      (d : ℝ) * Λ + (l : ℝ) * Θ := by
  have hd_eq : (d : ℝ) * transTemp m (maxwellian d l n m u Λ Θ) = (d : ℝ) * Λ := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp
    · rw [transTemp_maxwellian (Nat.pos_of_ne_zero hd) hn hm u hΛ hΘ]
  have hl_eq : (l : ℝ) * rotTemp m (maxwellian d l n m u Λ Θ) = (l : ℝ) * Θ := by
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · rw [rotTemp_maxwellian (Nat.pos_of_ne_zero hl) hn hm u hΛ (hΘ.resolve_left hl)]
  rw [hd_eq, hl_eq]

private lemma integral_eta_norm_sq_mul_fpCollisionTerm_maxwellian {d l : ℕ} (c nOther : ℝ)
    {n_k m_k : ℝ} (hn_k : n_k ≠ 0) (hm_k : 0 < m_k) (u_k u : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k T : ℝ} (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hT : 0 < T) :
    ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 *
        fpCollisionTerm c nOther m_k u T T n_k (maxwellian d l n_k m_k u_k Λ_k Θ_k) z =
      (2 * (l : ℝ) / m_k) * (c * nOther * n_k * (T - Θ_k)) := by
  have hnM : numberDensity (maxwellian d l n_k m_k u_k Λ_k Θ_k) ≠ 0 := by
    rwa [numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k]
  have hm := integral_fpCollisionTerm_eta_energy_centered c nOther hm_k u hn_k hT (Or.inr hT)
    (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
    (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k) hnM
    (meanInternal_maxwellian n_k hm_k u_k Λ_k hΘ_k)
  rw [numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k] at hm
  have hl_rot : (l : ℝ) * n_k * (T - rotTemp m_k (maxwellian d l n_k m_k u_k Λ_k Θ_k)) =
      (l : ℝ) * n_k * (T - Θ_k) := by
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · rw [rotTemp_maxwellian (Nat.pos_of_ne_zero hl) hn_k hm_k u_k hΛ_k (hΘ_k.resolve_left hl)]
  have hmul : (m_k / 2) * ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 *
      fpCollisionTerm c nOther m_k u T T n_k (maxwellian d l n_k m_k u_k Λ_k Θ_k) z =
      c * nOther * ((l : ℝ) * n_k * (T - Θ_k)) := by
    rw [← integral_const_mul,
      integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm),
      hm, hl_rot]
  rw [show ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 *
      fpCollisionTerm c nOther m_k u T T n_k (maxwellian d l n_k m_k u_k Λ_k Θ_k) z =
      (2 / m_k) * ((m_k / 2) * ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 *
        fpCollisionTerm c nOther m_k u T T n_k (maxwellian d l n_k m_k u_k Λ_k Θ_k) z) by
      field_simp [hm_k.ne'], hmul]
  ring

private lemma integrable_tempClosureIntra_weight {d l : ℕ} (c_kk Z_r : ℝ) {n_k m_k : ℝ}
    (hn_k : n_k ≠ 0) (hm_k : 0 < m_k) (u_k : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) {w : PhaseSpace d l → ℝ} (p q : ℕ)
    (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z : PhaseSpace d l ↦
      w z * tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hT_k := totalTemp_pos_of_vel (Nat.pos_of_ne_zero hd) hΛ_k hΘ_k
    simp_rw [tempClosureIntra_eq_fpCollisionTerm]
    exact integrable_fpCollisionTerm_weight (c_kk * n_k / Z_r) (((d : ℝ) + (l : ℝ)) / (d : ℝ))
      hm_k u_k hn_k hT_k (Or.inr hT_k) (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
      (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k) p q hp hq hw hbd

private lemma integrable_tempClosureInter_weight {d l : ℕ} (c_kj n_j : ℝ) {n_k m_k : ℝ}
    (hn_k : n_k ≠ 0) (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k Λ_kj Θ_kj : ℝ} (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k)
    (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) {w : PhaseSpace d l → ℝ} (p q : ℕ)
    (hp : p ≤ 2) (hq : q ≤ 2) (hw : Continuous w)
    (hbd : ∀ z : PhaseSpace d l, |w z| ≤ ‖z.1‖ ^ p * ‖z.2‖ ^ q) :
    Integrable (fun z : PhaseSpace d l ↦
      w z * tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z) := by
  simp_rw [tempClosureInter_eq_fpCollisionTerm]
  exact integrable_fpCollisionTerm_weight c_kj n_j hm_k u_kj hn_k hT_kj (Or.inr hT_kj)
    (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
    (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k) p q hp hq hw hbd

/-- Mass conservation for `tempClosureIntra`: `∫ tempClosureIntra = 0`. -/
theorem integral_tempClosureIntra_mass {d l : ℕ} (c_kk Z_r : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k : ℝ} (hΛ_k : 0 < Λ_k)
    (hΘ_k : l = 0 ∨ 0 < Θ_k) :
    ∫ z : PhaseSpace d l, tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hT_k := totalTemp_pos_of_vel (Nat.pos_of_ne_zero hd) hΛ_k hΘ_k
    simp_rw [tempClosureIntra_eq_fpCollisionTerm]
    exact integral_fpCollisionTerm_mass (c_kk * n_k / Z_r) (((d : ℝ) + (l : ℝ)) / (d : ℝ))
      hm_k u_k hn_k hT_k (Or.inr hT_k) (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
      (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)

/-- Momentum conservation for `tempClosureIntra`: `∫ tempClosureIntra • v = 0`. -/
theorem integral_tempClosureIntra_vel {d l : ℕ} (c_kk Z_r : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k : ℝ} (hΛ_k : 0 < Λ_k)
    (hΘ_k : l = 0 ∨ 0 < Θ_k) :
    ∫ z : PhaseSpace d l, tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z • z.1 = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hT_k := totalTemp_pos_of_vel (Nat.pos_of_ne_zero hd) hΛ_k hΘ_k
    have hnM : numberDensity (maxwellian d l n_k m_k u_k Λ_k Θ_k) ≠ 0 := by
      rwa [numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k]
    simp_rw [tempClosureIntra_eq_fpCollisionTerm]
    rw [integral_fpCollisionTerm_vel_centered (c_kk * n_k / Z_r) (((d : ℝ) + (l : ℝ)) / (d : ℝ))
        hm_k u_k hn_k hT_k (Or.inr hT_k) (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
        (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k) hnM,
      meanVelocity_maxwellian hn_k hm_k u_k hΛ_k hΘ_k, sub_self, smul_zero]

/-- Total energy conservation for `tempClosureIntra`:
`∫ (m_k / 2) (|v|² + |η|²) tempClosureIntra = 0` identically. -/
theorem integral_tempClosureIntra_energy {d l : ℕ} (c_kk Z_r : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k : ℝ} (hΛ_k : 0 < Λ_k)
    (hΘ_k : l = 0 ∨ 0 < Θ_k) :
    ∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · have hT_k := totalTemp_pos_of_vel (Nat.pos_of_ne_zero hd) hΛ_k hΘ_k
    have hnM : numberDensity (maxwellian d l n_k m_k u_k Λ_k Θ_k) ≠ 0 := by
      rwa [numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k]
    simp_rw [tempClosureIntra_eq_fpCollisionTerm]
    rw [integral_fpCollisionTerm_energy_centered (c_kk * n_k / Z_r)
        (((d : ℝ) + (l : ℝ)) / (d : ℝ)) hm_k u_k hn_k hT_k (Or.inr hT_k)
        (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
        (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k) hnM
        (meanInternal_maxwellian n_k hm_k u_k Λ_k hΘ_k),
      meanVelocity_maxwellian hn_k hm_k u_k hΛ_k hΘ_k, sub_self, inner_zero_right, mul_zero,
      zero_add, d_trans_add_l_rot_maxwellian hn_k hm_k u_k hΛ_k hΘ_k,
      show (d : ℝ) * totalTemp d l Λ_k Θ_k + (l : ℝ) * totalTemp d l Λ_k Θ_k =
        ((d : ℝ) + (l : ℝ)) * totalTemp d l Λ_k Θ_k from by ring,
      d_add_l_mul_totalTemp (by omega) Λ_k Θ_k, sub_self, mul_zero]

/-- Internal quadratic moment of `tempClosureIntra`:
`∫ |η|² tempClosureIntra = (2 * l / m_k) * (c_kk * n_k / Z_r) * n_k * (Λ_k - Θ_k)` when
`0 < d`. -/
theorem integral_tempClosureIntra_eta_norm_sq {d l : ℕ} (hd : 0 < d) (c_kk Z_r : ℝ)
    {n_k m_k : ℝ} (hn_k : n_k ≠ 0) (hm_k : 0 < m_k) (u_k : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k : ℝ} (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) :
    ∫ z : PhaseSpace d l, ‖z.2‖ ^ 2 * tempClosureIntra c_kk n_k Z_r m_k u_k Λ_k Θ_k z =
      (2 * (l : ℝ) / m_k) * (c_kk * n_k / Z_r) * n_k * (Λ_k - Θ_k) := by
  have hT_k := totalTemp_pos_of_vel hd hΛ_k hΘ_k
  simp_rw [tempClosureIntra_eq_fpCollisionTerm]
  rw [integral_eta_norm_sq_mul_fpCollisionTerm_maxwellian (c_kk * n_k / Z_r)
      (((d : ℝ) + (l : ℝ)) / (d : ℝ)) hn_k hm_k u_k u_k hΛ_k hΘ_k hT_k,
    show (2 * (l : ℝ) / m_k) * (c_kk * n_k / Z_r * (((d : ℝ) + (l : ℝ)) / (d : ℝ)) * n_k *
        (totalTemp d l Λ_k Θ_k - Θ_k)) = (2 * (l : ℝ) / m_k) * (c_kk * n_k / Z_r) * n_k *
        ((((d : ℝ) + (l : ℝ)) / (d : ℝ)) * (totalTemp d l Λ_k Θ_k - Θ_k)) from by ring,
    d_add_l_div_d_mul_totalTemp_sub (l := l) hd Λ_k Θ_k]

/-- Mass conservation for `tempClosureInter`: `∫ tempClosureInter = 0`. -/
theorem integral_tempClosureInter_mass {d l : ℕ} (c_kj n_j : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) :
    ∫ z : PhaseSpace d l, tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z = 0 := by
  simp_rw [tempClosureInter_eq_fpCollisionTerm]
  exact integral_fpCollisionTerm_mass c_kj n_j hm_k u_kj hn_k hT_kj (Or.inr hT_kj)
    (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
    (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)

/-- Momentum exchange for `tempClosureInter`:
`∫ tempClosureInter • v = (c_kj * n_j * n_k) • (u_kj - u_k)`. -/
theorem integral_tempClosureInter_vel {d l : ℕ} (c_kj n_j : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) :
    ∫ z : PhaseSpace d l,
        tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z • z.1 =
      (c_kj * n_j * n_k) • (u_kj - u_k) := by
  have hnM : numberDensity (maxwellian d l n_k m_k u_k Λ_k Θ_k) ≠ 0 := by
    rwa [numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k]
  simp_rw [tempClosureInter_eq_fpCollisionTerm]
  rw [integral_fpCollisionTerm_vel_centered c_kj n_j hm_k u_kj hn_k hT_kj (Or.inr hT_kj)
      (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
      (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k) hnM,
    numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k,
    meanVelocity_maxwellian hn_k hm_k u_k hΛ_k hΘ_k]

/-- Total energy exchange for `tempClosureInter`:
`∫ (m_k / 2)(|v|² + |η|²) tempClosureInter` equals
`c_kj * n_j * n_k * (m_k * ⟪u_k, u_kj - u_k⟫ + (d * Λ_kj + l * Θ_kj) - (d * Λ_k + l * Θ_k))`. -/
theorem integral_tempClosureInter_energy {d l : ℕ} (c_kj n_j : ℝ) {n_k m_k : ℝ} (hn_k : n_k ≠ 0)
    (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k Λ_kj Θ_kj : ℝ}
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) :
    ∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      c_kj * n_j * n_k * (m_k * ⟪u_k, u_kj - u_k⟫ + ((d : ℝ) * Λ_kj + (l : ℝ) * Θ_kj) -
        ((d : ℝ) * Λ_k + (l : ℝ) * Θ_k)) := by
  have hdl : 0 < d + l := by
    by_contra h
    have ⟨hd0, hl0⟩ : d = 0 ∧ l = 0 := by omega
    subst hd0 hl0; simp at hT_kj
  have hnM : numberDensity (maxwellian d l n_k m_k u_k Λ_k Θ_k) ≠ 0 := by
    rwa [numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k]
  simp_rw [tempClosureInter_eq_fpCollisionTerm]
  rw [integral_fpCollisionTerm_energy_centered c_kj n_j hm_k u_kj hn_k hT_kj (Or.inr hT_kj)
      (isVelFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k)
      (isEtaFPRegular_maxwellian n_k hm_k u_k hΛ_k hΘ_k) hnM
      (meanInternal_maxwellian n_k hm_k u_k Λ_k hΘ_k),
    numberDensity_maxwellian n_k hm_k u_k hΛ_k hΘ_k,
    meanVelocity_maxwellian hn_k hm_k u_k hΛ_k hΘ_k,
    d_trans_add_l_rot_maxwellian hn_k hm_k u_k hΛ_k hΘ_k,
    show (d : ℝ) * totalTemp d l Λ_kj Θ_kj + (l : ℝ) * totalTemp d l Λ_kj Θ_kj =
      ((d : ℝ) + (l : ℝ)) * totalTemp d l Λ_kj Θ_kj from by ring,
    d_add_l_mul_totalTemp hdl Λ_kj Θ_kj]

/-- Internal quadratic moment of `tempClosureInter`:
`∫ |η|² tempClosureInter = (2 * l / m_k) * c_kj * n_j * n_k * (T_kj - Θ_k)`. -/
theorem integral_tempClosureInter_eta_norm_sq {d l : ℕ} (c_kj n_j : ℝ) {n_k m_k : ℝ}
    (hn_k : n_k ≠ 0) (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k Λ_kj Θ_kj : ℝ} (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k)
    (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) :
    ∫ z : PhaseSpace d l,
        ‖z.2‖ ^ 2 * tempClosureInter c_kj n_j n_k m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      (2 * (l : ℝ) / m_k) * (c_kj * n_j * n_k * (totalTemp d l Λ_kj Θ_kj - Θ_k)) := by
  simp_rw [tempClosureInter_eq_fpCollisionTerm]
  exact integral_eta_norm_sq_mul_fpCollisionTerm_maxwellian c_kj n_j hn_k hm_k u_k u_kj hΛ_k
    hΘ_k hT_kj

/-- Exact internal-energy quadratic moment identity: multiplying `tempClosureRHS` by `|η|²`
and integrating yields `(2 * l / m_k) * ((c_kk * n_k / Z_r) * n_k * (Λ_k - Θ_k) +
c_kj * n_j * n_k * (T_kj - Θ_k))`. -/
theorem integral_eta_norm_sq_mul_tempClosureRHS {d l : ℕ} (hd : 0 < d) (c_kk c_kj Z_r n_j : ℝ)
    {n_k m_k : ℝ} (hn_k : n_k ≠ 0) (hm_k : 0 < m_k) (u_k u_kj : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k Λ_kj Θ_kj : ℝ} (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k)
    (hT_kj : 0 < totalTemp d l Λ_kj Θ_kj) :
    ∫ z : PhaseSpace d l,
        ‖z.2‖ ^ 2 * tempClosureRHS c_kk c_kj Z_r n_k n_j m_k u_k u_kj Λ_k Θ_k Λ_kj Θ_kj z =
      (2 * (l : ℝ) / m_k) * ((c_kk * n_k / Z_r) * n_k * (Λ_k - Θ_k) +
        c_kj * n_j * n_k * (totalTemp d l Λ_kj Θ_kj - Θ_k)) := by
  have hint1 := integrable_tempClosureIntra_weight c_kk Z_r hn_k hm_k u_k hΛ_k hΘ_k
    (w := fun z ↦ ‖z.2‖ ^ 2) 0 2 (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)
  have hint2 := integrable_tempClosureInter_weight c_kj n_j hn_k hm_k u_k u_kj hΛ_k hΘ_k hT_kj
    (w := fun z ↦ ‖z.2‖ ^ 2) 0 2 (by decide) (by decide) (by fun_prop) (fun _ ↦ by simp)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      rw [tempClosureRHS_apply, mul_add]), integral_add hint1 hint2,
    integral_tempClosureIntra_eta_norm_sq hd c_kk Z_r hn_k hm_k u_k hΛ_k hΘ_k,
    integral_tempClosureInter_eta_norm_sq c_kj n_j hn_k hm_k u_k u_kj hΛ_k hΘ_k hT_kj]
  ring

private lemma totalTemp_pos_of_pos_sum {d l : ℕ} (hdl : 0 < d + l) {Λ Θ : ℝ} (hΛ : 0 < Λ)
    (hΘ : l = 0 ∨ 0 < Θ) : 0 < totalTemp d l Λ Θ := by
  rcases eq_or_ne d 0 with rfl | hd
  · have hl : 0 < l := by omega
    have hΘpos : 0 < Θ := hΘ.resolve_left hl.ne'
    exact totalTemp_pos hdl hΛ.le hΘpos.le (Or.inr ⟨hΘpos, hl⟩)
  · exact totalTemp_pos_of_vel (Nat.pos_of_ne_zero hd) hΛ hΘ

/-- Mass-exchange consistency between the inter-species collision operator `fpCollisionTerm` and
the temperature-closure operator `tempClosureInter`: both integrate to `0`. -/
theorem consistency_mass_exchange {d l : ℕ} (hdl : 0 < d + l) (c_kj n_j : ℝ) {m_k : ℝ}
    (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k n_kj Λ_kj Θ_kj : ℝ}
    (hn_kj : n_kj ≠ 0) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) {f_k : PhaseSpace d l → ℝ}
    (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k) (hn_k : numberDensity f_k ≠ 0) :
    (∫ z : PhaseSpace d l, fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z = 0) ∧
      (∫ z : PhaseSpace d l,
          tempClosureInter c_kj n_j (numberDensity f_k) m_k (meanVelocity f_k) u_kj
            Λ_k Θ_k Λ_kj Θ_kj z = 0) :=
  ⟨integral_fpCollisionTerm_mass c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj hfv hfη,
   integral_tempClosureInter_mass c_kj n_j hn_k hm_k (meanVelocity f_k) u_kj hΛ_k hΘ_k
     (totalTemp_pos_of_pos_sum hdl hΛ_kj hΘ_kj)⟩

/-- Momentum-exchange consistency between the inter-species collision operator `fpCollisionTerm`
and the temperature-closure operator `tempClosureInter`: both equal
`c_kj * n_j * n_k • (u_kj - u_k)`. -/
theorem consistency_momentum_exchange {d l : ℕ} (hdl : 0 < d + l) (c_kj n_j : ℝ) {m_k : ℝ}
    (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k n_kj Λ_kj Θ_kj : ℝ}
    (hn_kj : n_kj ≠ 0) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) {f_k : PhaseSpace d l → ℝ}
    (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k) (hn_k : numberDensity f_k ≠ 0) :
    (∫ z : PhaseSpace d l, fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z • z.1 =
        (c_kj * n_j * numberDensity f_k) • (u_kj - meanVelocity f_k)) ∧
      (∫ z : PhaseSpace d l,
          tempClosureInter c_kj n_j (numberDensity f_k) m_k (meanVelocity f_k) u_kj
            Λ_k Θ_k Λ_kj Θ_kj z • z.1 =
        (c_kj * n_j * numberDensity f_k) • (u_kj - meanVelocity f_k)) :=
  ⟨integral_fpCollisionTerm_vel_centered c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj hfv hfη hn_k,
   integral_tempClosureInter_vel c_kj n_j hn_k hm_k (meanVelocity f_k) u_kj hΛ_k hΘ_k
     (totalTemp_pos_of_pos_sum hdl hΛ_kj hΘ_kj)⟩

/-- Total energy-exchange consistency between the inter-species collision operator `fpCollisionTerm`
and the temperature-closure operator `tempClosureInter` under internal-energy balance: both equal
`c_kj * n_j * n_k * (m_k * ⟪u_k, u_kj - u_k⟫ + (d Λ_kj + l Θ_kj) - (d Λ_k + l Θ_k))`. -/
theorem consistency_total_energy_exchange {d l : ℕ} (hdl : 0 < d + l) (c_kj n_j : ℝ) {m_k : ℝ}
    (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d)) {Λ_k Θ_k n_kj Λ_kj Θ_kj : ℝ}
    (hn_kj : n_kj ≠ 0) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) {f_k : PhaseSpace d l → ℝ}
    (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k) (hn_k : numberDensity f_k ≠ 0)
    (hη_k : meanInternal f_k = 0)
    (hbal : ((d : ℝ) / 2) * numberDensity f_k * Λ_k =
      ((d : ℝ) / 2) * numberDensity f_k * transTemp m_k f_k +
        ((l : ℝ) / 2) * numberDensity f_k * rotTemp m_k f_k -
        ((l : ℝ) / 2) * numberDensity f_k * Θ_k) :
    (∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionTerm c_kj n_j m_k u_kj Λ_kj Θ_kj n_kj f_k z =
      c_kj * n_j * numberDensity f_k * (m_k * ⟪meanVelocity f_k, u_kj - meanVelocity f_k⟫ +
        ((d : ℝ) * Λ_kj + (l : ℝ) * Θ_kj) - ((d : ℝ) * Λ_k + (l : ℝ) * Θ_k))) ∧
      (∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
          tempClosureInter c_kj n_j (numberDensity f_k) m_k (meanVelocity f_k) u_kj
            Λ_k Θ_k Λ_kj Θ_kj z =
        c_kj * n_j * numberDensity f_k * (m_k * ⟪meanVelocity f_k, u_kj - meanVelocity f_k⟫ +
          ((d : ℝ) * Λ_kj + (l : ℝ) * Θ_kj) - ((d : ℝ) * Λ_k + (l : ℝ) * Θ_k))) := by
  have h1 := integral_fpCollisionTerm_energy_centered c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj
    hfv hfη hn_k hη_k
  rw [← (internalEnergyBalance_iff hn_k).mp hbal] at h1
  exact ⟨h1, integral_tempClosureInter_energy c_kj n_j hn_k hm_k (meanVelocity f_k) u_kj
    hΛ_k hΘ_k (totalTemp_pos_of_pos_sum hdl hΛ_kj hΘ_kj)⟩

/-- Full right-hand-side momentum-exchange consistency between `fpCollisionRHS` and
`tempClosureRHS`. -/
theorem consistency_rhs_momentum_exchange {d l : ℕ} (hdl : 0 < d + l) (c_kk c_kj Z_r n_j : ℝ)
    {m_k : ℝ} (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k n_kj Λ_kj Θ_kj : ℝ} (hn_kj : n_kj ≠ 0) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) {f_k : PhaseSpace d l → ℝ}
    (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k) (hn_k : numberDensity f_k ≠ 0) :
    (∫ z : PhaseSpace d l,
        fpCollisionRHS c_kk c_kj (numberDensity f_k) n_j m_k (meanVelocity f_k) u_kj
          Λ_k Θ_k Λ_kj Θ_kj n_kj f_k z • z.1 =
        (c_kj * n_j * numberDensity f_k) • (u_kj - meanVelocity f_k)) ∧
      (∫ z : PhaseSpace d l,
        tempClosureRHS c_kk c_kj Z_r (numberDensity f_k) n_j m_k (meanVelocity f_k) u_kj
          Λ_k Θ_k Λ_kj Θ_kj z • z.1 =
        (c_kj * n_j * numberDensity f_k) • (u_kj - meanVelocity f_k)) := by
  have hT_kj := totalTemp_pos_of_pos_sum hdl hΛ_kj hΘ_kj
  have hcons := consistency_momentum_exchange hdl c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj hΛ_k hΘ_k
    hfv hfη hn_k
  constructor
  · rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        rw [fpCollisionRHS_apply, add_smul]),
      integral_add (integrable_fpCollisionTerm_vel c_kk (numberDensity f_k) hm_k
          (meanVelocity f_k) hn_k hΛ_k hΘ_k hfv hfη)
        (integrable_fpCollisionTerm_vel c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj hfv hfη),
      integral_fpCollisionTerm_vel_centered c_kk (numberDensity f_k) hm_k (meanVelocity f_k)
        hn_k hΛ_k hΘ_k hfv hfη hn_k, sub_self, smul_zero, zero_add, hcons.1]
  · have hint1 := integrable_smul_vel_of_norm_local
      ((integrable_tempClosureIntra_weight c_kk Z_r hn_k hm_k (meanVelocity f_k) hΛ_k hΘ_k
        (w := fun _ ↦ 1) 0 0 (by decide) (by decide) continuous_const
        (fun _ ↦ by simp)).congr (Filter.Eventually.of_forall fun _ ↦ one_mul _))
      (integrable_tempClosureIntra_weight c_kk Z_r hn_k hm_k (meanVelocity f_k) hΛ_k hΘ_k
        (w := fun z ↦ ‖z.1‖) 1 0 (by decide) (by decide) (by fun_prop)
        (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
    have hint2 := integrable_smul_vel_of_norm_local
      ((integrable_tempClosureInter_weight c_kj n_j hn_k hm_k (meanVelocity f_k) u_kj hΛ_k hΘ_k
        hT_kj (w := fun _ ↦ 1) 0 0 (by decide) (by decide) continuous_const
        (fun _ ↦ by simp)).congr (Filter.Eventually.of_forall fun _ ↦ one_mul _))
      (integrable_tempClosureInter_weight c_kj n_j hn_k hm_k (meanVelocity f_k) u_kj hΛ_k hΘ_k
        hT_kj (w := fun z ↦ ‖z.1‖) 1 0 (by decide) (by decide) (by fun_prop)
        (fun z ↦ by simp [abs_of_nonneg (norm_nonneg _)]))
    rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        rw [tempClosureRHS_apply, add_smul]), integral_add hint1 hint2,
      integral_tempClosureIntra_vel c_kk Z_r hn_k hm_k (meanVelocity f_k) hΛ_k hΘ_k, zero_add,
      hcons.2]

/-- Full right-hand-side total energy-exchange consistency between `fpCollisionRHS` and
`tempClosureRHS` under the macroscopic internal-energy balance relation. -/
theorem consistency_rhs_total_energy_exchange {d l : ℕ} (hdl : 0 < d + l)
    (c_kk c_kj Z_r n_j : ℝ) {m_k : ℝ} (hm_k : 0 < m_k) (u_kj : EuclideanSpace ℝ (Fin d))
    {Λ_k Θ_k n_kj Λ_kj Θ_kj : ℝ} (hn_kj : n_kj ≠ 0) (hΛ_kj : 0 < Λ_kj) (hΘ_kj : l = 0 ∨ 0 < Θ_kj)
    (hΛ_k : 0 < Λ_k) (hΘ_k : l = 0 ∨ 0 < Θ_k) {f_k : PhaseSpace d l → ℝ}
    (hfv : IsVelFPRegular f_k) (hfη : IsEtaFPRegular f_k) (hn_k : numberDensity f_k ≠ 0)
    (hη_k : meanInternal f_k = 0)
    (hbal : ((d : ℝ) / 2) * numberDensity f_k * Λ_k =
      ((d : ℝ) / 2) * numberDensity f_k * transTemp m_k f_k +
        ((l : ℝ) / 2) * numberDensity f_k * rotTemp m_k f_k -
        ((l : ℝ) / 2) * numberDensity f_k * Θ_k) :
    (∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        fpCollisionRHS c_kk c_kj (numberDensity f_k) n_j m_k (meanVelocity f_k) u_kj
          Λ_k Θ_k Λ_kj Θ_kj n_kj f_k z =
      c_kj * n_j * numberDensity f_k * (m_k * ⟪meanVelocity f_k, u_kj - meanVelocity f_k⟫ +
        ((d : ℝ) * Λ_kj + (l : ℝ) * Θ_kj) - ((d : ℝ) * Λ_k + (l : ℝ) * Θ_k))) ∧
      (∫ z : PhaseSpace d l, ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
          tempClosureRHS c_kk c_kj Z_r (numberDensity f_k) n_j m_k (meanVelocity f_k) u_kj
            Λ_k Θ_k Λ_kj Θ_kj z =
        c_kj * n_j * numberDensity f_k * (m_k * ⟪meanVelocity f_k, u_kj - meanVelocity f_k⟫ +
          ((d : ℝ) * Λ_kj + (l : ℝ) * Θ_kj) - ((d : ℝ) * Λ_k + (l : ℝ) * Θ_k))) := by
  have hT_kj := totalTemp_pos_of_pos_sum hdl hΛ_kj hΘ_kj
  have hintra :=
    integral_fpCollisionTerm_intra_conserves c_kk hm_k hΛ_k hΘ_k hfv hfη hn_k hη_k hbal
  have hcons := consistency_total_energy_exchange hdl c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj
    hΛ_k hΘ_k hfv hfη hn_k hη_k hbal
  constructor
  · rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        rw [fpCollisionRHS_apply, mul_add]),
      integral_add (integrable_fpCollisionTerm_energy c_kk (numberDensity f_k) hm_k
          (meanVelocity f_k) hn_k hΛ_k hΘ_k hfv hfη)
        (integrable_fpCollisionTerm_energy c_kj n_j hm_k u_kj hn_kj hΛ_kj hΘ_kj hfv hfη),
      hintra.2.2, zero_add, hcons.1]
  · have hint1 : Integrable (fun z : PhaseSpace d l ↦ ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        tempClosureIntra c_kk (numberDensity f_k) Z_r m_k (meanVelocity f_k) Λ_k Θ_k z) :=
      (((integrable_tempClosureIntra_weight c_kk Z_r hn_k hm_k (meanVelocity f_k)
          hΛ_k hΘ_k (w := fun z ↦ ‖z.1‖ ^ 2) 2 0 (by decide) (by decide) (by fun_prop)
          (fun _ ↦ by simp)).add
        (integrable_tempClosureIntra_weight c_kk Z_r hn_k hm_k (meanVelocity f_k) hΛ_k hΘ_k
          (w := fun z ↦ ‖z.2‖ ^ 2) 0 2 (by decide) (by decide) (by fun_prop)
          (fun _ ↦ by simp))).const_mul (m_k / 2)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    have hint2 : Integrable (fun z : PhaseSpace d l ↦ ((m_k / 2) * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) *
        tempClosureInter c_kj n_j (numberDensity f_k) m_k (meanVelocity f_k) u_kj
          Λ_k Θ_k Λ_kj Θ_kj z) :=
      (((integrable_tempClosureInter_weight c_kj n_j hn_k hm_k (meanVelocity f_k) u_kj
          hΛ_k hΘ_k hT_kj (w := fun z ↦ ‖z.1‖ ^ 2) 2 0 (by decide) (by decide) (by fun_prop)
          (fun _ ↦ by simp)).add
        (integrable_tempClosureInter_weight c_kj n_j hn_k hm_k (meanVelocity f_k) u_kj hΛ_k hΘ_k
          hT_kj (w := fun z ↦ ‖z.2‖ ^ 2) 0 2 (by decide) (by decide) (by fun_prop)
          (fun _ ↦ by simp))).const_mul (m_k / 2)).congr
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
    rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
        rw [tempClosureRHS_apply, mul_add]), integral_add hint1 hint2,
      integral_tempClosureIntra_energy c_kk Z_r hn_k hm_k (meanVelocity f_k) hΛ_k hΘ_k,
      zero_add, hcons.2]

end MomentIdentities

end Papers.arxiv_2501_04029

end
