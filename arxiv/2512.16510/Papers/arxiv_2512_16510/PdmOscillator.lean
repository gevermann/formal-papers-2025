module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne, "Rationally-extended
   radial harmonic oscillator in a position-dependent mass background", arXiv:2512.16510 (v1),
   https://arxiv.org/abs/2512.16510. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_16510.Defs

import PaperLib.Analysis.OrthogonalPolynomials.JacobiLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Point Canonical Transformation and Exact Solution of the PDM Radial Oscillator

Formalizes Section 2.1 of Christiane Quesne's *Rationally-extended radial harmonic oscillator in a
position-dependent mass background* (`arXiv:2512.16510v1`):

* Reduction of the general two-parameter von Roos kinetic energy operator (`ξ + η + ζ = -1`) to
  the Mustafa–Mazharimousavi ordering (`ξ = ζ = -1/4`, `η = -1/2`) and equivalence with the
  deformed radial harmonic oscillator `[π_r^2 + V(r; L, ω)] ψ = E ψ` for
  `m(α; r) = (1 + α r^2)^(-2)`.
* General point canonical transformation (PCT) theorem mapping `[π_r^2 + V(r)] ψ = E ψ` onto
  the constant-mass Schrödinger equation `(-d^2/du^2 + U(u)) φ = ε φ`.
* Explicit PCT `u(α; r) = arctan(√α r)` mapping the radial harmonic oscillator onto the
  Pöschl–Teller I potential (and Scarf I equivalence), yielding exact eigenvalues
  `E_n^{(α)}(L, ω)` and bound-state wavefunctions `ψ_n^{(α)}(r; L, ω)` in terms of Jacobi
  polynomials.
* Constant-mass asymptotic limits (`α → 0^+`) recovering the linearly-spaced spectrum
  `(2 n + L + 3 / 2) ω` and generalized Laguerre wavefunctions.

## Main declarations

* `Papers.arxiv_2512_16510.vonRoosOp_eq_mmOp`,
  `Papers.arxiv_2512_16510.mmOp_pdmMass_eq_deformedOscillatorOp`.
* `Papers.arxiv_2512_16510.pct_deformedOscillator_iff_schrodingerOp`,
  `Papers.arxiv_2512_16510.pctCoord_mem_Ioo`,
  `Papers.arxiv_2512_16510.pctInvCoord_pctCoord`,
  `Papers.arxiv_2512_16510.pctCoord_pctInvCoord`,
  `Papers.arxiv_2512_16510.radialOscPotential_eq_poschlTellerI`,
  `Papers.arxiv_2512_16510.scarfIPotential_eq_poschlTellerIPotential`.
* `Papers.arxiv_2512_16510.schrodingerOp_poschlTellerI_ptWavefunction`,
  `Papers.arxiv_2512_16510.pdmEigenvalue_eq_pct`,
  `Papers.arxiv_2512_16510.pdmWavefunction_eq_pct`,
  `Papers.arxiv_2512_16510.deformedOscillatorOp_pdmWavefunction`.
* `Papers.arxiv_2512_16510.tendsto_pdmEigenvalue_zero`,
  `Papers.arxiv_2512_16510.tendsto_deformingFn_rpow_zero`,
  `Papers.arxiv_2512_16510.tendsto_pdmJacobi_laguerre_zero`,
  `Papers.arxiv_2512_16510.tendsto_pdmWavefunction_div_norm_zero`.

## Source correspondence

* `RHO-PDM.tex` (`arXiv:2512.16510v1`, Section 2.1):
  - Eq. (2.3) (`vonRoosOp_eq_mmOp`), `\label{eq:def-SE}` (`mmOp_pdmMass_eq_deformedOscillatorOp`).
  - `\label{eq:CM-SE}`–`\label{eq:PCT3}` (`pct_deformedOscillator_iff_schrodingerOp`).
  - `\label{eq:u-r}` (`pctCoord_mem_Ioo`, `pctInvCoord_pctCoord`, `pctCoord_pctInvCoord`),
    `\label{eq:PT I}`–`\label{eq:c}` (`radialOscPotential_eq_poschlTellerI`,
    `scarfIPotential_eq_poschlTellerIPotential`).
  - `\label{eq:phi}`–`\label{eq:epsilon}` (`schrodingerOp_poschlTellerI_ptWavefunction`),
    `\label{eq:E}`–Eq. (2.20) (`pdmEigenvalue_eq_pct`, `pdmWavefunction_eq_pct`,
    `deformedOscillatorOp_pdmWavefunction`).
  - `\label{eq:SE}`–`\label{eq:limit-2}` (`tendsto_pdmEigenvalue_zero`,
    `tendsto_deformingFn_rpow_zero`, `tendsto_pdmJacobi_laguerre_zero`,
    `tendsto_pdmWavefunction_div_norm_zero`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2512_16510

/-! ### 1. Von Roos Reduction and Mustafa–Mazharimousavi Operator Equivalence -/

private lemma hasDerivAt_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt f (deriv f x) x :=
  (hf.differentiableAt (by norm_num)).hasDerivAt

private lemma hasDerivAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)).hasDerivAt

private lemma eventually_differentiableAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  (hf.eventually (by simp)).mono fun _ ht ↦ ht.differentiableAt (by norm_num)

private lemma rpow_chain_second_deriv {a b c r : ℝ} {m ψ : ℝ → ℝ}
    (hm : ContDiffAt ℝ 2 m r) (hψ : ContDiffAt ℝ 2 ψ r) (hmpos : 0 < m r)
    (habc : a + b + c = -1) :
    m r ^ a * deriv (fun s ↦ m s ^ b * deriv (fun t ↦ m t ^ c * ψ t) s) r =
      (m r)⁻¹ * deriv (deriv ψ) r +
        (b + 2 * c) * (deriv m r / m r ^ 2) * deriv ψ r +
        (c * deriv (deriv m) r / m r ^ 2 +
          c * (b + c - 1) * (deriv m r ^ 2 / m r ^ 3)) * ψ r := by
  have hm_ev : ∀ᶠ s in 𝓝 r, 0 < m s := hm.continuousAt.eventually (Ioi_mem_nhds hmpos)
  have h1_ev : deriv (fun t ↦ m t ^ c * ψ t) =ᶠ[𝓝 r]
      fun s ↦ c * m s ^ (c - 1) * deriv m s * ψ s + m s ^ c * deriv ψ s := by
    filter_upwards [eventually_differentiableAt_two hm, eventually_differentiableAt_two hψ,
      hm_ev] with s hms hψs hpos
    have hd := ((hms.hasDerivAt.rpow_const (p := c) (Or.inl hpos.ne')).fun_mul hψs.hasDerivAt).deriv
    exact hd.trans (by ring)
  have h2_ev : (fun s ↦ m s ^ b * deriv (fun t ↦ m t ^ c * ψ t) s) =ᶠ[𝓝 r]
      fun s ↦ c * m s ^ (b + c - 1) * deriv m s * ψ s + m s ^ (b + c) * deriv ψ s := by
    filter_upwards [h1_ev, hm_ev] with s hs hpos
    rw [hs, mul_add]
    congr 1
    · have hpow : m s ^ b * m s ^ (c - 1) = m s ^ (b + c - 1) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      linear_combination c * deriv m s * ψ s * hpow
    · have hpow : m s ^ b * m s ^ c = m s ^ (b + c) := (Real.rpow_add hpos b c).symm
      linear_combination deriv ψ s * hpow
  have hm1 := hasDerivAt_of_contDiffAt_two hm
  have hm2 := hasDerivAt_deriv_of_contDiffAt_two hm
  have hψ1 := hasDerivAt_of_contDiffAt_two hψ
  have hψ2 := hasDerivAt_deriv_of_contDiffAt_two hψ
  have ht1 : HasDerivAt (fun s ↦ c * m s ^ (b + c - 1) * deriv m s * ψ s)
      (c * ((b + c - 1) * m r ^ (b + c - 2) * deriv m r) * deriv m r * ψ r +
        c * m r ^ (b + c - 1) * deriv (deriv m) r * ψ r +
        c * m r ^ (b + c - 1) * deriv m r * deriv ψ r) r := by
    have hp := ((((hm1.rpow_const (p := b + c - 1) (Or.inl hmpos.ne')).const_mul c).fun_mul
      hm2).fun_mul hψ1)
    have hexp : b + c - 1 - 1 = b + c - 2 := by ring
    exact hp.congr_deriv (by rw [hexp]; ring)
  have ht2 : HasDerivAt (fun s ↦ m s ^ (b + c) * deriv ψ s)
      (((b + c) * m r ^ (b + c - 1) * deriv m r) * deriv ψ r +
        m r ^ (b + c) * deriv (deriv ψ) r) r :=
    ((hm1.rpow_const (p := b + c) (Or.inl hmpos.ne')).fun_mul hψ2).congr_deriv (by ring)
  rw [h2_ev.deriv_eq, (ht1.fun_add ht2).deriv]
  have hp1 : m r ^ a * m r ^ (b + c) = (m r)⁻¹ := by
    rw [← Real.rpow_add hmpos, show a + (b + c) = -1 by linarith, Real.rpow_neg_one]
  have hp2 : m r ^ a * m r ^ (b + c - 1) = (m r ^ 2)⁻¹ := by
    rw [← Real.rpow_add hmpos, show a + (b + c - 1) = -(2 : ℝ) by linarith,
      Real.rpow_neg hmpos.le, Real.rpow_two]
  have hp3 : m r ^ a * m r ^ (b + c - 2) = (m r ^ 3)⁻¹ := by
    rw [← Real.rpow_add hmpos, show a + (b + c - 2) = -(3 : ℝ) by linarith,
      Real.rpow_neg hmpos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  have h1 : m r ^ a * (m r ^ (b + c) * deriv (deriv ψ) r) = (m r)⁻¹ * deriv (deriv ψ) r := by
    linear_combination deriv (deriv ψ) r * hp1
  have h2 : m r ^ a * (c * m r ^ (b + c - 1) * deriv m r * deriv ψ r) =
      c * (deriv m r / m r ^ 2) * deriv ψ r := by
    rw [div_eq_mul_inv]; linear_combination c * deriv m r * deriv ψ r * hp2
  have h3 : m r ^ a * (((b + c) * m r ^ (b + c - 1) * deriv m r) * deriv ψ r) =
      (b + c) * (deriv m r / m r ^ 2) * deriv ψ r := by
    rw [div_eq_mul_inv]; linear_combination (b + c) * deriv m r * deriv ψ r * hp2
  have h4 : m r ^ a * (c * m r ^ (b + c - 1) * deriv (deriv m) r * ψ r) =
      (c * deriv (deriv m) r / m r ^ 2) * ψ r := by
    rw [div_eq_mul_inv]; linear_combination c * deriv (deriv m) r * ψ r * hp2
  have h5 : m r ^ a * (c * ((b + c - 1) * m r ^ (b + c - 2) * deriv m r) * deriv m r * ψ r) =
      (c * (b + c - 1) * (deriv m r ^ 2 / m r ^ 3)) * ψ r := by
    rw [div_eq_mul_inv]; linear_combination c * (b + c - 1) * deriv m r ^ 2 * ψ r * hp3
  simp only [mul_add]
  rw [h1, h2, h3, h4, h5]; ring

/-- **Von Roos to Mustafa–Mazharimousavi reduction** (Eq. (2.3)): for any `C^2` positive mass
profile `m` and ambiguity parameters `ξ + η + ζ = -1`, the symmetric von Roos Hamiltonian with
effective potential `vonRoosEffectivePotential ξ ζ m V` equals the Mustafa–Mazharimousavi
operator `mmOp m V`. -/
theorem vonRoosOp_eq_mmOp {ξ η ζ r : ℝ} {m V ψ : ℝ → ℝ}
    (hm : ContDiffAt ℝ 2 m r) (hψ : ContDiffAt ℝ 2 ψ r) (hmpos : 0 < m r)
    (hsum : ξ + η + ζ = -1) :
    vonRoosOp ξ η ζ m (vonRoosEffectivePotential ξ ζ m V) ψ r = mmOp m V ψ r := by
  rw [vonRoosOp_def, mmOp_def, vonRoosEffectivePotential_def]
  have h1 := rpow_chain_second_deriv hm hψ hmpos (a := ξ) (b := η) (c := ζ) hsum
  have h2 := rpow_chain_second_deriv hm hψ hmpos (a := ζ) (b := η) (c := ξ) (by linarith)
  have h3 := rpow_chain_second_deriv hm hψ hmpos (a := -(1 / 4 : ℝ)) (b := -(1 / 2 : ℝ))
    (c := -(1 / 4 : ℝ)) (by norm_num)
  rw [show η = -1 - ξ - ζ by linarith] at h1 h2 ⊢
  rw [h1, h2, h3]
  field_simp [hmpos.ne']; ring

/-- Equivalence of the Mustafa–Mazharimousavi Hamiltonian with `m(α; r) = (1 + α r^2)^(-2)` and
the deformed radial harmonic oscillator operator `deformedOscillatorOp α L ω`.
-/
theorem mmOp_pdmMass_eq_deformedOscillatorOp {α : ℝ} (hα : 0 < α) (L ω : ℝ) (ψ : ℝ → ℝ) (r : ℝ) :
    mmOp (pdmMass α) (radialOscPotential L ω) ψ r = deformedOscillatorOp α L ω ψ r := by
  have h1 : ∀ s, pdmMass α s ^ (-(1 / 4 : ℝ)) = Real.sqrt (deformingFn α s) := fun s ↦ by
    have hf : 0 < deformingFn α s := deformingFn_pos hα s
    rw [pdmMass_def, Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast ((deformingFn α s)⁻¹) 2, ← Real.rpow_mul (inv_nonneg.mpr hf.le),
      Real.inv_rpow hf.le, inv_inv, Real.sqrt_eq_rpow]
    congr 1; norm_num
  have h2 : ∀ s, pdmMass α s ^ (-(1 / 2 : ℝ)) = deformingFn α s := fun s ↦ by
    have hf : 0 < deformingFn α s := deformingFn_pos hα s
    rw [pdmMass_def, Real.rpow_neg (sq_nonneg _),
      ← Real.rpow_natCast ((deformingFn α s)⁻¹) 2, ← Real.rpow_mul (inv_nonneg.mpr hf.le),
      Real.inv_rpow hf.le, inv_inv]
    norm_num
  simp only [mmOp_def, deformedOscillatorOp_def, deformedKineticOp_def, h1, h2]

/-! ### 2. General Point Canonical Transformation and PT I Reduction -/

/-- **General Point Canonical Transformation (PCT) operator identity** (Eqs. `\label{eq:CM-SE}`–
`\label{eq:PCT3}`): under `u'(r) = a / f(r)` (`a ≠ 0`) and `ψ(r) = κ⁻¹ f(r)^(-1/2) φ(u(r))`
(`κ ≠ 0`), `[π_r^2 + V(r)] ψ(r) - E ψ(r) = (a^2 / (κ √f(r))) [(-d^2/du^2 + U(u)) φ(u) - ε φ(u)]`
whenever `V(r) = a^2 U(u(r)) + c` and `E = a^2 ε + c`. -/
theorem pct_deformedOscillator_iff_schrodingerOp {a c κ E ε r : ℝ}
    {f u V U φ ψ : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hu : ContDiffAt ℝ 2 u r) (hφ : ContDiffAt ℝ 2 φ (u r))
    (hfpos : 0 < f r) (ha : a ≠ 0) (hκ : κ ≠ 0)
    (huderiv : ∀ᶠ s in 𝓝 r, deriv u s = a / f s)
    (hwave : ∀ᶠ s in 𝓝 r, ψ s = κ⁻¹ * (Real.sqrt (f s))⁻¹ * φ (u s))
    (hpot : V r = a ^ 2 * U (u r) + c) (henergy : E = a ^ 2 * ε + c) :
    -(Real.sqrt (f r) *
        deriv (fun s ↦ f s * deriv (fun t ↦ Real.sqrt (f t) * ψ t) s) r) + V r * ψ r =
      E * ψ r ↔
      ODE.schrodingerOp U φ (u r) = ε * φ (u r) := by
  have hf_ev : ∀ᶠ s in 𝓝 r, 0 < f s := hf.continuousAt.eventually (Ioi_mem_nhds hfpos)
  have h1_ev : deriv (fun t ↦ Real.sqrt (f t) * ψ t) =ᶠ[𝓝 r]
      fun s ↦ κ⁻¹ * (a / f s) * deriv φ (u s) := by
    have hprod_ev : (fun t ↦ Real.sqrt (f t) * ψ t) =ᶠ[𝓝 r] fun t ↦ κ⁻¹ * φ (u t) := by
      filter_upwards [hwave, hf_ev] with t ht hpos
      rw [ht, ← mul_assoc, mul_left_comm (Real.sqrt (f t)),
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', mul_one]
    refine hprod_ev.deriv.trans ?_
    filter_upwards [eventually_differentiableAt_two hu,
      hu.continuousAt.eventually (eventually_differentiableAt_two hφ), huderiv] with s hus hφs hud
    have hcomp : HasDerivAt (fun t ↦ φ (u t)) (deriv φ (u s) * deriv u s) s :=
      hφs.hasDerivAt.comp s hus.hasDerivAt
    rw [(hcomp.const_mul κ⁻¹).deriv, hud]; ring
  have h2_ev : (fun s ↦ f s * deriv (fun t ↦ Real.sqrt (f t) * ψ t) s) =ᶠ[𝓝 r]
      fun s ↦ κ⁻¹ * a * deriv φ (u s) := by
    filter_upwards [h1_ev, hf_ev] with s hs hpos
    rw [hs]; field_simp [hpos.ne']
  have hu1 := hasDerivAt_of_contDiffAt_two hu
  have hφ2 := hasDerivAt_deriv_of_contDiffAt_two hφ
  have hcomp2 : HasDerivAt (fun s ↦ deriv φ (u s)) (deriv (deriv φ) (u r) * deriv u r) r :=
    hφ2.comp r hu1
  rw [h2_ev.deriv_eq, (hcomp2.const_mul (κ⁻¹ * a)).deriv, huderiv.self_of_nhds,
    hwave.self_of_nhds, hpot, henergy, ODE.schrodingerOp_def]
  have hLHS :
      -(Real.sqrt (f r) * (κ⁻¹ * a * (deriv (deriv φ) (u r) * (a / f r)))) +
          (a ^ 2 * U (u r) + c) * (κ⁻¹ * (Real.sqrt (f r))⁻¹ * φ (u r)) -
        (a ^ 2 * ε + c) * (κ⁻¹ * (Real.sqrt (f r))⁻¹ * φ (u r)) =
      (a ^ 2 * κ⁻¹ * (Real.sqrt (f r))⁻¹) *
        (-deriv (deriv φ) (u r) + U (u r) * φ (u r) - ε * φ (u r)) := by
    have hsq : Real.sqrt (f r) / f r = (Real.sqrt (f r))⁻¹ := by
      calc Real.sqrt (f r) / f r
          = Real.sqrt (f r) / (Real.sqrt (f r) * Real.sqrt (f r)) := by
              rw [Real.mul_self_sqrt hfpos.le]
        _ = (Real.sqrt (f r))⁻¹ := by
              rw [div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr hfpos).ne', one_div]
    calc -(Real.sqrt (f r) * (κ⁻¹ * a * (deriv (deriv φ) (u r) * (a / f r)))) +
            (a ^ 2 * U (u r) + c) * (κ⁻¹ * (Real.sqrt (f r))⁻¹ * φ (u r)) -
          (a ^ 2 * ε + c) * (κ⁻¹ * (Real.sqrt (f r))⁻¹ * φ (u r))
        = -(a ^ 2 * κ⁻¹ * (Real.sqrt (f r) / f r) * deriv (deriv φ) (u r)) +
            (a ^ 2 * κ⁻¹ * (Real.sqrt (f r))⁻¹) * (U (u r) * φ (u r) - ε * φ (u r)) := by ring
      _ = _ := by rw [hsq]; ring
  have hfac : a ^ 2 * κ⁻¹ * (Real.sqrt (f r))⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) (inv_ne_zero hκ))
      (inv_ne_zero (Real.sqrt_pos.mpr hfpos).ne')
  constructor
  · intro h
    have h0 : (a ^ 2 * κ⁻¹ * (Real.sqrt (f r))⁻¹) *
        (-deriv (deriv φ) (u r) + U (u r) * φ (u r) - ε * φ (u r)) = 0 := by linarith [hLHS]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac)
  · intro h
    have h0 : -deriv (deriv φ) (u r) + U (u r) * φ (u r) - ε * φ (u r) = 0 := sub_eq_zero.mpr h
    rw [h0, mul_zero] at hLHS
    exact sub_eq_zero.mp hLHS

/-- For `α > 0` and `r > 0`, `pctCoord α r = arctan(√α r)` lies in `(0, π/2)`. -/
theorem pctCoord_mem_Ioo {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    pctCoord α r ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [pctCoord_def]
  exact ⟨Real.arctan_pos.mpr (mul_pos (Real.sqrt_pos.mpr hα) hr), Real.arctan_lt_pi_div_two _⟩

/-- Left inverse `pctInvCoord α (pctCoord α r) = r` for `α > 0`. -/
theorem pctInvCoord_pctCoord {α : ℝ} (hα : 0 < α) (r : ℝ) :
    pctInvCoord α (pctCoord α r) = r := by
  rw [pctInvCoord_def, pctCoord_def, Real.tan_arctan]
  exact mul_div_cancel_left₀ r (Real.sqrt_pos.mpr hα).ne'

/-- Right inverse `pctCoord α (pctInvCoord α u) = u` for `α > 0` and `u ∈ (0, π/2)`. -/
theorem pctCoord_pctInvCoord {α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    pctCoord α (pctInvCoord α u) = u := by
  rw [pctCoord_def, pctInvCoord_def, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hα).ne']
  exact Real.arctan_tan (by linarith [hu.1, Real.pi_pos]) hu.2

/-- Trigonometric identities for `u = arctan(√α r)`: `sin u = √α r / √f(α; r)` and
`cos u = 1 / √f(α; r)`. -/
theorem sin_cos_pctCoord {α : ℝ} (hα : 0 < α) (r : ℝ) :
    Real.sin (pctCoord α r) = Real.sqrt α * r / Real.sqrt (deformingFn α r) ∧
      Real.cos (pctCoord α r) = 1 / Real.sqrt (deformingFn α r) := by
  have hsq : 1 + (Real.sqrt α * r) ^ 2 = deformingFn α r := by
    rw [deformingFn_def, mul_pow, Real.sq_sqrt hα.le]
  rw [pctCoord_def, Real.sin_arctan, Real.cos_arctan, hsq]; exact ⟨rfl, rfl⟩

/-- Double-angle cosine identity `cos(2 arctan(√α r)) = (1 - α r^2) / (1 + α r^2)`
(Eq. (2.20)). -/
theorem cos_two_mul_pctCoord {α : ℝ} (hα : 0 < α) (r : ℝ) :
    Real.cos (2 * pctCoord α r) = (1 - α * r ^ 2) / (1 + α * r ^ 2) := by
  obtain ⟨_, hcos⟩ := sin_cos_pctCoord hα r
  have hf := deformingFn_pos hα r
  rw [Real.cos_two_mul, hcos]
  have hsq : Real.sqrt (deformingFn α r) ^ 2 = deformingFn α r := Real.sq_sqrt hf.le
  field_simp [(Real.sqrt_pos.mpr hf).ne']
  rw [hsq, deformingFn_def]; ring

/-- Potential transformation under the PCT `u = arctan(√α r)`:
`V(r; L, ω) = α U_{PT I}(u; A, B) + c` (Eqs. (2.11)–`\label{eq:c}`). -/
theorem radialOscPotential_eq_poschlTellerI {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (L ω : ℝ) :
    radialOscPotential L ω r =
      α * poschlTellerIPotential (ptParamA L) (ptParamB α ω) (pctCoord α r) +
        ptEnergyShift α L ω := by
  obtain ⟨hsin, hcos⟩ := sin_cos_pctCoord hα r
  have hf := deformingFn_pos hα r
  have hA : ptParamA L * (ptParamA L - 1) = L * (L + 1) := by rw [ptParamA_def]; ring
  have hB : ptParamB α ω * (ptParamB α ω - 1) = ω ^ 2 / (4 * α ^ 2) := by
    rw [ptParamB_def]
    have hD : ptDelta α ω ^ 2 = ω ^ 2 + α ^ 2 := ptDelta_sq α ω
    calc (1 / 2 : ℝ) * (1 + ptDelta α ω / α) * ((1 / 2 : ℝ) * (1 + ptDelta α ω / α) - 1)
        = (ptDelta α ω ^ 2 - α ^ 2) / (4 * α ^ 2) := by field_simp [hα.ne']; ring
      _ = ω ^ 2 / (4 * α ^ 2) := by rw [hD]; ring
  rw [poschlTellerIPotential_def, hA, hB, hsin, hcos, ptEnergyShift_def, radialOscPotential_def]
  have hsq : Real.sqrt (deformingFn α r) ^ 2 = deformingFn α r := Real.sq_sqrt hf.le
  field_simp [(Real.sqrt_pos.mpr hf).ne', (Real.sqrt_pos.mpr hα).ne', hr.ne']
  rw [hsq, Real.sq_sqrt hα.le, deformingFn_def]; ring

/-- Equivalence between the Scarf I potential and the Pöschl–Teller I potential away from
the singularities `sin u = 0` and `cos u = 0` under `Ā = (A + B)/2`, `B̄ = (A - B)/2`,
`ū = 2 u - π/2` (Footnote 1; the factor `4` arises from `d^2/du^2 = 4 d^2/dū^2`). -/
theorem scarfIPotential_eq_poschlTellerIPotential (A B u : ℝ)
    (hs : Real.sin u ≠ 0) (hc : Real.cos u ≠ 0) :
    4 * scarfIPotential ((A + B) / 2) ((A - B) / 2) (2 * u - Real.pi / 2) =
      poschlTellerIPotential A B u := by
  rw [scarfIPotential_def, poschlTellerIPotential_def, Real.sin_sub_pi_div_two,
    Real.cos_sub_pi_div_two, Real.sin_two_mul, Real.cos_two_mul]
  have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
  field_simp [hs, hc]
  have hsc' : Real.sin u ^ 2 = 1 - Real.cos u ^ 2 := by linarith
  rw [hsc']
  ring

/-! ### 3. Exact PT I and PDM Radial Harmonic Oscillator Eigenfunctions -/

/-- Exact constant-mass Schrödinger eigenvalue equation for the Pöschl–Teller I bound-state
wavefunctions `ptWavefunction A B n` on `(0, π/2)` (`\label{eq:phi}`–`\label{eq:epsilon}`). -/
theorem schrodingerOp_poschlTellerI_ptWavefunction (A B : ℝ) (n : ℕ)
    {u : ℝ} (hu : u ∈ Set.Ioo 0 (Real.pi / 2)) :
    ODE.schrodingerOp (poschlTellerIPotential A B) (ptWavefunction A B n) u =
      ptEigenvalue A B n * ptWavefunction A B n u := by
  have hpot : poschlTellerIPotential A B = fun t ↦ Polynomial.jacobiPotential A B t + (A + B) ^ 2 :=
    funext (poschlTellerIPotential_eq_jacobiPotential_add A B)
  have hwave : ptWavefunction A B n = fun t ↦ ptNormConst A B n * Polynomial.jacobiWave A B n t :=
    funext (ptWavefunction_def A B n)
  rw [hpot, hwave, ODE.schrodingerOp_smul, ODE.schrodingerOp_def, add_mul, ← add_assoc,
    ← ODE.schrodingerOp_def, Polynomial.schrodingerOp_jacobiWave A B n hu,
    Polynomial.jacobiEnergy_def, ptEigenvalue_def]
  ring

/-- Algebraic relation `E_n^{(α)}(L, ω) = α ε_n(A, B) + c`. -/
theorem pdmEigenvalue_eq_pct {α : ℝ} (hα : α ≠ 0) (L ω : ℝ) (n : ℕ) :
    pdmEigenvalue α L ω n =
      α * ptEigenvalue (ptParamA L) (ptParamB α ω) n + ptEnergyShift α L ω := by
  rw [pdmEigenvalue_def, ptEigenvalue_def, ptParamA_def, ptParamB_def, ptEnergyShift_def]
  have hD : ptDelta α ω ^ 2 = ω ^ 2 + α ^ 2 := ptDelta_sq α ω
  calc α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
          4 * (α * (L + 3 / 2) + (1 / 2 : ℝ) * ptDelta α ω) * (n : ℝ) +
          4 * α * (n : ℝ) ^ 2
      = α * (L + 1 + (1 / 2 : ℝ) * (1 + ptDelta α ω / α) + 2 * (n : ℝ)) ^ 2 -
          α * L * (L + 1) - (ptDelta α ω ^ 2 - α ^ 2) / (4 * α) := by field_simp [hα]; ring
    _ = _ := by rw [hD]; ring

/-- Exact factorization `ψ_n^{(α)}(r; L, ω) = α^(1/4) f(α; r)^(-1/2) φ_n(u(α; r); A, B)`
(`\label{eq:psi-phi}`–Eq. (2.20)) for `α > 0`, `r > 0`, and `L + 3/2 > 0`. -/
theorem pdmWavefunction_eq_pct {α r L : ℝ} (hα : 0 < α) (hr : 0 < r) (hL : 0 < L + 3 / 2)
    (ω : ℝ) (n : ℕ) :
    pdmWavefunction α L ω n r =
      α ^ (1 / 4 : ℝ) * (Real.sqrt (deformingFn α r))⁻¹ *
        ptWavefunction (ptParamA L) (ptParamB α ω) n (pctCoord α r) := by
  have hf := deformingFn_pos hα r
  have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
  have hAB : ptParamA L + ptParamB α ω = L + 3 / 2 + ptDelta α ω / (2 * α) := by
    rw [ptParamA_def, ptParamB_def]; ring
  have hA1 : ptParamA L + (n : ℝ) + 1 / 2 = (n : ℝ) + L + 3 / 2 := by rw [ptParamA_def]; ring
  have hB1 : ptParamB α ω + (n : ℝ) + 1 / 2 = (n : ℝ) + 1 + ptDelta α ω / (2 * α) := by
    rw [ptParamB_def]; ring
  have hnorm :
      α ^ (1 / 4 : ℝ) * Real.sqrt α ^ (L + 1) * ptNormConst (ptParamA L) (ptParamB α ω) n =
        pdmNormConst α L ω n := by
    rw [ptNormConst_def, pdmNormConst_def, hAB, hA1, hB1]
    have hapow : α ^ (1 / 4 : ℝ) * Real.sqrt α ^ (L + 1) =
        Real.sqrt (α ^ (L + 3 / 2)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le, ← Real.rpow_add hα,
        ← Real.rpow_mul hα.le]
      congr 1; ring
    have hrad_nonneg : 0 ≤ 2 * (L + 3 / 2 + ptDelta α ω / (2 * α) + 2 * (n : ℝ)) *
        (n.factorial : ℝ) * Real.Gamma (L + 3 / 2 + ptDelta α ω / (2 * α) + (n : ℝ)) /
        (Real.Gamma ((n : ℝ) + L + 3 / 2) *
          Real.Gamma ((n : ℝ) + 1 + ptDelta α ω / (2 * α))) := by
      have hb : 0 < ptDelta α ω / (2 * α) := div_pos hD (by positivity)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
          (Nat.cast_nonneg _)) (Real.Gamma_pos_of_pos (by linarith)).le)
        (mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
          (Real.Gamma_pos_of_pos (by linarith)).le)
    rw [hapow, ← Real.sqrt_mul (Real.rpow_nonneg hα.le _) _]
    congr 1
    have hgam : L + 3 / 2 + ptDelta α ω / (2 * α) + (n : ℝ) =
        (n : ℝ) + L + 3 / 2 + ptDelta α ω / (2 * α) := by ring
    rw [hgam]
    ring
  obtain ⟨hsin, hcos⟩ := sin_cos_pctCoord hα r
  have htrig :
      (Real.sqrt (deformingFn α r))⁻¹ *
          (Real.sin (pctCoord α r) ^ ptParamA L * Real.cos (pctCoord α r) ^ ptParamB α ω) =
        Real.sqrt α ^ (L + 1) * r ^ (L + 1) *
          deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) := by
    rw [hsin, hcos, ptParamA_def, ptParamB_def,
      Real.div_rpow (mul_nonneg (Real.sqrt_nonneg α) hr.le) (Real.sqrt_nonneg _),
      Real.mul_rpow (Real.sqrt_nonneg α) hr.le, one_div, div_eq_mul_inv,
      Real.inv_rpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hf.le, ← Real.rpow_mul hf.le, ← Real.rpow_neg hf.le,
      ← Real.rpow_neg hf.le, ← Real.rpow_neg hf.le]
    have hexp : -(1 / 2 : ℝ) + -(1 / 2 * (L + 1)) +
        -(1 / 2 * ((1 / 2 : ℝ) * (1 + ptDelta α ω / α))) =
        -(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α)) := by ring
    calc deformingFn α r ^ (-(1 / 2 : ℝ)) *
            (Real.sqrt α ^ (L + 1) * r ^ (L + 1) *
              deformingFn α r ^ (-(1 / 2 * (L + 1))) *
              deformingFn α r ^ (-(1 / 2 * ((1 / 2 : ℝ) * (1 + ptDelta α ω / α)))))
        = Real.sqrt α ^ (L + 1) * r ^ (L + 1) *
            (deformingFn α r ^ (-(1 / 2 : ℝ)) * deformingFn α r ^ (-(1 / 2 * (L + 1))) *
              deformingFn α r ^ (-(1 / 2 * ((1 / 2 : ℝ) * (1 + ptDelta α ω / α))))) := by ring
      _ = Real.sqrt α ^ (L + 1) * r ^ (L + 1) *
            deformingFn α r ^ (-(1 / 2 : ℝ) + -(1 / 2 * (L + 1)) +
              -(1 / 2 * ((1 / 2 : ℝ) * (1 + ptDelta α ω / α)))) := by
          rw [← Real.rpow_add hf, ← Real.rpow_add hf]
      _ = _ := by rw [hexp]
  have h1 : α ^ (1 / 4 : ℝ) * (Real.sqrt (deformingFn α r))⁻¹ *
      (ptNormConst (ptParamA L) (ptParamB α ω) n *
        (Real.sin (pctCoord α r) ^ ptParamA L * Real.cos (pctCoord α r) ^ ptParamB α ω *
          (jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
            ((1 - α * r ^ 2) / (1 + α * r ^ 2)))) =
      (α ^ (1 / 4 : ℝ) * Real.sqrt α ^ (L + 1) * ptNormConst (ptParamA L) (ptParamB α ω) n) *
        r ^ (L + 1) *
        deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
        (jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)) := by
    calc α ^ (1 / 4 : ℝ) * (Real.sqrt (deformingFn α r))⁻¹ *
            (ptNormConst (ptParamA L) (ptParamB α ω) n *
              (Real.sin (pctCoord α r) ^ ptParamA L * Real.cos (pctCoord α r) ^ ptParamB α ω *
                (jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
                  ((1 - α * r ^ 2) / (1 + α * r ^ 2))))
        = (α ^ (1 / 4 : ℝ) * ptNormConst (ptParamA L) (ptParamB α ω) n) *
            ((Real.sqrt (deformingFn α r))⁻¹ *
              (Real.sin (pctCoord α r) ^ ptParamA L * Real.cos (pctCoord α r) ^ ptParamB α ω)) *
            (jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
              ((1 - α * r ^ 2) / (1 + α * r ^ 2)) := by ring
      _ = _ := by rw [htrig]; ring
  rw [pdmWavefunction_def, ptWavefunction_def, Polynomial.jacobiWave_def,
    Polynomial.jacobiGround_def, cos_two_mul_pctCoord hα r,
    show ptParamA L - 1 / 2 = L + 1 / 2 by rw [ptParamA_def]; ring,
    show ptParamB α ω - 1 / 2 = ptDelta α ω / (2 * α) by rw [ptParamB_def]; ring,
    h1, hnorm]

private lemma contDiffAt_poly_eval (p : ℝ[X]) (x : ℝ) :
    ContDiffAt ℝ 2 (fun t ↦ p.eval t) x := by
  have heq : (fun t ↦ p.eval t) =
      fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i := by
    ext t; exact Polynomial.eval_eq_sum_range t
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

/-- **Main Exact Solution Theorem (Section 2.1)**: for `α > 0`, `L > -3/2`, `ω : ℝ`, and `n : ℕ`,
`pdmWavefunction α L ω n` is an exact eigenfunction of the deformed radial harmonic oscillator
Hamiltonian `deformedOscillatorOp α L ω` on `(0, ∞)` with eigenvalue `pdmEigenvalue α L ω n`. -/
theorem deformedOscillatorOp_pdmWavefunction {α r L : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hL : 0 < L + 3 / 2) (ω : ℝ) (n : ℕ) :
    deformedOscillatorOp α L ω (pdmWavefunction α L ω n) r =
      pdmEigenvalue α L ω n * pdmWavefunction α L ω n r := by
  rw [deformedOscillatorOp_def, deformedKineticOp_def]
  have hf_cd : ContDiffAt ℝ 2 (deformingFn α) r :=
    (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.pow 2)))
  have hu_cd : ContDiffAt ℝ 2 (pctCoord α) r :=
    (Real.contDiff_arctan.contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id))
  have hφ_cd : ContDiffAt ℝ 2 (ptWavefunction (ptParamA L) (ptParamB α ω) n) (pctCoord α r) := by
    have hu := pctCoord_mem_Ioo hα hr
    have hsin : 0 < Real.sin (pctCoord α r) :=
      Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hcos : 0 < Real.cos (pctCoord α r) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have hpoly : ContDiffAt ℝ 2
        (fun t ↦ (jacobiPoly ℝ (ptParamA L - 1 / 2) (ptParamB α ω - 1 / 2) n).eval
          (Real.cos (2 * t))) (pctCoord α r) :=
      (contDiffAt_poly_eval _ _).comp _
        (Real.contDiff_cos.contDiffAt.comp _ (contDiffAt_const.mul contDiffAt_id))
    have hfn : ptWavefunction (ptParamA L) (ptParamB α ω) n =
        fun t ↦ ptNormConst (ptParamA L) (ptParamB α ω) n *
          (Real.sin t ^ ptParamA L * Real.cos t ^ ptParamB α ω *
            (jacobiPoly ℝ (ptParamA L - 1 / 2) (ptParamB α ω - 1 / 2) n).eval
              (Real.cos (2 * t))) := by
      ext t; simp only [ptWavefunction_def, Polynomial.jacobiWave_def, Polynomial.jacobiGround_def]
    rw [hfn]
    exact contDiffAt_const.mul
      (((Real.contDiff_sin.contDiffAt.rpow_const_of_ne hsin.ne').mul
        (Real.contDiff_cos.contDiffAt.rpow_const_of_ne hcos.ne')).mul hpoly)
  have huderiv : ∀ᶠ s in 𝓝 r, deriv (pctCoord α) s = Real.sqrt α / deformingFn α s := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    have hd : HasDerivAt (pctCoord α)
        (1 / (1 + (Real.sqrt α * s) ^ 2) * (Real.sqrt α * 1)) s :=
      (Real.hasDerivAt_arctan (Real.sqrt α * s)).comp s
        ((hasDerivAt_id s).const_mul (Real.sqrt α))
    rw [hd.deriv, deformingFn_def, mul_pow, Real.sq_sqrt hα.le]; ring
  have hwave : ∀ᶠ s in 𝓝 r, pdmWavefunction α L ω n s =
      (α ^ (-(1 / 4 : ℝ)))⁻¹ * (Real.sqrt (deformingFn α s))⁻¹ *
        ptWavefunction (ptParamA L) (ptParamB α ω) n (pctCoord α s) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    rw [pdmWavefunction_eq_pct hα hs hL ω n, Real.rpow_neg hα.le, inv_inv]
  have hpot : radialOscPotential L ω r =
      Real.sqrt α ^ 2 * poschlTellerIPotential (ptParamA L) (ptParamB α ω) (pctCoord α r) +
        ptEnergyShift α L ω := by
    rw [Real.sq_sqrt hα.le]; exact radialOscPotential_eq_poschlTellerI hα hr L ω
  have heig : pdmEigenvalue α L ω n =
      Real.sqrt α ^ 2 * ptEigenvalue (ptParamA L) (ptParamB α ω) n +
        ptEnergyShift α L ω := by
    rw [Real.sq_sqrt hα.le]; exact pdmEigenvalue_eq_pct hα.ne' L ω n
  rw [pct_deformedOscillator_iff_schrodingerOp hf_cd hu_cd hφ_cd (deformingFn_pos hα r)
    (Real.sqrt_pos.mpr hα).ne' (Real.rpow_pos_of_pos hα _).ne' huderiv hwave hpot heig]
  exact schrodingerOp_poschlTellerI_ptWavefunction _ _ n (pctCoord_mem_Ioo hα hr)

/-! ### 4. Constant-Mass Limit (`α → 0^+`) -/

private lemma tendsto_ptDelta_zero {ω : ℝ} (hω : 0 < ω) :
    Tendsto (fun α ↦ ptDelta α ω) (𝓝[>] 0) (𝓝 ω) := by
  have h0 : Tendsto (fun α : ℝ ↦ ω ^ 2 + α ^ 2) (𝓝[>] 0) (𝓝 (ω ^ 2)) := by
    have hc : Continuous (fun α : ℝ ↦ ω ^ 2 + α ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  simpa [Function.comp_def, ptDelta_def, Real.sqrt_sq hω.le] using
    (Real.continuous_sqrt.tendsto (ω ^ 2)).comp h0

/-- **Constant-mass spectrum limit** (Eq. (2.22)): for `ω > 0`,
`lim_{α → 0^+} E_n^{(α)}(L, ω) = (2 n + L + 3 / 2) ω = E_n^{(0)}(L, ω)`. -/
theorem tendsto_pdmEigenvalue_zero (L : ℝ) {ω : ℝ} (hω : 0 < ω) (n : ℕ) :
    Tendsto (fun α ↦ pdmEigenvalue α L ω n) (𝓝[>] 0) (𝓝 (constMassEigenvalue L ω n)) := by
  have hD := tendsto_ptDelta_zero hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simp only [pdmEigenvalue_def, constMassEigenvalue_def]
  have hlim : Tendsto (fun α : ℝ ↦
      α * (2 * L + 5 / 2) + (L + 3 / 2) * ptDelta α ω +
        4 * (α * (L + 3 / 2) + (1 / 2 : ℝ) * ptDelta α ω) * (n : ℝ) +
        4 * α * (n : ℝ) ^ 2) (𝓝[>] 0)
      (𝓝 (0 * (2 * L + 5 / 2) + (L + 3 / 2) * ω +
        4 * (0 * (L + 3 / 2) + (1 / 2 : ℝ) * ω) * (n : ℝ) +
        4 * 0 * (n : ℝ) ^ 2)) :=
    (((hid.mul_const (2 * L + 5 / 2)).add (hD.const_mul (L + 3 / 2))).add
      (((hid.mul_const (L + 3 / 2)).add (hD.const_mul (1 / 2 : ℝ))).const_mul 4 |>.mul_const
        (n : ℝ))).add ((hid.const_mul 4).mul_const ((n : ℝ) ^ 2))
  convert hlim using 2; ring

/-- **Gaussian envelope limit**: for `ω > 0` and `r : ℝ`,
`lim_{α → 0^+} f(α; r)^(-(1/2)(L + 5/2 + Δ/(2α))) = exp(-(1/4) ω r^2)`. -/
theorem tendsto_deformingFn_rpow_zero (L : ℝ) {ω : ℝ} (hω : 0 < ω) (r : ℝ) :
    Tendsto (fun α ↦ deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))))
      (𝓝[>] 0) (𝓝 (Real.exp (-(1 / 4 : ℝ) * ω * r ^ 2))) := by
  by_cases hr : r = 0
  · subst hr
    simp [deformingFn_def]
  have hlog_div : Tendsto (fun α : ℝ ↦ Real.log (1 + α * r ^ 2) / α) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
    have hder : HasDerivAt (fun α : ℝ ↦ Real.log (1 + α * r ^ 2)) (r ^ 2) 0 := by
      have hd1 : HasDerivAt (fun α : ℝ ↦ 1 + α * r ^ 2) (r ^ 2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r ^ 2)).const_add (1 : ℝ)
      have hd := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 * r ^ 2 ≠ 0)).comp (0 : ℝ) hd1
      exact hd.congr_deriv (by ring)
    have hslope := hder.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun _ h ↦ ne_of_gt h)
    refine hslope.congr fun α ↦ ?_
    simp [div_eq_inv_mul]
  have hlog0 : Tendsto (fun α : ℝ ↦ Real.log (1 + α * r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun α : ℝ ↦ 1 + α * r ^ 2) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have hcont : ContinuousAt (fun α : ℝ ↦ Real.log (1 + α * r ^ 2)) 0 :=
      ContinuousAt.comp (g := Real.log) (f := fun α : ℝ ↦ 1 + α * r ^ 2)
        (Real.continuousAt_log (by norm_num : (1 : ℝ) + 0 * r ^ 2 ≠ 0)) h1
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hD := tendsto_ptDelta_zero hω
  have hprod : Tendsto (fun α : ℝ ↦
      -(1 / 2 : ℝ) * ((L + 5 / 2) * Real.log (1 + α * r ^ 2) +
        (ptDelta α ω / 2) * (Real.log (1 + α * r ^ 2) / α)))
      (𝓝[>] 0) (𝓝 (-(1 / 4 : ℝ) * ω * r ^ 2)) := by
    have h1 : Tendsto (fun α : ℝ ↦
        -(1 / 2 : ℝ) * ((L + 5 / 2) * Real.log (1 + α * r ^ 2) +
          (ptDelta α ω / 2) * (Real.log (1 + α * r ^ 2) / α)))
        (𝓝[>] 0)
        (𝓝 (-(1 / 2 : ℝ) * ((L + 5 / 2) * 0 + (ω / 2) * r ^ 2))) :=
      (hlog0.const_mul (L + 5 / 2) |>.add ((hD.div_const 2).mul hlog_div)).const_mul (-(1 / 2 : ℝ))
    convert h1 using 2; ring
  refine ((Real.continuous_exp.tendsto _).comp hprod).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  have hf : 0 < deformingFn α r := deformingFn_pos hα r
  have hrpow : deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) =
      Real.exp (Real.log (deformingFn α r) *
        (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α)))) :=
    Real.rpow_def_of_pos hf _
  rw [hrpow, deformingFn_def]
  exact congrArg Real.exp (by dsimp only; field_simp [hα.ne'])

private lemma factorial_mul_ringChoose_eq_prod (x : ℝ) (j : ℕ) :
    (j.factorial : ℝ) * Ring.choose (x + j) j = ∏ i ∈ Finset.range j, (x + 1 + (i : ℝ)) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hpascal := Ring.choose_succ_succ (x + (k : ℝ)) k
    have hsmul : (((k + 1 : ℕ) : ℝ) * Ring.choose (x + (k : ℝ)) (k + 1)) =
        Ring.choose (x + (k : ℝ)) k * x := by
      have h0 := Ring.choose_smul_choose (x + (k : ℝ)) (Nat.le_succ k)
      have hsub : k.succ - k = 1 := by omega
      rw [Nat.choose_succ_self_right, nsmul_eq_mul, add_sub_cancel_right, hsub,
        Ring.choose_one_right] at h0
      exact h0
    rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih,
      Nat.cast_add, Nat.cast_one, ← add_assoc, hpascal, mul_add]
    calc (((k : ℝ) + 1) * (k.factorial : ℝ)) * Ring.choose (x + (k : ℝ)) k +
            (((k : ℝ) + 1) * (k.factorial : ℝ)) * Ring.choose (x + (k : ℝ)) (k + 1)
        = (k.factorial : ℝ) * (((k : ℝ) + 1) * Ring.choose (x + (k : ℝ)) k +
            (((k + 1 : ℕ) : ℝ) * Ring.choose (x + (k : ℝ)) (k + 1))) := by
          push_cast; ring
      _ = (k.factorial : ℝ) * (((k : ℝ) + 1) * Ring.choose (x + (k : ℝ)) k +
            Ring.choose (x + (k : ℝ)) k * x) := by rw [hsmul]
      _ = _ := by ring

private lemma tendsto_range_sum {ι : Type*} {l : Filter ι} (m : ℕ) {f : ℕ → ι → ℝ} {a : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range m, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun x ↦ ∑ j ∈ Finset.range m, f j x) l (𝓝 (∑ j ∈ Finset.range m, a j)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun j hj ↦ hf j (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).add
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))

private lemma tendsto_range_prod {ι : Type*} {l : Filter ι} (m : ℕ) {f : ℕ → ι → ℝ} {a : ℕ → ℝ}
    (hf : ∀ j ∈ Finset.range m, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun x ↦ ∏ j ∈ Finset.range m, f j x) l (𝓝 (∏ j ∈ Finset.range m, a j)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact (ih fun j hj ↦ hf j (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))).mul
      (hf k (Finset.mem_range.mpr (Nat.lt_succ_self k)))

/-- **Positive-parameter Szegő Jacobi-to-Laguerre limit along `β = Δ / (2 α)`**: for `ω > 0`,
`lim_{α → 0^+} P_n^{(γ, Δ/(2α))}((1 - α r^2)/(1 + α r^2)) = L_n^{(γ)}((1/2) ω r^2)`. -/
theorem tendsto_jacobiPoly_pos_param_zero (γ : ℝ) {ω : ℝ} (hω : 0 < ω) (r : ℝ) (n : ℕ) :
    Tendsto (fun α ↦
        (Polynomial.jacobiPoly ℝ γ (ptDelta α ω / (2 * α)) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ γ n).eval ((1 / 2 : ℝ) * ω * r ^ 2))) := by
  have hD := tendsto_ptDelta_zero hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Tendsto (fun α : ℝ ↦
          Ring.choose (γ + (n : ℝ)) (n - j) *
            Ring.choose ((n : ℝ) + γ + ptDelta α ω / (2 * α) + (j : ℝ)) j *
            (((1 - α * r ^ 2) / (1 + α * r ^ 2) - 1) / 2) ^ j)
        (𝓝[>] 0)
        (𝓝 ((-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
          ((1 / 2 : ℝ) * ω * r ^ 2) ^ j)) := by
    intro j _
    have hprod : Tendsto (fun α : ℝ ↦
        ∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) + ptDelta α ω / 2))
        (𝓝[>] 0) (𝓝 ((ω / 2) ^ j)) := by
      have hfac : ∀ i ∈ Finset.range j,
          Tendsto (fun α : ℝ ↦ α * ((n : ℝ) + γ + 1 + (i : ℝ)) + ptDelta α ω / 2)
            (𝓝[>] 0) (𝓝 (ω / 2)) := fun i _ ↦ by
        have h1 : Tendsto (fun α : ℝ ↦ α * ((n : ℝ) + γ + 1 + (i : ℝ)) + ptDelta α ω / 2)
            (𝓝[>] 0) (𝓝 (0 * ((n : ℝ) + γ + 1 + (i : ℝ)) + ω / 2)) :=
          (hid.mul_const ((n : ℝ) + γ + 1 + (i : ℝ))).add (hD.div_const 2)
        simpa using h1
      simpa only [Finset.prod_const, Finset.card_range] using tendsto_range_prod j hfac
    have hrat : Tendsto (fun α : ℝ ↦ (-r ^ 2 / (1 + α * r ^ 2)) ^ j)
        (𝓝[>] 0) (𝓝 ((-r ^ 2) ^ j)) := by
      have hbase : Tendsto (fun α : ℝ ↦ -r ^ 2 / (1 + α * r ^ 2)) (𝓝[>] 0) (𝓝 (-r ^ 2)) := by
        have h1 : Tendsto (fun α : ℝ ↦ -r ^ 2 / (1 + α * r ^ 2)) (𝓝[>] 0)
            (𝓝 (-r ^ 2 / (1 + 0 * r ^ 2))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add (hid.mul_const (r ^ 2))) (by norm_num)
        simpa using h1
      exact hbase.pow j
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hlim :=
      (hprod.mul hrat).const_mul (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ))
    have hval : Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
        ((ω / 2) ^ j * (-r ^ 2) ^ j) =
        (-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
          ((1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
      rw [neg_pow (r ^ 2) j]
      have hpow : (ω / 2) ^ j * (r ^ 2) ^ j = ((1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
        rw [← mul_pow]; congr 1; ring
      calc (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ)) *
              ((ω / 2) ^ j * ((-1 : ℝ) ^ j * (r ^ 2) ^ j))
          = (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ)) * (-1 : ℝ) ^ j *
              ((ω / 2) ^ j * (r ^ 2) ^ j) := by ring
        _ = _ := by rw [hpow]; ring
    rw [← hval]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
    have harg : ((1 - α * r ^ 2) / (1 + α * r ^ 2) - 1) / 2 =
        α * (-r ^ 2 / (1 + α * r ^ 2)) := by field_simp [hf]; ring
    rw [harg, mul_pow, div_mul_eq_mul_div, div_eq_iff hjfac]
    have hpoch := factorial_mul_ringChoose_eq_prod ((n : ℝ) + γ + ptDelta α ω / (2 * α)) j
    have haprod :
        α ^ j * ∏ i ∈ Finset.range j, ((n : ℝ) + γ + ptDelta α ω / (2 * α) + 1 + (i : ℝ)) =
          ∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) + ptDelta α ω / 2) := by
      have hpow_prod : α ^ j = ∏ _ ∈ Finset.range j, α := by simp
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hα.ne']; ring
    calc Ring.choose (γ + (n : ℝ)) (n - j) *
            ((∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) + ptDelta α ω / 2)) *
              (-r ^ 2 / (1 + α * r ^ 2)) ^ j)
        = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) + ptDelta α ω / 2)) := by
          ring
      _ = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (α ^ j * ∏ i ∈ Finset.range j,
              ((n : ℝ) + γ + ptDelta α ω / (2 * α) + 1 + (i : ℝ))) := by rw [← haprod]
      _ = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (α ^ j * ((j.factorial : ℝ) *
              Ring.choose ((n : ℝ) + γ + ptDelta α ω / (2 * α) + (j : ℝ)) j)) := by rw [hpoch]
      _ = _ := by ring
  have hsum := tendsto_range_sum (n + 1) hterm
  have hlim_eq :
      (Polynomial.genLaguerre ℝ γ n).eval ((1 / 2 : ℝ) * ω * r ^ 2) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
            ((1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
    rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hlim_eq]
  refine hsum.congr fun α ↦ ?_
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  congr 1; ring

/-- **Negative-parameter Szegő Jacobi-to-Laguerre limit along `β = -Δ / (2 α)`**
(Eqs. (3.24)–(3.28)): for `ω > 0`,
`lim_{α → 0^+} P_n^{(γ, -Δ/(2α))}((1 - α r^2)/(1 + α r^2)) = L_n^{(γ)}(-(1/2) ω r^2)`. -/
theorem tendsto_jacobiPoly_neg_param_zero (γ : ℝ) {ω : ℝ} (hω : 0 < ω) (r : ℝ) (n : ℕ) :
    Tendsto (fun α ↦
        (Polynomial.jacobiPoly ℝ γ (-ptDelta α ω / (2 * α)) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ γ n).eval (-(1 / 2 : ℝ) * ω * r ^ 2))) := by
  have hD := tendsto_ptDelta_zero hω
  have hid : Tendsto (fun α : ℝ ↦ α) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Tendsto (fun α : ℝ ↦
          Ring.choose (γ + (n : ℝ)) (n - j) *
            Ring.choose ((n : ℝ) + γ + -ptDelta α ω / (2 * α) + (j : ℝ)) j *
            (((1 - α * r ^ 2) / (1 + α * r ^ 2) - 1) / 2) ^ j)
        (𝓝[>] 0)
        (𝓝 ((-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
          (-(1 / 2 : ℝ) * ω * r ^ 2) ^ j)) := by
    intro j _
    have hprod : Tendsto (fun α : ℝ ↦
        ∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) - ptDelta α ω / 2))
        (𝓝[>] 0) (𝓝 ((-ω / 2) ^ j)) := by
      have hfac : ∀ i ∈ Finset.range j,
          Tendsto (fun α : ℝ ↦ α * ((n : ℝ) + γ + 1 + (i : ℝ)) - ptDelta α ω / 2)
            (𝓝[>] 0) (𝓝 (-ω / 2)) := fun i _ ↦ by
        have h1 : Tendsto (fun α : ℝ ↦ α * ((n : ℝ) + γ + 1 + (i : ℝ)) - ptDelta α ω / 2)
            (𝓝[>] 0) (𝓝 (0 * ((n : ℝ) + γ + 1 + (i : ℝ)) - ω / 2)) :=
          (hid.mul_const ((n : ℝ) + γ + 1 + (i : ℝ))).sub (hD.div_const 2)
        simpa [neg_div] using h1
      simpa only [Finset.prod_const, Finset.card_range] using tendsto_range_prod j hfac
    have hrat : Tendsto (fun α : ℝ ↦ (-r ^ 2 / (1 + α * r ^ 2)) ^ j)
        (𝓝[>] 0) (𝓝 ((-r ^ 2) ^ j)) := by
      have hbase : Tendsto (fun α : ℝ ↦ -r ^ 2 / (1 + α * r ^ 2)) (𝓝[>] 0) (𝓝 (-r ^ 2)) := by
        have h1 : Tendsto (fun α : ℝ ↦ -r ^ 2 / (1 + α * r ^ 2)) (𝓝[>] 0)
            (𝓝 (-r ^ 2 / (1 + 0 * r ^ 2))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.add (hid.mul_const (r ^ 2))) (by norm_num)
        simpa using h1
      exact hbase.pow j
    have hjfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hlim :=
      (hprod.mul hrat).const_mul (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ))
    have hval : Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
        ((-ω / 2) ^ j * (-r ^ 2) ^ j) =
        (-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
          (-(1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
      have hpow : (-ω / 2) ^ j * (-r ^ 2) ^ j = (-1 : ℝ) ^ j * (-(1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ)) * ((-ω / 2) ^ j * (-r ^ 2) ^ j)
          = (Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ)) *
              ((-1 : ℝ) ^ j * (-(1 / 2 : ℝ) * ω * r ^ 2) ^ j) := by rw [hpow]
        _ = _ := by ring
    rw [← hval]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hf : 1 + α * r ^ 2 ≠ 0 := (deformingFn_pos hα r).ne'
    have harg : ((1 - α * r ^ 2) / (1 + α * r ^ 2) - 1) / 2 =
        α * (-r ^ 2 / (1 + α * r ^ 2)) := by field_simp [hf]; ring
    rw [harg, mul_pow, div_mul_eq_mul_div, div_eq_iff hjfac]
    have hpoch := factorial_mul_ringChoose_eq_prod ((n : ℝ) + γ + -ptDelta α ω / (2 * α)) j
    have haprod :
        α ^ j * ∏ i ∈ Finset.range j, ((n : ℝ) + γ + -ptDelta α ω / (2 * α) + 1 + (i : ℝ)) =
          ∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) - ptDelta α ω / 2) := by
      have hpow_prod : α ^ j = ∏ _ ∈ Finset.range j, α := by simp
      rw [hpow_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hα.ne']; ring
    calc Ring.choose (γ + (n : ℝ)) (n - j) *
            ((∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) - ptDelta α ω / 2)) *
              (-r ^ 2 / (1 + α * r ^ 2)) ^ j)
        = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (∏ i ∈ Finset.range j, (α * ((n : ℝ) + γ + 1 + (i : ℝ)) - ptDelta α ω / 2)) := by
          ring
      _ = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (α ^ j * ∏ i ∈ Finset.range j,
              ((n : ℝ) + γ + -ptDelta α ω / (2 * α) + 1 + (i : ℝ))) := by rw [← haprod]
      _ = Ring.choose (γ + (n : ℝ)) (n - j) * (-r ^ 2 / (1 + α * r ^ 2)) ^ j *
            (α ^ j * ((j.factorial : ℝ) *
              Ring.choose ((n : ℝ) + γ + -ptDelta α ω / (2 * α) + (j : ℝ)) j)) := by rw [hpoch]
      _ = _ := by ring
  have hsum := tendsto_range_sum (n + 1) hterm
  have hlim_eq :
      (Polynomial.genLaguerre ℝ γ n).eval (-(1 / 2 : ℝ) * ω * r ^ 2) =
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ j * Ring.choose (γ + (n : ℝ)) (n - j) / (j.factorial : ℝ) *
            (-(1 / 2 : ℝ) * ω * r ^ 2) ^ j := by
    rw [Polynomial.genLaguerre_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hlim_eq]
  refine hsum.congr fun α ↦ ?_
  rw [Polynomial.jacobiPoly_eq_sum_sub_one, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  congr 1; ring

/-- **Jacobi-to-Laguerre limit for the PDM radial oscillator polynomials**:
for `ω > 0`, `lim_{α → 0^+} P_n^{(L + 1/2, Δ/(2α))}(t) = L_n^{(L + 1/2)}((1/2) ω r^2)`. -/
theorem tendsto_pdmJacobi_laguerre_zero (L : ℝ) {ω : ℝ} (hω : 0 < ω) (r : ℝ) (n : ℕ) :
    Tendsto (fun α ↦
        (Polynomial.jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0) (𝓝 ((Polynomial.genLaguerre ℝ (L + 1 / 2) n).eval ((1 / 2 : ℝ) * ω * r ^ 2))) :=
  tendsto_jacobiPoly_pos_param_zero (L + 1 / 2) hω r n

/-- **Constant-mass wavefunction convergence** (Eqs. (2.23)–`\label{eq:limit-2}`): for `ω > 0`
and `L + 3/2 > 0`, the normalized profile `ψ_n^{(α)}(r; L, ω) / 𝒩_{n, L, ω}^{(α)}` converges as
`α → 0^+` to `ψ_n^{(0)}(r; L, ω) / 𝒩_{n, L, ω}^{(0)}`. -/
theorem tendsto_pdmWavefunction_div_norm_zero {L ω : ℝ} (hL : 0 < L + 3 / 2) (hω : 0 < ω)
    (n : ℕ) (r : ℝ) :
    Tendsto (fun α ↦ pdmWavefunction α L ω n r / pdmNormConst α L ω n)
      (𝓝[>] 0) (𝓝 (constMassWavefunction L ω n r / constMassNormConst L ω n)) := by
  have henv := tendsto_deformingFn_rpow_zero L hω r
  have hpoly := tendsto_pdmJacobi_laguerre_zero L hω r n
  have hlim : Tendsto (fun α : ℝ ↦
      r ^ (L + 1) *
        deformingFn α r ^ (-(1 / 2 : ℝ) * (L + 5 / 2 + ptDelta α ω / (2 * α))) *
        (Polynomial.jacobiPoly ℝ (L + 1 / 2) (ptDelta α ω / (2 * α)) n).eval
          ((1 - α * r ^ 2) / (1 + α * r ^ 2)))
      (𝓝[>] 0)
      (𝓝 (r ^ (L + 1) * Real.exp (-(1 / 4 : ℝ) * ω * r ^ 2) *
        (Polynomial.genLaguerre ℝ (L + 1 / 2) n).eval ((1 / 2 : ℝ) * ω * r ^ 2))) := by
    exact (tendsto_const_nhds.mul henv).mul hpoly
  have hconst_nz : constMassNormConst L ω n ≠ 0 := by
    rw [constMassNormConst_def]
    refine mul_ne_zero (Real.rpow_pos_of_pos (half_pos hω) _).ne' (Real.sqrt_pos.mpr ?_).ne'
    exact div_pos (mul_pos two_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)))
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  refine (hlim.congr' ?_).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hD := ptDelta_pos_of_alpha_ne_zero hα.ne' ω
    have hpdm_nz : pdmNormConst α L ω n ≠ 0 := by
      rw [pdmNormConst_def]
      refine (Real.sqrt_pos.mpr ?_).ne'
      have hb : 0 < ptDelta α ω / (2 * α) := div_pos hD (by positivity)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      exact div_pos
        (mul_pos (mul_pos (mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos hα _))
          (Nat.cast_pos.mpr (Nat.factorial_pos n))) (by linarith))
          (Real.Gamma_pos_of_pos (by linarith)))
        (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    rw [pdmWavefunction_def, mul_assoc (pdmNormConst α L ω n), mul_assoc (pdmNormConst α L ω n),
      mul_div_cancel_left₀ _ hpdm_nz]
  · rw [constMassWavefunction_def, mul_assoc (constMassNormConst L ω n),
      mul_assoc (constMassNormConst L ω n), mul_div_cancel_left₀ _ hconst_nz]

end Papers.arxiv_2512_16510
