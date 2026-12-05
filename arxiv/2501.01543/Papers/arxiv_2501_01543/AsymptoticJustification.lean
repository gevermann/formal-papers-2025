module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Tro, Ian Grooms, Keith Julien,
   "Asymptotic approximations for convection onset with Ekman pumping at low wavenumbers",
   arXiv:2501.01543 (v1), https://arxiv.org/abs/2501.01543v1, DOI:
   https://doi.org/10.1017/jfm.2024.1207. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2501_01543.Formulation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unstable Wavenumber Bounds and Incompressible Navier–Stokes Asymptotic Justification

Formalizes Section 4 (Discussion and Conclusions: unstable wavenumber range comparison between
Ekman pumping and stress-free boundaries, Eqs. (4.1)–(4.2)) and the Appendix
(`\label{sec:appendix}`, asymptotic justification for Cases (iii) and (iv) directly from the
incompressible Navier–Stokes equations, Eqs. (A1)–(A10)) of Tro, Grooms, and Julien
(`arXiv:2501.01543v1`).

## Main declarations

* `Papers.arxiv_2501_01543.stressFree_unstable_wavenumber_bounds`: unstable horizontal wavenumber
  range `π ^ 2 / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)` above the `n = 1` stress-free marginal
  curve (Section 4, Eq. (4.2)).
* `Papers.arxiv_2501_01543.pumping_unstable_wavenumber_bounds`: unstable horizontal wavenumber
  range `24 * √2 * ε ^ (3 / 2) / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)` for Ekman pumping when
  `Ra_tilde > 2 * √2 / ε ^ (1 / 2)` (Section 4, Eq. (4.1)).
* `Papers.arxiv_2501_01543.pumping_lower_wavenumber_lt_stressFree`: strict widening of the
  low-wavenumber instability threshold `24 * √2 * ε ^ (3 / 2) / Ra_tilde < π ^ 2 / Ra_tilde` in
  the rapidly rotating regime `24 * √2 * ε ^ (3 / 2) < π ^ 2` (Section 4, lines 482–490).
* `Papers.arxiv_2501_01543.horizontalWavenumber`,
  `Papers.arxiv_2501_01543.anisotropicLaplacian`,
  `Papers.arxiv_2501_01543.IsINSENormalMode`,
  `Papers.arxiv_2501_01543.IsRescaledINSENormalMode`,
  `Papers.arxiv_2501_01543.isINSENormalMode_iff_rescaled`: linearized `s = 0` incompressible
  Navier–Stokes normal-mode equations (2.2) and exact rescaling equivalence to Eqs. (A2)–(A4)
  under Eq. (A1) for Cases (iii) and (iv).
* `Papers.arxiv_2501_01543.appendix_leading_order_streamfunction`,
  `Papers.arxiv_2501_01543.appendix_first_order_solvability`,
  `Papers.arxiv_2501_01543.IsAppendixAsymptoticHierarchy`,
  `Papers.arxiv_2501_01543.appendix_recovers_case3_ode`,
  `Papers.arxiv_2501_01543.appendix_recovers_case4_ode`: two-scale asymptotic expansion in
  `k_⊥ * ε ^ (3 / 2)` (Eqs. (A6)–(A10)) recovering the CQG Case (iii) and Case (iv) interior ODE
  systems (Eqs. (3.12a–c), (3.16a–c)) with geostrophic streamfunction `ψ_check₀ = p₀`.

## Source correspondence

* `main1223.tex`, Section 4 (lines 474–491): Eqs. (4.1)–(4.2).
* `main1223.tex`, Appendix (`\label{sec:appendix}`, lines 497–579):
  Eqs. (A1)–(A10).

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2501_01543

open Set

/-! ### Unstable Wavenumber Range Comparison (Section 4, Eqs. (4.1)–(4.2)) -/

/-- Above the `n = 1` stress-free marginal stability curve
`Ra_tilde ≥ stressFreeRa k_⊥ 1 = (k_⊥ ^ 6 + π ^ 2) / k_⊥ ^ 2` (Eq. (2.8)), the unstable
horizontal wavenumber squared satisfies `π ^ 2 / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)`
(Section 4, Eq. (4.2), lines 486–489). -/
theorem stressFree_unstable_wavenumber_bounds {k_perp Ra_tilde : ℝ}
    (hk : 0 < k_perp) (hRa : 0 < Ra_tilde)
    (h_above : stressFreeRa k_perp 1 ≤ Ra_tilde) :
    Real.pi ^ 2 / Ra_tilde ≤ k_perp ^ 2 ∧ k_perp ^ 2 ≤ Ra_tilde ^ ((1 : ℝ) / 2) := by
  rw [stressFreeRa_apply] at h_above
  have hk2_pos : 0 < k_perp ^ 2 := sq_pos_of_ne_zero hk.ne'
  have h_clear : k_perp ^ 6 + Real.pi ^ 2 ≤ Ra_tilde * k_perp ^ 2 := by
    have h1 := (div_le_iff₀ hk2_pos).mp h_above
    norm_num at h1
    linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hRa]
    have hk6_nonneg : 0 ≤ k_perp ^ 6 := by positivity
    linarith
  · have hpi2_nonneg : 0 ≤ Real.pi ^ 2 := sq_nonneg _
    have hk6_le : k_perp ^ 6 ≤ Ra_tilde * k_perp ^ 2 := by linarith
    have hk4_le : k_perp ^ 4 ≤ Ra_tilde := by
      have hmul : k_perp ^ 4 * k_perp ^ 2 ≤ Ra_tilde * k_perp ^ 2 := by
        linarith [show k_perp ^ 6 = k_perp ^ 4 * k_perp ^ 2 by ring]
      exact le_of_mul_le_mul_right hmul hk2_pos
    have hsq_le : (k_perp ^ 2) ^ (2 : ℝ) ≤ Ra_tilde := by
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      linarith [show (k_perp ^ 2) ^ 2 = k_perp ^ 4 by ring]
    calc k_perp ^ 2
        = ((k_perp ^ 2) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_mul (sq_nonneg k_perp)]
            norm_num
      _ ≤ Ra_tilde ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)

/-- Above the Case (iv) Ekman-pumping marginal stability curve
`Ra_tilde ≥ 24 * √2 * ε ^ (3 / 2) / k_⊥ ^ 2` (Eq. (3.18)) and below the short-wave cutoff
`k_⊥ ^ 4 ≤ Ra_tilde`, when `Ra_tilde > 2 * √2 / ε ^ (1 / 2)` (Eq. (3.11)), the unstable
horizontal wavenumber range is `24 * √2 * ε ^ (3 / 2) / Ra_tilde ≤ k_⊥ ^ 2 ≤ Ra_tilde ^ (1 / 2)`
(Section 4, Eq. (4.1), lines 482–485). -/
theorem pumping_unstable_wavenumber_bounds {ε k_perp Ra_tilde : ℝ}
    (hε : 0 < ε) (hk : 0 < k_perp)
    (hRa_gt : 2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) < Ra_tilde) :
    (24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / k_perp ^ 2 ≤ Ra_tilde ∧ k_perp ^ 4 ≤ Ra_tilde) ↔
      (24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / Ra_tilde ≤ k_perp ^ 2 ∧
        k_perp ^ 2 ≤ Ra_tilde ^ ((1 : ℝ) / 2)) := by
  have heps_pos : 0 < ε ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hRa_pos : 0 < Ra_tilde := lt_trans (div_pos (by positivity) heps_pos) hRa_gt
  have hk2_pos : 0 < k_perp ^ 2 := sq_pos_of_ne_zero hk.ne'
  refine and_congr ?_ ?_
  · rw [div_le_iff₀ hk2_pos, div_le_iff₀ hRa_pos, mul_comm Ra_tilde (k_perp ^ 2)]
  · constructor
    · intro hk4
      have hsq_le : (k_perp ^ 2) ^ (2 : ℝ) ≤ Ra_tilde := by
        rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        linarith [show (k_perp ^ 2) ^ 2 = k_perp ^ 4 by ring]
      calc k_perp ^ 2
          = ((k_perp ^ 2) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_mul (sq_nonneg k_perp)]
              norm_num
        _ ≤ Ra_tilde ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)
    · intro hk2
      have hpow := pow_le_pow_left₀ (sq_nonneg k_perp) hk2 2
      have hrhs : (Ra_tilde ^ ((1 : ℝ) / 2)) ^ 2 = Ra_tilde := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hRa_pos)]
        norm_num
      linarith [show (k_perp ^ 2) ^ 2 = k_perp ^ 4 by ring]

/-- Whenever `24 * √2 * ε ^ (3 / 2) < π ^ 2` (i.e. in the rapidly rotating regime `ε ≪ 1`),
the Ekman-pumping lower instability threshold `24 * √2 * ε ^ (3 / 2) / Ra_tilde` (Eq. (4.1)) is
strictly smaller than the stress-free threshold `π ^ 2 / Ra_tilde` (Eq. (4.2)), widening the
range of unstable low wavenumbers (Section 4, lines 482–490). -/
theorem pumping_lower_wavenumber_lt_stressFree {ε Ra_tilde : ℝ} :
    0 < ε → 0 < Ra_tilde →
    24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) < Real.pi ^ 2 →
    24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / Ra_tilde < Real.pi ^ 2 / Ra_tilde :=
  fun _ hRa h_coeff ↦ div_lt_div_of_pos_right h_coeff hRa

/-- Every horizontal wavenumber in the stress-free unstable interval
`[π ^ 2 / Ra_tilde, Ra_tilde ^ (1 / 2)]` (Eq. (4.2)) lies strictly inside the interior of the
Ekman-pumping unstable interval `(24 * √2 * ε ^ (3 / 2) / Ra_tilde, Ra_tilde ^ (1 / 2)]`
(Eq. (4.1)) when `24 * √2 * ε ^ (3 / 2) < π ^ 2` and `Ra_tilde > 2 * √2 / ε ^ (1 / 2)`
(Section 4, lines 482–490). -/
theorem stressFree_unstable_wavenumbers_subset_pumping {ε k_perp Ra_tilde : ℝ}
    (hε : 0 < ε) (hk : 0 < k_perp)
    (h_coeff : 24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) < Real.pi ^ 2)
    (hRa_gt : 2 * Real.sqrt 2 / ε ^ ((1 : ℝ) / 2) < Ra_tilde)
    (h_above : stressFreeRa k_perp 1 ≤ Ra_tilde) :
    24 * Real.sqrt 2 * ε ^ ((3 : ℝ) / 2) / Ra_tilde < k_perp ^ 2 ∧
      k_perp ^ 2 ≤ Ra_tilde ^ ((1 : ℝ) / 2) := by
  have heps_pos : 0 < ε ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hRa_pos : 0 < Ra_tilde := lt_trans (div_pos (by positivity) heps_pos) hRa_gt
  obtain ⟨hlow, hhigh⟩ := stressFree_unstable_wavenumber_bounds hk hRa_pos h_above
  exact ⟨lt_of_lt_of_le (pumping_lower_wavenumber_lt_stressFree hε hRa_pos h_coeff) hlow, hhigh⟩

/-! ### Rescaled Incompressible Navier–Stokes Normal-Mode System (Eqs. (2.2), (A1)–(A4)) -/

/-- Horizontal wavenumber magnitude `k_⊥ = √(kx ^ 2 + ky ^ 2)` for horizontal wavevector
`(kx, ky)` (Section 2, line 263). -/
noncomputable def horizontalWavenumber (kx ky : ℝ) : ℝ :=
  Real.sqrt (kx ^ 2 + ky ^ 2)

@[simp]
lemma horizontalWavenumber_apply (kx ky : ℝ) :
    horizontalWavenumber kx ky = Real.sqrt (kx ^ 2 + ky ^ 2) := rfl

/-- Squared horizontal wavenumber `(horizontalWavenumber kx ky) ^ 2 = kx ^ 2 + ky ^ 2`. -/
theorem horizontalWavenumber_sq (kx ky : ℝ) :
    (horizontalWavenumber kx ky) ^ 2 = kx ^ 2 + ky ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Positivity of `horizontalWavenumber kx ky` for a nonzero horizontal wavevector
`(kx, ky) ≠ (0, 0)`. -/
theorem horizontalWavenumber_pos {kx ky : ℝ} (hk : (kx, ky) ≠ (0, 0)) :
    0 < horizontalWavenumber kx ky := by
  rw [horizontalWavenumber_apply, Real.sqrt_pos]
  by_contra hle
  push Not at hle
  have hkx : kx = 0 := by nlinarith [sq_nonneg kx, sq_nonneg ky]
  have hky : ky = 0 := by nlinarith [sq_nonneg kx, sq_nonneg ky]
  exact hk (Prod.ext hkx hky)

/-- Nonvanishing of `horizontalWavenumber kx ky` for `(kx, ky) ≠ (0, 0)`. -/
theorem horizontalWavenumber_ne_zero {kx ky : ℝ} (hk : (kx, ky) ≠ (0, 0)) :
    horizontalWavenumber kx ky ≠ 0 :=
  (horizontalWavenumber_pos hk).ne'

/-- Anisotropic normal-mode Laplacian `Δ_⊥Z f Z = -k_⊥ ^ 2 * f Z + ε ^ 2 * deriv (deriv f) Z`
corresponding to `∇ ^ 2 = (∂_x, ∂_y, ε ∂_Z) ^ 2` acting on a normal mode with horizontal
wavenumber `k_⊥ = horizontalWavenumber kx ky` (Section 2, lines 256–263; Appendix, Eq. (A2)). -/
noncomputable def anisotropicLaplacian (kx ky ε : ℝ) (f : ℝ → ℝ) (Z : ℝ) : ℝ :=
  -(horizontalWavenumber kx ky) ^ 2 * f Z + ε ^ 2 * deriv (deriv f) Z

@[simp]
lemma anisotropicLaplacian_apply (kx ky ε : ℝ) (f : ℝ → ℝ) (Z : ℝ) :
    anisotropicLaplacian kx ky ε f Z =
      -(horizontalWavenumber kx ky) ^ 2 * f Z + ε ^ 2 * deriv (deriv f) Z := rfl

private lemma anisotropicLaplacian_const_mul (kx ky ε c : ℝ) {f : ℝ → ℝ}
    (hf1 : Differentiable ℝ f) (hf2 : Differentiable ℝ (deriv f)) (Z : ℝ) :
    anisotropicLaplacian kx ky ε (fun x ↦ c * f x) Z = c * anisotropicLaplacian kx ky ε f Z := by
  have hd1 : deriv (fun x ↦ c * f x) = fun x ↦ c * deriv f x :=
    funext fun x ↦ deriv_const_mul c (hf1 x)
  rw [anisotropicLaplacian_apply, anisotropicLaplacian_apply, hd1, deriv_const_mul c (hf2 Z)]
  ring

/-- Linearized marginal-stability (`s = 0`) incompressible Navier–Stokes normal-mode system
(Eqs. (2.2), (2.6)) for horizontal wavevector `(kx, ky)` in terms of the fluctuating temperature
(`θ_NSE = ε * θ` with conduction base state `Theta_bar = 0`, Section 2, line 256). When
`caseIV = false`, full anisotropic thermal diffusion `Δ_⊥Z θ` is retained; when `caseIV = true`
(`k_⊥ ^ 2 ≲ ε ^ 2`), horizontal thermal diffusion `-k_⊥ ^ 2 * θ` is neglected relative to
vertical thermal diffusion `ε ^ 2 * ∂_Z ^ 2 θ` as in Eq. (A3b) (Appendix, lines 504–525). -/
def IsINSENormalMode (caseIV : Bool) (ε σ kx ky Ra_tilde : ℝ)
    (u v w p θ : ℝ → ℝ) : Prop :=
  (∀ Z ∈ Ioo (0 : ℝ) 1, (1 / ε) * (-v Z + kx * p Z) = anisotropicLaplacian kx ky ε u Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, (1 / ε) * (u Z + ky * p Z) = anisotropicLaplacian kx ky ε v Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    deriv p Z = anisotropicLaplacian kx ky ε w Z + (Ra_tilde / σ) * θ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -w Z = (1 / σ) *
      (if caseIV then ε ^ 2 * deriv (deriv θ) Z else anisotropicLaplacian kx ky ε θ Z)) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1, kx * u Z + ky * v Z + ε * deriv w Z = 0)

/-- Rescaled incompressible Navier–Stokes normal-mode system for Cases (iii) (`caseIV = false`)
and (iv) (`caseIV = true`) obtained under Eq. (A1) (Appendix, Eqs. (A2)–(A4), lines 506–525). -/
def IsRescaledINSENormalMode (caseIV : Bool) (ε σ kx ky Ra_hat : ℝ)
    (u_check v_check w p_check θ_check : ℝ → ℝ) : Prop :=
  let k_perp := horizontalWavenumber kx ky
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -v_check Z + kx * p_check Z = ε * anisotropicLaplacian kx ky ε u_check Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    u_check Z + ky * p_check Z = ε * anisotropicLaplacian kx ky ε v_check Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    0 = k_perp * ε ^ ((3 : ℝ) / 2) *
      (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * anisotropicLaplacian kx ky ε w Z +
        (Ra_hat / σ) * θ_check Z - deriv p_check Z)) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    if caseIV then
      0 = k_perp * ε ^ ((3 : ℝ) / 2) * (w Z + (1 / σ) * deriv (deriv θ_check) Z)
    else
      0 = k_perp * ε ^ ((3 : ℝ) / 2) *
        (w Z + (1 / σ) * (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check) Z - θ_check Z))) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    kx * u_check Z + ky * v_check Z + k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) * deriv w Z = 0)

lemma isINSENormalMode_def (caseIV : Bool) (ε σ kx ky Ra_tilde : ℝ)
    (u v w p θ : ℝ → ℝ) :
    IsINSENormalMode caseIV ε σ kx ky Ra_tilde u v w p θ ↔
      (∀ Z ∈ Ioo (0 : ℝ) 1, (1 / ε) * (-v Z + kx * p Z) = anisotropicLaplacian kx ky ε u Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, (1 / ε) * (u Z + ky * p Z) = anisotropicLaplacian kx ky ε v Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        deriv p Z = anisotropicLaplacian kx ky ε w Z + (Ra_tilde / σ) * θ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -w Z = (1 / σ) *
          (if caseIV then ε ^ 2 * deriv (deriv θ) Z else anisotropicLaplacian kx ky ε θ Z)) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1, kx * u Z + ky * v Z + ε * deriv w Z = 0) :=
  Iff.rfl

lemma isRescaledINSENormalMode_def (caseIV : Bool) (ε σ kx ky Ra_hat : ℝ)
    (u_check v_check w p_check θ_check : ℝ → ℝ) :
    IsRescaledINSENormalMode caseIV ε σ kx ky Ra_hat u_check v_check w p_check θ_check ↔
      let k_perp := horizontalWavenumber kx ky
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -v_check Z + kx * p_check Z = ε * anisotropicLaplacian kx ky ε u_check Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        u_check Z + ky * p_check Z = ε * anisotropicLaplacian kx ky ε v_check Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        0 = k_perp * ε ^ ((3 : ℝ) / 2) *
          (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * anisotropicLaplacian kx ky ε w Z +
            (Ra_hat / σ) * θ_check Z - deriv p_check Z)) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        if caseIV then
          0 = k_perp * ε ^ ((3 : ℝ) / 2) * (w Z + (1 / σ) * deriv (deriv θ_check) Z)
        else
          0 = k_perp * ε ^ ((3 : ℝ) / 2) *
            (w Z + (1 / σ) * (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check) Z - θ_check Z))) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        kx * u_check Z + ky * v_check Z + k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) * deriv w Z = 0) :=
  Iff.rfl

/-- Exact equivalence between the linearized `s = 0` incompressible Navier–Stokes normal-mode
system (Eq. (2.2)) and the rescaled system (Eqs. (A2)–(A4)) under
`(u, v, p) = k_⊥ ^ (-2) * ε ^ (-1 / 2) * (u_check, v_check, p_check)` with
`(θ, Ra_tilde) = (k_⊥ ^ (-2) * θ_check, ε ^ (-1 / 2) * Ra_hat)` for Case (iii) (`caseIV = false`)
and `(θ, Ra_tilde) = (ε ^ (-2) * θ_check, ε ^ (3 / 2) * k_⊥ ^ (-2) * Ra_hat)` for Case (iv)
(`caseIV = true`) (Appendix, Eqs. (A1)–(A4), lines 500–525). -/
theorem isINSENormalMode_iff_rescaled (caseIV : Bool) {ε σ kx ky Ra_hat : ℝ}
    (hε : 0 < ε) (hk : (kx, ky) ≠ (0, 0))
    {u_check v_check w p_check θ_check : ℝ → ℝ}
    (hu1 : Differentiable ℝ u_check) (hu2 : Differentiable ℝ (deriv u_check))
    (hv1 : Differentiable ℝ v_check) (hv2 : Differentiable ℝ (deriv v_check))
    (hp1 : Differentiable ℝ p_check)
    (hθ1 : Differentiable ℝ θ_check) (hθ2 : Differentiable ℝ (deriv θ_check)) :
    let k_perp := horizontalWavenumber kx ky
    let c_uvp := k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
    let c_θ := if caseIV then ε ^ (-2 : ℤ) else k_perp ^ (-2 : ℤ)
    let Ra_tilde :=
      if caseIV then ε ^ ((3 : ℝ) / 2) * k_perp ^ (-2 : ℤ) * Ra_hat
      else ε ^ (-(1 : ℝ) / 2) * Ra_hat
    IsINSENormalMode caseIV ε σ kx ky Ra_tilde
      (fun Z ↦ c_uvp * u_check Z) (fun Z ↦ c_uvp * v_check Z) w
      (fun Z ↦ c_uvp * p_check Z) (fun Z ↦ c_θ * θ_check Z) ↔
      IsRescaledINSENormalMode caseIV ε σ kx ky Ra_hat
        u_check v_check w p_check θ_check := by
  dsimp only
  set k_perp := horizontalWavenumber kx ky
  set c_uvp := k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2)
  set c_θ := if caseIV then ε ^ (-2 : ℤ) else k_perp ^ (-2 : ℤ)
  set Ra_tilde :=
    if caseIV then ε ^ ((3 : ℝ) / 2) * k_perp ^ (-2 : ℤ) * Ra_hat
    else ε ^ (-(1 : ℝ) / 2) * Ra_hat
  have hk_pos : 0 < k_perp := horizontalWavenumber_pos hk
  have hk_ne : k_perp ≠ 0 := hk_pos.ne'
  have hk2_ne : k_perp ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
  have heps_ne : ε ≠ 0 := hε.ne'
  have heps_half_pos : 0 < ε ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have heps_half_ne : ε ^ ((1 : ℝ) / 2) ≠ 0 := heps_half_pos.ne'
  have heps_nhalf_ne : ε ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have heps_32_ne : ε ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hc_uvp_ne : c_uvp ≠ 0 := mul_ne_zero (zpow_ne_zero (-2) hk_ne) heps_nhalf_ne
  have hk_eps_32_ne : k_perp * ε ^ ((3 : ℝ) / 2) ≠ 0 := mul_ne_zero hk_ne heps_32_ne
  have hk2_eps_half_ne : k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) ≠ 0 := mul_ne_zero hk2_ne heps_half_ne
  have hk2_neg2 : k_perp ^ 2 * k_perp ^ (-2 : ℤ) = 1 := by
    rw [show k_perp ^ (-2 : ℤ) = (k_perp ^ 2)⁻¹ by norm_cast]
    exact mul_inv_cancel₀ hk2_ne
  have heps_32_eq : ε ^ ((3 : ℝ) / 2) = ε ^ ((1 : ℝ) / 2) * ε := by
    calc ε ^ ((3 : ℝ) / 2)
        = ε ^ ((1 : ℝ) / 2 + 1) := by norm_num
      _ = ε ^ ((1 : ℝ) / 2) * ε ^ (1 : ℝ) := Real.rpow_add hε _ _
      _ = ε ^ ((1 : ℝ) / 2) * ε := by rw [Real.rpow_one]
  have heps_32_neg2 : ε ^ ((3 : ℝ) / 2) * ε ^ (-2 : ℤ) = ε ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_intCast ε (-2), ← Real.rpow_add hε]
    norm_num
  have heps_2_neg2 : ε ^ 2 * ε ^ (-2 : ℤ) = 1 := by
    rw [show ε ^ (-2 : ℤ) = (ε ^ 2)⁻¹ by norm_cast]
    exact mul_inv_cancel₀ (pow_ne_zero 2 heps_ne)
  have hdp : ∀ Z : ℝ, deriv (fun x ↦ c_uvp * p_check x) Z = c_uvp * deriv p_check Z :=
    fun Z ↦ deriv_const_mul c_uvp (hp1 Z)
  have hd2θ : ∀ Z : ℝ,
      deriv (deriv (fun x ↦ c_θ * θ_check x)) Z = c_θ * deriv (deriv θ_check) Z := by
    intro Z
    have hd1 : deriv (fun x ↦ c_θ * θ_check x) = fun x ↦ c_θ * deriv θ_check x :=
      funext fun x ↦ deriv_const_mul c_θ (hθ1 x)
    rw [hd1, deriv_const_mul c_θ (hθ2 Z)]
  have hbuoy_coeff : (Ra_tilde / σ) * c_θ = c_uvp * (Ra_hat / σ) := by
    cases caseIV
    · simp only [Ra_tilde, c_θ, Bool.false_eq_true, ↓reduceIte, c_uvp]
      ring
    · simp only [Ra_tilde, c_θ, ↓reduceIte, c_uvp]
      calc (ε ^ ((3 : ℝ) / 2) * k_perp ^ (-2 : ℤ) * Ra_hat / σ) * (ε ^ (-2 : ℤ))
          = k_perp ^ (-2 : ℤ) * (ε ^ ((3 : ℝ) / 2) * ε ^ (-2 : ℤ)) * (Ra_hat / σ) := by ring
        _ = k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * (Ra_hat / σ) := by rw [heps_32_neg2]
  rw [isINSENormalMode_def, isRescaledINSENormalMode_def]
  dsimp only
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · refine forall₂_congr fun Z _ ↦ ?_
    rw [anisotropicLaplacian_const_mul kx ky ε c_uvp hu1 hu2 Z]
    have hlhs : (1 / ε) * (-(c_uvp * v_check Z) + kx * (c_uvp * p_check Z)) =
        c_uvp * ((1 / ε) * (-v_check Z + kx * p_check Z)) := by ring
    rw [hlhs, mul_right_inj' hc_uvp_ne, one_div, inv_mul_eq_iff_eq_mul₀ heps_ne]
  · refine forall₂_congr fun Z _ ↦ ?_
    rw [anisotropicLaplacian_const_mul kx ky ε c_uvp hv1 hv2 Z]
    have hlhs : (1 / ε) * (c_uvp * u_check Z + ky * (c_uvp * p_check Z)) =
        c_uvp * ((1 / ε) * (u_check Z + ky * p_check Z)) := by ring
    rw [hlhs, mul_right_inj' hc_uvp_ne, one_div, inv_mul_eq_iff_eq_mul₀ heps_ne]
  · refine forall₂_congr fun Z _ ↦ ?_
    rw [hdp Z]
    have hbuoy : (Ra_tilde / σ) * (c_θ * θ_check Z) = c_uvp * ((Ra_hat / σ) * θ_check Z) := by
      rw [← mul_assoc, hbuoy_coeff]
      ring
    rw [hbuoy]
    have hw_scale : anisotropicLaplacian kx ky ε w Z =
        c_uvp * (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * anisotropicLaplacian kx ky ε w Z) := by
      dsimp only [c_uvp]
      calc anisotropicLaplacian kx ky ε w Z
          = (k_perp ^ 2 * k_perp ^ (-2 : ℤ)) *
              (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) *
              anisotropicLaplacian kx ky ε w Z := by
                rw [hk2_neg2, ← Real.rpow_add hε]
                norm_num
        _ = k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) *
              (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * anisotropicLaplacian kx ky ε w Z) := by ring
    constructor
    · intro h3
      have hsub : c_uvp * (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * anisotropicLaplacian kx ky ε w Z +
          (Ra_hat / σ) * θ_check Z - deriv p_check Z) = 0 := by
        linarith [hw_scale]
      have hzero := (mul_eq_zero.mp hsub).resolve_left hc_uvp_ne
      rw [hzero, mul_zero]
    · intro h3
      have hzero := (mul_eq_zero.mp h3.symm).resolve_left hk_eps_32_ne
      have hmul : c_uvp * (k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) * anisotropicLaplacian kx ky ε w Z +
          (Ra_hat / σ) * θ_check Z - deriv p_check Z) = 0 := by
        rw [hzero, mul_zero]
      linarith [hw_scale]
  · refine forall₂_congr fun Z _ ↦ ?_
    cases caseIV
    · simp only [Bool.false_eq_true, ↓reduceIte, anisotropicLaplacian_apply]
      rw [hd2θ Z]
      dsimp only [c_θ]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrhs : (1 / σ) * (-k_perp ^ 2 * (k_perp ^ (-2 : ℤ) * θ_check Z) +
          ε ^ 2 * (k_perp ^ (-2 : ℤ) * deriv (deriv θ_check) Z)) =
          (1 / σ) * (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check) Z - θ_check Z) := by
        have hk_cancel : -k_perp ^ 2 * (k_perp ^ (-2 : ℤ) * θ_check Z) = -θ_check Z := by
          calc -k_perp ^ 2 * (k_perp ^ (-2 : ℤ) * θ_check Z)
              = -(k_perp ^ 2 * k_perp ^ (-2 : ℤ)) * θ_check Z := by ring
            _ = -θ_check Z := by rw [hk2_neg2]; ring
        rw [hk_cancel]
        ring
      rw [hrhs]
      constructor
      · intro h4
        have hsum : w Z + (1 / σ) *
            (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check) Z - θ_check Z) = 0 := by
          linarith
        rw [hsum, mul_zero]
      · intro h4
        have hsum := (mul_eq_zero.mp h4.symm).resolve_left hk_eps_32_ne
        linarith
    · simp only [↓reduceIte]
      rw [hd2θ Z]
      dsimp only [c_θ]
      simp only [↓reduceIte]
      have hrhs : (1 / σ) * (ε ^ 2 * (ε ^ (-2 : ℤ) * deriv (deriv θ_check) Z)) =
          (1 / σ) * deriv (deriv θ_check) Z := by
        calc (1 / σ) * (ε ^ 2 * (ε ^ (-2 : ℤ) * deriv (deriv θ_check) Z))
            = (1 / σ) * ((ε ^ 2 * ε ^ (-2 : ℤ)) * deriv (deriv θ_check) Z) := by ring
          _ = (1 / σ) * deriv (deriv θ_check) Z := by rw [heps_2_neg2, one_mul]
      rw [hrhs]
      constructor
      · intro h4
        have hsum : w Z + (1 / σ) * deriv (deriv θ_check) Z = 0 := by linarith
        rw [hsum, mul_zero]
      · intro h4
        have hsum := (mul_eq_zero.mp h4.symm).resolve_left hk_eps_32_ne
        linarith
  · refine forall₂_congr fun Z _ ↦ ?_
    have hscale : kx * u_check Z + ky * v_check Z + k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) * deriv w Z =
        k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) *
          (kx * (c_uvp * u_check Z) + ky * (c_uvp * v_check Z) + ε * deriv w Z) := by
      dsimp only [c_uvp]
      calc kx * u_check Z + ky * v_check Z + k_perp ^ 2 * ε ^ ((3 : ℝ) / 2) * deriv w Z
          = (k_perp ^ 2 * k_perp ^ (-2 : ℤ)) *
              (ε ^ ((1 : ℝ) / 2) * ε ^ (-(1 : ℝ) / 2)) *
              (kx * u_check Z + ky * v_check Z) +
              k_perp ^ 2 * (ε ^ ((1 : ℝ) / 2) * ε) * deriv w Z := by
                rw [hk2_neg2, ← Real.rpow_add hε, ← heps_32_eq]
                norm_num
        _ = k_perp ^ 2 * ε ^ ((1 : ℝ) / 2) *
              (kx * (k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * u_check Z) +
                ky * (k_perp ^ (-2 : ℤ) * ε ^ (-(1 : ℝ) / 2) * v_check Z) +
                ε * deriv w Z) := by ring
    constructor
    · intro h5
      rw [hscale, h5, mul_zero]
    · intro h5
      rw [hscale] at h5
      exact (mul_eq_zero.mp h5).resolve_left hk2_eps_half_ne

/-! ### Appendix Two-Scale Asymptotic Expansion & Recovery of Cases (iii)–(iv) (Eqs. (A6)–(A10)) -/

/-- Leading-order (`O(1)`) geostrophic balance and horizontal incompressibility
(Appendix, Eq. (A6), lines 538–545): for `(kx, ky) ≠ (0, 0)`, the leading-order horizontal
velocity `(u₀, v₀)` and pressure `p₀` satisfy `-v₀ + kx * p₀ = 0`, `u₀ + ky * p₀ = 0`, and
`kx * u₀ + ky * v₀ = 0` if and only if `p₀ = ψ₀`, `u₀ = -ky * ψ₀`, and `v₀ = kx * ψ₀` for a
streamfunction `ψ₀` (uniquely given by `ψ₀ = (kx * v₀ - ky * u₀) / (kx ^ 2 + ky ^ 2) = p₀`). -/
theorem appendix_leading_order_streamfunction {kx ky u₀ v₀ p₀ : ℝ}
    (hk : (kx, ky) ≠ (0, 0)) :
    (-v₀ + kx * p₀ = 0 ∧ u₀ + ky * p₀ = 0 ∧ kx * u₀ + ky * v₀ = 0) ↔
      ∃ ψ₀, p₀ = ψ₀ ∧ u₀ = -ky * ψ₀ ∧ v₀ = kx * ψ₀ := by
  have hk2_pos : 0 < kx ^ 2 + ky ^ 2 := by
    have hsq := sq_pos_of_ne_zero (horizontalWavenumber_ne_zero hk)
    rwa [horizontalWavenumber_sq] at hsq
  have hk2_ne : kx ^ 2 + ky ^ 2 ≠ 0 := hk2_pos.ne'
  constructor
  · rintro ⟨hv, hu, _⟩
    refine ⟨(kx * v₀ - ky * u₀) / (kx ^ 2 + ky ^ 2), ?_, ?_, ?_⟩
    · rw [eq_div_iff hk2_ne]
      linear_combination kx * hv + ky * hu
    · rw [mul_div_assoc', eq_div_iff hk2_ne]
      linear_combination (kx ^ 2 + ky ^ 2) * hu - ky * kx * hv - ky ^ 2 * hu
    · rw [mul_div_assoc', eq_div_iff hk2_ne]
      linear_combination -(kx ^ 2 + ky ^ 2) * hv + kx ^ 2 * hv + kx * ky * hu
  · rintro ⟨ψ₀, rfl, rfl, rfl⟩
    exact ⟨by ring, by ring, by ring⟩

/-- First-order (`O(k_⊥ * ε ^ (3 / 2))`) solvability condition (Appendix, Eqs. (A7)–(A8),
lines 552–564): for `(kx, ky) ≠ (0, 0)`, geostrophic balance `-v₁ + kx * p₁ = 0`,
`u₁ + ky * p₁ = 0` together with `kx * u₁ + ky * v₁ = -deriv w₀ Z` forces `deriv w₀ Z = 0`. -/
theorem appendix_first_order_solvability {kx ky u₁ v₁ p₁ Z : ℝ} {w₀ : ℝ → ℝ}
    (hk : (kx, ky) ≠ (0, 0))
    (hv1 : -v₁ + kx * p₁ = 0)
    (hu1 : u₁ + ky * p₁ = 0)
    (hdiv1 : kx * u₁ + ky * v₁ = -deriv w₀ Z) :
    deriv w₀ Z = 0 := by
  have hk2_pos : 0 < kx ^ 2 + ky ^ 2 := by
    have hsq := sq_pos_of_ne_zero (horizontalWavenumber_ne_zero hk)
    rwa [horizontalWavenumber_sq] at hsq
  have hmul : (kx ^ 2 + ky ^ 2) * deriv w₀ Z = 0 := by
    linear_combination (kx ^ 2 + ky ^ 2) * hdiv1 -
      (kx ^ 2 + ky ^ 2) * kx * hu1 + (kx ^ 2 + ky ^ 2) * ky * hv1
  exact (mul_eq_zero.mp hmul).resolve_left hk2_pos.ne'

/-- Asymptotic hierarchy obtained from the rescaled incompressible Navier–Stokes normal-mode
equations (Eqs. (A2)–(A4)) at `O(1)` and `O(k_⊥ * ε ^ (3 / 2))` on `Z ∈ (0, 1)` for Case (iii)
(`caseIV = false`) and Case (iv) (`caseIV = true`) (Appendix, Eqs. (A6)–(A10), lines 536–577). -/
def IsAppendixAsymptoticHierarchy (caseIV : Bool) (ε σ kx ky Ra_hat₀ : ℝ)
    (u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀ : ℝ → ℝ) : Prop :=
  let k_perp := horizontalWavenumber kx ky
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -v₀ Z + kx * p₀ Z = 0 ∧ u₀ Z + ky * p₀ Z = 0 ∧ kx * u₀ Z + ky * v₀ Z = 0) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    -v₁ Z + kx * p₁ Z = 0 ∧ u₁ Z + ky * p₁ Z = 0 ∧ kx * u₁ Z + ky * v₁ Z = -deriv w₀ Z) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    if caseIV then
      0 = w₀ Z + (1 / σ) * deriv (deriv θ_check₀) Z
    else
      0 = w₀ Z + (1 / σ) * (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) ∧
  (∀ Z ∈ Ioo (0 : ℝ) 1,
    deriv p₀ Z = (Ra_hat₀ / σ) * θ_check₀ Z)

lemma isAppendixAsymptoticHierarchy_def (caseIV : Bool) (ε σ kx ky Ra_hat₀ : ℝ)
    (u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀ : ℝ → ℝ) :
    IsAppendixAsymptoticHierarchy caseIV ε σ kx ky Ra_hat₀ u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀ ↔
      let k_perp := horizontalWavenumber kx ky
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -v₀ Z + kx * p₀ Z = 0 ∧ u₀ Z + ky * p₀ Z = 0 ∧ kx * u₀ Z + ky * v₀ Z = 0) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        -v₁ Z + kx * p₁ Z = 0 ∧ u₁ Z + ky * p₁ Z = 0 ∧ kx * u₁ Z + ky * v₁ Z = -deriv w₀ Z) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        if caseIV then
          0 = w₀ Z + (1 / σ) * deriv (deriv θ_check₀) Z
        else
          0 = w₀ Z + (1 / σ) *
            (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) ∧
      (∀ Z ∈ Ioo (0 : ℝ) 1,
        deriv p₀ Z = (Ra_hat₀ / σ) * θ_check₀ Z) :=
  Iff.rfl

/-- Direct derivation of the CQG Case (iii) (`k_⊥ ^ 2 ~ ε ^ 2`) interior ODE system
(Eq. (3.12a–c)) with geostrophic streamfunction `ψ_check₀ = p₀` from the incompressible
Navier–Stokes asymptotic hierarchy (Appendix, Eqs. (A6)–(A10), lines 536–578). -/
theorem appendix_recovers_case3_ode {ε σ kx ky Ra_hat₀ : ℝ}
    (hk : (kx, ky) ≠ (0, 0))
    {u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀ : ℝ → ℝ}
    (hhier : IsAppendixAsymptoticHierarchy false ε σ kx ky Ra_hat₀
      u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀) :
    let k_perp := horizontalWavenumber kx ky
    (∀ Z ∈ Ioo (0 : ℝ) 1, u₀ Z = -ky * p₀ Z ∧ v₀ Z = kx * p₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = (Ra_hat₀ / σ) * θ_check₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1,
      -w₀ Z = (1 / σ) * (ε ^ 2 * k_perp ^ (-2 : ℤ) * deriv (deriv θ_check₀) Z - θ_check₀ Z)) := by
  rw [isAppendixAsymptoticHierarchy_def] at hhier
  obtain ⟨h0, h1, htemp, hbuoy⟩ := hhier
  dsimp only
  refine ⟨?_, ?_, hbuoy, ?_⟩
  · intro Z hZ
    obtain ⟨ψ₀, hp0, hu0, hv0⟩ := (appendix_leading_order_streamfunction hk).mp (h0 Z hZ)
    rw [hp0]
    exact ⟨hu0, hv0⟩
  · intro Z hZ
    obtain ⟨hv1, hu1, hdiv1⟩ := h1 Z hZ
    exact appendix_first_order_solvability hk hv1 hu1 hdiv1
  · intro Z hZ
    have hT := htemp Z hZ
    simp only [Bool.false_eq_true, ↓reduceIte] at hT
    linarith

/-- Direct derivation of the CQG Case (iv) (`k_⊥ ^ 2 ≲ ε ^ 2`) interior ODE system
(Eq. (3.16a–c)) with geostrophic streamfunction `ψ_check₀ = p₀` from the incompressible
Navier–Stokes asymptotic hierarchy (Appendix, Eqs. (A6)–(A10), lines 536–578). -/
theorem appendix_recovers_case4_ode {ε σ kx ky Ra_hat₀ : ℝ}
    (hk : (kx, ky) ≠ (0, 0))
    {u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀ : ℝ → ℝ}
    (hhier : IsAppendixAsymptoticHierarchy true ε σ kx ky Ra_hat₀
      u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀) :
    (∀ Z ∈ Ioo (0 : ℝ) 1, u₀ Z = -ky * p₀ Z ∧ v₀ Z = kx * p₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, deriv p₀ Z = (Ra_hat₀ / σ) * θ_check₀ Z) ∧
    (∀ Z ∈ Ioo (0 : ℝ) 1, -w₀ Z = (1 / σ) * deriv (deriv θ_check₀) Z) := by
  rw [isAppendixAsymptoticHierarchy_def] at hhier
  obtain ⟨h0, h1, htemp, hbuoy⟩ := hhier
  refine ⟨?_, ?_, hbuoy, ?_⟩
  · intro Z hZ
    obtain ⟨ψ₀, hp0, hu0, hv0⟩ := (appendix_leading_order_streamfunction hk).mp (h0 Z hZ)
    rw [hp0]
    exact ⟨hu0, hv0⟩
  · intro Z hZ
    obtain ⟨hv1, hu1, hdiv1⟩ := h1 Z hZ
    exact appendix_first_order_solvability hk hv1 hu1 hdiv1
  · intro Z hZ
    have hT := htemp Z hZ
    simp only [↓reduceIte] at hT
    linarith

/-- Any continuous, interior-differentiable leading-order vertical velocity `w₀` in the Appendix
asymptotic hierarchy (Cases (iii) or (iv)) is constant across the fluid layer `Z ∈ [0, 1]`
(Appendix, Eq. (A8); Section 3.3–3.4, Eqs. (3.12a), (3.16a)). -/
theorem appendix_vertical_velocity_const_on_Icc (caseIV : Bool) {ε σ kx ky Ra_hat₀ : ℝ}
    (hk : (kx, ky) ≠ (0, 0))
    {u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀ : ℝ → ℝ}
    (hw_cont : ContinuousOn w₀ (Icc 0 1))
    (hw_diff : DifferentiableOn ℝ w₀ (Ioo 0 1))
    (hhier : IsAppendixAsymptoticHierarchy caseIV ε σ kx ky Ra_hat₀
      u₀ v₀ p₀ u₁ v₁ p₁ w₀ θ_check₀) :
    ∀ Z ∈ Icc (0 : ℝ) 1, w₀ Z = w₀ 0 := by
  have hdw : ∀ Z ∈ Ioo (0 : ℝ) 1, deriv w₀ Z = 0 := by
    cases caseIV
    · exact (appendix_recovers_case3_ode hk hhier).2.1
    · exact (appendix_recovers_case4_ode hk hhier).2.1
  exact eq_const_of_deriv_eq_zero_on_Icc hw_cont hw_diff hdw

end Papers.arxiv_2501_01543

end
