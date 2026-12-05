module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narumi Fujii, Keisuke Taga, Riccardo Muolo,
   Bob Rink, Hiroya Nakao, "Emergence of higher-order interactions in systems of coupled
   Kuramoto oscillators with time delay", arXiv:2512.16193 (v1),
   https://arxiv.org/abs/2512.16193, DOI: https://doi.org/10.1103/s2n5-4ps2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_16193.Models

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Stability, Bistability, and Bifurcations of the Reduced Order-Parameter Dynamics

Formalization of the equilibrium classification, linear stability analysis, bistability criteria,
quantitative bifurcation thresholds, and delay-periodic regime repetition for the Ott--Antonsen
polar amplitude equation (`main.tex` Eqs. `(14)`--`(16)`, lines 299--350).

## Main declarations

- `interiorRootSq`, `interiorFixedPoint`: squared amplitude and amplitude $\tilde{R}$ of the
  interior equilibrium branch (`main.tex` Eq. `(14)`).
- `nonneg_fixedPoint_iff`: complete classification of nonnegative equilibria $R \ge 0$ of
  `orderParamAmpRHS` into $R = 0$, $R = 1$, and $R = \tilde{R}$.
- `orderParamAmpDeriv`, `hasDerivAt_orderParamAmpRHS`: derivative of `orderParamAmpRHS` with
  respect to $R$.
- `incoherent_linearlyStable_iff`, `synchronized_linearlyStable_iff`: linear stability criteria
  for the incoherent state $R = 0$ and fully synchronized state $R = 1$ (`main.tex` Eqs. `(15)`
  and `(16)`).
- `interiorFixedPoint_deriv_eq`, `interiorFixedPoint_not_linearlyStable`: proof that
  $R = \tilde{R} \in [0, 1]$ is never linearly stable.
- `bistable_iff_interiorRootSq`: equivalence between simultaneous linear stability of $R = 0$
  and $R = 1$ and $0 < \tilde{R}^2 < 1$.
- `subcritical_pitchfork_cubic_pos`: positivity of the $R^3$ coefficient at the linear
  instability threshold of $R = 0$.
- `saddleNodeThreshold`, `pitchforkThreshold`, `saddleNodeThreshold_bounds`,
  `pitchforkThreshold_bounds`: explicit bifurcation thresholds and bounds
  $0.12 < \varepsilon_{\mathrm{SN}} < 0.13$ and $0.27 < \varepsilon_{\mathrm{PF}} < 0.28$ at
  $\omega_0 = \pi / 2, \tau = 2.8$.
- `stability_periodic_in_tau`, `periodic_synchrony_only_interval`, `periodic_bistable_interval`,
  `periodic_incoherence_only_interval`: $2\pi / \omega_0$-periodicity in $\tau$ and periodic
  repetition of the three dynamical regimes.

## Source correspondence

- `interiorRootSq`, `interiorFixedPoint`, `nonneg_fixedPoint_iff`: `main.tex` Eq. `(14)`
  (lines 299--307).
- `incoherent_linearlyStable_iff`: `main.tex` Eq. `(15)` (`\label{eq:stable_R0}`, lines 309--314).
- `synchronized_linearlyStable_iff`: `main.tex` Eq. `(16)` (`\label{eq:stable_R1}`,
  lines 316--321).
- `interiorFixedPoint_not_linearlyStable`: `main.tex` line 322.
- `bistable_iff_interiorRootSq`: `main.tex` lines 325--327.
- `subcritical_pitchfork_cubic_pos`, `saddleNodeThreshold`, `pitchforkThreshold`: `main.tex`
  lines 335--342.
- `stability_periodic_in_tau` and periodic intervals: `main.tex` lines 344--349.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2512_16193

open Real

public section

/-! ### 1. Fixed-Point Classification of Eq. (12) -/

/-- Squared amplitude `R̃² = -(2 / (ε τ)) cos(ω₀ τ) + cos(2 ω₀ τ)` of the interior equilibrium
branch of the polar amplitude ODE (`main.tex` Eq. 14, lines 302--306). -/
noncomputable def interiorRootSq (ω₀ ε τ : ℝ) : ℝ :=
  -(2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos (2 * ω₀ * τ)

/-- Unfolding lemma for `interiorRootSq`. -/
theorem interiorRootSq_def (ω₀ ε τ : ℝ) :
    interiorRootSq ω₀ ε τ = -(2 / (ε * τ)) * Real.cos (ω₀ * τ) + Real.cos (2 * ω₀ * τ) := by
  unfold interiorRootSq
  rfl

/-- Interior equilibrium amplitude `R̃ = √(-(2 / (ε τ)) cos(ω₀ τ) + cos(2 ω₀ τ))` of the polar
amplitude ODE (`main.tex` Eq. 14, line 303). -/
noncomputable def interiorFixedPoint (ω₀ ε τ : ℝ) : ℝ :=
  Real.sqrt (interiorRootSq ω₀ ε τ)

/-- Unfolding lemma for `interiorFixedPoint`. -/
theorem interiorFixedPoint_def (ω₀ ε τ : ℝ) :
    interiorFixedPoint ω₀ ε τ = Real.sqrt (interiorRootSq ω₀ ε τ) := by
  unfold interiorFixedPoint
  rfl

theorem interiorFixedPoint_nonneg (ω₀ ε τ : ℝ) :
    0 ≤ interiorFixedPoint ω₀ ε τ := by
  rw [interiorFixedPoint_def]
  exact Real.sqrt_nonneg _

theorem interiorFixedPoint_sq {ω₀ ε τ : ℝ} (h : 0 ≤ interiorRootSq ω₀ ε τ) :
    interiorFixedPoint ω₀ ε τ ^ 2 = interiorRootSq ω₀ ε τ := by
  rw [interiorFixedPoint_def, Real.sq_sqrt h]

theorem interiorFixedPoint_le_one_iff (ω₀ ε τ : ℝ) :
    interiorFixedPoint ω₀ ε τ ≤ 1 ↔ interiorRootSq ω₀ ε τ ≤ 1 := by
  rw [interiorFixedPoint_def, Real.sqrt_le_iff]
  norm_num

theorem interiorFixedPoint_mem_Icc_iff (ω₀ ε τ : ℝ) :
    interiorFixedPoint ω₀ ε τ ∈ Set.Icc (0 : ℝ) 1 ↔ interiorRootSq ω₀ ε τ ≤ 1 := by
  simp [interiorFixedPoint_nonneg, interiorFixedPoint_le_one_iff]

/-- The incoherent state `R = 0` is always an equilibrium of `orderParamAmpRHS`. -/
@[simp]
theorem orderParamAmpRHS_zero (ω₀ ε τ : ℝ) :
    orderParamAmpRHS ω₀ ε τ 0 = 0 := by
  rw [orderParamAmpRHS_factorization]
  ring

/-- The fully synchronized state `R = 1` is always an equilibrium of `orderParamAmpRHS`. -/
@[simp]
theorem orderParamAmpRHS_one (ω₀ ε τ : ℝ) :
    orderParamAmpRHS ω₀ ε τ 1 = 0 := by
  rw [orderParamAmpRHS_factorization]
  ring

/-- Whenever `0 ≤ interiorRootSq ω₀ ε τ`, `R = interiorFixedPoint ω₀ ε τ` is an equilibrium of
`orderParamAmpRHS` (`main.tex` Eq. 14). -/
theorem orderParamAmpRHS_interiorFixedPoint {ω₀ ε τ : ℝ}
    (h : 0 ≤ interiorRootSq ω₀ ε τ) :
    orderParamAmpRHS ω₀ ε τ (interiorFixedPoint ω₀ ε τ) = 0 := by
  by_cases hε : ε = 0
  · subst hε
    rw [orderParamAmpRHS_factorization]
    ring
  by_cases hτ : τ = 0
  · subst hτ
    rw [orderParamAmpRHS_factorization, interiorFixedPoint_sq h, interiorRootSq_def]
    simp
  rw [orderParamAmpRHS_factorization, interiorFixedPoint_sq h, interiorRootSq_def]
  field_simp [hε, hτ]
  ring

/-- Complete classification of nonnegative equilibria `R ≥ 0` of the polar amplitude ODE
(`main.tex` Eq. 14, lines 299--307) for `ε > 0` and `τ > 0`. -/
theorem nonneg_fixedPoint_iff {ω₀ ε τ R : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hR : 0 ≤ R) :
    orderParamAmpRHS ω₀ ε τ R = 0 ↔
      R = 0 ∨ R = 1 ∨ (0 ≤ interiorRootSq ω₀ ε τ ∧ R = interiorFixedPoint ω₀ ε τ) := by
  constructor
  · intro hRHS
    rw [orderParamAmpRHS_factorization] at hRHS
    rcases mul_eq_zero.mp hRHS with h12 | h3
    · rcases mul_eq_zero.mp h12 with hR0 | hR1
      · exact Or.inl hR0
      · have hsq : R ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.mp hsq with rfl | hneg
        · exact Or.inr (Or.inl rfl)
        · linarith
    · have hsq : R ^ 2 = interiorRootSq ω₀ ε τ := by
        rw [interiorRootSq_def]
        have hε_ne : ε ≠ 0 := ne_of_gt hε
        have hτ_ne : τ ≠ 0 := ne_of_gt hτ
        field_simp [hε_ne, hτ_ne] at h3 ⊢
        rw [mul_zero] at h3
        have h3' : Real.cos (ω₀ * τ) * 4 - ε * 2 * τ * Real.cos (2 * ω₀ * τ) +
            ε * 2 * τ * R ^ 2 = 0 := (mul_eq_zero.mp h3).resolve_left hε_ne
        linarith
      have hnonneg : 0 ≤ interiorRootSq ω₀ ε τ := hsq ▸ sq_nonneg R
      refine Or.inr (Or.inr ⟨hnonneg, ?_⟩)
      rw [interiorFixedPoint_def, ← hsq, Real.sqrt_sq hR]
  · rintro (rfl | rfl | ⟨hnonneg, rfl⟩)
    · exact orderParamAmpRHS_zero ω₀ ε τ
    · exact orderParamAmpRHS_one ω₀ ε τ
    · exact orderParamAmpRHS_interiorFixedPoint hnonneg

/-! ### 2. Derivative and Linear Stability Criteria (Eqs. 15–16) -/

/-- Derivative with respect to `R` of the polar amplitude ODE right-hand side (`main.tex`
Eq. 12), governing linear stability of equilibria (`main.tex` lines 308--322). -/
noncomputable def orderParamAmpDeriv (ω₀ ε τ R : ℝ) : ℝ :=
  ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) -
    3 * ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
      (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * R ^ 2 -
    5 * (ε ^ 2 * τ / 4) * R ^ 4

/-- Unfolding lemma for `orderParamAmpDeriv`. -/
theorem orderParamAmpDeriv_def (ω₀ ε τ R : ℝ) :
    orderParamAmpDeriv ω₀ ε τ R =
      ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) -
        3 * ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
          (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * R ^ 2 -
        5 * (ε ^ 2 * τ / 4) * R ^ 4 := by
  unfold orderParamAmpDeriv
  rfl

/-- `orderParamAmpDeriv ω₀ ε τ R` is the derivative of `orderParamAmpRHS ω₀ ε τ` at `R`. -/
theorem hasDerivAt_orderParamAmpRHS (ω₀ ε τ R : ℝ) :
    HasDerivAt (orderParamAmpRHS ω₀ ε τ) (orderParamAmpDeriv ω₀ ε τ R) R := by
  have hfun : orderParamAmpRHS ω₀ ε τ = fun r : ℝ ↦
      ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * r -
        ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
          (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) * r ^ 3 -
        (ε ^ 2 * τ / 4) * r ^ 5 :=
    funext (orderParamAmpRHS_def ω₀ ε τ)
  rw [hfun]
  have h1 := (hasDerivAt_id R).const_mul
    ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ))
  have h3 := (hasDerivAt_pow 3 R).const_mul
    ((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
      (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ))
  have h5 := (hasDerivAt_pow 5 R).const_mul (ε ^ 2 * τ / 4)
  convert (h1.sub h3).sub h5 using 1
  · rfl
  · rw [orderParamAmpDeriv_def]
    norm_num
    ring

theorem orderParamAmpDeriv_zero (ω₀ ε τ : ℝ) :
    orderParamAmpDeriv ω₀ ε τ 0 =
      (ε / 2) * (Real.cos (ω₀ * τ) - (ε * τ / 2) * Real.cos (2 * ω₀ * τ)) := by
  rw [orderParamAmpDeriv_def]
  ring

theorem orderParamAmpDeriv_one (ω₀ ε τ : ℝ) :
    orderParamAmpDeriv ω₀ ε τ 1 =
      ε * ((ε * τ / 2) * (Real.cos (2 * ω₀ * τ) - 1) - Real.cos (ω₀ * τ)) := by
  rw [orderParamAmpDeriv_def]
  ring

/-- Linear stability criterion for the incoherent state `R = 0` (`main.tex` Eq. 15):
`dṘ/dR|_{R=0} < 0` iff `(ε τ / 2) cos(2 ω₀ τ) > cos(ω₀ τ)`. -/
theorem incoherent_linearlyStable_iff {ω₀ ε τ : ℝ} (hε : 0 < ε) :
    orderParamAmpDeriv ω₀ ε τ 0 < 0 ↔
      (ε * τ / 2) * Real.cos (2 * ω₀ * τ) > Real.cos (ω₀ * τ) := by
  rw [orderParamAmpDeriv_zero]
  have hhalf : 0 < ε / 2 := half_pos hε
  constructor <;> intro h <;> nlinarith

/-- Linear stability criterion for the fully synchronized state `R = 1` (`main.tex` Eq. 16):
`dṘ/dR|_{R=1} < 0` iff `(ε τ / 2) (cos(2 ω₀ τ) - 1) < cos(ω₀ τ)`. -/
theorem synchronized_linearlyStable_iff {ω₀ ε τ : ℝ} (hε : 0 < ε) :
    orderParamAmpDeriv ω₀ ε τ 1 < 0 ↔
      (ε * τ / 2) * (Real.cos (2 * ω₀ * τ) - 1) < Real.cos (ω₀ * τ) := by
  rw [orderParamAmpDeriv_one]
  constructor <;> intro h <;> nlinarith

/-- Derivative of `orderParamAmpRHS` along the interior equilibrium branch `R = R̃`, factoring
as `(ε² τ / 2) R̃² (1 - R̃²)` for `ε ≠ 0, τ ≠ 0`. -/
theorem interiorFixedPoint_deriv_eq {ω₀ ε τ : ℝ}
    (hε : ε ≠ 0) (hτ : τ ≠ 0) (h : 0 ≤ interiorRootSq ω₀ ε τ) :
    orderParamAmpDeriv ω₀ ε τ (interiorFixedPoint ω₀ ε τ) =
      (ε ^ 2 * τ / 2) * interiorRootSq ω₀ ε τ * (1 - interiorRootSq ω₀ ε τ) := by
  have hsq : interiorFixedPoint ω₀ ε τ ^ 2 = interiorRootSq ω₀ ε τ := interiorFixedPoint_sq h
  have hfourth : interiorFixedPoint ω₀ ε τ ^ 4 = interiorRootSq ω₀ ε τ ^ 2 := by
    calc
      interiorFixedPoint ω₀ ε τ ^ 4 = (interiorFixedPoint ω₀ ε τ ^ 2) ^ 2 := by ring
      _ = interiorRootSq ω₀ ε τ ^ 2 := by rw [hsq]
  rw [orderParamAmpDeriv_def, hsq, hfourth, interiorRootSq_def]
  field_simp [hε, hτ]
  ring

/-- Whenever `0 < R̃² < 1` and `ε, τ > 0`, the interior equilibrium `R = R̃` has strictly positive
linearization `dṘ/dR|_{R=R̃} > 0` and is therefore linearly unstable (`main.tex` line 322). -/
theorem interiorFixedPoint_deriv_pos {ω₀ ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ)
    (hpos : 0 < interiorRootSq ω₀ ε τ) (hlt : interiorRootSq ω₀ ε τ < 1) :
    0 < orderParamAmpDeriv ω₀ ε τ (interiorFixedPoint ω₀ ε τ) := by
  rw [interiorFixedPoint_deriv_eq (ne_of_gt hε) (ne_of_gt hτ) (le_of_lt hpos)]
  have h1 : 0 < ε ^ 2 * τ / 2 := by positivity
  have h2 : 0 < 1 - interiorRootSq ω₀ ε τ := sub_pos.mpr hlt
  positivity

/-- There is no parameter regime with `ε > 0, τ > 0` and `0 ≤ R̃² ≤ 1` in which the interior
equilibrium `R = R̃` is linearly stable (`main.tex` line 322). -/
theorem interiorFixedPoint_not_linearlyStable {ω₀ ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ)
    (h0 : 0 ≤ interiorRootSq ω₀ ε τ) (h1 : interiorRootSq ω₀ ε τ ≤ 1) :
    ¬ (orderParamAmpDeriv ω₀ ε τ (interiorFixedPoint ω₀ ε τ) < 0) := by
  rw [not_lt, interiorFixedPoint_deriv_eq (ne_of_gt hε) (ne_of_gt hτ) h0]
  have hcoeff : 0 ≤ ε ^ 2 * τ / 2 := by positivity
  have hsub : 0 ≤ 1 - interiorRootSq ω₀ ε τ := sub_nonneg.mpr h1
  positivity

/-! ### 3. Bistability and Subcritical Pitchfork Bifurcation -/

theorem incoherent_linearlyStable_iff_interiorRootSq_pos {ω₀ ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) :
    orderParamAmpDeriv ω₀ ε τ 0 < 0 ↔ 0 < interiorRootSq ω₀ ε τ := by
  rw [incoherent_linearlyStable_iff hε, interiorRootSq_def]
  have hετ : 0 < ε * τ := mul_pos hε hτ
  have hne : ε * τ ≠ 0 := ne_of_gt hετ
  constructor
  · intro h
    have hmul : 2 * Real.cos (ω₀ * τ) < (ε * τ) * Real.cos (2 * ω₀ * τ) := by linarith
    have hdiv : (2 / (ε * τ)) * Real.cos (ω₀ * τ) < Real.cos (2 * ω₀ * τ) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hετ]
      linarith
    linarith
  · intro h
    have hdiv : (2 / (ε * τ)) * Real.cos (ω₀ * τ) < Real.cos (2 * ω₀ * τ) := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hετ] at hdiv
    linarith

theorem synchronized_linearlyStable_iff_interiorRootSq_lt_one {ω₀ ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) :
    orderParamAmpDeriv ω₀ ε τ 1 < 0 ↔ interiorRootSq ω₀ ε τ < 1 := by
  rw [synchronized_linearlyStable_iff hε, interiorRootSq_def]
  have hετ : 0 < ε * τ := mul_pos hε hτ
  constructor
  · intro h
    have hmul : (ε * τ) * (Real.cos (2 * ω₀ * τ) - 1) < 2 * Real.cos (ω₀ * τ) := by linarith
    have hdiv : Real.cos (2 * ω₀ * τ) - 1 < (2 / (ε * τ)) * Real.cos (ω₀ * τ) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hετ]
      linarith
    linarith
  · intro h
    have hdiv : Real.cos (2 * ω₀ * τ) - 1 < (2 / (ε * τ)) * Real.cos (ω₀ * τ) := by linarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hετ] at hdiv
    linarith

/-- Bistability characterization (`main.tex` lines 325--327): for `ε > 0, τ > 0`, the incoherent
state `R = 0` and synchronized state `R = 1` are simultaneously linearly stable iff
`0 < interiorRootSq ω₀ ε τ < 1` (i.e., iff the unstable interior branch `R̃ ∈ (0, 1)` exists). -/
theorem bistable_iff_interiorRootSq {ω₀ ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    (orderParamAmpDeriv ω₀ ε τ 0 < 0 ∧ orderParamAmpDeriv ω₀ ε τ 1 < 0) ↔
      (0 < interiorRootSq ω₀ ε τ ∧ interiorRootSq ω₀ ε τ < 1) := by
  rw [incoherent_linearlyStable_iff_interiorRootSq_pos hε hτ,
    synchronized_linearlyStable_iff_interiorRootSq_lt_one hε hτ]

/-- Subcriticality of the pitchfork bifurcation at `R = 0` (`main.tex` lines 339, 346--347):
whenever the linear `R`-coefficient in Eq. (12) vanishes (`orderParamAmpDeriv ω₀ ε τ 0 = 0`),
the cubic `R³`-coefficient in `orderParamAmpRHS` equals `+(ε² τ / 4) > 0` for `ε > 0, τ > 0`. -/
theorem subcritical_pitchfork_cubic_pos {ω₀ ε τ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hcrit : orderParamAmpDeriv ω₀ ε τ 0 = 0) :
    -((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
        (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) = ε ^ 2 * τ / 4 ∧
      0 < -((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
        (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) := by
  rw [orderParamAmpDeriv_def] at hcrit
  have heq : -((ε / 2) * Real.cos (ω₀ * τ) - (ε ^ 2 * τ / 4) -
      (ε ^ 2 * τ / 4) * Real.cos (2 * ω₀ * τ)) = ε ^ 2 * τ / 4 := by
    linarith
  exact ⟨heq, heq.symm ▸ by positivity⟩

/-! ### 4. Quantitative Thresholds and Regime Trichotomy at `ω₀ = π / 2, τ = 2.8` -/

/-- Saddle-node bifurcation threshold `ε_SN = 2 cos(ω₀ τ) / (τ (cos(2 ω₀ τ) - 1))` where the
synchronized state `R = 1` changes linear stability (`main.tex` line 340). -/
noncomputable def saddleNodeThreshold (ω₀ τ : ℝ) : ℝ :=
  2 * Real.cos (ω₀ * τ) / (τ * (Real.cos (2 * ω₀ * τ) - 1))

/-- Unfolding lemma for `saddleNodeThreshold`. -/
theorem saddleNodeThreshold_def (ω₀ τ : ℝ) :
    saddleNodeThreshold ω₀ τ =
      2 * Real.cos (ω₀ * τ) / (τ * (Real.cos (2 * ω₀ * τ) - 1)) := by
  unfold saddleNodeThreshold
  rfl

/-- Subcritical pitchfork bifurcation threshold `ε_PF = 2 cos(ω₀ τ) / (τ cos(2 ω₀ τ))` where
the incoherent state `R = 0` changes linear stability (`main.tex` line 339). -/
noncomputable def pitchforkThreshold (ω₀ τ : ℝ) : ℝ :=
  2 * Real.cos (ω₀ * τ) / (τ * Real.cos (2 * ω₀ * τ))

/-- Unfolding lemma for `pitchforkThreshold`. -/
theorem pitchforkThreshold_def (ω₀ τ : ℝ) :
    pitchforkThreshold ω₀ τ =
      2 * Real.cos (ω₀ * τ) / (τ * Real.cos (2 * ω₀ * τ)) := by
  unfold pitchforkThreshold
  rfl

private theorem sin_pi_div_ten_bounds :
    0.3089 < Real.sin (Real.pi / 10) ∧ Real.sin (Real.pi / 10) < 0.3142 := by
  have hx_nonneg : 0 ≤ Real.pi / 10 := by linarith [Real.pi_gt_d4]
  have hx_lo : (0.31415 : ℝ) < Real.pi / 10 := by linarith [Real.pi_gt_d4]
  have hx_hi : Real.pi / 10 < (0.31416 : ℝ) := by linarith [Real.pi_lt_d4]
  constructor
  · have hge := Real.sin_ge_sub_cube hx_nonneg
    have hcube := pow_lt_pow_left₀ hx_hi hx_nonneg (by norm_num : 3 ≠ 0)
    linarith
  · linarith [Real.sin_le hx_nonneg]

private theorem cos_benchmark_identities :
    Real.cos ((Real.pi / 2) * (2.8 : ℝ)) = -Real.sin (Real.pi / 10) ∧
      Real.cos (2 * (Real.pi / 2) * (2.8 : ℝ)) = 2 * Real.sin (Real.pi / 10) ^ 2 - 1 := by
  have harg1 : (Real.pi / 2) * (2.8 : ℝ) = (Real.pi / 2 - Real.pi / 10) + Real.pi := by ring
  have harg2 : 2 * (Real.pi / 2) * (2.8 : ℝ) = (Real.pi - 2 * (Real.pi / 10)) + 2 * Real.pi := by
    ring
  refine ⟨?_, ?_⟩
  · rw [harg1, Real.cos_add_pi, Real.cos_pi_div_two_sub]
  · rw [harg2, Real.cos_add_two_pi, Real.cos_pi_sub, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (Real.pi / 10)]

private theorem benchmark_cos2_bounds :
    -0.8092 < Real.cos (2 * (Real.pi / 2) * (2.8 : ℝ)) ∧
      Real.cos (2 * (Real.pi / 2) * (2.8 : ℝ)) < -0.8024 := by
  obtain ⟨hs_lo, hs_hi⟩ := sin_pi_div_ten_bounds
  obtain ⟨_, hc2⟩ := cos_benchmark_identities
  have hsq_lo : (0.3089 : ℝ) ^ 2 < Real.sin (Real.pi / 10) ^ 2 := by nlinarith
  have hsq_hi : Real.sin (Real.pi / 10) ^ 2 < (0.3142 : ℝ) ^ 2 := by nlinarith
  rw [hc2]
  constructor <;> linarith

/-- At `ω₀ = π / 2, τ = 2.8`, the saddle-node threshold satisfies `0.12 < ε_SN < 0.13`
(`main.tex` line 340). -/
theorem saddleNodeThreshold_bounds :
    0.12 < saddleNodeThreshold (Real.pi / 2) 2.8 ∧
      saddleNodeThreshold (Real.pi / 2) 2.8 < 0.13 := by
  obtain ⟨hs_lo, hs_hi⟩ := sin_pi_div_ten_bounds
  obtain ⟨hc1, _⟩ := cos_benchmark_identities
  obtain ⟨hc2_lo, hc2_hi⟩ := benchmark_cos2_bounds
  rw [saddleNodeThreshold_def, hc1]
  have hden_neg : (2.8 : ℝ) * (Real.cos (2 * (Real.pi / 2) * 2.8) - 1) < 0 := by linarith
  constructor
  · rw [lt_div_iff_of_neg hden_neg]; nlinarith
  · rw [div_lt_iff_of_neg hden_neg]; nlinarith

/-- At `ω₀ = π / 2, τ = 2.8`, the subcritical pitchfork threshold satisfies `0.27 < ε_PF < 0.28`
(`main.tex` line 339). -/
theorem pitchforkThreshold_bounds :
    0.27 < pitchforkThreshold (Real.pi / 2) 2.8 ∧
      pitchforkThreshold (Real.pi / 2) 2.8 < 0.28 := by
  obtain ⟨hs_lo, hs_hi⟩ := sin_pi_div_ten_bounds
  obtain ⟨hc1, _⟩ := cos_benchmark_identities
  obtain ⟨hc2_lo, hc2_hi⟩ := benchmark_cos2_bounds
  rw [pitchforkThreshold_def, hc1]
  have hden_neg : (2.8 : ℝ) * Real.cos (2 * (Real.pi / 2) * 2.8) < 0 := by linarith
  constructor
  · rw [lt_div_iff_of_neg hden_neg]; nlinarith
  · rw [div_lt_iff_of_neg hden_neg]; nlinarith

private theorem benchmark_incoherent_stable_iff {ε : ℝ} (hε : 0 < ε) :
    orderParamAmpDeriv (Real.pi / 2) ε 2.8 0 < 0 ↔
      ε < pitchforkThreshold (Real.pi / 2) 2.8 := by
  obtain ⟨_, hc2_hi⟩ := benchmark_cos2_bounds
  rw [incoherent_linearlyStable_iff hε, pitchforkThreshold_def]
  have hden_neg : (2.8 : ℝ) * Real.cos (2 * (Real.pi / 2) * 2.8) < 0 := by linarith
  rw [lt_div_iff_of_neg hden_neg]
  constructor <;> intro h <;> linarith

private theorem benchmark_synchronized_stable_iff {ε : ℝ} (hε : 0 < ε) :
    orderParamAmpDeriv (Real.pi / 2) ε 2.8 1 < 0 ↔
      saddleNodeThreshold (Real.pi / 2) 2.8 < ε := by
  obtain ⟨_, hc2_hi⟩ := benchmark_cos2_bounds
  rw [synchronized_linearlyStable_iff hε, saddleNodeThreshold_def]
  have hden_neg : (2.8 : ℝ) * (Real.cos (2 * (Real.pi / 2) * 2.8) - 1) < 0 := by linarith
  rw [div_lt_iff_of_neg hden_neg]
  constructor <;> intro h <;> linarith

/-- Sub-threshold regime (`0 < ε < ε_SN`) at `ω₀ = π / 2, τ = 2.8`: `R = 0` is linearly stable
and `R = 1` is linearly unstable (`main.tex` line 335). -/
theorem benchmark_regime_incoherent_only {ε : ℝ}
    (hε : 0 < ε) (hlt : ε < saddleNodeThreshold (Real.pi / 2) 2.8) :
    orderParamAmpDeriv (Real.pi / 2) ε 2.8 0 < 0 ∧
      0 < orderParamAmpDeriv (Real.pi / 2) ε 2.8 1 := by
  have hsn := saddleNodeThreshold_bounds.2
  have hpf := pitchforkThreshold_bounds.1
  have h0 : orderParamAmpDeriv (Real.pi / 2) ε 2.8 0 < 0 :=
    (benchmark_incoherent_stable_iff hε).mpr (by linarith)
  obtain ⟨_, hc2_hi⟩ := benchmark_cos2_bounds
  have hden_neg : (2.8 : ℝ) * (Real.cos (2 * (Real.pi / 2) * 2.8) - 1) < 0 := by linarith
  rw [saddleNodeThreshold_def, lt_div_iff_of_neg hden_neg] at hlt
  refine ⟨h0, ?_⟩
  rw [orderParamAmpDeriv_one]
  exact mul_pos hε (by linarith)

/-- Intermediate bistable regime (`ε_SN < ε < ε_PF`) at `ω₀ = π / 2, τ = 2.8`: both `R = 0` and
`R = 1` are linearly stable (`main.tex` line 341). -/
theorem benchmark_regime_bistable {ε : ℝ}
    (hgt : saddleNodeThreshold (Real.pi / 2) 2.8 < ε)
    (hlt : ε < pitchforkThreshold (Real.pi / 2) 2.8) :
    orderParamAmpDeriv (Real.pi / 2) ε 2.8 0 < 0 ∧
      orderParamAmpDeriv (Real.pi / 2) ε 2.8 1 < 0 := by
  have hε : 0 < ε := lt_trans (lt_trans (by norm_num) saddleNodeThreshold_bounds.1) hgt
  exact ⟨(benchmark_incoherent_stable_iff hε).mpr hlt,
    (benchmark_synchronized_stable_iff hε).mpr hgt⟩

/-- Super-threshold regime (`ε_PF < ε`) at `ω₀ = π / 2, τ = 2.8`: `R = 0` is linearly unstable
and `R = 1` is linearly stable (`main.tex` line 341). -/
theorem benchmark_regime_synchronized_only {ε : ℝ}
    (hgt : pitchforkThreshold (Real.pi / 2) 2.8 < ε) :
    0 < orderParamAmpDeriv (Real.pi / 2) ε 2.8 0 ∧
      orderParamAmpDeriv (Real.pi / 2) ε 2.8 1 < 0 := by
  have hsn := saddleNodeThreshold_bounds.2
  have hpf := pitchforkThreshold_bounds.1
  have hε : 0 < ε := lt_trans (by linarith) hgt
  have h1 : orderParamAmpDeriv (Real.pi / 2) ε 2.8 1 < 0 :=
    (benchmark_synchronized_stable_iff hε).mpr (by linarith)
  obtain ⟨_, hc2_hi⟩ := benchmark_cos2_bounds
  have hden_neg : (2.8 : ℝ) * Real.cos (2 * (Real.pi / 2) * 2.8) < 0 := by linarith
  rw [pitchforkThreshold_def, div_lt_iff_of_neg hden_neg] at hgt
  refine ⟨?_, h1⟩
  rw [orderParamAmpDeriv_zero]
  exact mul_pos (half_pos hε) (by linarith)

/-! ### 5. Periodicity in Time Delay `τ` and Periodic Regime Repetition -/

/-- Shifting `τ ↦ τ + n · (2π / ω₀)` (`n : ℕ`) leaves `cos(ω₀ τ)` and `cos(2 ω₀ τ)` invariant
for `ω₀ ≠ 0` (`main.tex` line 345). -/
theorem stability_periodic_in_tau {ω₀ : ℝ} (hω : ω₀ ≠ 0) (τ : ℝ) (n : ℕ) :
    Real.cos (ω₀ * (τ + (n : ℝ) * (2 * Real.pi / ω₀))) = Real.cos (ω₀ * τ) ∧
      Real.cos (2 * ω₀ * (τ + (n : ℝ) * (2 * Real.pi / ω₀))) = Real.cos (2 * ω₀ * τ) := by
  have harg1 : ω₀ * (τ + (n : ℝ) * (2 * Real.pi / ω₀)) = ω₀ * τ + (n : ℝ) * (2 * Real.pi) := by
    field_simp [hω]
  have harg2 : 2 * ω₀ * (τ + (n : ℝ) * (2 * Real.pi / ω₀)) =
      2 * ω₀ * τ + (2 * n : ℕ) * (2 * Real.pi) := by
    push_cast; field_simp [hω]
  rw [harg1, harg2, Real.cos_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  exact ⟨rfl, rfl⟩

private theorem cos_gt_four_fifths_of_abs_lt_pi_div_six {δ : ℝ} (hδ : |δ| < Real.pi / 6) :
    (4 / 5 : ℝ) < Real.cos δ := by
  have hpi : Real.pi < (3.3 : ℝ) := by linarith [Real.pi_lt_d2]
  have habs : |δ| < (0.55 : ℝ) := by linarith
  have hsq : δ ^ 2 < (0.55 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
  linarith [Real.one_sub_sq_div_two_le_cos (x := δ)]

/-- Periodic synchrony-only intervals around `τ = 2 n π / ω₀` (`n ≥ 1`): for `ε > 0, ω₀ > 0`,
every `τ ∈ (2 n π / ω₀ - π / (6 ω₀), 2 n π / ω₀ + π / (6 ω₀))` with `ε τ ≤ 1` satisfies
`τ > 0`, `R = 0` linearly unstable, and `R = 1` linearly stable (`main.tex` line 344). -/
theorem periodic_synchrony_only_interval {ω₀ ε τ : ℝ}
    (hω : 0 < ω₀) (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n)
    (hlo : 2 * (n : ℝ) * Real.pi / ω₀ - Real.pi / (6 * ω₀) < τ)
    (hhi : τ < 2 * (n : ℝ) * Real.pi / ω₀ + Real.pi / (6 * ω₀))
    (hsmall : ε * τ ≤ 1) :
    0 < τ ∧
      0 < orderParamAmpDeriv ω₀ ε τ 0 ∧
      orderParamAmpDeriv ω₀ ε τ 1 < 0 := by
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hτ : 0 < τ := by
    have hpos_num : 0 < (2 * (n : ℝ) - 1 / 6) * Real.pi := mul_pos (by linarith) Real.pi_pos
    have hrew : 2 * (n : ℝ) * Real.pi / ω₀ - Real.pi / (6 * ω₀) =
        (2 * (n : ℝ) - 1 / 6) * Real.pi / ω₀ := by ring
    linarith [div_pos hpos_num hω]
  set δ : ℝ := ω₀ * τ - (n : ℝ) * (2 * Real.pi)
  have hδ_abs : |δ| < Real.pi / 6 := by
    rw [abs_lt]
    have h1 := mul_lt_mul_of_pos_left hlo hω
    have h2 := mul_lt_mul_of_pos_left hhi hω
    field_simp [ne_of_gt hω] at h1 h2
    dsimp [δ]; constructor <;> linarith
  have hcos1 : (4 / 5 : ℝ) < Real.cos (ω₀ * τ) := by
    have harg : ω₀ * τ = δ + (n : ℝ) * (2 * Real.pi) := by dsimp [δ]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
    exact cos_gt_four_fifths_of_abs_lt_pi_div_six hδ_abs
  have hcos2_le : Real.cos (2 * ω₀ * τ) ≤ 1 := Real.cos_le_one _
  have hετ_pos : 0 < ε * τ := mul_pos hε hτ
  have h0 : 0 < orderParamAmpDeriv ω₀ ε τ 0 := by
    rw [orderParamAmpDeriv_zero]; exact mul_pos (half_pos hε) (by nlinarith)
  have h1 : orderParamAmpDeriv ω₀ ε τ 1 < 0 := by
    rw [synchronized_linearlyStable_iff hε]; nlinarith
  exact ⟨hτ, h0, h1⟩

private theorem bistable_of_sin_cos_bounds {ω₀ ε τ δ : ℝ}
    (hε : 0 < ε) (hδ : |δ - Real.pi / 6| < 1 / 20)
    (hcos1 : Real.cos (ω₀ * τ) = -Real.sin δ)
    (hcos2 : Real.cos (2 * ω₀ * τ) = -Real.cos (2 * δ))
    (hlo : (4 / 5 : ℝ) < ε * τ) (hhi : ε * τ < (3 / 2 : ℝ)) :
    orderParamAmpDeriv ω₀ ε τ 0 < 0 ∧ orderParamAmpDeriv ω₀ ε τ 1 < 0 := by
  have hsin_lt : |Real.sin δ - 1 / 2| < 1 / 20 := by
    have := Real.abs_sin_sub_sin_le δ (Real.pi / 6)
    rw [Real.sin_pi_div_six] at this
    linarith
  rw [abs_lt] at hsin_lt
  have hcos_lt : |Real.cos (2 * δ) - 1 / 2| < 1 / 10 := by
    have hdiff := Real.abs_cos_sub_cos_le (2 * δ) (Real.pi / 3)
    rw [Real.cos_pi_div_three] at hdiff
    rw [abs_lt] at hδ
    have habs2 : |2 * δ - Real.pi / 3| < 1 / 10 := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  rw [abs_lt] at hcos_lt
  refine ⟨?_, ?_⟩
  · rw [incoherent_linearlyStable_iff hε, hcos1, hcos2]; nlinarith
  · rw [synchronized_linearlyStable_iff hε, hcos1, hcos2]; nlinarith

/-- Periodic bistable intervals near `τ = (2 n + 1) π / (2 ω₀)` (`n : ℕ`): for `ε > 0, ω₀ > 0`,
there exists a nonempty open interval `(a, b)` of delays `τ > 0` near `(2 n + 1) π / (2 ω₀)`
on which any `ε` with `4 / 5 < ε τ < 3 / 2` (in particular `ε τ < 2`) makes both `R = 0` and
`R = 1` linearly stable (`main.tex` line 344). -/
theorem periodic_bistable_interval {ω₀ ε : ℝ}
    (hω : 0 < ω₀) (hε : 0 < ε) (n : ℕ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ τ, a < τ → τ < b → (4 / 5 : ℝ) < ε * τ → ε * τ < (3 / 2 : ℝ) →
        orderParamAmpDeriv ω₀ ε τ 0 < 0 ∧ orderParamAmpDeriv ω₀ ε τ 1 < 0 := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  by_cases heven : Even n
  · rcases heven with ⟨k, rfl⟩
    refine ⟨((2 * ((k + k : ℕ) : ℝ) + 1) * Real.pi + Real.pi / 3) / (2 * ω₀) - 1 / (20 * ω₀),
      ((2 * ((k + k : ℕ) : ℝ) + 1) * Real.pi + Real.pi / 3) / (2 * ω₀) + 1 / (20 * ω₀),
      ?_, ?_, ?_⟩
    · have hk : (0 : ℝ) ≤ ((k + k : ℕ) : ℝ) := Nat.cast_nonneg _
      have hnum : 0 < (2 * ((k + k : ℕ) : ℝ) + 1) * Real.pi + Real.pi / 3 - 1 / 10 := by nlinarith
      have hrew : ((2 * ((k + k : ℕ) : ℝ) + 1) * Real.pi + Real.pi / 3) / (2 * ω₀) -
          1 / (20 * ω₀) =
          ((2 * ((k + k : ℕ) : ℝ) + 1) * Real.pi + Real.pi / 3 - 1 / 10) / (2 * ω₀) := by ring
      rw [hrew]; exact div_pos hnum (by positivity)
    · have : 0 < (1 / (20 * ω₀) : ℝ) := by positivity
      linarith
    · intro τ ha hb hlo hhi
      set δ : ℝ := ω₀ * τ - ((k : ℝ) * (2 * Real.pi) + Real.pi / 2)
      have hδ : |δ - Real.pi / 6| < 1 / 20 := by
        rw [abs_lt]
        have h1 := mul_lt_mul_of_pos_left ha hω
        have h2 := mul_lt_mul_of_pos_left hb hω
        field_simp [ne_of_gt hω] at h1 h2
        dsimp [δ]; push_cast at h1 h2; constructor <;> linarith
      refine bistable_of_sin_cos_bounds hε hδ ?_ ?_ hlo hhi
      · have harg : ω₀ * τ = (δ + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) := by dsimp [δ]; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi_div_two]
      · have harg : 2 * ω₀ * τ = (2 * δ + Real.pi) + (2 * k : ℕ) * (2 * Real.pi) := by
          dsimp [δ]; push_cast; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
  · rw [Nat.not_even_iff_odd] at heven
    rcases heven with ⟨k, rfl⟩
    refine ⟨((2 * ((2 * k + 1 : ℕ) : ℝ) + 1) * Real.pi - Real.pi / 3) / (2 * ω₀) - 1 / (20 * ω₀),
      ((2 * ((2 * k + 1 : ℕ) : ℝ) + 1) * Real.pi - Real.pi / 3) / (2 * ω₀) + 1 / (20 * ω₀),
      ?_, ?_, ?_⟩
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hnum : 0 < (4 * (k : ℝ) + 8 / 3) * Real.pi - 1 / 10 := by nlinarith
      have hrew : ((2 * ((2 * k + 1 : ℕ) : ℝ) + 1) * Real.pi - Real.pi / 3) / (2 * ω₀) -
          1 / (20 * ω₀) =
          ((4 * (k : ℝ) + 8 / 3) * Real.pi - 1 / 10) / (2 * ω₀) := by push_cast; ring
      rw [hrew]; exact div_pos hnum (by positivity)
    · have : 0 < (1 / (20 * ω₀) : ℝ) := by positivity
      linarith
    · intro τ ha hb hlo hhi
      set δ : ℝ := ((k : ℝ) * (2 * Real.pi) + 3 * Real.pi / 2) - ω₀ * τ
      have hδ : |δ - Real.pi / 6| < 1 / 20 := by
        rw [abs_lt]
        have h1 := mul_lt_mul_of_pos_left ha hω
        have h2 := mul_lt_mul_of_pos_left hb hω
        field_simp [ne_of_gt hω] at h1 h2
        dsimp [δ]; push_cast at h1 h2; constructor <;> linarith
      refine bistable_of_sin_cos_bounds hε hδ ?_ ?_ hlo hhi
      · have harg : ω₀ * τ = ((Real.pi / 2 - δ) + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
          dsimp [δ]; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi, Real.cos_pi_div_two_sub]
      · have harg : 2 * ω₀ * τ = ((Real.pi - 2 * δ) + 2 * Real.pi) +
            (2 * k : ℕ) * (2 * Real.pi) := by
          dsimp [δ]; push_cast; ring
        rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_two_pi, Real.cos_pi_sub]

/-- Periodic incoherence-only intervals around `τ = (2 n + 1) π / ω₀` (`n : ℕ`): for `ε > 0,
ω₀ > 0`, every `τ ∈ ((2 n + 1) π / ω₀ - π / (6 ω₀), (2 n + 1) π / ω₀ + π / (6 ω₀))` with
`ε τ < 8 / 5` (in particular `ε τ < 2`) satisfies `τ > 0`, `R = 0` linearly stable, and
`R = 1` linearly unstable (`main.tex` line 344). -/
theorem periodic_incoherence_only_interval {ω₀ ε τ : ℝ}
    (hω : 0 < ω₀) (hε : 0 < ε) (n : ℕ)
    (hlo : (2 * (n : ℝ) + 1) * Real.pi / ω₀ - Real.pi / (6 * ω₀) < τ)
    (hhi : τ < (2 * (n : ℝ) + 1) * Real.pi / ω₀ + Real.pi / (6 * ω₀))
    (hsmall : ε * τ < (8 / 5 : ℝ)) :
    0 < τ ∧ orderParamAmpDeriv ω₀ ε τ 0 < 0 ∧ 0 < orderParamAmpDeriv ω₀ ε τ 1 := by
  have hτ : 0 < τ := by
    have hrew : (2 * (n : ℝ) + 1) * Real.pi / ω₀ - Real.pi / (6 * ω₀) =
        (2 * (n : ℝ) + 5 / 6) * Real.pi / ω₀ := by ring
    have : 0 < (2 * (n : ℝ) + 5 / 6) * Real.pi / ω₀ := by positivity
    linarith
  set δ : ℝ := ω₀ * τ - ((n : ℝ) * (2 * Real.pi) + Real.pi)
  have hδ_abs : |δ| < Real.pi / 6 := by
    rw [abs_lt]
    have h1 := mul_lt_mul_of_pos_left hlo hω
    have h2 := mul_lt_mul_of_pos_left hhi hω
    field_simp [ne_of_gt hω] at h1 h2
    dsimp [δ]; constructor <;> linarith
  have hcos1 : Real.cos (ω₀ * τ) < -(4 / 5 : ℝ) := by
    have harg : ω₀ * τ = (δ + Real.pi) + (n : ℝ) * (2 * Real.pi) := by dsimp [δ]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    linarith [cos_gt_four_fifths_of_abs_lt_pi_div_six hδ_abs]
  have hcos2_nonneg : 0 ≤ Real.cos (2 * ω₀ * τ) := by
    have harg : 2 * ω₀ * τ = 2 * δ + (2 * n + 1 : ℕ) * (2 * Real.pi) := by
      dsimp [δ]; push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    rw [abs_lt] at hδ_abs
    constructor <;> linarith [Real.pi_pos]
  have hετ_pos : 0 < ε * τ := mul_pos hε hτ
  have h0 : orderParamAmpDeriv ω₀ ε τ 0 < 0 := by
    rw [incoherent_linearlyStable_iff hε]; nlinarith
  have h1 : 0 < orderParamAmpDeriv ω₀ ε τ 1 := by
    rw [orderParamAmpDeriv_one]; exact mul_pos hε (by nlinarith)
  exact ⟨hτ, h0, h1⟩

end

end Papers.arxiv_2512_16193
