module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Rupture in Aperiodic
   Nonlinear Oscillators: Theory and Simulation", arXiv:2512.00121,
   https://arxiv.org/abs/2512.00121v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00121.DepressedCubic
public import Papers.arxiv_2512_00121.OscillatorSystem

/-!
# Secular Sampling, Polar Cubic Transformation, and Analytic Rupture Function

Formalization of the secular approximation, stroboscopic sampling at $\tau = n\pi$, polar
coordinate cubic reduction, and polar double-root rupture index function $n(\varphi)$ from
Section 2 and Subsection 2.1 of Johannes Hagel, *Tube Rupture in Aperiodic Nonlinear Oscillators:
Theory and Simulation* (`arXiv:2512.00121`).

## Main declarations

* `secularInvariant` and `oscillatoryInvariantRemainder`: the secularly reduced invariant
  $I_s(z, p, \tau)$ retaining the unperturbed cubic energy and the $O(\varepsilon^2 \tau)$ secular
  drift terms, together with the bounded oscillatory remainder.
* `secularInvariant_eq_unperturbed_add_secular`: exact algebraic decomposition of `fullInvariant`
  into `secularInvariant` plus `oscillatoryInvariantRemainder` for $y_0 > 0$.
* `cos_two_mul_int_mul_pi`, `sin_two_mul_int_mul_pi`, `sampledInvariant`, and
  `secularInvariant_int_mul_pi`: exact stroboscopic evaluation at $\tau = n\pi$
  ($n \in \mathbb{Z}$), eliminating all oscillatory harmonics.
* `initialInvariantConst`, `cubicCoeffA`, `cubicCoeffB`, `cubicCoeffD`, and `radialCubic`:
  polar-coordinate transformation $z = r\cos\varphi$, $p = r\sin\varphi$ reducing
  $I_s(z, p, n) = K$ (with $p_0 = 0$) to the depressed cubic
  $A(\varphi) r^3 + B(\varphi, n) r^2 + D = 0$.
* `cubicCoeffD_neg` and `cubicCoeffD_neg_of_pos`: strict negativity $D < 0$ inside the potential
  well $z_0 > -\frac{3}{2} y_0^{5/2}$ ($z_0 \ne 0$) and in particular for $z_0 > 0$.
* `sampledInvariant_polar_sub_initial_eq` and `radialCubic_eval_eq_zero_iff`: equivalence between
  lying on the sampled level set $I_s(r\cos\varphi, r\sin\varphi, n) = K$ and radial root condition.
* `radialCubic_doubleRoot_iff`, `radialRuptureRadius`, `ruptureRadius_polar_eq`,
  `reducedRuptureFn`, `ruptureIndexFn`, `cubicCoeffB_ruptureIndexFn`, and
  `radialRuptureRadius_doubleRoot_at_ruptureIndexFn`: polar double-root characterization
  $B(\varphi, n) = C^{1/3}\cos^2\varphi$, explicit critical radius
  $r^*(\varphi) = -C^{1/3} y_0^{3/2} / \cos\varphi$, and the analytic rupture index function
  $n(\varphi) = \frac{96 y_0^6}{5\pi\varepsilon^2}
  \frac{y_0 - C^{1/3}\cos^2\varphi}{\sin(2\varphi)}$.

## Source correspondence

* Section 2, Eq. (11) (`paper3.tex`, lines 214–218): secular invariant `secularInvariant` and
  decomposition `secularInvariant_eq_unperturbed_add_secular`.
* Section 2 (`paper3.tex`, lines 220–286): discrete sampling identities at $\tau = n\pi$,
  sampled algebraic invariant `sampledInvariant`, and initial constant `initialInvariantConst`.
* Section 2 and Subsection 2.1, Eq. (12)–(16) (`paper3.tex`, lines 290–335): polar coordinate
  transformation and depressed cubic coefficients `cubicCoeffA`, `cubicCoeffB`, `cubicCoeffD`.
* Subsection 2.1, Eq. (17)–(24) (`paper3.tex`, lines 339–376): polar double-root criterion,
  critical radius `radialRuptureRadius`, reduced rupture function `reducedRuptureFn`, and
  analytic rupture index function `ruptureIndexFn`.

## Formalization Notes

* None for the definitions and theorems formalized here (the unnumbered display on line 284 of
  `paper3.tex` prints $y_0^{2/3}$ in the cubic denominator of $I_s(z, p, n)$, whereas Eq. (11),
  the constant $K$ on the same line, and Eq. (13) all carry the consistent exponent $y_0^{3/2}$;
  see `ValidityAndBenchmarks` and `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2512_00121

/-! ### Secular Invariant and Exact Decomposition of the Full Invariant -/

/-- The secularly reduced second-order invariant
$$I_s(z, p, \tau) = y_0 p^2 + y_0 z^2 + \frac{2 z^3}{3 y_0^{3/2}}
  + \varepsilon^2 \tau \left[ -\frac{5 p z}{48 y_0^6}\cos(2\tau)
  + \frac{15}{288 y_0^{17/2}} \left(p^2 y_0^{5/2} - y_0^{5/2} z^2 - z^3\right)\sin(2\tau) \right]$$
retaining the unperturbed ($\varepsilon = 0$) energy and the secular $O(\varepsilon^2 \tau)$
terms. -/
noncomputable def secularInvariant (y₀ ε z p τ : ℝ) : ℝ :=
  y₀ * p ^ 2 + y₀ * z ^ 2 + 2 * z ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) +
    ε ^ 2 * τ * (-(5 * p * z / (48 * y₀ ^ 6)) * Real.cos (2 * τ) +
      15 / (288 * y₀ ^ ((17 : ℝ) / 2)) *
        (p ^ 2 * y₀ ^ ((5 : ℝ) / 2) - y₀ ^ ((5 : ℝ) / 2) * z ^ 2 - z ^ 3) * Real.sin (2 * τ))

/-- Definitional unfolding of `secularInvariant`. -/
theorem secularInvariant_def (y₀ ε z p τ : ℝ) :
    secularInvariant y₀ ε z p τ =
      y₀ * p ^ 2 + y₀ * z ^ 2 + 2 * z ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) +
        ε ^ 2 * τ * (-(5 * p * z / (48 * y₀ ^ 6)) * Real.cos (2 * τ) +
          15 / (288 * y₀ ^ ((17 : ℝ) / 2)) *
            (p ^ 2 * y₀ ^ ((5 : ℝ) / 2) - y₀ ^ ((5 : ℝ) / 2) * z ^ 2 - z ^ 3) *
              Real.sin (2 * τ)) :=
  rfl

/-- At $\varepsilon = 0$, `secularInvariant` coincides with `unperturbedInvariant`. -/
@[simp]
theorem secularInvariant_zero_eps (y₀ z p τ : ℝ) :
    secularInvariant y₀ 0 z p τ = unperturbedInvariant y₀ z p := by
  rw [secularInvariant_def, unperturbedInvariant_def]
  ring

/-- At $\tau = 0$, `secularInvariant` coincides with `unperturbedInvariant`. -/
@[simp]
theorem secularInvariant_zero_tau (y₀ ε z p : ℝ) :
    secularInvariant y₀ ε z p 0 = unperturbedInvariant y₀ z p := by
  rw [secularInvariant_def, unperturbedInvariant_def]
  ring

/-- The pure trigonometric (non-secular) remainder $I(z, p, \tau) - I_s(z, p, \tau)$ of the
full second-order algebraic invariant, containing no factors growing linearly in $\tau$. -/
noncomputable def oscillatoryInvariantRemainder (y₀ ε z p τ : ℝ) : ℝ :=
  coeffA1 ε τ * z + coeffA2 ε τ * p
    + (-(ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)))
        + 1 / (144 * y₀ ^ 6) * (
            5 * ε ^ 2 * Real.cos τ
            + 4 * ε ^ 2 * Real.cos (2 * τ)
            - 9 * ε ^ 2 * Real.cos (3 * τ)
            - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ
            + 48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ))
        + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) * (
            5 * Real.sin (τ / 2)
            - 15 * Real.sin (3 * τ / 2)
            - 4 * Real.sin (5 * τ / 2))) * z ^ 2
    + (-(ε * (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2)))
        - ε ^ 2 / (288 * y₀ ^ 6) * (
            20 * Real.sin τ
            - 7 * Real.sin (2 * τ)
            - 12 * Real.sin (3 * τ))) * (z * p)
    + (-(ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)))
        + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) * (
            5 * Real.sin (τ / 2)
            - 15 * Real.sin (3 * τ / 2)
            - 4 * Real.sin (5 * τ / 2))) * p ^ 2
    + (ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ 5)
        + ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ ((17 : ℝ) / 2)) * (
            20 * Real.sin (τ / 2)
            + 20 * Real.sin (3 * τ / 2)
            - 11 * Real.sin (5 * τ / 2)
            + 5 * Real.sin (7 * τ / 2))) * z ^ 3

/-- At $\varepsilon = 0$, the oscillatory remainder vanishes identically. -/
@[simp]
theorem oscillatoryInvariantRemainder_zero_eps (y₀ z p τ : ℝ) :
    oscillatoryInvariantRemainder y₀ 0 z p τ = 0 := by
  simp [oscillatoryInvariantRemainder]

private lemma sin_half_mul_cos_add_cos (τ : ℝ) :
    Real.sin (τ / 2) * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)) = Real.sin (2 * τ) / 2 := by
  have hsum : Real.cos (τ / 2) + Real.cos (3 * τ / 2) = 2 * Real.cos τ * Real.cos (τ / 2) := by
    rw [Real.cos_add_cos]
    have h1 : (τ / 2 + 3 * τ / 2) / 2 = τ := by ring
    have h2 : (τ / 2 - 3 * τ / 2) / 2 = -(τ / 2) := by ring
    rw [h1, h2, Real.cos_neg]
  have hsin1 : 2 * Real.sin (τ / 2) * Real.cos (τ / 2) = Real.sin τ := by
    have h := (Real.sin_two_mul (τ / 2)).symm
    have harg : 2 * (τ / 2) = τ := by ring
    rwa [harg] at h
  have hsin2 : 2 * Real.sin τ * Real.cos τ = Real.sin (2 * τ) := (Real.sin_two_mul τ).symm
  calc
    Real.sin (τ / 2) * (Real.cos (τ / 2) + Real.cos (3 * τ / 2))
        = (2 * Real.sin (τ / 2) * Real.cos (τ / 2)) * Real.cos τ := by
            rw [hsum]
            ring
    _ = Real.sin τ * Real.cos τ := by rw [hsin1]
    _ = (2 * Real.sin τ * Real.cos τ) / 2 := by ring
    _ = Real.sin (2 * τ) / 2 := by rw [hsin2]

private lemma rpow_seventeen_halves_eq {y₀ : ℝ} (hy₀ : 0 < y₀) :
    y₀ ^ ((17 : ℝ) / 2) = y₀ ^ ((5 : ℝ) / 2) * y₀ ^ 6 := by
  calc
    y₀ ^ ((17 : ℝ) / 2) = y₀ ^ ((5 : ℝ) / 2 + (6 : ℕ)) := by norm_num
    _ = y₀ ^ ((5 : ℝ) / 2) * y₀ ^ (6 : ℕ) := by rw [Real.rpow_add hy₀, Real.rpow_natCast]

/-- Exact secular reduction of the full second-order invariant for $y_0 > 0$:
$I(z, p, \tau) = I_s(z, p, \tau) + R_{\mathrm{osc}}(z, p, \tau)$,
combining the half-angle trigonometric products in $A_3, A_5, A_6$ into $\sin(2\tau)$ and
canceling $y_0^{5/2} / y_0^{17/2} = y_0^{-6}$. -/
theorem secularInvariant_eq_unperturbed_add_secular {y₀ : ℝ} (hy₀ : 0 < y₀) (ε z p τ : ℝ) :
    fullInvariant y₀ ε z p τ =
      secularInvariant y₀ ε z p τ + oscillatoryInvariantRemainder y₀ ε z p τ := by
  have htrig := sin_half_mul_cos_add_cos τ
  have h17 := rpow_seventeen_halves_eq hy₀
  have hs_ne : y₀ ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  have hy6_ne : y₀ ^ 6 ≠ 0 := pow_ne_zero 6 hy₀.ne'
  rw [fullInvariant_def, coeffA3_def, coeffA4_def, coeffA5_def, coeffA6_def,
    secularInvariant_def, oscillatoryInvariantRemainder]
  have hfac1 :
      15 * τ * Real.cos (τ / 2) + 15 * τ * Real.cos (3 * τ / 2) =
        15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)) := by ring
  have hfac2 :
      -15 * τ * Real.cos (τ / 2) - 15 * τ * Real.cos (3 * τ / 2) =
        -(15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2))) := by ring
  rw [hfac1, hfac2]
  have hprod :
      Real.sin (τ / 2) * (15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2))) =
        15 * τ * (Real.sin (2 * τ) / 2) := by
    calc
      Real.sin (τ / 2) * (15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)))
          = 15 * τ * (Real.sin (τ / 2) * (Real.cos (τ / 2) + Real.cos (3 * τ / 2))) := by ring
      _ = 15 * τ * (Real.sin (2 * τ) / 2) := by rw [htrig]
  calc
    coeffA1 ε τ * z + coeffA2 ε τ * p +
        (y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
          1 / (144 * y₀ ^ 6) * (5 * ε ^ 2 * Real.cos τ + 4 * ε ^ 2 * Real.cos (2 * τ) -
            9 * ε ^ 2 * Real.cos (3 * τ) - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ +
            48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ) - 15 * ε ^ 2 * τ * Real.sin (2 * τ)) +
          ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
            (15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)) + 5 * Real.sin (τ / 2) -
              15 * Real.sin (3 * τ / 2) - 4 * Real.sin (5 * τ / 2))) * z ^ 2 +
        (-(ε * (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) -
          ε ^ 2 / (288 * y₀ ^ 6) * (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ -
            7 * Real.sin (2 * τ) - 12 * Real.sin (3 * τ))) * (z * p) +
        (y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
          ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
            (15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)) + 5 * Real.sin (τ / 2) -
              15 * Real.sin (3 * τ / 2) - 4 * Real.sin (5 * τ / 2))) * p ^ 2 +
        (2 / (3 * y₀ ^ ((3 : ℝ) / 2)) +
          ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ 5) +
          ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ ((17 : ℝ) / 2)) *
            (-(15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2))) + 20 * Real.sin (τ / 2) +
              20 * Real.sin (3 * τ / 2) - 11 * Real.sin (5 * τ / 2) +
              5 * Real.sin (7 * τ / 2))) * z ^ 3
      = coeffA1 ε τ * z + coeffA2 ε τ * p +
          (y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
            1 / (144 * y₀ ^ 6) * (5 * ε ^ 2 * Real.cos τ + 4 * ε ^ 2 * Real.cos (2 * τ) -
              9 * ε ^ 2 * Real.cos (3 * τ) - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ +
              48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ) -
              15 * ε ^ 2 * τ * Real.sin (2 * τ)) +
            ε ^ 2 / (144 * y₀ ^ 6) *
              (Real.sin (τ / 2) * (15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)))) +
            ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
              (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
                4 * Real.sin (5 * τ / 2))) * z ^ 2 +
          (-(ε * (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) -
            ε ^ 2 / (288 * y₀ ^ 6) * (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ -
              7 * Real.sin (2 * τ) - 12 * Real.sin (3 * τ))) * (z * p) +
          (y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
            ε ^ 2 / (144 * y₀ ^ 6) *
              (Real.sin (τ / 2) * (15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)))) +
            ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
              (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
                4 * Real.sin (5 * τ / 2))) * p ^ 2 +
          (2 / (3 * y₀ ^ ((3 : ℝ) / 2)) +
            ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ 5) -
            ε ^ 2 / (144 * y₀ ^ ((17 : ℝ) / 2)) *
              (Real.sin (τ / 2) * (15 * τ * (Real.cos (τ / 2) + Real.cos (3 * τ / 2)))) +
            ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ ((17 : ℝ) / 2)) *
              (20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) - 11 * Real.sin (5 * τ / 2) +
                5 * Real.sin (7 * τ / 2))) * z ^ 3 := by ring
    _ = coeffA1 ε τ * z + coeffA2 ε τ * p +
          (y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
            1 / (144 * y₀ ^ 6) * (5 * ε ^ 2 * Real.cos τ + 4 * ε ^ 2 * Real.cos (2 * τ) -
              9 * ε ^ 2 * Real.cos (3 * τ) - 24 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin τ +
              48 * y₀ ^ ((7 : ℝ) / 2) * ε * Real.sin (2 * τ) -
              15 * ε ^ 2 * τ * Real.sin (2 * τ)) +
            ε ^ 2 / (144 * y₀ ^ 6) * (15 * τ * (Real.sin (2 * τ) / 2)) +
            ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
              (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
                4 * Real.sin (5 * τ / 2))) * z ^ 2 +
          (-(ε * (Real.cos τ - Real.cos (2 * τ)) / (3 * y₀ ^ ((5 : ℝ) / 2))) -
            ε ^ 2 / (288 * y₀ ^ 6) * (30 * τ * Real.cos (2 * τ) + 20 * Real.sin τ -
              7 * Real.sin (2 * τ) - 12 * Real.sin (3 * τ))) * (z * p) +
          (y₀ - ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ ((5 : ℝ) / 2)) +
            ε ^ 2 / (144 * y₀ ^ 6) * (15 * τ * (Real.sin (2 * τ) / 2)) +
            ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ 6) *
              (5 * Real.sin (τ / 2) - 15 * Real.sin (3 * τ / 2) -
                4 * Real.sin (5 * τ / 2))) * p ^ 2 +
          (2 / (3 * y₀ ^ ((3 : ℝ) / 2)) +
            ε * (-1 + Real.cos τ) * Real.sin τ / (3 * y₀ ^ 5) -
            ε ^ 2 / (144 * y₀ ^ ((17 : ℝ) / 2)) * (15 * τ * (Real.sin (2 * τ) / 2)) +
            ε ^ 2 * Real.sin (τ / 2) / (144 * y₀ ^ ((17 : ℝ) / 2)) *
              (20 * Real.sin (τ / 2) + 20 * Real.sin (3 * τ / 2) - 11 * Real.sin (5 * τ / 2) +
                5 * Real.sin (7 * τ / 2))) * z ^ 3 := by rw [hprod]
    _ = _ := by
          rw [h17]
          field_simp
          ring

/-! ### Discrete Stroboscopic Sampling at $\tau = n\pi$ -/

/-- Exact cosine evaluation $\cos(2 n \pi) = 1$ at stroboscopic times $\tau = n\pi$
($n \in \mathbb{Z}$). -/
@[simp]
theorem cos_two_mul_int_mul_pi (n : ℤ) :
    Real.cos (2 * ((n : ℝ) * Real.pi)) = 1 := by
  rw [Real.cos_two_mul, Real.cos_int_mul_pi]
  have hsq : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
    simp [zpow_mul]
  rw [hsq]
  norm_num

/-- Exact sine evaluation $\sin(2 n \pi) = 0$ at stroboscopic times $\tau = n\pi$
($n \in \mathbb{Z}$). -/
@[simp]
theorem sin_two_mul_int_mul_pi (n : ℤ) :
    Real.sin (2 * ((n : ℝ) * Real.pi)) = 0 := by
  rw [Real.sin_two_mul, Real.sin_int_mul_pi]
  ring

/-- The stroboscopically sampled secular invariant
$$I_s(z, p, n) = y_0 p^2 + y_0 z^2 + \frac{2 z^3}{3 y_0^{3/2}}
  - \frac{5 n \pi \varepsilon^2}{48 y_0^6} p z$$
obtained by evaluating $I_s(z, p, \tau)$ at $\tau = n\pi$. -/
noncomputable def sampledInvariant (y₀ ε z p n : ℝ) : ℝ :=
  y₀ * p ^ 2 + y₀ * z ^ 2 + 2 * z ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) -
    5 * n * Real.pi * ε ^ 2 / (48 * y₀ ^ 6) * (p * z)

/-- Definitional unfolding of `sampledInvariant`. -/
theorem sampledInvariant_def (y₀ ε z p n : ℝ) :
    sampledInvariant y₀ ε z p n =
      y₀ * p ^ 2 + y₀ * z ^ 2 + 2 * z ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) -
        5 * n * Real.pi * ε ^ 2 / (48 * y₀ ^ 6) * (p * z) :=
  rfl

/-- At $\varepsilon = 0$, `sampledInvariant` reduces to `unperturbedInvariant`. -/
@[simp]
theorem sampledInvariant_zero_eps (y₀ z p n : ℝ) :
    sampledInvariant y₀ 0 z p n = unperturbedInvariant y₀ z p := by
  rw [sampledInvariant_def, unperturbedInvariant_def]
  ring

/-- At sample index $n = 0$, `sampledInvariant` reduces to `unperturbedInvariant`. -/
@[simp]
theorem sampledInvariant_zero_n (y₀ ε z p : ℝ) :
    sampledInvariant y₀ ε z p 0 = unperturbedInvariant y₀ z p := by
  rw [sampledInvariant_def, unperturbedInvariant_def]
  ring

/-- Evaluating `secularInvariant` at any integer multiple $\tau = n\pi$ yields
`sampledInvariant y₀ ε z p n`. -/
theorem secularInvariant_int_mul_pi (y₀ ε z p : ℝ) (n : ℤ) :
    secularInvariant y₀ ε z p ((n : ℝ) * Real.pi) = sampledInvariant y₀ ε z p n := by
  simp only [secularInvariant, sampledInvariant, cos_two_mul_int_mul_pi, sin_two_mul_int_mul_pi]
  ring

/-! ### Initial Invariant Constant and Polar Coordinate Cubic Transformation -/

/-- Initial invariant value $K = I_0(z_0, 0)$ fixed by initial conditions $(z_0, p_0 = 0)$. -/
noncomputable def initialInvariantConst (y₀ z₀ : ℝ) : ℝ :=
  unperturbedInvariant y₀ z₀ 0

/-- Definitional unfolding of `initialInvariantConst`. -/
theorem initialInvariantConst_def (y₀ z₀ : ℝ) :
    initialInvariantConst y₀ z₀ = unperturbedInvariant y₀ z₀ 0 :=
  rfl

/-- Expanded formula $K = y_0 z_0^2 + \frac{2 z_0^3}{3 y_0^{3/2}}$ for `initialInvariantConst`. -/
theorem initialInvariantConst_eq (y₀ z₀ : ℝ) :
    initialInvariantConst y₀ z₀ = y₀ * z₀ ^ 2 + 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) := by
  rw [initialInvariantConst_def, unperturbedInvariant_def]
  ring

/-- At $z_0 = 0$, the initial invariant constant vanishes. -/
@[simp]
theorem initialInvariantConst_zero_right (y₀ : ℝ) :
    initialInvariantConst y₀ 0 = 0 := by
  simp [initialInvariantConst]

/-- Polar cubic coefficient $A(\varphi) = \frac{2 \cos^3\varphi}{3 y_0^{3/2}}$ from Eq. (14). -/
noncomputable def cubicCoeffA (y₀ φ : ℝ) : ℝ :=
  2 * Real.cos φ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2))

/-- Definitional unfolding of `cubicCoeffA`. -/
theorem cubicCoeffA_def (y₀ φ : ℝ) :
    cubicCoeffA y₀ φ = 2 * Real.cos φ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) :=
  rfl

/-- For $y_0 > 0$ and $\cos\varphi \ne 0$, the leading polar cubic coefficient $A(\varphi)$ is
nonzero. -/
theorem cubicCoeffA_ne_zero {y₀ φ : ℝ} (hy₀ : 0 < y₀) (hcos : Real.cos φ ≠ 0) :
    cubicCoeffA y₀ φ ≠ 0 := by
  unfold cubicCoeffA
  have hy32 : y₀ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  positivity

/-- Polar quadratic coefficient
$$B(\varphi, n) = y_0 - \frac{5 n \pi \varepsilon^2}{96 y_0^6} \sin(2\varphi)$$
from Eq. (15). -/
noncomputable def cubicCoeffB (y₀ ε φ n : ℝ) : ℝ :=
  y₀ - 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * Real.sin (2 * φ)

/-- Definitional unfolding of `cubicCoeffB`. -/
theorem cubicCoeffB_def (y₀ ε φ n : ℝ) :
    cubicCoeffB y₀ ε φ n = y₀ - 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * Real.sin (2 * φ) :=
  rfl

/-- At $\varepsilon = 0$, `cubicCoeffB` reduces to $y_0$. -/
@[simp]
theorem cubicCoeffB_zero_eps (y₀ φ n : ℝ) :
    cubicCoeffB y₀ 0 φ n = y₀ := by
  simp [cubicCoeffB]

/-- At $n = 0$, `cubicCoeffB` reduces to $y_0$. -/
@[simp]
theorem cubicCoeffB_zero_n (y₀ ε φ : ℝ) :
    cubicCoeffB y₀ ε φ 0 = y₀ := by
  simp [cubicCoeffB]

/-- Polar constant term $D = -y_0 z_0^2 - \frac{2 z_0^3}{3 y_0^{3/2}}$ from Eq. (16). -/
noncomputable def cubicCoeffD (y₀ z₀ : ℝ) : ℝ :=
  -y₀ * z₀ ^ 2 - 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2))

/-- Definitional unfolding of `cubicCoeffD`. -/
theorem cubicCoeffD_def (y₀ z₀ : ℝ) :
    cubicCoeffD y₀ z₀ = -y₀ * z₀ ^ 2 - 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) :=
  rfl

/-- At $z_0 = 0$, the constant term `cubicCoeffD` vanishes. -/
@[simp]
theorem cubicCoeffD_zero_right (y₀ : ℝ) :
    cubicCoeffD y₀ 0 = 0 := by
  simp [cubicCoeffD]

/-- Relation $D = -K$ between the polar constant term and the initial invariant constant. -/
theorem cubicCoeffD_eq_neg_initialInvariantConst (y₀ z₀ : ℝ) :
    cubicCoeffD y₀ z₀ = -initialInvariantConst y₀ z₀ := by
  rw [cubicCoeffD, initialInvariantConst_eq]
  ring

/-- Strict negativity $D < 0$ inside the potential-well region $z_0 > -\frac{3}{2} y_0^{5/2}$
for $y_0 > 0$ and $z_0 \ne 0$. -/
theorem cubicCoeffD_neg {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀) :
    cubicCoeffD y₀ z₀ < 0 := by
  set y32 : ℝ := y₀ ^ ((3 : ℝ) / 2)
  have hy32_pos : 0 < y32 := Real.rpow_pos_of_pos hy₀ _
  have hy32_ne : y32 ≠ 0 := hy32_pos.ne'
  have hy52 : y₀ ^ ((5 : ℝ) / 2) = y₀ * y32 := by
    calc
      y₀ ^ ((5 : ℝ) / 2) = y₀ ^ ((1 : ℝ) + (3 : ℝ) / 2) := by norm_num
      _ = y₀ ^ (1 : ℝ) * y₀ ^ ((3 : ℝ) / 2) := Real.rpow_add hy₀ _ _
      _ = y₀ * y32 := by rw [Real.rpow_one]
  have hD_eq :
      cubicCoeffD y₀ z₀ = -(z₀ ^ 2 * (3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₀) / (3 * y32)) := by
    unfold cubicCoeffD
    rw [hy52]
    field_simp
    ring
  rw [hD_eq, neg_lt_zero]
  have hz2 : 0 < z₀ ^ 2 := sq_pos_of_ne_zero hz₀
  have hlin : 0 < 3 * y₀ ^ ((5 : ℝ) / 2) + 2 * z₀ := by linarith
  positivity

/-- Strict negativity $D < 0$ whenever $y_0 > 0$ and $z_0 > 0$. -/
theorem cubicCoeffD_neg_of_pos {y₀ z₀ : ℝ} (hy₀ : 0 < y₀) (hz₀ : 0 < z₀) :
    cubicCoeffD y₀ z₀ < 0 := by
  apply cubicCoeffD_neg hy₀ hz₀.ne'
  have hs : 0 < y₀ ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  linarith

/-- The radial depressed cubic $A(\varphi) r^3 + B(\varphi, n) r^2 + D$ in polar coordinates. -/
noncomputable def radialCubic (y₀ ε z₀ φ n : ℝ) : Cubic ℝ :=
  depressedCubic (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) (cubicCoeffD y₀ z₀)

/-- Definitional unfolding of `radialCubic`. -/
theorem radialCubic_def (y₀ ε z₀ φ n : ℝ) :
    radialCubic y₀ ε z₀ φ n =
      depressedCubic (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) (cubicCoeffD y₀ z₀) :=
  rfl

/-- Substituting polar coordinates $z = r\cos\varphi$, $p = r\sin\varphi$ into
$I_s(z, p, n) - K$ yields the depressed cubic evaluation
$A(\varphi) r^3 + B(\varphi, n) r^2 + D$. -/
theorem sampledInvariant_polar_sub_initial_eq (y₀ ε z₀ r φ n : ℝ) :
    sampledInvariant y₀ ε (r * Real.cos φ) (r * Real.sin φ) n - initialInvariantConst y₀ z₀ =
      depressedCubicEval (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) (cubicCoeffD y₀ z₀) r := by
  rw [sampledInvariant_def, depressedCubicEval_def, cubicCoeffA_def, cubicCoeffB_def,
    cubicCoeffD_def, initialInvariantConst_eq]
  have htrig : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have hsin2 : Real.sin (2 * φ) = 2 * Real.sin φ * Real.cos φ := Real.sin_two_mul φ
  rw [hsin2]
  calc
    y₀ * (r * Real.sin φ) ^ 2 + y₀ * (r * Real.cos φ) ^ 2 +
        2 * (r * Real.cos φ) ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) -
        5 * n * Real.pi * ε ^ 2 / (48 * y₀ ^ 6) * (r * Real.sin φ * (r * Real.cos φ)) -
        (y₀ * z₀ ^ 2 + 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)))
      = y₀ * r ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) +
          2 * Real.cos φ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) * r ^ 3 -
          5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * (2 * Real.sin φ * Real.cos φ) * r ^ 2 +
          (-y₀ * z₀ ^ 2 - 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2))) := by ring
    _ = 2 * Real.cos φ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2)) * r ^ 3 +
          (y₀ - 5 * n * Real.pi * ε ^ 2 / (96 * y₀ ^ 6) * (2 * Real.sin φ * Real.cos φ)) *
            r ^ 2 +
          (-y₀ * z₀ ^ 2 - 2 * z₀ ^ 3 / (3 * y₀ ^ ((3 : ℝ) / 2))) := by
        rw [htrig]
        ring

/-- Equivalence between $r$ being a root of `radialCubic y₀ ε z₀ φ n` and the polar point
$(z, p) = (r\cos\varphi, r\sin\varphi)$ lying on the sampled invariant surface
$I_s(z, p, n) = K$. -/
theorem radialCubic_eval_eq_zero_iff (y₀ ε z₀ r φ n : ℝ) :
    (radialCubic y₀ ε z₀ φ n).toPoly.eval r = 0 ↔
      sampledInvariant y₀ ε (r * Real.cos φ) (r * Real.sin φ) n =
        initialInvariantConst y₀ z₀ := by
  rw [radialCubic, depressedCubic_toPoly_eval, ← sampledInvariant_polar_sub_initial_eq,
    sub_eq_zero]

/-! ### Polar Double-Root Condition and Analytic Rupture Function -/

private lemma neg_twentySeven_div_four_polar_coeffs {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀) :
    -(27 / 4) * cubicCoeffD y₀ z₀ * cubicCoeffA y₀ φ ^ 2 =
      ruptureParamC y₀ z₀ * Real.cos φ ^ 6 := by
  rw [cubicCoeffD_def, cubicCoeffA_def,
    ← neg_twentySeven_div_four_polar_coeff_eq (y₀ := y₀) (z₀ := z₀) (c := Real.cos φ) hy₀]
  ring

/-- Polar double-root equivalence (Eq. (22) of Subsection 2.1): for $y_0 > 0$, $\cos\varphi \ne 0$,
and $D \ne 0$, the radial cubic $A(\varphi) r^3 + B(\varphi, n) r^2 + D$ admits a nonzero double
real root if and only if $B(\varphi, n) = C^{1/3} \cos^2\varphi$. -/
theorem radialCubic_doubleRoot_iff {y₀ ε z₀ φ n : ℝ}
    (hy₀ : 0 < y₀) (hcos : Real.cos φ ≠ 0) (hD : cubicCoeffD y₀ z₀ ≠ 0) :
    (∃ r ≠ 0, (radialCubic y₀ ε z₀ φ n).toPoly.eval r = 0 ∧
        depressedCubicDeriv (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) r = 0) ↔
      cubicCoeffB y₀ ε φ n = Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 := by
  have hA : cubicCoeffA y₀ φ ≠ 0 := cubicCoeffA_ne_zero hy₀ hcos
  simp only [radialCubic, depressedCubic_toPoly_eval]
  rw [(depressedCubic_doubleRoot_iff hA hD).trans (depressedCubic_B_eq_signedCbrt_iff hA hD),
    neg_twentySeven_div_four_polar_coeffs hy₀, Real.signedCbrt_mul]
  have hcos6 : Real.signedCbrt (Real.cos φ ^ 6) = Real.cos φ ^ 2 := by
    have hpow : Real.cos φ ^ 6 = (Real.cos φ ^ 2) ^ 3 := by ring
    rw [hpow, Real.signedCbrt_cube]
  rw [hcos6]

/-- Critical radial coordinate
$$r^*(\varphi) = -\frac{C^{1/3} y_0^{3/2}}{\cos\varphi}$$
at a polar double root. -/
noncomputable def radialRuptureRadius (y₀ z₀ φ : ℝ) : ℝ :=
  -(Real.signedCbrt (ruptureParamC y₀ z₀) * y₀ ^ ((3 : ℝ) / 2)) / Real.cos φ

/-- Definitional unfolding of `radialRuptureRadius`. -/
theorem radialRuptureRadius_def (y₀ z₀ φ : ℝ) :
    radialRuptureRadius y₀ z₀ φ =
      -(Real.signedCbrt (ruptureParamC y₀ z₀) * y₀ ^ ((3 : ℝ) / 2)) / Real.cos φ :=
  rfl

/-- Under the polar double-root relation $B(\varphi, n) = C^{1/3} \cos^2\varphi$, the nontrivial
critical radius $r^* = -2 B(\varphi, n) / (3 A(\varphi))$ simplifies to
`radialRuptureRadius y₀ z₀ φ`. -/
theorem ruptureRadius_polar_eq {y₀ ε z₀ φ n : ℝ} (hy₀ : 0 < y₀) (hcos : Real.cos φ ≠ 0)
    (hB : cubicCoeffB y₀ ε φ n = Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) :
    ruptureRadius (cubicCoeffA y₀ φ) (cubicCoeffB y₀ ε φ n) = radialRuptureRadius y₀ z₀ φ := by
  have hy32_ne : y₀ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  rw [ruptureRadius_def, hB, cubicCoeffA_def, radialRuptureRadius_def]
  field_simp

/-- Nonvanishing of `radialRuptureRadius` inside the potential well $z_0 > -\frac{3}{2} y_0^{5/2}$
for $y_0 > 0$, $z_0 \ne 0$, and $\cos\varphi \ne 0$. -/
theorem radialRuptureRadius_ne_zero {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀) (hcos : Real.cos φ ≠ 0) :
    radialRuptureRadius y₀ z₀ φ ≠ 0 := by
  unfold radialRuptureRadius
  have hC : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
  have hcbrt : Real.signedCbrt (ruptureParamC y₀ z₀) ≠ 0 :=
    (Real.signedCbrt_pos_iff.mpr hC).ne'
  have hy32 : y₀ ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hy₀ _).ne'
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hcbrt hy32)) hcos

/-- For $y_0 > 0$, $z_0 \ne 0$ in the potential well, and $\cos\varphi < 0$ (left half-plane),
the critical radial coordinate $r^*(\varphi)$ is strictly positive. -/
theorem radialRuptureRadius_pos_of_cos_neg {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀) (hcos : Real.cos φ < 0) :
    0 < radialRuptureRadius y₀ z₀ φ := by
  unfold radialRuptureRadius
  have hC : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
  have hcbrt : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC
  have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos hcbrt hy32)) hcos

/-- For $y_0 > 0$, $z_0 \ne 0$ in the potential well, and $\cos\varphi > 0$ (right half-plane),
the critical radial coordinate $r^*(\varphi)$ is strictly negative. -/
theorem radialRuptureRadius_neg_of_cos_pos {y₀ z₀ φ : ℝ} (hy₀ : 0 < y₀) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀) (hcos : 0 < Real.cos φ) :
    radialRuptureRadius y₀ z₀ φ < 0 := by
  unfold radialRuptureRadius
  have hC : 0 < ruptureParamC y₀ z₀ := ruptureParamC_pos hy₀ hz₀ hwell
  have hcbrt : 0 < Real.signedCbrt (ruptureParamC y₀ z₀) := Real.signedCbrt_pos_iff.mpr hC
  have hy32 : 0 < y₀ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hy₀ _
  rw [neg_div, neg_lt_zero]
  positivity

/-- The reduced polar rupture function
$$\tilde n(\varphi) = \frac{y_0 - C^{1/3}\cos^2\varphi}{\sin(2\varphi)}$$
obtained by factoring out the positive prefactor $\frac{96 y_0^6}{5\pi\varepsilon^2}$ from
$n(\varphi)$. -/
noncomputable def reducedRuptureFn (y₀ z₀ φ : ℝ) : ℝ :=
  (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) / Real.sin (2 * φ)

/-- Definitional unfolding of `reducedRuptureFn`. -/
theorem reducedRuptureFn_def (y₀ z₀ φ : ℝ) :
    reducedRuptureFn y₀ z₀ φ =
      (y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) / Real.sin (2 * φ) :=
  rfl

/-- Periodicity $\tilde n(\varphi + \pi) = \tilde n(\varphi)$ of the reduced rupture function. -/
theorem reducedRuptureFn_add_pi (y₀ z₀ φ : ℝ) :
    reducedRuptureFn y₀ z₀ (φ + Real.pi) = reducedRuptureFn y₀ z₀ φ := by
  unfold reducedRuptureFn
  have harg : 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi := by ring
  rw [Real.cos_add_pi, harg, Real.sin_add_two_pi]
  ring

/-- The analytic polar rupture index function
$$n(\varphi) = \frac{96 y_0^6}{5\pi\varepsilon^2}\,
  \frac{y_0 - C^{1/3}\cos^2\varphi}{\sin(2\varphi)}$$
from Eq. (24) of Subsection 2.1. -/
noncomputable def ruptureIndexFn (y₀ ε z₀ φ : ℝ) : ℝ :=
  96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) * reducedRuptureFn y₀ z₀ φ

/-- Definitional unfolding of `ruptureIndexFn`. -/
theorem ruptureIndexFn_def (y₀ ε z₀ φ : ℝ) :
    ruptureIndexFn y₀ ε z₀ φ =
      96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) * reducedRuptureFn y₀ z₀ φ :=
  rfl

/-- Expanded formula for `ruptureIndexFn` matching Eq. (24) of Subsection 2.1. -/
theorem ruptureIndexFn_eq (y₀ ε z₀ φ : ℝ) :
    ruptureIndexFn y₀ ε z₀ φ =
      96 * y₀ ^ 6 / (5 * Real.pi * ε ^ 2) *
        ((y₀ - Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2) / Real.sin (2 * φ)) :=
  rfl

/-- Periodicity $n(\varphi + \pi) = n(\varphi)$ of the analytic rupture index function. -/
theorem ruptureIndexFn_add_pi (y₀ ε z₀ φ : ℝ) :
    ruptureIndexFn y₀ ε z₀ (φ + Real.pi) = ruptureIndexFn y₀ ε z₀ φ := by
  unfold ruptureIndexFn
  rw [reducedRuptureFn_add_pi]

/-- Evaluating the quadratic polar coefficient $B(\varphi, n)$ at $n = n(\varphi)$ recovers
$C^{1/3} \cos^2\varphi$ whenever $y_0 > 0$, $\varepsilon \ne 0$, and $\sin(2\varphi) \ne 0$. -/
theorem cubicCoeffB_ruptureIndexFn {y₀ ε z₀ φ : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hsin2 : Real.sin (2 * φ) ≠ 0) :
    cubicCoeffB y₀ ε φ (ruptureIndexFn y₀ ε z₀ φ) =
      Real.signedCbrt (ruptureParamC y₀ z₀) * Real.cos φ ^ 2 := by
  have hy6_ne : y₀ ^ 6 ≠ 0 := pow_ne_zero 6 hy₀.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have heps2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  unfold cubicCoeffB ruptureIndexFn reducedRuptureFn
  field_simp
  ring

/-- Complete double-root verification at the analytic rupture index $n = n(\varphi)$ and critical
radius $r^*(\varphi) = -C^{1/3} y_0^{3/2} / \cos\varphi$: for $y_0 > 0$, $\varepsilon \ne 0$,
$z_0 \ne 0$ in the potential well $z_0 > -\frac{3}{2} y_0^{5/2}$, and $\cos\varphi \ne 0$,
$\sin\varphi \ne 0$, $r^*(\varphi)$ is a nonzero double root of the radial cubic. -/
theorem radialRuptureRadius_doubleRoot_at_ruptureIndexFn {y₀ ε z₀ φ : ℝ}
    (hy₀ : 0 < y₀) (hε : ε ≠ 0) (hz₀ : z₀ ≠ 0)
    (hwell : -(3 / 2) * y₀ ^ ((5 : ℝ) / 2) < z₀)
    (hcos : Real.cos φ ≠ 0) (hsin : Real.sin φ ≠ 0) :
    (radialCubic y₀ ε z₀ φ (ruptureIndexFn y₀ ε z₀ φ)).toPoly.eval
        (radialRuptureRadius y₀ z₀ φ) = 0 ∧
      depressedCubicDeriv (cubicCoeffA y₀ φ)
        (cubicCoeffB y₀ ε φ (ruptureIndexFn y₀ ε z₀ φ))
        (radialRuptureRadius y₀ z₀ φ) = 0 ∧
      radialRuptureRadius y₀ z₀ φ ≠ 0 := by
  have hsin2 : Real.sin (2 * φ) ≠ 0 := by
    rw [Real.sin_two_mul]
    positivity
  have hB := cubicCoeffB_ruptureIndexFn (z₀ := z₀) hy₀ hε hsin2
  have hr := ruptureRadius_polar_eq hy₀ hcos hB
  have hA : cubicCoeffA y₀ φ ≠ 0 := cubicCoeffA_ne_zero hy₀ hcos
  have hD : cubicCoeffD y₀ z₀ ≠ 0 := (cubicCoeffD_neg hy₀ hz₀ hwell).ne
  obtain ⟨r, hr0, heval, hderiv⟩ := (radialCubic_doubleRoot_iff hy₀ hcos hD).mpr hB
  have hreq : r = radialRuptureRadius y₀ z₀ φ := by
    rcases (depressedCubicDeriv_eq_zero_iff hA r).mp hderiv with rfl | rfl
    · exact (hr0 rfl).elim
    · exact hr
  rw [hreq] at hr0 heval hderiv
  exact ⟨heval, hderiv, hr0⟩

end Papers.arxiv_2512_00121
