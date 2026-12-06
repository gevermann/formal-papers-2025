module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Spohn, "The Popkov-Schütz two-lane
   lattice gas: Universality for general jump rates", arXiv:2510.12678 (v2),
   https://arxiv.org/abs/2510.12678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_12678.Expansion

/-!
# Universality Classes, Coupled Burgers Normal Form, and Symmetries

Formalizes Section 4 (*Summary and discussions*) of Herbert Spohn, *The Popkov-Schütz two-lane
lattice gas: Universality for general jump rates* (`arXiv:2510.12678v2`):

1. Orthogonal rotation by `\pi/4` and diagonal dilation transforming the stationary second-order
   current `(j_{\eta,2}, j_{\zeta,2})` into the coupled Burgers flux `(21)` and, upon rescaling,
   into the cyclic coupled Burgers normal form `(22)` with coupling constant
   `X(q) = \sqrt{1+q} / (2\sqrt{1+q} - 1)` (`(23)`).
2. Exact characterization of the image of `q \mapsto X(q)` for `q > -1` (`2\sqrt{1+q} - 1 \ne 0`):
   `X(q) \in (-\infty, 0) \cup (1/2, \infty)`, proving that the interval `[0, 1/2]` is excluded
   while every point in `(-\infty, 0) \cup (1/2, \infty)` is realized uniquely.
3. Parameter classification of the four-parameter stationary universality class at fixed `q > -1`
   and time scale `a = 1`, collapsing to the unique point `tasepCyclicRates q` for TASEP.
4. Exact comparison between microscopic particle-hole plus lane-exchange symmetry
   (`\alpha = \beta` and `\tilde{\alpha} = \tilde{\beta}`) and emergent `\phi_1 \mapsto -\phi_1`
   symmetry of the quadratic coupled Burgers equations for all stationary jump rates.

## Main declarations

- `Papers.arxiv_2510_12678.rotPiFour`: Orthogonal rotation by `\pi/4`.
- `Papers.arxiv_2510_12678.burgers21Flux1`, `Papers.arxiv_2510_12678.burgers21Flux2`,
  `Papers.arxiv_2510_12678.rotated_dilated_eq_burgers21`: Reduction of the second-order current
  to the coupled Burgers system `(21)`.
- `Papers.arxiv_2510_12678.couplingX`, `Papers.arxiv_2510_12678.burgers22Flux1`,
  `Papers.arxiv_2510_12678.burgers22Flux2`,
  `Papers.arxiv_2510_12678.burgers21_rescale_eq_burgers22`:
  Rescaling to the cyclic coupled Burgers normal form `(22)`–`(23)`.
- `Papers.arxiv_2510_12678.couplingX_not_mem_Icc`,
  `Papers.arxiv_2510_12678.couplingX_surjective_complement`:
  Exact range `(-\infty, 0) \cup (1/2, \infty)` of `X(q)` along the cyclic diagonal.
- `Papers.arxiv_2510_12678.stationary_rates_eq_generalStationaryRates`,
  `Papers.arxiv_2510_12678.stationary_tasep_eq_tasepCyclicRates`,
  `Papers.arxiv_2510_12678.generalStationaryRates_quad_universal`: Four-parameter stationary
  universality class and TASEP uniqueness.
- `Papers.arxiv_2510_12678.IsParticleHoleSymmetric`,
  `Papers.arxiv_2510_12678.exchangeRate_particleHole_iff`,
  `Papers.arxiv_2510_12678.burgers22_particleHole_symmetry`: Microscopic vs. emergent
  macroscopic particle-hole symmetry.

## Source correspondence

- Equation `(21)`: `rotPiFour`, `burgers21Flux1`, `burgers21Flux2`, `dilatedField1`,
  `dilatedField2`, `rotated_dilated_eq_burgers21`.
- Equations `(22)`–`(23)`: `couplingX`, `burgers22Flux1`, `burgers22Flux2`,
  `burgers21_rescale_eq_burgers22`.
- Section 4 diagonal range `[0, 1/2]` exclusion: `couplingX_lt_zero_of_lt`,
  `half_lt_couplingX_of_gt`, `couplingX_not_mem_Icc`, `couplingX_surjective_complement`.
- Section 4 four-parameter stationary class and TASEP singleton:
  `stationary_rates_eq_generalStationaryRates`, `stationary_tasep_eq_tasepCyclicRates`,
  `generalStationaryRates_quad_universal`.
- Section 4 particle-hole symmetry: `IsParticleHoleSymmetric`, `exchangeRate_particleHole_iff`,
  `tasepCyclicRates_isParticleHoleSymmetric`,
  `generalStationaryRates_isParticleHoleSymmetric_iff`, `burgers22_particleHole_symmetry`,
  `currentEtaQuad_swap_eq_neg_currentZetaQuad`.
-/

namespace Papers.arxiv_2510_12678

public section

/-! ### Orthogonal rotation by `\pi/4` and dilation to coupled Burgers equations `(21)`–`(23)` -/

/-- Orthogonal rotation by `\pi/4` mapping `(u, v)` to `((u + v)/\sqrt{2}, (u - v)/\sqrt{2})`. -/
@[nolint defsWithUnderscore]
noncomputable def rotPiFour (x y : ℝ) : ℝ × ℝ :=
  ((x + y) / Real.sqrt 2, (x - y) / Real.sqrt 2)

lemma rotPiFour_def (x y : ℝ) :
    rotPiFour x y = ((x + y) / Real.sqrt 2, (x - y) / Real.sqrt 2) := by
  unfold rotPiFour; rfl

/-- `rotPiFour` is an orthogonal transformation preserving the Euclidean norm squared. -/
theorem rotPiFour_norm_sq (x y : ℝ) :
    (rotPiFour x y).1 ^ 2 + (rotPiFour x y).2 ^ 2 = x ^ 2 + y ^ 2 := by
  rw [rotPiFour_def]
  dsimp only
  rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Sum of the reduced second-order lane currents `(j_{\eta,2} + j_{\zeta,2})(\epsilon, \kappa)`
simplifies to `-a(\epsilon + \kappa)(\epsilon - \kappa)` independently of `q`. -/
theorem currentEtaQuad_add_currentZetaQuad (a q ε κ : ℝ) :
    currentEtaQuad a q ε κ + currentZetaQuad a q ε κ = -a * (ε + κ) * (ε - κ) := by
  rw [currentZetaQuad_def, currentEtaQuad_def, currentEtaQuad_def]
  ring

/-- Difference of the reduced second-order lane currents
`(j_{\eta,2} - j_{\zeta,2})(\epsilon, \kappa)` diagonalizes in `(\epsilon + \kappa)` and
`(\epsilon - \kappa)` for `q > -1`. -/
theorem currentEtaQuad_sub_currentZetaQuad {q : ℝ} (hq : -1 < q) (a ε κ : ℝ) :
    currentEtaQuad a q ε κ - currentZetaQuad a q ε κ =
      -(a / 2) * (Real.sqrt (1 + q) * (ε + κ) ^ 2 +
        (2 - 1 / Real.sqrt (1 + q)) * (ε - κ) ^ 2) := by
  have h1q : 0 < 1 + q := by linarith
  set s := Real.sqrt (1 + q)
  have hs_sq : s ^ 2 = 1 + q := Real.sq_sqrt h1q.le
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr h1q).ne'
  rw [currentZetaQuad_def, currentEtaQuad_def, currentEtaQuad_def]
  change a * (-ε ^ 2 - (q / (4 * s)) * (ε ^ 2 + κ ^ 2) +
        ((2 * s - 2 - q) / (2 * s)) * ε * κ) -
      -(a * (-κ ^ 2 - (q / (4 * s)) * (κ ^ 2 + ε ^ 2) +
        ((2 * s - 2 - q) / (2 * s)) * κ * ε)) =
    -(a / 2) * (s * (ε + κ) ^ 2 + (2 - 1 / s) * (ε - κ) ^ 2)
  have hq_sub : q = s ^ 2 - 1 := by linarith
  rw [hq_sub]
  field_simp [hs_ne]
  ring

/-- Nonlinear flux component `2 \phi_1 \phi_2` of the first coupled Burgers equation `(21)`. -/
@[nolint defsWithUnderscore]
def burgers21Flux1 (φ₁ φ₂ : ℝ) : ℝ := 2 * φ₁ * φ₂

lemma burgers21Flux1_def (φ₁ φ₂ : ℝ) : burgers21Flux1 φ₁ φ₂ = 2 * φ₁ * φ₂ := by
  unfold burgers21Flux1; rfl

/-- Nonlinear flux component `\phi_1^2 + (2 - (1 + q)^{-1/2})\phi_2^2` of the second coupled
Burgers equation `(21)`. -/
@[nolint defsWithUnderscore]
noncomputable def burgers21Flux2 (q φ₁ φ₂ : ℝ) : ℝ :=
  φ₁ ^ 2 + (2 - 1 / Real.sqrt (1 + q)) * φ₂ ^ 2

lemma burgers21Flux2_def (q φ₁ φ₂ : ℝ) :
    burgers21Flux2 q φ₁ φ₂ = φ₁ ^ 2 + (2 - 1 / Real.sqrt (1 + q)) * φ₂ ^ 2 := by
  unfold burgers21Flux2; rfl

/-- First rotated-and-dilated continuum field `\phi_1` from `(21)`. -/
@[nolint defsWithUnderscore]
noncomputable def dilatedField1 (a q ε κ : ℝ) : ℝ :=
  (a / 2) * Real.sqrt (Real.sqrt (1 + q)) * (ε + κ)

lemma dilatedField1_def (a q ε κ : ℝ) :
    dilatedField1 a q ε κ = (a / 2) * Real.sqrt (Real.sqrt (1 + q)) * (ε + κ) := by
  unfold dilatedField1; rfl

/-- Second rotated-and-dilated continuum field `\phi_2` from `(21)`. -/
@[nolint defsWithUnderscore]
noncomputable def dilatedField2 (a ε κ : ℝ) : ℝ :=
  (a / 2) * (ε - κ)

lemma dilatedField2_def (a ε κ : ℝ) :
    dilatedField2 a ε κ = (a / 2) * (ε - κ) := by
  unfold dilatedField2; rfl

/-- Explicit expression of the dilated fields `(dilatedField1, dilatedField2)` as a positive
diagonal rescaling of the `\pi/4`-rotated coordinates `rotPiFour \epsilon \kappa`. -/
theorem dilatedField_eq_rotPiFour (a q ε κ : ℝ) :
    dilatedField1 a q ε κ =
        (a / 2) * Real.sqrt (Real.sqrt (1 + q)) * Real.sqrt 2 * (rotPiFour ε κ).1 ∧
      dilatedField2 a ε κ = (a / 2) * Real.sqrt 2 * (rotPiFour ε κ).2 := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [dilatedField1_def, dilatedField2_def, rotPiFour_def]
  constructor <;> dsimp only <;> field_simp [h2]

/-- Evenness of the coupled Burgers flux `(21)` under simultaneous sign reversal
`(\phi_1, \phi_2) \mapsto (-\phi_1, -\phi_2)`. -/
theorem burgers21Flux_neg (q φ₁ φ₂ : ℝ) :
    burgers21Flux1 (-φ₁) (-φ₂) = burgers21Flux1 φ₁ φ₂ ∧
      burgers21Flux2 q (-φ₁) (-φ₂) = burgers21Flux2 q φ₁ φ₂ := by
  simp only [burgers21Flux1_def, burgers21Flux2_def]
  constructor <;> ring

/-- Rotation by `\pi/4` followed by diagonal dilation maps the stationary second-order current
vector `(j_{\eta,2}, j_{\zeta,2})` directly onto the coupled Burgers nonlinearity `(21)`. -/
theorem rotated_dilated_eq_burgers21 {q : ℝ} (hq : -1 < q) (a ε κ : ℝ) :
    -(a / 2) * Real.sqrt (Real.sqrt (1 + q)) *
        (currentEtaQuad a q ε κ + currentZetaQuad a q ε κ) =
      burgers21Flux1 (dilatedField1 a q ε κ) (dilatedField2 a ε κ) ∧
    -(a / 2) *
        (currentEtaQuad a q ε κ - currentZetaQuad a q ε κ) =
      burgers21Flux2 q (dilatedField1 a q ε κ) (dilatedField2 a ε κ) := by
  refine ⟨?_, ?_⟩
  · rw [currentEtaQuad_add_currentZetaQuad, burgers21Flux1_def,
      dilatedField1_def, dilatedField2_def]
    ring
  · rw [currentEtaQuad_sub_currentZetaQuad hq, burgers21Flux2_def,
      dilatedField1_def, dilatedField2_def]
    have hsq : Real.sqrt (Real.sqrt (1 + q)) ^ 2 = Real.sqrt (1 + q) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    linear_combination -((a / 2) ^ 2 * (ε + κ) ^ 2) * hsq

/-- Cyclic Burgers coupling parameter `X(q) = \sqrt{1 + q} / (2\sqrt{1 + q} - 1)` from `(23)`. -/
@[nolint defsWithUnderscore]
noncomputable def couplingX (q : ℝ) : ℝ :=
  Real.sqrt (1 + q) / (2 * Real.sqrt (1 + q) - 1)

lemma couplingX_def (q : ℝ) :
    couplingX q = Real.sqrt (1 + q) / (2 * Real.sqrt (1 + q) - 1) := by
  unfold couplingX; rfl

/-- Nonlinear flux component `2 X \psi_1 \psi_2` of the rescaled cyclic Burgers equation `(22)`. -/
@[nolint defsWithUnderscore]
def burgers22Flux1 (X ψ₁ ψ₂ : ℝ) : ℝ := 2 * X * ψ₁ * ψ₂

lemma burgers22Flux1_def (X ψ₁ ψ₂ : ℝ) : burgers22Flux1 X ψ₁ ψ₂ = 2 * X * ψ₁ * ψ₂ := by
  unfold burgers22Flux1; rfl

/-- Nonlinear flux component `X \psi_1^2 + \psi_2^2` of the rescaled cyclic Burgers equation
`(22)`. -/
@[nolint defsWithUnderscore]
def burgers22Flux2 (X ψ₁ ψ₂ : ℝ) : ℝ := X * ψ₁ ^ 2 + ψ₂ ^ 2

lemma burgers22Flux2_def (X ψ₁ ψ₂ : ℝ) : burgers22Flux2 X ψ₁ ψ₂ = X * ψ₁ ^ 2 + ψ₂ ^ 2 := by
  unfold burgers22Flux2; rfl

/-- Isotropic field rescaling `\phi_i = X(q)\psi_i` (where
`X(q) = (2 - (1 + q)^{-1/2})^{-1} = \sqrt{1 + q} / (2\sqrt{1 + q} - 1)`) transforms the coupled
Burgers nonlinearities `(21)` directly into the cyclic coupled Burgers system `(22)`–`(23)`:
`X^{-1} (2 \phi_1 \phi_2) = 2 X \psi_1 \psi_2` and
`X^{-1} (\phi_1^2 + (2 - (1 + q)^{-1/2})\phi_2^2) = X \psi_1^2 + \psi_2^2`. -/
theorem burgers21_rescale_eq_burgers22 {q : ℝ} (hq : -1 < q)
    (hreg : 2 * Real.sqrt (1 + q) - 1 ≠ 0) (ψ₁ ψ₂ : ℝ) :
    let X := couplingX q
    let r := 2 - 1 / Real.sqrt (1 + q)
    r * burgers21Flux1 (X * ψ₁) (X * ψ₂) = burgers22Flux1 X ψ₁ ψ₂ ∧
    r * burgers21Flux2 q (X * ψ₁) (X * ψ₂) = burgers22Flux2 X ψ₁ ψ₂ := by
  intro X r
  have h1q : 0 < 1 + q := by linarith
  set s := Real.sqrt (1 + q)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr h1q).ne'
  have hr_eq : r = (2 * s - 1) / s := by
    dsimp [r, s]
    field_simp [hs_ne]
  have hXr : X * r = 1 := by
    dsimp [X]
    rw [couplingX_def, hr_eq]
    change (s / (2 * s - 1)) * ((2 * s - 1) / s) = 1
    rw [div_mul_div_comm, mul_comm s, div_self (mul_ne_zero hreg hs_ne)]
  refine ⟨?_, ?_⟩
  · rw [burgers21Flux1_def, burgers22Flux1_def]
    linear_combination 2 * X * ψ₁ * ψ₂ * hXr
  · rw [burgers21Flux2_def, burgers22Flux2_def]
    change r * ((X * ψ₁) ^ 2 + r * (X * ψ₂) ^ 2) = X * ψ₁ ^ 2 + ψ₂ ^ 2
    linear_combination (X * ψ₁ ^ 2 + (X * r + 1) * ψ₂ ^ 2) * hXr

/-! ### Range of the cyclic coupling parameter `X(q)` along `{X = Y}` -/

/-- For `-1 < q < -3/4`, `2\sqrt{1+q} - 1 < 0` and `X(q) < 0`. -/
theorem couplingX_lt_zero_of_lt {q : ℝ} (hq : -1 < q) (hq_lt : q < -3 / 4) :
    couplingX q < 0 := by
  have h1q : 0 < 1 + q := by linarith
  have hs_pos : 0 < Real.sqrt (1 + q) := Real.sqrt_pos.mpr h1q
  have hs_lt : Real.sqrt (1 + q) < 1 / 2 := by
    have hlt : 1 + q < (1 / 2 : ℝ) ^ 2 := by linarith
    calc
      Real.sqrt (1 + q) < Real.sqrt ((1 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt h1q.le hlt
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  rw [couplingX_def]
  exact div_neg_of_pos_of_neg hs_pos (by linarith)

/-- For `q > -3/4`, `2\sqrt{1+q} - 1 > 0` and `X(q) > 1/2`. -/
theorem half_lt_couplingX_of_gt {q : ℝ} (hq_gt : -3 / 4 < q) :
    1 / 2 < couplingX q := by
  have h1q : 0 < 1 + q := by linarith
  have hs_gt : 1 / 2 < Real.sqrt (1 + q) := by
    have hgt : (1 / 2 : ℝ) ^ 2 < 1 + q := by linarith
    calc
      (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (1 + q) := Real.sqrt_lt_sqrt (by norm_num) hgt
  have hden : 0 < 2 * Real.sqrt (1 + q) - 1 := by linarith
  rw [couplingX_def, div_lt_div_iff₀ (by norm_num) hden]
  linarith

/-- The interval `0 \le X \le 1/2` along the diagonal `{X = Y}` cannot be covered by any
`q > -1` in the regular coupled Burgers regime `2\sqrt{1 + q} - 1 \ne 0`. -/
theorem couplingX_not_mem_Icc {q : ℝ} (hq : -1 < q) (hreg : 2 * Real.sqrt (1 + q) - 1 ≠ 0) :
    ¬ (0 ≤ couplingX q ∧ couplingX q ≤ 1 / 2) := by
  have hne : q ≠ -3 / 4 := by
    intro hq34
    subst hq34
    have h14 : (1 + (-3 / 4 : ℝ)) = (1 / 2 : ℝ) ^ 2 := by norm_num
    apply hreg
    rw [h14, Real.sqrt_sq (by norm_num)]
    norm_num
  rcases lt_trichotomy q (-3 / 4) with hlt | rfl | hgt
  · have hlt0 := couplingX_lt_zero_of_lt hq hlt
    intro hmem
    linarith [hmem.1]
  · exact absurd rfl hne
  · have hgt_half := half_lt_couplingX_of_gt hgt
    intro hmem
    linarith [hmem.2]

/-- Every cyclic coupling value `X \in (-\infty, 0) \cup (1/2, \infty)` is realized by a unique
correlation parameter `q > -1` (`2\sqrt{1 + q} - 1 \ne 0`). -/
theorem couplingX_surjective_complement {X : ℝ} (hX : X < 0 ∨ 1 / 2 < X) :
    ∃! q : ℝ, -1 < q ∧ 2 * Real.sqrt (1 + q) - 1 ≠ 0 ∧ couplingX q = X := by
  have h2X1_ne : 2 * X - 1 ≠ 0 := by
    rcases hX with hlt | hgt <;> linarith
  have hs_pos : 0 < X / (2 * X - 1) := by
    rcases hX with hlt | hgt
    · exact div_pos_of_neg_of_neg hlt (by linarith)
    · exact div_pos (by linarith) (by linarith)
  set q₀ := (X / (2 * X - 1)) ^ 2 - 1
  have h1q₀ : 1 + q₀ = (X / (2 * X - 1)) ^ 2 := by dsimp [q₀]; ring
  have hq₀ : -1 < q₀ := by
    have : 0 < (X / (2 * X - 1)) ^ 2 := sq_pos_of_pos hs_pos
    linarith
  have hs₀ : Real.sqrt (1 + q₀) = X / (2 * X - 1) := by
    rw [h1q₀, Real.sqrt_sq hs_pos.le]
  have hden₀ : 2 * (X / (2 * X - 1)) - 1 = 1 / (2 * X - 1) := by
    rw [eq_comm, div_eq_iff h2X1_ne, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ h2X1_ne]
    ring
  have hreg₀ : 2 * Real.sqrt (1 + q₀) - 1 ≠ 0 := by
    rw [hs₀, hden₀]
    exact one_div_ne_zero h2X1_ne
  have hX₀ : couplingX q₀ = X := by
    rw [couplingX_def, hs₀, hden₀, div_div_eq_mul_div, div_one, div_mul_cancel₀ _ h2X1_ne]
  refine ⟨q₀, ⟨hq₀, hreg₀, hX₀⟩, ?_⟩
  rintro q ⟨hq, hreg, hXq⟩
  rw [couplingX_def] at hXq
  have hs_eq : Real.sqrt (1 + q) = X / (2 * X - 1) := by
    have hmul : Real.sqrt (1 + q) = X * (2 * Real.sqrt (1 + q) - 1) :=
      (div_eq_iff hreg).mp hXq
    have hlin : (2 * X - 1) * Real.sqrt (1 + q) = X := by linarith
    exact eq_div_of_mul_eq h2X1_ne (by linarith)
  have h1q_nonneg : 0 ≤ 1 + q := by linarith
  have hsq_eq : 1 + q = (X / (2 * X - 1)) ^ 2 := by
    rw [← Real.sq_sqrt h1q_nonneg, hs_eq]
  linarith

/-! ### Four-parameter stationary universality class and TASEP singleton -/

/-- At fixed `q > -1` and normalized time scale `a = 1`, every stationary jump-rate tuple `r` is
uniquely determined by its four nonnegative backward rates
`(\tilde{\alpha}, \tilde{\beta}, \tilde{\gamma}, \tilde{\delta})`. -/
theorem stationary_rates_eq_generalStationaryRates {q : ℝ} (hq : -1 < q) (r : JumpRates)
    (hstat : IsStationary r (Real.log (1 + q))) (ha : aRate r = 1) :
    r = generalStationaryRates q hq r.αTilde r.βTilde r.γTilde r.δTilde
      r.αTilde_nonneg r.βTilde_nonneg r.γTilde_nonneg r.δTilde_nonneg := by
  have h1q : 0 < 1 + q := by linarith
  have h1q_ne : 1 + q ≠ 0 := h1q.ne'
  rcases (isStationary_def r (Real.log (1 + q))).mp hstat with ⟨hab, hγ, hδ⟩
  rw [ha, Real.exp_neg, Real.exp_log h1q] at hγ hδ
  rw [ha] at hab
  ext
  · simp only [generalStationaryRates_α]
    have : r.α - r.αTilde = 1 := by rw [← aRate_def]; exact ha
    linarith
  · simp only [generalStationaryRates_β]
    have : r.β - r.βTilde = 1 := by rw [← bRate_def]; linarith
    linarith
  · simp only [generalStationaryRates_γ]
    have hγ1 : r.γ * (1 + q)⁻¹ = 1 + r.γTilde := by linarith
    calc
      r.γ = (r.γ * (1 + q)⁻¹) * (1 + q) := by field_simp [h1q_ne]
      _ = (1 + r.γTilde) * (1 + q) := by rw [hγ1]
      _ = (1 + q) * (1 + r.γTilde) := by ring
  · simp only [generalStationaryRates_δ]
    have hδ1 : r.δTilde * (1 + q)⁻¹ = r.δ - 1 := by linarith
    have : r.δTilde / (1 + q) = r.δ - 1 := by
      rw [div_eq_mul_inv]; exact hδ1
    linarith
  · simp
  · simp
  · simp
  · simp

/-- For TASEP (`\tilde{\alpha} = \tilde{\beta} = \tilde{\gamma} = \tilde{\delta} = 0`), the
stationary class at fixed `q > -1` and `a = 1` collapses to the single point `tasepCyclicRates`. -/
theorem stationary_tasep_eq_tasepCyclicRates {q : ℝ} (hq : -1 < q) (r : JumpRates)
    (hstat : IsStationary r (Real.log (1 + q))) (ha : aRate r = 1)
    (hαT : r.αTilde = 0) (hβT : r.βTilde = 0) (hγT : r.γTilde = 0) (hδT : r.δTilde = 0) :
    r = tasepCyclicRates q hq := by
  have hgen := stationary_rates_eq_generalStationaryRates hq r hstat ha
  rw [hgen]
  ext <;> simp [hαT, hβT, hγT, hδT]

/-- All members of the four-parameter stationary family `generalStationaryRates` share the exact
same second-order current `currentEtaQuad 1 q \epsilon \kappa` (`q \ne 0`). -/
theorem generalStationaryRates_quad_universal {q : ℝ} (hq : -1 < q) (hq0 : q ≠ 0)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) (ε κ : ℝ) :
    currentEtaQuadUnreduced
        (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT) q ε κ =
      currentEtaQuad 1 q ε κ := by
  have h1q : 0 < 1 + q := by linarith
  have hq_eq : qParam (Real.log (1 + q)) = q := by
    rw [qParam_def, Real.exp_log h1q]
    ring
  have hq0' : qParam (Real.log (1 + q)) ≠ 0 := by
    rw [hq_eq]; exact hq0
  have hstat := generalStationaryRates_isStationary q hq αT βT γT δT hαT hβT hγT hδT
  have ha := generalStationaryRates_aRate q hq αT βT γT δT hαT hβT hγT hδT
  have h := currentEtaQuadUnreduced_eq_currentEtaQuad
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT)
    (Real.log (1 + q)) hstat hq0' ε κ
  rw [hq_eq, ha] at h
  exact h

/-- All members of the four-parameter stationary family `generalStationaryRates` share the exact
same second-order Taylor expansion `currentEtaQuad 1 q` around half-filling for all `q > -1`
(including the uncorrelated point `q = 0`). -/
theorem generalStationaryRates_taylor2 {q : ℝ} (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    let r := generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT
    (fun p : ℝ × ℝ =>
      currentEta r q (1 / 2 + p.1) (1 / 2 + p.2) - currentEta r q (1 / 2) (1 / 2) -
        currentEtaQuad 1 q p.1 p.2)
      =O[nhds (0 : ℝ × ℝ)] (fun p : ℝ × ℝ => (|p.1| + |p.2|) ^ 3) := by
  have h1q : 0 < 1 + q := by linarith
  have hq_eq : qParam (Real.log (1 + q)) = q := by
    rw [qParam_def, Real.exp_log h1q]
    ring
  have hstat := generalStationaryRates_isStationary q hq αT βT γT δT hαT hβT hγT hδT
  have ha := generalStationaryRates_aRate q hq αT βT γT δT hαT hβT hγT hδT
  have h := currentEta_taylor2_stationary
    (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT) (Real.log (1 + q)) hstat
  rw [hq_eq, ha] at h
  exact h

/-! ### Microscopic vs. emergent macroscopic particle-hole symmetry -/

/-- Microscopic particle-hole plus lane-exchange symmetry condition `\alpha = \beta` and
`\tilde{\alpha} = \tilde{\beta}` from Section 4. -/
@[nolint defsWithUnderscore]
def IsParticleHoleSymmetric (r : JumpRates) : Prop :=
  r.α = r.β ∧ r.αTilde = r.βTilde

lemma isParticleHoleSymmetric_def (r : JumpRates) :
    IsParticleHoleSymmetric r ↔ r.α = r.β ∧ r.αTilde = r.βTilde := Iff.rfl

/-- Interchanging particles and holes (`b \mapsto !b`) together with exchanging the two lanes maps
`c^\eta` to `c^\zeta` if and only if `\alpha = \beta` and `\tilde{\alpha} = \tilde{\beta}`. -/
theorem exchangeRate_particleHole_iff (r : JumpRates) :
    (∀ η₀ η₁ ζ₀ ζ₁ : Bool,
      exchangeRateZeta r η₀ η₁ ζ₀ ζ₁ = exchangeRateEta r (!ζ₀) (!ζ₁) (!η₀) (!η₁)) ↔
      IsParticleHoleSymmetric r := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h false false false true
      simp only [exchangeRateZeta_def, exchangeRateEta_def, Bool.not_false, Bool.not_true,
        occ_false, occ_true] at h1
      linarith
    · have h2 := h false false true false
      simp only [exchangeRateZeta_def, exchangeRateEta_def, Bool.not_false, Bool.not_true,
        occ_false, occ_true] at h2
      linarith
  · rintro ⟨hαβ, hαβT⟩ η₀ η₁ ζ₀ ζ₁
    cases η₀ <;> cases η₁ <;> cases ζ₀ <;> cases ζ₁ <;>
      simp [exchangeRateZeta_def, exchangeRateEta_def, hαβ, hαβT]

/-- The cyclic TASEP family satisfies microscopic particle-hole plus lane-exchange symmetry. -/
theorem tasepCyclicRates_isParticleHoleSymmetric {q : ℝ} (hq : -1 < q) :
    IsParticleHoleSymmetric (tasepCyclicRates q hq) := by
  rw [isParticleHoleSymmetric_def]
  simp

/-- For stationary jump rates (`a = b`), microscopic particle-hole symmetry holds if and only if
`\tilde{\alpha} = \tilde{\beta}`. -/
theorem stationary_isParticleHoleSymmetric_iff (r : JumpRates) (ν : ℝ)
    (hstat : IsStationary r ν) :
    IsParticleHoleSymmetric r ↔ r.αTilde = r.βTilde := by
  rcases (isStationary_def r ν).mp hstat with ⟨hab, _, _⟩
  rw [aRate_def, bRate_def] at hab
  rw [isParticleHoleSymmetric_def]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by linarith, h⟩

/-- Inside the four-parameter stationary family `generalStationaryRates`, microscopic particle-hole
symmetry holds if and only if `\tilde{\alpha} = \tilde{\beta}`. -/
theorem generalStationaryRates_isParticleHoleSymmetric_iff {q : ℝ} (hq : -1 < q)
    (αT βT γT δT : ℝ) (hαT : 0 ≤ αT) (hβT : 0 ≤ βT) (hγT : 0 ≤ γT) (hδT : 0 ≤ δT) :
    IsParticleHoleSymmetric (generalStationaryRates q hq αT βT γT δT hαT hβT hγT hδT) ↔
      αT = βT := by
  rw [stationary_isParticleHoleSymmetric_iff _ (Real.log (1 + q))
    (generalStationaryRates_isStationary q hq αT βT γT δT hαT hβT hγT hδT)]
  simp

/-- Emergent continuum particle-hole symmetry `\phi_1 \mapsto -\phi_1` of the coupled Burgers
nonlinearities `(22)`, holding identically for all `X` without requiring `\alpha = \beta` or
`\tilde{\alpha} = \tilde{\beta}`. -/
theorem burgers22_particleHole_symmetry (X ψ₁ ψ₂ : ℝ) :
    burgers22Flux1 X (-ψ₁) ψ₂ = -burgers22Flux1 X ψ₁ ψ₂ ∧
      burgers22Flux2 X (-ψ₁) ψ₂ = burgers22Flux2 X ψ₁ ψ₂ := by
  simp only [burgers22Flux1_def, burgers22Flux2_def]
  constructor <;> ring

/-- Reflection symmetry of the reduced stationary second-order currents:
`j_{\eta,2}(\kappa, \epsilon) = -j_{\zeta,2}(\epsilon, \kappa)` for all `a, q, \epsilon, \kappa`. -/
theorem currentEtaQuad_swap_eq_neg_currentZetaQuad (a q ε κ : ℝ) :
    currentEtaQuad a q κ ε = -currentZetaQuad a q ε κ := by
  rw [currentZetaQuad_def]
  ring

/-- In rotated-and-dilated continuum coordinates `(dilatedField1, dilatedField2)`, microscopic
particle-hole exchange plus lane swap `(\epsilon, \kappa) \mapsto (-\kappa, -\epsilon)` acts
exact-for-exact as `\phi_1 \mapsto -\phi_1` with `\phi_2` fixed. -/
theorem dilatedField_particleHole_symm (a q ε κ : ℝ) :
    dilatedField1 a q (-κ) (-ε) = -dilatedField1 a q ε κ ∧
      dilatedField2 a (-κ) (-ε) = dilatedField2 a ε κ := by
  simp only [dilatedField1_def, dilatedField2_def]
  constructor <;> ring

/-- Equivalently, in density perturbation coordinates `(\epsilon, \kappa)`, particle-hole plus
lane-exchange transformation `(\epsilon, \kappa) \mapsto (-\kappa, -\epsilon)` (corresponding to
`\phi_1 \mapsto -\phi_1` with `\phi_2` fixed) satisfies
`j_{\eta,2}(-\kappa, -\epsilon) = -j_{\zeta,2}(\epsilon, \kappa)` for all
`a, q, \epsilon, \kappa`. -/
theorem currentEtaQuad_particleHole_neg_swap (a q ε κ : ℝ) :
    currentEtaQuad a q (-κ) (-ε) = -currentZetaQuad a q ε κ := by
  rw [currentZetaQuad_def, currentEtaQuad_def, currentEtaQuad_def]
  ring

end

end Papers.arxiv_2510_12678
