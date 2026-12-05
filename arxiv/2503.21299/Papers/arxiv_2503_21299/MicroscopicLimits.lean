module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ronald Mickens and Talitha Washington, "Microscopic limits of PDEs modeling macroscopic heat
conduction", arXiv:2503.21299, https://arxiv.org/abs/2503.21299. Original paper copyright (c)
2025 Ronald Mickens and Talitha Washington, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2503_21299.ContinuumLimit

/-!
# Microscopic Limit Equations for Three Macroscopic Heat Conduction PDEs

Complete formalization of Section 4 of Ronald Mickens and Talitha Washington, *Microscopic limits
of PDEs modeling macroscopic heat conduction* (`arXiv:2503.21299`), deriving discrete random-walk
microscopic equations from:
1. the standard 1D heat PDE `u_t = D u_{xx}` via forward-Euler / central differences (Section 4.1);
2. the Maxwell-Cattaneo damped wave PDE `τ u_{tt} + u_t = D u_{xx}` via central/backward-Euler
   and DuFort-Frankel discretizations (Section 4.2);
3. the standard 1D heat PDE via central-time / DuFort-Frankel discretization (Section 4.3);
4. the symmetry-derived heat PDE `u_t = D u_{xx} + (τ D) u_{txx}` via nonstandard spatial-average
   forward time differencing (Section 4.4).

## Main declarations

- **Section 4.1 (Standard heat PDE)**:
  `Papers.arxiv_2503_21299.forwardCentralHeatScheme`,
  `Papers.arxiv_2503_21299.forwardCentralHeatScheme_iff_modifiedRandomWalkStep`,
  `Papers.arxiv_2503_21299.forwardCentralHeatScheme_positivity_window`,
  `Papers.arxiv_2503_21299.forwardCentralHeatScheme_nonneg`,
  `Papers.arxiv_2503_21299.forwardCentralHeatScheme_iff_standardRandomWalk`,
  `Papers.arxiv_2503_21299.standardHeat_bidirectional_mil_mal`,
  `Papers.arxiv_2503_21299.erratum_eq4pt1_missing_diffusivity`.
- **Section 4.2 (Maxwell-Cattaneo model)**:
  `Papers.arxiv_2503_21299.maxwellCattaneoDuFortFrankelScheme`,
  `Papers.arxiv_2503_21299.maxwellCattaneoDuFortFrankelScheme_iff_collected`,
  `Papers.arxiv_2503_21299.maxwellCattaneo_coeff_elimination_iff`,
  `Papers.arxiv_2503_21299.maxwellCattaneo_leading_coeff_eq_two`,
  `Papers.arxiv_2503_21299.maxwellCattaneoDuFortFrankelScheme_iff_standardRandomWalk_step`,
  `Papers.arxiv_2503_21299.maxwellCattaneo_diffusivity_and_lengthScale`,
  `Papers.arxiv_2503_21299.exists_maxwellCattaneo_microscopic_witness`.
- **Section 4.3 (DuFort-Frankel standard heat discretization)**:
  `Papers.arxiv_2503_21299.standardHeatDuFortFrankelScheme`,
  `Papers.arxiv_2503_21299.standardHeatDuFortFrankelScheme_iff_collected`,
  `Papers.arxiv_2503_21299.standardHeatDuFortFrankelScheme_iff_standardRandomWalk_step`.
- **Section 4.4 (Symmetry-derived heat PDE)**:
  `Papers.arxiv_2503_21299.nonstandardAvgForwardTimeDiff`,
  `Papers.arxiv_2503_21299.centralSpaceSecondDiff`,
  `Papers.arxiv_2503_21299.forwardCentralMixedDiff`,
  `Papers.arxiv_2503_21299.symmetryHeatNSFDMethod`,
  `Papers.arxiv_2503_21299.symmetryHeatNSFDMethod_iff_collected`,
  `Papers.arxiv_2503_21299.symmetryHeat_coeff_elimination_iff`,
  `Papers.arxiv_2503_21299.symmetryHeatNSFDMethod_iff_uniformThreePointWalk`,
  `Papers.arxiv_2503_21299.exists_symmetryHeat_microscopic_witness`,
  `Papers.arxiv_2503_21299.erratum_eq4pt22_asymmetric_term`.

## Source correspondence

`maina.tex`:
- Section 4.1, Eqs. `\label{4pt1}`–`\label{4pt6}`: `forwardCentralHeatScheme`,
  `forwardCentralHeatScheme_iff_modifiedRandomWalkStep`,
  `forwardCentralHeatScheme_positivity_window`, `forwardCentralHeatScheme_nonneg`,
  `forwardCentralHeatScheme_iff_standardRandomWalk`, `standardHeat_bidirectional_mil_mal`,
  `erratum_eq4pt1_missing_diffusivity`.
- Section 4.2, Eqs. `\label{4pt7}`–`\label{4pt14}`: `maxwellCattaneoDuFortFrankelScheme`,
  `maxwellCattaneoDuFortFrankelScheme_iff_collected`, `maxwellCattaneo_coeff_elimination_iff`,
  `maxwellCattaneo_leading_coeff_eq_two`,
  `maxwellCattaneoDuFortFrankelScheme_iff_standardRandomWalk_step`,
  `maxwellCattaneo_diffusivity_and_lengthScale`, `exists_maxwellCattaneo_microscopic_witness`.
- Section 4.3, Eqs. `\label{4pt15}`–`\label{4pt18}`: `standardHeatDuFortFrankelScheme`,
  `standardHeatDuFortFrankelScheme_iff_collected`,
  `standardHeatDuFortFrankelScheme_iff_standardRandomWalk_step`.
- Section 4.4, Eqs. `\label{4pt19}`–`\label{4pt26}`: `nonstandardAvgForwardTimeDiff`,
  `centralSpaceSecondDiff`, `forwardCentralMixedDiff`, `symmetryHeatNSFDMethod`,
  `symmetryHeatNSFDMethod_iff_collected`, `symmetryHeat_coeff_elimination_iff`,
  `symmetryHeatNSFDMethod_iff_uniformThreePointWalk`, `exists_symmetryHeat_microscopic_witness`,
  `erratum_eq4pt22_asymmetric_term`.

## Formalization Notes

See `README.md#formalization-notes` (Items 1 and 2):
- Eq. `\label{4pt1}` (`maina.tex`, line 202) omits the diffusion factor `D` on the right-hand side;
  formalized in `erratum_eq4pt1_missing_diffusivity`.
- Eq. `\label{4pt22}` (`maina.tex`, line 326) prints `-2 u_{m-1}^k` instead of `-u_{m-1}^k` (and
  absorbs `τ D` into the `u_{txx}` arrow); formalized in `erratum_eq4pt22_asymmetric_term`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2503_21299

/-! ### 1. Section 4.1: Standard Heat PDE Discretization -/

section Section41StandardHeat

/-- Forward-Euler in time, central-difference in space discretization of `u_t = D u_{xx}` at
discrete step `(k, m)` with step sizes `(Δx, Δt)`. -/
def forwardCentralHeatScheme (D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) : Prop :=
  (u (k + 1) m - u k m) / Δt = D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2)

/-- Definitional expansion of `forwardCentralHeatScheme`. -/
theorem forwardCentralHeatScheme_def (D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    forwardCentralHeatScheme D Δx Δt u k m =
      ((u (k + 1) m - u k m) / Δt =
        D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2)) := by rfl

/-- For nonzero step sizes `Δt ≠ 0` and `Δx ≠ 0`, `forwardCentralHeatScheme D Δx Δt` is
algebraically equivalent to the modified random walk recurrence with `p = (Δt * D) / Δx ^ 2`. -/
theorem forwardCentralHeatScheme_iff_modifiedRandomWalkStep {D Δx Δt : ℝ}
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    forwardCentralHeatScheme D Δx Δt u k m ↔
      u (k + 1) m = modifiedRandomWalkStep ((Δt * D) / Δx ^ 2) (u k) m := by
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  rw [forwardCentralHeatScheme_def, modifiedRandomWalkStep_apply, div_eq_iff hΔt]
  constructor
  · intro h
    calc u (k + 1) m
        = (D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2)) * Δt + u k m := by linarith
      _ = ((Δt * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) +
            (1 - 2 * ((Δt * D) / Δx ^ 2)) * u k m := by
          field_simp [hΔx2]
          ring
  · intro h
    calc u (k + 1) m - u k m
        = (((Δt * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) +
            (1 - 2 * ((Δt * D) / Δx ^ 2)) * u k m) - u k m := by rw [h]
      _ = D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2) * Δt := by
          field_simp [hΔx2]
          ring

/-- Characterization of the positivity-preserving CFL interval `0 < p ≤ 1 / 2` for
`p = (Δt * D) / Δx ^ 2` when `0 < D`, `0 < Δt`, and `Δx ≠ 0`. -/
theorem forwardCentralHeatScheme_positivity_window {D Δx Δt : ℝ}
    (hD : 0 < D) (hΔt : 0 < Δt) (hΔx : Δx ≠ 0) :
    (0 < (Δt * D) / Δx ^ 2 ∧ (Δt * D) / Δx ^ 2 ≤ 1 / 2) ↔ Δt ≤ Δx ^ 2 / (2 * D) := by
  have hΔx2 : 0 < Δx ^ 2 := sq_pos_of_ne_zero hΔx
  have hp_pos : 0 < (Δt * D) / Δx ^ 2 := by positivity
  constructor
  · rintro ⟨_, hp_le⟩
    rw [div_le_div_iff₀ hΔx2 (by positivity)] at hp_le
    rw [le_div_iff₀ (by positivity)]
    linarith
  · intro hdt
    refine ⟨hp_pos, ?_⟩
    rw [le_div_iff₀ (by positivity)] at hdt
    rw [div_le_div_iff₀ hΔx2 (by positivity)]
    linarith

/-- Global nonnegativity preservation for lattice solutions of `forwardCentralHeatScheme D Δx Δt`
under `0 < D`, `0 < Δt`, `Δx ≠ 0`, and the CFL step restriction `Δt ≤ Δx ^ 2 / (2 * D)`. -/
theorem forwardCentralHeatScheme_nonneg {D Δx Δt : ℝ}
    (hD : 0 < D) (hΔt : 0 < Δt) (hΔx : Δx ≠ 0) (hcfl : Δt ≤ Δx ^ 2 / (2 * D))
    {u : ℕ → ℤ → ℝ} (hscheme : ∀ k m, forwardCentralHeatScheme D Δx Δt u k m)
    (hu0 : ∀ m, 0 ≤ u 0 m) (k : ℕ) (m : ℤ) : 0 ≤ u k m := by
  obtain ⟨hp0, hp1⟩ := (forwardCentralHeatScheme_positivity_window hD hΔt hΔx).mpr hcfl
  have hrw : IsModifiedRandomWalk ((Δt * D) / Δx ^ 2) u :=
    (isModifiedRandomWalk_iff _ u).mpr fun k' m' ↦
      (forwardCentralHeatScheme_iff_modifiedRandomWalkStep hΔt.ne' hΔx u k' m').mp (hscheme k' m')
  exact hrw.nonneg_of_pos hp0 hp1 hu0 k m

/-- At `p = 1 / 2`, i.e., `Δx ^ 2 / (2 * Δt) = D`, `forwardCentralHeatScheme D Δx Δt` reduces to
the standard symmetric random walk `IsStandardRandomWalk u`. -/
theorem forwardCentralHeatScheme_iff_standardRandomWalk {D Δx Δt : ℝ}
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (hscale : Δx ^ 2 / (2 * Δt) = D) (u : ℕ → ℤ → ℝ) :
    (∀ k m, forwardCentralHeatScheme D Δx Δt u k m) ↔ IsStandardRandomWalk u := by
  have hp : (Δt * D) / Δx ^ 2 = 1 / 2 := by
    have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
    have h2Δt : 2 * Δt ≠ 0 := mul_ne_zero two_ne_zero hΔt
    rw [div_eq_iff h2Δt] at hscale
    field_simp [hΔx2]
    linarith
  simp only [forwardCentralHeatScheme_iff_modifiedRandomWalkStep hΔt hΔx, hp,
    ← isModifiedRandomWalk_iff, isModifiedRandomWalk_one_half_iff]

/-- Bidirectional MIL ↔ MAL consistency for the standard heat PDE: if the lattice samples
`gridSample aSeq τSeq u` of a continuum field `u` satisfy the forward-Euler/central scheme along
`(aSeq n)^2 / (2 * τSeq n) = D` as `aSeq n, τSeq n → 0`, then `u_t(x, t) = D u_{xx}(x, t)`. -/
theorem standardHeat_bidirectional_mil_mal {u : ℝ × ℝ → ℝ} {D x t : ℝ}
    {aSeq τSeq : ℕ → ℝ}
    (ha_lim : Tendsto aSeq atTop (nhds 0))
    (hτ_lim : Tendsto τSeq atTop (nhds 0))
    (ha_ne : ∀ n, aSeq n ≠ 0)
    (hτ_ne : ∀ n, τSeq n ≠ 0)
    (hscale : ∀ n, (aSeq n) ^ 2 / (2 * τSeq n) = D)
    (hscheme : ∀ n k m, forwardCentralHeatScheme D (aSeq n) (τSeq n)
      (gridSample (aSeq n) (τSeq n) (fun p ↦ u (x + p.1, t + p.2))) k m)
    (ht : DifferentiableAt ℝ (fun s ↦ u (x, s)) t)
    (hx : ContDiff ℝ 2 (fun y ↦ u (y, t))) :
    partialT u x t = D * partialXX u x t := by
  have hrw : ∀ n, u (x, t + τSeq n) = (1 / 2 : ℝ) * u (x + aSeq n, t) +
      (1 / 2 : ℝ) * u (x - aSeq n, t) := by
    intro n
    have hstep := (isStandardRandomWalk_iff _).mp
      ((forwardCentralHeatScheme_iff_standardRandomWalk (hτ_ne n) (ha_ne n) (hscale n)
        (gridSample (aSeq n) (τSeq n) (fun p ↦ u (x + p.1, t + p.2)))).mp (hscheme n)) 0 0
    simpa [gridSample_apply, sub_eq_add_neg] using hstep
  exact partialT_eq_mul_partialXX_of_continuumLimit ha_lim hτ_lim ha_ne hτ_ne hscale hrw ht hx

/-- Source discrepancy witness for Eq. `\label{4pt1}` (`maina.tex`, line 202): the unscaled
discretization `(u^{k+1}_m - u^k_m) / Δt = (u^k_{m+1} - 2 u^k_m + u^k_{m-1}) / (Δx)^2` (omitting
`D`) yields walk weight `Δt / (Δx)^2 ≠ (Δt * D) / (Δx)^2` whenever `D ≠ 1` and `Δt, Δx ≠ 0`. -/
theorem erratum_eq4pt1_missing_diffusivity {D Δx Δt : ℝ}
    (hD1 : D ≠ 1) (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) :
    Δt / Δx ^ 2 ≠ (Δt * D) / Δx ^ 2 := by
  intro h
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  have hmul : Δt = Δt * D := (div_left_inj₀ hΔx2).mp h
  have : D = 1 := mul_left_cancel₀ hΔt (by linarith)
  exact hD1 this

end Section41StandardHeat

/-! ### 2. Section 4.2: Maxwell-Cattaneo Model Discretization -/

section Section42MaxwellCattaneo

/-- Central-time (`u_{tt}`), backward-Euler (`u_t`), and DuFort-Frankel (`u_{xx}`) discretization
of the Maxwell-Cattaneo PDE `τ u_{tt} + u_t = D u_{xx}` at time index `k ≥ 1` and site `m`. -/
def maxwellCattaneoDuFortFrankelScheme (τ D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) : Prop :=
  τ * ((u (k + 1) m - 2 * u k m + u (k - 1) m) / Δt ^ 2) + (u k m - u (k - 1) m) / Δt =
    D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)

/-- Definitional expansion of `maxwellCattaneoDuFortFrankelScheme`. -/
theorem maxwellCattaneoDuFortFrankelScheme_def (τ D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    maxwellCattaneoDuFortFrankelScheme τ D Δx Δt u k m =
      (τ * ((u (k + 1) m - 2 * u k m + u (k - 1) m) / Δt ^ 2) + (u k m - u (k - 1) m) / Δt =
        D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)) := by rfl

/-- Collected normal-form rearrangement (Eq. `\label{4pt8}`) of
`maxwellCattaneoDuFortFrankelScheme` for nonzero `τ`, `Δt`, and `Δx`. -/
theorem maxwellCattaneoDuFortFrankelScheme_iff_collected {τ D Δx Δt : ℝ}
    (hτ : τ ≠ 0) (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    maxwellCattaneoDuFortFrankelScheme τ D Δx Δt u k m ↔
      (1 + (D / τ) * (Δt / Δx) ^ 2) * u (k + 1) m =
        (2 - Δt / τ) * u k m +
          ((D / τ) * (Δt / Δx) ^ 2) * (u k (m + 1) + u k (m - 1)) +
          (-1 + Δt / τ - (D / τ) * (Δt / Δx) ^ 2) * u (k - 1) m := by
  have hΔt2 : Δt ^ 2 ≠ 0 := pow_ne_zero 2 hΔt
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  rw [maxwellCattaneoDuFortFrankelScheme_def]
  constructor
  · intro h
    have hmul : (τ * ((u (k + 1) m - 2 * u k m + u (k - 1) m) / Δt ^ 2) +
          (u k m - u (k - 1) m) / Δt) * (Δt ^ 2 / τ) =
        (D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)) *
          (Δt ^ 2 / τ) := by rw [h]
    have hlhs : (τ * ((u (k + 1) m - 2 * u k m + u (k - 1) m) / Δt ^ 2) +
          (u k m - u (k - 1) m) / Δt) * (Δt ^ 2 / τ) =
        u (k + 1) m - (2 - Δt / τ) * u k m + (1 - Δt / τ) * u (k - 1) m := by
      field_simp [hτ, hΔt2]
      ring
    have hrhs : (D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)) *
          (Δt ^ 2 / τ) =
        ((D / τ) * (Δt / Δx) ^ 2) * (u k (m + 1) + u k (m - 1)) -
          ((D / τ) * (Δt / Δx) ^ 2) * u (k + 1) m -
          ((D / τ) * (Δt / Δx) ^ 2) * u (k - 1) m := by
      field_simp [hτ, hΔx2]
      ring
    linarith
  · intro h
    have hstep : u (k + 1) m - (2 - Δt / τ) * u k m + (1 - Δt / τ) * u (k - 1) m =
        ((D / τ) * (Δt / Δx) ^ 2) * (u k (m + 1) + u k (m - 1)) -
          ((D / τ) * (Δt / Δx) ^ 2) * u (k + 1) m -
          ((D / τ) * (Δt / Δx) ^ 2) * u (k - 1) m := by linarith
    have hlhs : (τ * ((u (k + 1) m - 2 * u k m + u (k - 1) m) / Δt ^ 2) +
          (u k m - u (k - 1) m) / Δt) * (Δt ^ 2 / τ) =
        u (k + 1) m - (2 - Δt / τ) * u k m + (1 - Δt / τ) * u (k - 1) m := by
      field_simp [hτ, hΔt2]
      ring
    have hrhs : (D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)) *
          (Δt ^ 2 / τ) =
        ((D / τ) * (Δt / Δx) ^ 2) * (u k (m + 1) + u k (m - 1)) -
          ((D / τ) * (Δt / Δx) ^ 2) * u (k + 1) m -
          ((D / τ) * (Δt / Δx) ^ 2) * u (k - 1) m := by
      field_simp [hτ, hΔx2]
      ring
    have hmul : (τ * ((u (k + 1) m - 2 * u k m + u (k - 1) m) / Δt ^ 2) +
          (u k m - u (k - 1) m) / Δt) * (Δt ^ 2 / τ) =
        (D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)) *
          (Δt ^ 2 / τ) := by linarith
    exact mul_right_cancel₀ (div_ne_zero hΔt2 hτ) hmul

/-- Unique determination of `(Δt, (Δx)^2)` in Eq. `\label{4pt8}` (Eqs. `\label{4pt9}`): for
nonzero `τ` and `Δx`, the coefficients of `u_m^k` and `u_m^{k-1}` vanish
simultaneously if and only if `Δt = 2 τ` and `(Δx)^2 = 4 D τ`. -/
theorem maxwellCattaneo_coeff_elimination_iff {τ D Δx Δt : ℝ}
    (hτ : τ ≠ 0) (hΔx : Δx ≠ 0) :
    (2 - Δt / τ = 0 ∧ -1 + Δt / τ - (D / τ) * (Δt / Δx) ^ 2 = 0) ↔
      (Δt = 2 * τ ∧ Δx ^ 2 = 4 * D * τ) := by
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  constructor
  · rintro ⟨hc1, hc2⟩
    have hdt : Δt = 2 * τ := by
      have : Δt / τ = 2 := by linarith
      exact (div_eq_iff hτ).mp this
    have hratio : (D / τ) * (2 * τ / Δx) ^ 2 = 1 := by
      rw [hdt, mul_div_cancel_right₀ _ hτ] at hc2
      linarith
    have hdx2 : Δx ^ 2 = 4 * D * τ := by
      field_simp [hτ, hΔx2] at hratio
      linarith
    exact ⟨hdt, hdx2⟩
  · rintro ⟨hdt, hdx2⟩
    refine ⟨?_, ?_⟩
    · rw [hdt, mul_div_cancel_right₀ _ hτ]; ring
    · rw [hdt]
      field_simp [hτ, hΔx2]
      linarith

/-- Leading-coefficient identity (Eq. `\label{4pt11}`): under `Δt = 2 τ` and `(Δx)^2 = 4 D τ`
with `τ ≠ 0` and `D ≠ 0`, `1 + (D / τ) (Δt / Δx)^2 = 2`. -/
theorem maxwellCattaneo_leading_coeff_eq_two {τ D Δx Δt : ℝ}
    (hτ : τ ≠ 0) (hD : D ≠ 0) (hdt : Δt = 2 * τ) (hdx2 : Δx ^ 2 = 4 * D * τ) :
    1 + (D / τ) * (Δt / Δx) ^ 2 = 2 := by
  rw [hdt, div_pow, hdx2]
  field_simp [hτ, hD]
  ring

/-- Microscopic random-walk reduction for the Maxwell-Cattaneo PDE (Eq. `\label{4pt12}`): when
`Δt = 2 τ` and `(Δx)^2 = 4 D τ` (`τ ≠ 0`, `D ≠ 0`), `maxwellCattaneoDuFortFrankelScheme` is
equivalent to the standard symmetric random walk step `u^{k+1}_m = (1/2)(u^k_{m+1} + u^k_{m-1})`. -/
theorem maxwellCattaneoDuFortFrankelScheme_iff_standardRandomWalk_step {τ D Δx Δt : ℝ}
    (hτ : τ ≠ 0) (hD : D ≠ 0) (hdt : Δt = 2 * τ) (hdx2 : Δx ^ 2 = 4 * D * τ)
    (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    maxwellCattaneoDuFortFrankelScheme τ D Δx Δt u k m ↔
      u (k + 1) m = (1 / 2 : ℝ) * u k (m + 1) + (1 / 2 : ℝ) * u k (m - 1) := by
  have hΔt : Δt ≠ 0 := by rw [hdt]; exact mul_ne_zero two_ne_zero hτ
  have hΔx : Δx ≠ 0 := by
    intro h0
    have : (0 : ℝ) = 4 * D * τ := by simpa [h0] using hdx2
    exact mul_ne_zero (mul_ne_zero (by norm_num) hD) hτ this.symm
  obtain ⟨hc1, hc2⟩ := (maxwellCattaneo_coeff_elimination_iff hτ hΔx).mpr ⟨hdt, hdx2⟩
  have hlead := maxwellCattaneo_leading_coeff_eq_two hτ hD hdt hdx2
  have hcoeff : (D / τ) * (Δt / Δx) ^ 2 = 1 := by linarith
  rw [maxwellCattaneoDuFortFrankelScheme_iff_collected hτ hΔt hΔx, hlead, hc1, hc2, hcoeff]
  constructor <;> intro h <;> linarith

/-- Diffusivity relation (Eq. `\label{4pt13}`) and microscopic length scale `L = √(τ D)`
(Eq. `\label{4pt14}`) for the Maxwell-Cattaneo discretization when `0 < τ` and `0 < D`. -/
theorem maxwellCattaneo_diffusivity_and_lengthScale {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) :
    let Δt : ℝ := 2 * τ
    let Δx : ℝ := 2 * Real.sqrt (τ * D)
    let L : ℝ := Real.sqrt (τ * D)
    Δx ^ 2 = 4 * D * τ ∧ Δx ^ 2 / (2 * Δt) = D ∧ Δx = 2 * L := by
  intro Δt Δx L
  have hdx2 : Δx ^ 2 = 4 * D * τ := by
    dsimp [Δx]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  refine ⟨hdx2, ?_, rfl⟩
  rw [hdx2]
  dsimp [Δt]
  field_simp [hτ.ne']
  ring

/-- Joint non-vacuity witness for Section 4.2: for any `0 < τ` and `0 < D`, choosing
`Δt = 2 τ` and `Δx = 2 √(τ D)` yields positive step sizes satisfying the Maxwell-Cattaneo
DuFort-Frankel scheme if and only if the lattice field obeys the standard random walk. -/
theorem exists_maxwellCattaneo_microscopic_witness {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) :
    ∃ Δx Δt : ℝ, 0 < Δx ∧ 0 < Δt ∧ Δx ^ 2 / (2 * Δt) = D ∧
      ∀ (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ),
        maxwellCattaneoDuFortFrankelScheme τ D Δx Δt u k m ↔
          u (k + 1) m = (1 / 2 : ℝ) * u k (m + 1) + (1 / 2 : ℝ) * u k (m - 1) := by
  obtain ⟨hdx2, hdiff, _⟩ := maxwellCattaneo_diffusivity_and_lengthScale hτ hD
  refine ⟨2 * Real.sqrt (τ * D), 2 * τ, by positivity, by positivity, hdiff, ?_⟩
  intro u k m
  exact maxwellCattaneoDuFortFrankelScheme_iff_standardRandomWalk_step hτ.ne' hD.ne' rfl hdx2 u k m

end Section42MaxwellCattaneo

/-! ### 3. Section 4.3: DuFort-Frankel Discretization of the Standard Heat PDE -/

section Section43DuFortFrankel

/-- Central-time, DuFort-Frankel space discretization of `u_t = D u_{xx}` (Eq. `\label{4pt15}`)
at discrete time `k ≥ 1` and spatial index `m`. -/
def standardHeatDuFortFrankelScheme (D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) : Prop :=
  (u (k + 1) m - u (k - 1) m) / (2 * Δt) =
    D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)

/-- Definitional expansion of `standardHeatDuFortFrankelScheme`. -/
theorem standardHeatDuFortFrankelScheme_def (D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    standardHeatDuFortFrankelScheme D Δx Δt u k m =
      ((u (k + 1) m - u (k - 1) m) / (2 * Δt) =
        D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2)) := by rfl

/-- Collected algebraic normal form (Eq. `\label{4pt16}`) of
`standardHeatDuFortFrankelScheme` for nonzero `Δt` and `Δx`. -/
theorem standardHeatDuFortFrankelScheme_iff_collected {D Δx Δt : ℝ}
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    standardHeatDuFortFrankelScheme D Δx Δt u k m ↔
      (1 + (2 * Δt * D) / Δx ^ 2) * u (k + 1) m =
        ((2 * Δt * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) +
          (1 - (2 * Δt * D) / Δx ^ 2) * u (k - 1) m := by
  have h2Δt : 2 * Δt ≠ 0 := mul_ne_zero two_ne_zero hΔt
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  rw [standardHeatDuFortFrankelScheme_def, div_eq_iff h2Δt]
  constructor
  · intro h
    calc (1 + (2 * Δt * D) / Δx ^ 2) * u (k + 1) m
        = (u (k + 1) m - u (k - 1) m) + u (k - 1) m + ((2 * Δt * D) / Δx ^ 2) * u (k + 1) m := by
            ring
      _ = D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2) * (2 * Δt) +
            u (k - 1) m + ((2 * Δt * D) / Δx ^ 2) * u (k + 1) m := by rw [h]
      _ = ((2 * Δt * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) +
            (1 - (2 * Δt * D) / Δx ^ 2) * u (k - 1) m := by
          field_simp [hΔx2]
          ring
  · intro h
    calc u (k + 1) m - u (k - 1) m
        = ((1 + (2 * Δt * D) / Δx ^ 2) * u (k + 1) m) -
            ((2 * Δt * D) / Δx ^ 2) * u (k + 1) m - u (k - 1) m := by ring
      _ = (((2 * Δt * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) +
            (1 - (2 * Δt * D) / Δx ^ 2) * u (k - 1) m) -
            ((2 * Δt * D) / Δx ^ 2) * u (k + 1) m - u (k - 1) m := by rw [h]
      _ = D * ((u k (m + 1) - u (k + 1) m - u (k - 1) m + u k (m - 1)) / Δx ^ 2) * (2 * Δt) := by
          field_simp [hΔx2]
          ring

/-- Microscopic random-walk reduction for the DuFort-Frankel standard heat scheme (Eqs.
`\label{4pt17}`): when `(2 * Δt * D) / Δx ^ 2 = 1` (`Δt ≠ 0`, `Δx ≠ 0`),
`standardHeatDuFortFrankelScheme` is equivalent to the standard symmetric random walk step. -/
theorem standardHeatDuFortFrankelScheme_iff_standardRandomWalk_step {D Δx Δt : ℝ}
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (hcond : (2 * Δt * D) / Δx ^ 2 = 1)
    (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    standardHeatDuFortFrankelScheme D Δx Δt u k m ↔
      u (k + 1) m = (1 / 2 : ℝ) * u k (m + 1) + (1 / 2 : ℝ) * u k (m - 1) := by
  rw [standardHeatDuFortFrankelScheme_iff_collected hΔt hΔx, hcond]
  constructor <;> intro h <;> linarith

end Section43DuFortFrankel

/-! ### 4. Section 4.4: Symmetry-Derived Heat PDE Discretization -/

section Section44SymmetryHeat

/-- Nonstandard three-point spatial-average forward time difference (Eq. `\label{4pt20}`):
`((u^{k+1}_{m+1} + u^{k+1}_m + u^{k+1}_{m-1}) / 3 - u^k_m) / Δt`. -/
noncomputable def nonstandardAvgForwardTimeDiff (Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) : ℝ :=
  ((u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1)) / 3 - u k m) / Δt

/-- Central second-order spatial difference (Eq. `\label{eq4pt21}`):
`(u^k_{m+1} - 2 u^k_m + u^k_{m-1}) / (Δx)^2`. -/
noncomputable def centralSpaceSecondDiff (Δx : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) : ℝ :=
  (u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2

/-- Forward-Euler in time, central-difference in space discretization of `u_{txx}`
(repaired Eq. `\label{4pt22}`):
`((u^{k+1}_{m+1} - 2 u^{k+1}_m + u^{k+1}_{m-1}) - (u^k_{m+1} - 2 u^k_m + u^k_{m-1})) / (Δt Δx^2)`.
-/
noncomputable def forwardCentralMixedDiff (Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) : ℝ :=
  ((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
    (u k (m + 1) - 2 * u k m + u k (m - 1))) / (Δt * Δx ^ 2)

/-- Nonstandard finite difference scheme for the symmetry-derived heat PDE
`u_t = D u_{xx} + (τ D) u_{txx}` (Eqs. `\label{4pt19}`–`\label{4pt22}`). -/
def symmetryHeatNSFDMethod (τ D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) : Prop :=
  nonstandardAvgForwardTimeDiff Δt u k m =
    D * centralSpaceSecondDiff Δx u k m + (τ * D) * forwardCentralMixedDiff Δx Δt u k m

/-- Definitional expansion of `symmetryHeatNSFDMethod`. -/
theorem symmetryHeatNSFDMethod_def (τ D Δx Δt : ℝ) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    symmetryHeatNSFDMethod τ D Δx Δt u k m =
      (nonstandardAvgForwardTimeDiff Δt u k m =
        D * centralSpaceSecondDiff Δx u k m + (τ * D) * forwardCentralMixedDiff Δx Δt u k m) := by
  rfl

/-- Collected algebraic normal form (Eq. `\label{4pt23}`) of `symmetryHeatNSFDMethod` for
nonzero `Δt` and `Δx`. -/
theorem symmetryHeatNSFDMethod_iff_collected {τ D Δx Δt : ℝ}
    (hΔt : Δt ≠ 0) (hΔx : Δx ≠ 0) (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ) :
    symmetryHeatNSFDMethod τ D Δx Δt u k m ↔
      (1 - (3 * τ * D) / Δx ^ 2) * (u (k + 1) (m + 1) + u (k + 1) (m - 1)) +
          (1 + (6 * τ * D) / Δx ^ 2) * u (k + 1) m =
        ((3 * Δt * D) / Δx ^ 2 - (3 * τ * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) +
          (3 - (6 * Δt * D) / Δx ^ 2 + (6 * τ * D) / Δx ^ 2) * u k m := by
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  have h3Δt : 3 * Δt ≠ 0 := mul_ne_zero (by norm_num) hΔt
  rw [symmetryHeatNSFDMethod_def, nonstandardAvgForwardTimeDiff, centralSpaceSecondDiff,
    forwardCentralMixedDiff]
  constructor
  · intro h
    have hmul : (((u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1)) / 3 - u k m) / Δt) *
          (3 * Δt) =
        (D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2) +
          (τ * D) * (((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
            (u k (m + 1) - 2 * u k m + u k (m - 1))) / (Δt * Δx ^ 2))) * (3 * Δt) := by rw [h]
    have hlhs : (((u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1)) / 3 - u k m) / Δt) *
          (3 * Δt) =
        u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1) - 3 * u k m := by
      field_simp [hΔt]
    have hrhs : (D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2) +
          (τ * D) * (((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
            (u k (m + 1) - 2 * u k m + u k (m - 1))) / (Δt * Δx ^ 2))) * (3 * Δt) =
        ((3 * τ * D) / Δx ^ 2) * (u (k + 1) (m + 1) + u (k + 1) (m - 1)) -
          ((6 * τ * D) / Δx ^ 2) * u (k + 1) m +
          ((3 * Δt * D) / Δx ^ 2 - (3 * τ * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) -
          ((6 * Δt * D) / Δx ^ 2 - (6 * τ * D) / Δx ^ 2) * u k m := by
      field_simp [hΔt, hΔx2]
      ring
    linarith
  · intro h
    have hstep : u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1) - 3 * u k m =
        ((3 * τ * D) / Δx ^ 2) * (u (k + 1) (m + 1) + u (k + 1) (m - 1)) -
          ((6 * τ * D) / Δx ^ 2) * u (k + 1) m +
          ((3 * Δt * D) / Δx ^ 2 - (3 * τ * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) -
          ((6 * Δt * D) / Δx ^ 2 - (6 * τ * D) / Δx ^ 2) * u k m := by linarith
    have hlhs : (((u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1)) / 3 - u k m) / Δt) *
          (3 * Δt) =
        u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1) - 3 * u k m := by
      field_simp [hΔt]
    have hrhs : (D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2) +
          (τ * D) * (((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
            (u k (m + 1) - 2 * u k m + u k (m - 1))) / (Δt * Δx ^ 2))) * (3 * Δt) =
        ((3 * τ * D) / Δx ^ 2) * (u (k + 1) (m + 1) + u (k + 1) (m - 1)) -
          ((6 * τ * D) / Δx ^ 2) * u (k + 1) m +
          ((3 * Δt * D) / Δx ^ 2 - (3 * τ * D) / Δx ^ 2) * (u k (m + 1) + u k (m - 1)) -
          ((6 * Δt * D) / Δx ^ 2 - (6 * τ * D) / Δx ^ 2) * u k m := by
      field_simp [hΔt, hΔx2]
      ring
    have hmul : (((u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1)) / 3 - u k m) / Δt) *
          (3 * Δt) =
        (D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2) +
          (τ * D) * (((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
            (u k (m + 1) - 2 * u k m + u k (m - 1))) / (Δt * Δx ^ 2))) * (3 * Δt) := by linarith
    exact mul_right_cancel₀ h3Δt hmul

/-- Unique determination of `(Δx)^2` and `Δt` in Eq. `\label{4pt23}` (Eq. `\label{4pt24}`): for
nonzero `τ`, `D`, `Δx`, the implicit neighbor coefficient `1 - (3 τ D) / (Δx)^2` vanishes and the
central weight `3 - (6 Δt D) / (Δx)^2 + (6 τ D) / (Δx)^2` equals `1` if and only if
`(3 τ D) / (Δx)^2 = 1` and `Δt = 2 τ`. -/
theorem symmetryHeat_coeff_elimination_iff {τ D Δx Δt : ℝ}
    (hτ : τ ≠ 0) (hD : D ≠ 0) (hΔx : Δx ≠ 0) :
    (1 - (3 * τ * D) / Δx ^ 2 = 0 ∧
        3 - (6 * Δt * D) / Δx ^ 2 + (6 * τ * D) / Δx ^ 2 = 1) ↔
      ((3 * τ * D) / Δx ^ 2 = 1 ∧ Δt = 2 * τ) := by
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  constructor
  · rintro ⟨hc1, hc2⟩
    have h1 : (3 * τ * D) / Δx ^ 2 = 1 := by linarith
    have h6τ : (6 * τ * D) / Δx ^ 2 = 2 := by
      calc (6 * τ * D) / Δx ^ 2 = 2 * ((3 * τ * D) / Δx ^ 2) := by ring
        _ = 2 := by rw [h1]; ring
    have h2 : (6 * Δt * D) / Δx ^ 2 = 4 := by linarith
    have hdx2 : Δx ^ 2 = 3 * τ * D := by
      have := (div_eq_iff hΔx2).mp h1
      linarith
    have hdt : Δt = 2 * τ := by
      have hmul : 6 * Δt * D = 4 * Δx ^ 2 := (div_eq_iff hΔx2).mp h2
      rw [hdx2] at hmul
      have h6D : 6 * D ≠ 0 := mul_ne_zero (by norm_num) hD
      exact mul_left_cancel₀ h6D (by linear_combination hmul)
    exact ⟨h1, hdt⟩
  · rintro ⟨h1, hdt⟩
    refine ⟨by linarith, ?_⟩
    have h2 : (6 * Δt * D) / Δx ^ 2 = 4 := by
      calc (6 * Δt * D) / Δx ^ 2 = 2 * (Δt / τ) * ((3 * τ * D) / Δx ^ 2) := by
            field_simp [hτ, hΔx2]; ring
        _ = 4 := by rw [hdt, mul_div_cancel_right₀ _ hτ, h1]; ring
    have h3 : (6 * τ * D) / Δx ^ 2 = 2 := by
      calc (6 * τ * D) / Δx ^ 2 = 2 * ((3 * τ * D) / Δx ^ 2) := by ring
        _ = 2 := by rw [h1]; ring
    linarith

/-- Microscopic random-walk reduction for the symmetry-derived heat PDE (Eq. `\label{4pt25}`):
when `(3 τ D) / (Δx)^2 = 1` and `Δt = 2 τ` (`τ ≠ 0`), `symmetryHeatNSFDMethod` is equivalent to
the uniform three-point random walk `IsUniformThreePointWalk u` (i.e.
`IsModifiedRandomWalk (1 / 3) u`). -/
theorem symmetryHeatNSFDMethod_iff_uniformThreePointWalk {τ D Δx Δt : ℝ}
    (hτ : τ ≠ 0) (hcond : (3 * τ * D) / Δx ^ 2 = 1) (hdt : Δt = 2 * τ)
    (u : ℕ → ℤ → ℝ) :
    (∀ k m, symmetryHeatNSFDMethod τ D Δx Δt u k m) ↔ IsUniformThreePointWalk u := by
  have hΔt : Δt ≠ 0 := by rw [hdt]; exact mul_ne_zero two_ne_zero hτ
  have hΔx : Δx ≠ 0 := by
    intro h0
    simp [h0] at hcond
  have h6τ : (6 * τ * D) / Δx ^ 2 = 2 := by
    calc (6 * τ * D) / Δx ^ 2 = 2 * ((3 * τ * D) / Δx ^ 2) := by ring
      _ = 2 := by rw [hcond]; ring
  have h3dt : (3 * Δt * D) / Δx ^ 2 = 2 := by
    calc (3 * Δt * D) / Δx ^ 2 = (Δt / τ) * ((3 * τ * D) / Δx ^ 2) := by
          field_simp [hτ]
      _ = 2 := by rw [hdt, mul_div_cancel_right₀ _ hτ, hcond]; ring
  have h6dt : (6 * Δt * D) / Δx ^ 2 = 4 := by
    calc (6 * Δt * D) / Δx ^ 2 = 2 * ((3 * Δt * D) / Δx ^ 2) := by ring
      _ = 4 := by rw [h3dt]; ring
  simp only [symmetryHeatNSFDMethod_iff_collected hΔt hΔx, hcond, h6τ, h3dt, h6dt,
    isUniformThreePointWalk_iff]
  refine forall₂_congr fun k m ↦ ?_
  constructor <;> intro h <;> linarith

/-- Joint non-vacuity witness for Section 4.4 (Eqs. `\label{4pt24}`–`\label{4pt26}`): for any
`0 < τ` and `0 < D`, choosing `Δx = √(3 τ D)` and `Δt = 2 τ` yields positive step sizes such that
`symmetryHeatNSFDMethod` reduces to `IsUniformThreePointWalk` (and hence `IsModifiedRandomWalk
(1 / 3)`). -/
theorem exists_symmetryHeat_microscopic_witness {τ D : ℝ} (hτ : 0 < τ) (hD : 0 < D) :
    ∃ Δx Δt : ℝ, 0 < Δx ∧ 0 < Δt ∧ Δx = Real.sqrt (3 * τ * D) ∧
      ∀ u : ℕ → ℤ → ℝ,
        (∀ k m, symmetryHeatNSFDMethod τ D Δx Δt u k m) ↔ IsUniformThreePointWalk u := by
  have hΔx_pos : 0 < Real.sqrt (3 * τ * D) := Real.sqrt_pos.mpr (by positivity)
  have hcond : (3 * τ * D) / (Real.sqrt (3 * τ * D)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), div_self (by positivity)]
  refine ⟨Real.sqrt (3 * τ * D), 2 * τ, hΔx_pos, by positivity, rfl, ?_⟩
  intro u
  exact symmetryHeatNSFDMethod_iff_uniformThreePointWalk hτ.ne' hcond rfl u

/-- Source discrepancy witness for Eq. `\label{4pt22}` (`maina.tex`, line 326): substituting the
printed asymmetric expression `((u^{k+1}_{m+1} - 2 u^{k+1}_m + u^{k+1}_{m-1}) - (u^k_{m+1} - 2 u^k_m
+ 2 u^k_{m-1})) / (Δt Δx^2)` (with `-2 u^k_{m-1}` instead of `-u^k_{m-1}`) under Eq. `\label{4pt24}`
yields `(1 / 3) u^k_{m+1} + (1 / 3) u^k_m` with zero weight on `u^k_{m-1}`, violating Eq.
`\label{4pt25}` on any profile with `u^k_{m-1} ≠ 0`. -/
theorem erratum_eq4pt22_asymmetric_term {τ D Δx Δt : ℝ}
    (hτ : τ ≠ 0) (hcond : (3 * τ * D) / Δx ^ 2 = 1) (hdt : Δt = 2 * τ)
    (u : ℕ → ℤ → ℝ) (k : ℕ) (m : ℤ)
    (hraw : nonstandardAvgForwardTimeDiff Δt u k m =
      D * centralSpaceSecondDiff Δx u k m +
        (τ * D) * (((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
          (u k (m + 1) - 2 * u k m + 2 * u k (m - 1))) / (Δt * Δx ^ 2))) :
    u (k + 1) m = (1 / 3 : ℝ) * u k (m + 1) + (1 / 3 : ℝ) * u k m := by
  have hΔt : Δt ≠ 0 := by rw [hdt]; exact mul_ne_zero two_ne_zero hτ
  have hΔx : Δx ≠ 0 := by intro h0; simp [h0] at hcond
  have hΔx2 : Δx ^ 2 ≠ 0 := pow_ne_zero 2 hΔx
  rw [nonstandardAvgForwardTimeDiff, centralSpaceSecondDiff] at hraw
  have hmul : (((u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1)) / 3 - u k m) / Δt) *
        (3 * Δt) =
      (D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2) +
        (τ * D) * (((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
          (u k (m + 1) - 2 * u k m + 2 * u k (m - 1))) / (Δt * Δx ^ 2))) * (3 * Δt) := by
    rw [hraw]
  have hlhs : (((u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1)) / 3 - u k m) / Δt) *
        (3 * Δt) =
      u (k + 1) (m + 1) + u (k + 1) m + u (k + 1) (m - 1) - 3 * u k m := by
    field_simp [hΔt]
  have hrhs : (D * ((u k (m + 1) - 2 * u k m + u k (m - 1)) / Δx ^ 2) +
        (τ * D) * (((u (k + 1) (m + 1) - 2 * u (k + 1) m + u (k + 1) (m - 1)) -
          (u k (m + 1) - 2 * u k m + 2 * u k (m - 1))) / (Δt * Δx ^ 2))) * (3 * Δt) =
      ((3 * τ * D) / Δx ^ 2) * (u (k + 1) (m + 1) + u (k + 1) (m - 1)) -
        ((6 * τ * D) / Δx ^ 2) * u (k + 1) m +
        ((3 * Δt * D) / Δx ^ 2 - (3 * τ * D) / Δx ^ 2) * u k (m + 1) +
        ((3 * Δt * D) / Δx ^ 2 - (6 * τ * D) / Δx ^ 2) * u k (m - 1) -
        ((6 * Δt * D) / Δx ^ 2 - (6 * τ * D) / Δx ^ 2) * u k m := by
    field_simp [hΔt, hΔx2]; ring
  have h6τ : (6 * τ * D) / Δx ^ 2 = 2 := by
    calc (6 * τ * D) / Δx ^ 2 = 2 * ((3 * τ * D) / Δx ^ 2) := by ring
      _ = 2 := by rw [hcond]; ring
  have h3dt : (3 * Δt * D) / Δx ^ 2 = 2 := by
    calc (3 * Δt * D) / Δx ^ 2 = (Δt / τ) * ((3 * τ * D) / Δx ^ 2) := by
          field_simp [hτ]
      _ = 2 := by rw [hdt, mul_div_cancel_right₀ _ hτ, hcond]; ring
  have h6dt : (6 * Δt * D) / Δx ^ 2 = 4 := by
    calc (6 * Δt * D) / Δx ^ 2 = 2 * ((3 * Δt * D) / Δx ^ 2) := by ring
      _ = 4 := by rw [h3dt]; ring
  rw [hlhs, hrhs, hcond, h6τ, h3dt, h6dt] at hmul
  linarith

end Section44SymmetryHeat

end Papers.arxiv_2503_21299
