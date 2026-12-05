module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Artigue, "Relativistic
   one-dimensional billiards", arXiv:2504.00166v1, https://arxiv.org/abs/2504.00166v1, DOI:
   https://doi.org/10.1007/s10955-024-03364-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Complex.Multiplier.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2504_00166.FreeParticle

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Real.Cardinality

/-!
# One-Dimensional Mirror Map, Collision Reductions, Conjugacies, and Bilateral Iterates

Formalization of the one-dimensional mirror map reduction, binary collision symmetries, fixed-point
multiplier classification, real/parabolic/complex Möbius conjugacies, and bilateral
$\mathbb{Z}$-orbit regularity from Section 4 of Alfonso Artigue, *Relativistic one-dimensional
billiards* (`arXiv:2504.00166v1`), under standard Lean axioms.

For a symmetric $4$-particle relativistic billiard with outer squared mass $\mu > 0$, massless
inner particles, and conserved half-energy $\mathcal{E} = E_1 + E_2$, the binary collision map on
the forward light-cone coordinate $\sigma_1 = E_1 + P_1$ reduces to the rational transformation
$f(\sigma) = \mu / (2 \mathcal{E} - \sigma)$ with discriminant $\Delta = \mathcal{E}^2 - \mu$.

## Main declarations

- `Papers.arxiv_2504_00166.mirrorMap`, `Papers.arxiv_2504_00166.mirrorInvMap`,
  `Papers.arxiv_2504_00166.mirrorDiscriminant`: the one-dimensional mirror map
  $f(\sigma) = \mu / (2 \mathcal{E} - \sigma)$, its algebraic inverse
  $f^{-1}(\sigma) = 2 \mathcal{E} - \mu / \sigma$, and the discriminant
  $\Delta = \mathcal{E}^2 - \mu$.
- `Papers.arxiv_2504_00166.mirrorInvMap_mirrorMap`,
  `Papers.arxiv_2504_00166.mirrorMap_mirrorInvMap`,
  `Papers.arxiv_2504_00166.sub_sq_sub_mirrorDiscriminant`,
  `Papers.arxiv_2504_00166.mirrorMap_quadratic_eq`,
  `Papers.arxiv_2504_00166.mirrorInvMap_quadratic_eq`,
  `Papers.arxiv_2504_00166.mirrorMap_quadratic_eq_zero_iff`: guarded mutual invertibility and
  transformation of $\sigma^2 - 2 \mathcal{E} \sigma + \mu$.
- `Papers.arxiv_2504_00166.mirrorCollision12_ecuSimpliSigma`,
  `Papers.arxiv_2504_00166.mirrorCollision12_sr_eq`,
  `Papers.arxiv_2504_00166.mirrorCollision12_isValid_iff`,
  `Papers.arxiv_2504_00166.mirrorCollision12_isTachyonic_iff`,
  `Papers.arxiv_2504_00166.mirrorCollision12_postSigma₁`,
  `Papers.arxiv_2504_00166.mirrorCollision12_postEnergy₂`,
  `Papers.arxiv_2504_00166.mirrorCollision34_state`,
  `Papers.arxiv_2504_00166.mirrorCollision23_central`: binary collision reductions for the $1$-$2$,
  $3$-$4$, and central $2$-$3$ collisions in a symmetric $4$-particle mirror system.
- `Papers.arxiv_2504_00166.hasDerivAt_mirrorMap`, `Papers.arxiv_2504_00166.deriv_mirrorMap`,
  `Papers.arxiv_2504_00166.isFixedPt_mirrorMap_iff`, `Papers.arxiv_2504_00166.mirrorAttractingPt`,
  `Papers.arxiv_2504_00166.mirrorRepellingPt`,
  `Papers.arxiv_2504_00166.isAttractingFixedPt_mirrorAttractingPt`,
  `Papers.arxiv_2504_00166.isRepellingFixedPt_mirrorRepellingPt`,
  `Papers.arxiv_2504_00166.isIndifferentFixedPt_mirrorMap_of_discriminant_eq_zero`,
  `isParabolicFixedPt_mirrorMap_of_discriminant_eq_zero`: derivative formula,
  Vieta identities, and dynamical fixed-point classification for $\Delta > 0$ and $\Delta = 0$.
- `Papers.arxiv_2504_00166.mirrorMobius`, `Papers.arxiv_2504_00166.mirrorMobiusInv`,
  `Papers.arxiv_2504_00166.mirrorMobius_div_eq`,
  `Papers.arxiv_2504_00166.mirrorMap_parabolic_inv_sub`, `Papers.arxiv_2504_00166.mirrorComplexAt`,
  `Papers.arxiv_2504_00166.mirrorComplexRe`, `Papers.arxiv_2504_00166.mirrorComplexMultiplier`,
  `Papers.arxiv_2504_00166.norm_mirrorComplexMultiplier`,
  `Papers.arxiv_2504_00166.norm_mirrorMobius_ofReal`,
  `Papers.arxiv_2504_00166.mirrorMobius_mirrorMap_complex`: polymorphic field Möbius conjugacy,
  parabolic reciprocal conjugacy for $\Delta = 0$, and unit-circle rotation conjugacy on
  $\mathbb{C}$
  for $\Delta < 0$.
- `Papers.arxiv_2504_00166.mirrorIter`, `Papers.arxiv_2504_00166.IsRegularMirrorInitial`,
  `Papers.arxiv_2504_00166.mirrorIter_add_one`, `Papers.arxiv_2504_00166.mirrorIter_sub_one`,
  `Papers.arxiv_2504_00166.mirrorIter_quadratic_ne_zero`,
  `Papers.arxiv_2504_00166.exists_isRegularMirrorInitial`: bilateral $\mathbb{Z}$-iterates and
  existence of pole-free, fixed-point-free bilateral initial conditions for every $\mu > 0$ and
  $\mathcal{E} \in \mathbb{R}$.

## Source correspondence

From `main.tex` (`arXiv:2504.00166v1`):
- Section 4.1 (`\label{secMirrorSystem}`, `\label{secReductionOneDim}`, `\eqref{ecuE2Espejo}`,
  `\eqref{ecuSimpliSigma}`, `\eqref{ecuReduc1Dim}`, lines 488–546):
  `Papers.arxiv_2504_00166.mirrorMap`, `Papers.arxiv_2504_00166.mirrorInvMap`,
  `Papers.arxiv_2504_00166.mirrorDiscriminant`,
  `Papers.arxiv_2504_00166.mirrorCollision12_ecuSimpliSigma`,
  `Papers.arxiv_2504_00166.mirrorCollision12_sr_eq`,
  `Papers.arxiv_2504_00166.mirrorCollision12_postSigma₁_eq_ecuE2Espejo`,
  `Papers.arxiv_2504_00166.mirrorCollision12_postSigma₁`,
  `Papers.arxiv_2504_00166.mirrorCollision12_postEnergy₂_eq_ecuE2Espejo`,
  `Papers.arxiv_2504_00166.mirrorCollision12_postEnergy₂`,
  `Papers.arxiv_2504_00166.mirrorCollision34_state`,
  `Papers.arxiv_2504_00166.mirrorCollision23_central`.
- Section 4.2 (`\eqref{ecuFixedPtEq}`, `\eqref{ecuAtRepENeg}`, lines 589–623, 635–636):
  `Papers.arxiv_2504_00166.hasDerivAt_mirrorMap`, `Papers.arxiv_2504_00166.deriv_mirrorMap`,
  `Papers.arxiv_2504_00166.isFixedPt_mirrorMap_iff`, `Papers.arxiv_2504_00166.mirrorAttractingPt`,
  `Papers.arxiv_2504_00166.mirrorRepellingPt`,
  `Papers.arxiv_2504_00166.isAttractingFixedPt_mirrorAttractingPt`,
  `Papers.arxiv_2504_00166.isRepellingFixedPt_mirrorRepellingPt`,
  `Papers.arxiv_2504_00166.isIndifferentFixedPt_mirrorMap_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.isParabolicFixedPt_mirrorMap_of_discriminant_eq_zero`,
  `Papers.arxiv_2504_00166.mirrorMap_parabolic_inv_sub`.
- Section 4.3 (`\label{secSmallSP}`, lines 757–784):
  `Papers.arxiv_2504_00166.mirrorMobius`, `Papers.arxiv_2504_00166.mirrorMobiusInv`,
  `Papers.arxiv_2504_00166.mirrorMobius_div_eq`, `Papers.arxiv_2504_00166.mirrorComplexAt`,
  `Papers.arxiv_2504_00166.mirrorComplexRe`, `Papers.arxiv_2504_00166.mirrorComplexMultiplier`,
  `Papers.arxiv_2504_00166.norm_mirrorComplexMultiplier`,
  `Papers.arxiv_2504_00166.norm_mirrorMobius_ofReal`,
  `Papers.arxiv_2504_00166.mirrorMobius_mirrorMap_complex`.
-/

@[expose] public section

open Dynamics (IsAttractingFixedPt IsRepellingFixedPt IsIndifferentFixedPt IsParabolicFixedPt
  isAttractingFixedPt_iff isRepellingFixedPt_iff isIndifferentFixedPt_iff isParabolicFixedPt_iff)

namespace Papers.arxiv_2504_00166

/-! ### One-dimensional mirror map, inverse map, and discriminant -/

/-- One-dimensional mirror collision map $f(\sigma) = \mu / (2 \mathcal{E} - \sigma)$. -/
noncomputable def mirrorMap (μ ℰ σ : ℝ) : ℝ := μ / (2 * ℰ - σ)

/-- Algebraic inverse $f^{-1}(\sigma) = 2 \mathcal{E} - \mu / \sigma$ of the mirror map. -/
noncomputable def mirrorInvMap (μ ℰ σ : ℝ) : ℝ := 2 * ℰ - μ / σ

/-- Discriminant $\Delta = \mathcal{E}^2 - \mu$ of the mirror system. -/
def mirrorDiscriminant (μ ℰ : ℝ) : ℝ := ℰ ^ 2 - μ

theorem mirrorMap_def (μ ℰ σ : ℝ) : mirrorMap μ ℰ σ = μ / (2 * ℰ - σ) := rfl
theorem mirrorInvMap_def (μ ℰ σ : ℝ) : mirrorInvMap μ ℰ σ = 2 * ℰ - μ / σ := rfl
theorem mirrorDiscriminant_def (μ ℰ : ℝ) : mirrorDiscriminant μ ℰ = ℰ ^ 2 - μ := rfl

/-- When $\mu > 0$ and $\sigma \neq 2 \mathcal{E}$, `mirrorMap μ ℰ σ` is nonzero and
`mirrorInvMap μ ℰ` is a left inverse to `mirrorMap μ ℰ` at $\sigma$. -/
theorem mirrorInvMap_mirrorMap {μ ℰ σ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 2 * ℰ) :
    mirrorMap μ ℰ σ ≠ 0 ∧ mirrorInvMap μ ℰ (mirrorMap μ ℰ σ) = σ := by
  refine ⟨by rw [mirrorMap_def]; exact div_ne_zero hμ.ne' (sub_ne_zero.mpr hσ.symm), ?_⟩
  rw [mirrorInvMap_def, mirrorMap_def, div_div_cancel₀ hμ.ne']
  ring

/-- When $\mu > 0$ and $\sigma \neq 0$, `mirrorInvMap μ ℰ σ` avoids $2 \mathcal{E}$ and
`mirrorMap μ ℰ` is a right inverse to `mirrorInvMap μ ℰ` at $\sigma$. -/
theorem mirrorMap_mirrorInvMap {μ ℰ σ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) :
    mirrorInvMap μ ℰ σ ≠ 2 * ℰ ∧ mirrorMap μ ℰ (mirrorInvMap μ ℰ σ) = σ := by
  refine ⟨fun h ↦ div_ne_zero hμ.ne' hσ (by rw [mirrorInvMap_def] at h; linarith), ?_⟩
  rw [mirrorMap_def, mirrorInvMap_def, sub_sub_cancel, div_div_cancel₀ hμ.ne']

/-- Completing the square relates $(\sigma - \mathcal{E})^2 - \Delta$ to the fixed-point quadratic
$\sigma^2 - 2 \mathcal{E} \sigma + \mu$. -/
theorem sub_sq_sub_mirrorDiscriminant (μ ℰ σ : ℝ) :
    (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ = σ ^ 2 - 2 * ℰ * σ + μ := by
  rw [mirrorDiscriminant_def]; ring

/-- Transformation of the quadratic $\sigma^2 - 2 \mathcal{E} \sigma + \mu$ under `mirrorMap` away
from the pole $\sigma = 2 \mathcal{E}$. -/
theorem mirrorMap_quadratic_eq {μ ℰ σ : ℝ} (hσ : σ ≠ 2 * ℰ) :
    mirrorMap μ ℰ σ ^ 2 - 2 * ℰ * mirrorMap μ ℰ σ + μ =
      μ * (σ ^ 2 - 2 * ℰ * σ + μ) / (2 * ℰ - σ) ^ 2 := by
  have hd : 2 * ℰ - σ ≠ 0 := sub_ne_zero.mpr hσ.symm
  rw [mirrorMap_def]; field_simp; ring

/-- Transformation of the quadratic $\sigma^2 - 2 \mathcal{E} \sigma + \mu$ under `mirrorInvMap`
away from the pole $\sigma = 0$. -/
theorem mirrorInvMap_quadratic_eq {μ ℰ σ : ℝ} (hσ : σ ≠ 0) :
    mirrorInvMap μ ℰ σ ^ 2 - 2 * ℰ * mirrorInvMap μ ℰ σ + μ =
      μ * (σ ^ 2 - 2 * ℰ * σ + μ) / σ ^ 2 := by
  rw [mirrorInvMap_def]; field_simp; ring

/-- When $\mu > 0$ and $\sigma \neq 2 \mathcal{E}$, `mirrorMap μ ℰ σ` is a root of the fixed-point
quadratic if and only if $\sigma$ is. -/
theorem mirrorMap_quadratic_eq_zero_iff {μ ℰ σ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 2 * ℰ) :
    mirrorMap μ ℰ σ ^ 2 - 2 * ℰ * mirrorMap μ ℰ σ + μ = 0 ↔ σ ^ 2 - 2 * ℰ * σ + μ = 0 := by
  have hd2 : (2 * ℰ - σ) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hσ.symm)
  rw [mirrorMap_quadratic_eq hσ, div_eq_zero_iff, or_iff_left hd2, mul_eq_zero,
    or_iff_right hμ.ne']

/-- When $\mu > 0$ and $\sigma \neq 0$, `mirrorInvMap μ ℰ σ` is a root of the fixed-point quadratic
if and only if $\sigma$ is. -/
theorem mirrorInvMap_quadratic_eq_zero_iff {μ ℰ σ : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) :
    mirrorInvMap μ ℰ σ ^ 2 - 2 * ℰ * mirrorInvMap μ ℰ σ + μ = 0 ↔ σ ^ 2 - 2 * ℰ * σ + μ = 0 := by
  rw [mirrorInvMap_quadratic_eq hσ, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hσ), mul_eq_zero,
    or_iff_right hμ.ne']

/-! ### Binary collision reductions for symmetric $4$-particle mirror systems -/

/-- Any massive bradyon ($\mu > 0$) has $\sigma \neq 0$. -/
theorem sigma_ne_zero_of_sqMass_pos {p : RelativisticParticle} (hμ : 0 < p.sqMass) :
    p.sigma ≠ 0 := by
  intro h0
  exact hμ.ne' (by rw [← sigma_mul_rho p, h0, zero_mul])

/-- A massless particle with negative velocity moves at velocity $v = -1$. -/
theorem velocity_eq_neg_one_of_isMassless_of_neg {p : RelativisticParticle}
    (hm : p.IsMassless) (hv : p.velocity < 0) : p.velocity = -1 := by
  have habs : |p.velocity| = 1 := (isMassless_iff_abs_velocity_eq_one p).mp hm
  rw [abs_of_neg hv] at habs; linarith

/-- A particle moving at velocity $v = -1$ satisfies $P = -E$, $\sigma = 0$, $\rho = 2 E$, and is
massless. -/
theorem kinematics_of_velocity_eq_neg_one {p : RelativisticParticle} (hv : p.velocity = -1) :
    p.P = -p.E ∧ p.sigma = 0 ∧ p.rho = 2 * p.E ∧ p.IsMassless := by
  have hP : p.P = -p.E := by have hm := momentum_eq p; rw [hv] at hm; linarith
  refine ⟨hP, by rw [RelativisticParticle.sigma_def, hP]; ring,
    by rw [RelativisticParticle.rho_def, hP]; ring, ?_⟩
  rw [RelativisticParticle.isMassless_iff, RelativisticParticle.sqMass_def, hP]; ring

/-- Energy-light-cone elimination $2 E_2 + \mu / \sigma_1 = 2 \mathcal{E} - \sigma_1$ and
$2 E_2 = 2 \mathcal{E} - \sigma_1 - \mu / \sigma_1$ for $\mu_1 = \mu > 0$ and
$\mathcal{E} = E_1 + E_2$. -/
theorem mirrorCollision12_ecuSimpliSigma {p₁ p₂ : RelativisticParticle} {μ ℰ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hℰ : ℰ = p₁.E + p₂.E) :
    2 * p₂.E + μ / p₁.sigma = 2 * ℰ - p₁.sigma ∧
      2 * p₂.E = 2 * ℰ - p₁.sigma - μ / p₁.sigma := by
  have hE₁ := two_mul_energy_eq_sigma_add_sqMass_div p₁ (sigma_ne_zero_of_sqMass_pos (hμ ▸ hμ_pos))
  rw [hμ] at hE₁
  exact ⟨by linarith, by linarith⟩

/-- For $v_2 = -1$ and $\mathcal{E} = E_1 + E_2$, the light-cone sum product simplifies to
$(\sigma_1 + \sigma_2)(\rho_1 + \rho_2) = \sigma_1 (2 \mathcal{E} - \sigma_1)$. -/
theorem mirrorCollision12_sr_eq {p₁ p₂ : RelativisticParticle} {ℰ : ℝ}
    (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E) :
    (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) = p₁.sigma * (2 * ℰ - p₁.sigma) := by
  obtain ⟨-, hσ₂, hρ₂, -⟩ := kinematics_of_velocity_eq_neg_one hv₂
  rw [hσ₂, hρ₂]
  linear_combination p₁.sigma * (-two_mul_energy_eq_sigma_add_rho p₁ - 2 * hℰ)

/-- In a $1$-$2$ mirror collision ($\mu_1 = \mu > 0$, $v_2 = -1$, $\mathcal{E} = E_1 + E_2$), the
binary collision is nondegenerate if and only if $\sigma_1 \neq 2 \mathcal{E}$. -/
theorem mirrorCollision12_isValid_iff {p₁ p₂ : RelativisticParticle} {μ ℰ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E) :
    IsValidBinaryCollision p₁ p₂ ↔ p₁.sigma ≠ 2 * ℰ := by
  have hσ₁ : p₁.sigma ≠ 0 := sigma_ne_zero_of_sqMass_pos (hμ ▸ hμ_pos)
  rw [isValidBinaryCollision_iff, mirrorCollision12_sr_eq hv₂ hℰ, mul_ne_zero_iff,
    and_iff_right hσ₁, sub_ne_zero, ne_comm]

/-- In a $1$-$2$ mirror collision ($v_2 = -1$, $\mathcal{E} = E_1 + E_2$), the binary collision is
tachyonic if and only if $0 < \sigma_1 (\sigma_1 - 2 \mathcal{E})$. -/
theorem mirrorCollision12_isTachyonic_iff {p₁ p₂ : RelativisticParticle} {ℰ : ℝ}
    (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E) :
    IsTachyonicBinaryCollision p₁ p₂ ↔ 0 < p₁.sigma * (p₁.sigma - 2 * ℰ) := by
  rw [isTachyonicBinaryCollision_def, mirrorCollision12_sr_eq hv₂ hℰ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every massive bradyon ($\mu_1 > 0$) has strictly greater velocity than a left-moving massless
particle ($v_2 = -1$). -/
theorem mirrorCollision12_velocity_lt {p₁ p₂ : RelativisticParticle}
    (hμ₁ : 0 < p₁.sqMass) (hv₂ : p₂.velocity = -1) :
    p₂.velocity < p₁.velocity := by
  have hlt : |p₁.velocity| < 1 :=
    (isMassiveBradyon_iff_abs_velocity_lt_one p₁).mp
      ((RelativisticParticle.isMassiveBradyon_iff p₁).mpr hμ₁)
  rw [hv₂]; exact (abs_lt.mp hlt).1

/-- Post-collision $\sigma_1'$ in terms of $(\sigma_1, E_2)$ for a $1$-$2$ mirror collision:
$\sigma_1' = \mu / (2 E_2 + \mu / \sigma_1)$. -/
theorem mirrorCollision12_postSigma₁_eq_ecuE2Espejo {p₁ p₂ : RelativisticParticle} {μ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) :
    postSigma₁ p₁ p₂ = μ / (2 * p₂.E + μ / p₁.sigma) := by
  have hσ₁ : p₁.sigma ≠ 0 := sigma_ne_zero_of_sqMass_pos (hμ ▸ hμ_pos)
  obtain ⟨-, hσ₂, hρ₂, -⟩ := kinematics_of_velocity_eq_neg_one hv₂
  have hρ₁ : p₁.rho = μ / p₁.sigma := by
    rw [← hμ, ← sigma_mul_rho p₁, mul_div_cancel_left₀ _ hσ₁]
  rw [postSigma₁_def, hσ₂, hρ₂, add_zero, ← mul_div_assoc, mul_comm p₁.rho,
    sigma_mul_rho p₁, hμ, hρ₁, add_comm]

/-- Post-collision $\sigma_1'$ in a $1$-$2$ mirror collision equals `mirrorMap μ ℰ p₁.sigma`. -/
theorem mirrorCollision12_postSigma₁ {p₁ p₂ : RelativisticParticle} {μ ℰ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E) :
    postSigma₁ p₁ p₂ = mirrorMap μ ℰ p₁.sigma := by
  rw [mirrorCollision12_postSigma₁_eq_ecuE2Espejo hμ hμ_pos hv₂,
    (mirrorCollision12_ecuSimpliSigma hμ hμ_pos hℰ).1, mirrorMap_def]

/-- Post-collision $\rho_1'$ in a $1$-$2$ mirror collision equals
$\mu / \mathrm{mirrorMap}(\mu, \mathcal{E}, \sigma_1) = 2 \mathcal{E} - \sigma_1$. -/
theorem mirrorCollision12_postRho₁ {p₁ p₂ : RelativisticParticle} {μ ℰ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E) :
    postRho₁ p₁ p₂ = μ / mirrorMap μ ℰ p₁.sigma := by
  have hσ₁ : p₁.sigma ≠ 0 := sigma_ne_zero_of_sqMass_pos (hμ ▸ hμ_pos)
  obtain ⟨-, hσ₂, hρ₂, -⟩ := kinematics_of_velocity_eq_neg_one hv₂
  have hρ₁ : p₁.rho = μ / p₁.sigma := by
    rw [← hμ, ← sigma_mul_rho p₁, mul_div_cancel_left₀ _ hσ₁]
  rw [postRho₁_def, hσ₂, hρ₂, add_zero, mul_div_cancel₀ _ hσ₁, hρ₁, add_comm,
    (mirrorCollision12_ecuSimpliSigma hμ hμ_pos hℰ).1, mirrorMap_def, div_div_cancel₀ hμ_pos.ne']

/-- Post-collision energy $E_2'$ in terms of $(\sigma_1, E_2)$ for a $1$-$2$ mirror collision:
$E_2' = E_2 \sigma_1 / (2 E_2 + \mu / \sigma_1)$. -/
theorem mirrorCollision12_postEnergy₂_eq_ecuE2Espejo {p₁ p₂ : RelativisticParticle} {μ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) :
    postEnergy₂ p₁ p₂ = p₂.E * p₁.sigma / (2 * p₂.E + μ / p₁.sigma) := by
  have hσ₁ : p₁.sigma ≠ 0 := sigma_ne_zero_of_sqMass_pos (hμ ▸ hμ_pos)
  obtain ⟨-, hσ₂, hρ₂, -⟩ := kinematics_of_velocity_eq_neg_one hv₂
  have hρ₁ : p₁.rho = μ / p₁.sigma := by
    rw [← hμ, ← sigma_mul_rho p₁, mul_div_cancel_left₀ _ hσ₁]
  rw [postEnergy₂_def, postSigma₂_def, postRho₂_def, hσ₂, hρ₂, zero_mul, add_zero, add_zero,
    hρ₁, add_comm]
  ring

/-- Post-collision energy $E_2'$ in a $1$-$2$ mirror collision equals
$E_2 \sigma_1 / (2 \mathcal{E} - \sigma_1)$. -/
theorem mirrorCollision12_postEnergy₂ {p₁ p₂ : RelativisticParticle} {μ ℰ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E) :
    postEnergy₂ p₁ p₂ = p₂.E * p₁.sigma / (2 * ℰ - p₁.sigma) := by
  rw [mirrorCollision12_postEnergy₂_eq_ecuE2Espejo hμ hμ_pos hv₂,
    (mirrorCollision12_ecuSimpliSigma hμ hμ_pos hℰ).1]

/-- After a $1$-$2$ mirror collision ($v_2 = -1$), the massless second particle moves rightwards
with $P_2' = E_2'$. -/
theorem mirrorCollision12_postMomentum₂ {p₁ p₂ : RelativisticParticle} (hv₂ : p₂.velocity = -1) :
    postMomentum₂ p₁ p₂ = postEnergy₂ p₁ p₂ := by
  obtain ⟨-, hσ₂, -, -⟩ := kinematics_of_velocity_eq_neg_one hv₂
  rw [postMomentum₂_def, postEnergy₂_def, postRho₂_def, hσ₂, zero_mul, sub_zero, add_zero]

/-- Complete post-collision characterization of a nondegenerate $1$-$2$ mirror collision
($\sigma_1 \neq 2 \mathcal{E}$), including validity and nonvanishing post-collision energies. -/
theorem mirrorCollision12_state {p₁ p₂ : RelativisticParticle} {μ ℰ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E)
    (hσ : p₁.sigma ≠ 2 * ℰ) :
    IsValidBinaryCollision p₁ p₂ ∧
      postEnergy₁ p₁ p₂ ≠ 0 ∧
      postEnergy₂ p₁ p₂ ≠ 0 ∧
      postSigma₁ p₁ p₂ = mirrorMap μ ℰ p₁.sigma ∧
      postRho₁ p₁ p₂ = μ / mirrorMap μ ℰ p₁.sigma ∧
      postEnergy₂ p₁ p₂ = p₂.E * p₁.sigma / (2 * ℰ - p₁.sigma) ∧
      postMomentum₂ p₁ p₂ = postEnergy₂ p₁ p₂ := by
  have hv : IsValidBinaryCollision p₁ p₂ :=
    (mirrorCollision12_isValid_iff hμ hμ_pos hv₂ hℰ).mpr hσ
  have hb₁ : p₁.IsBradyon := (RelativisticParticle.isBradyon_iff p₁).mpr (hμ ▸ hμ_pos.le)
  obtain ⟨-, -, -, hm₂⟩ := kinematics_of_velocity_eq_neg_one hv₂
  have hb₂ : p₂.IsBradyon :=
    (RelativisticParticle.isBradyon_iff p₂).mpr ((RelativisticParticle.isMassless_iff p₂).mp hm₂).ge
  exact ⟨hv, postEnergy₁_ne_zero_of_isBradyon hb₁ hv, postEnergy₂_ne_zero_of_isBradyon hb₂ hv,
    mirrorCollision12_postSigma₁ hμ hμ_pos hv₂ hℰ,
    mirrorCollision12_postRho₁ hμ hμ_pos hv₂ hℰ,
    mirrorCollision12_postEnergy₂ hμ hμ_pos hv₂ hℰ,
    mirrorCollision12_postMomentum₂ hv₂⟩

/-- Spatial parity symmetry between $(p_1, p_2)$ and the reflected pair $(p_3, p_4)$ with
$p_3 = (E_2, -P_2)$ and $p_4 = (E_1, -P_1)$. -/
theorem mirrorCollision34_parity (p₁ p₂ : RelativisticParticle) :
    let p₃ : RelativisticParticle := ⟨p₂.E, -p₂.P, p₂.energy_ne_zero⟩
    let p₄ : RelativisticParticle := ⟨p₁.E, -p₁.P, p₁.energy_ne_zero⟩
    (p₃.sigma + p₄.sigma) * (p₃.rho + p₄.rho) =
        (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) ∧
      (IsValidBinaryCollision p₃ p₄ ↔ IsValidBinaryCollision p₁ p₂) ∧
      (IsTachyonicBinaryCollision p₃ p₄ ↔ IsTachyonicBinaryCollision p₁ p₂) ∧
      (p₄.velocity < p₃.velocity ↔ p₂.velocity < p₁.velocity) ∧
      (postEnergy₁ p₃ p₄, postMomentum₁ p₃ p₄, postEnergy₂ p₃ p₄, postMomentum₂ p₃ p₄) =
        (postEnergy₂ p₁ p₂, -postMomentum₂ p₁ p₂, postEnergy₁ p₁ p₂, -postMomentum₁ p₁ p₂) := by
  intro p₃ p₄
  have hσ₃ : p₃.sigma = p₂.rho := by
    rw [RelativisticParticle.sigma_mk, RelativisticParticle.rho_def]; ring
  have hρ₃ : p₃.rho = p₂.sigma := by
    rw [RelativisticParticle.rho_mk, RelativisticParticle.sigma_def]; ring
  have hσ₄ : p₄.sigma = p₁.rho := by
    rw [RelativisticParticle.sigma_mk, RelativisticParticle.rho_def]; ring
  have hρ₄ : p₄.rho = p₁.sigma := by
    rw [RelativisticParticle.rho_mk, RelativisticParticle.sigma_def]; ring
  have hsum_s : p₃.sigma + p₄.sigma = p₁.rho + p₂.rho := by rw [hσ₃, hσ₄, add_comm]
  have hsum_r : p₃.rho + p₄.rho = p₁.sigma + p₂.sigma := by rw [hρ₃, hρ₄, add_comm]
  have hsr : (p₃.sigma + p₄.sigma) * (p₃.rho + p₄.rho) =
      (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) := by rw [hsum_s, hsum_r, mul_comm]
  have hvel : p₄.velocity < p₃.velocity ↔ p₂.velocity < p₁.velocity := by
    rw [RelativisticParticle.velocity_mk, RelativisticParticle.velocity_mk, neg_div, neg_div,
      neg_lt_neg_iff, ← RelativisticParticle.velocity_def, ← RelativisticParticle.velocity_def]
  have hpσ₁ : postSigma₁ p₃ p₄ = postRho₂ p₁ p₂ := by
    rw [postSigma₁_def, postRho₂_def, hsum_s, hsum_r, hρ₃]
  have hpρ₁ : postRho₁ p₃ p₄ = postSigma₂ p₁ p₂ := by
    rw [postRho₁_def, postSigma₂_def, hsum_s, hsum_r, hσ₃]
  have hpσ₂ : postSigma₂ p₃ p₄ = postRho₁ p₁ p₂ := by
    rw [postSigma₂_def, postRho₁_def, hsum_s, hsum_r, hρ₄]
  have hpρ₂ : postRho₂ p₃ p₄ = postSigma₁ p₁ p₂ := by
    rw [postRho₂_def, postSigma₁_def, hsum_s, hsum_r, hσ₄]
  refine ⟨hsr, ?_, ?_, hvel, ?_⟩
  · rw [isValidBinaryCollision_iff, isValidBinaryCollision_iff, hsr]
  · rw [isTachyonicBinaryCollision_def, isTachyonicBinaryCollision_def, hsr]
  · rw [postEnergy₁_def, postMomentum₁_def, postEnergy₂_def, postMomentum₂_def,
      postEnergy₁_def, postMomentum₁_def, postEnergy₂_def, postMomentum₂_def,
      hpσ₁, hpρ₁, hpσ₂, hpρ₂]
    ext <;> simp <;> ring

/-- Mirror $3$-$4$ collision reduction for $p_3 = (E_2, -P_2)$ and $p_4 = (E_1, -P_1)$ when
$\mu_1 = \mu > 0$, $v_2 = -1$, and $\mathcal{E} = E_1 + E_2$. -/
theorem mirrorCollision34_state {p₁ p₂ : RelativisticParticle} {μ ℰ : ℝ}
    (hμ : p₁.sqMass = μ) (hμ_pos : 0 < μ) (hv₂ : p₂.velocity = -1) (hℰ : ℰ = p₁.E + p₂.E) :
    let p₃ : RelativisticParticle := ⟨p₂.E, -p₂.P, p₂.energy_ne_zero⟩
    let p₄ : RelativisticParticle := ⟨p₁.E, -p₁.P, p₁.energy_ne_zero⟩
    (p₃.sigma + p₄.sigma) * (p₃.rho + p₄.rho) = p₁.sigma * (2 * ℰ - p₁.sigma) ∧
      (IsValidBinaryCollision p₃ p₄ ↔ p₁.sigma ≠ 2 * ℰ) ∧
      (IsTachyonicBinaryCollision p₃ p₄ ↔ 0 < p₁.sigma * (p₁.sigma - 2 * ℰ)) ∧
      p₄.velocity < p₃.velocity ∧
      (postEnergy₁ p₃ p₄, postMomentum₁ p₃ p₄, postEnergy₂ p₃ p₄, postMomentum₂ p₃ p₄) =
        (postEnergy₂ p₁ p₂, -postMomentum₂ p₁ p₂, postEnergy₁ p₁ p₂, -postMomentum₁ p₁ p₂) := by
  obtain ⟨hsr, hval, htach, hvel, hpost⟩ := mirrorCollision34_parity p₁ p₂
  exact ⟨hsr.trans (mirrorCollision12_sr_eq hv₂ hℰ),
    hval.trans (mirrorCollision12_isValid_iff hμ hμ_pos hv₂ hℰ),
    htach.trans (mirrorCollision12_isTachyonic_iff hv₂ hℰ),
    hvel.mpr (mirrorCollision12_velocity_lt (hμ ▸ hμ_pos) hv₂), hpost⟩

/-- Central $2$-$3$ collision at $x = 0$ between symmetric massless particles
$p_2 = (E_2', E_2')$ and $p_3 = (E_2', -E_2')$ with $E_2' \neq 0$: the light-cone sum product
equals $4 E_2'^2 > 0$, the collision is valid and never tachyonic, $v_3 < v_2$, and the two
particles exchange momenta. -/
theorem mirrorCollision23_central {E₂' : ℝ} (hE : E₂' ≠ 0) :
    let p₂ : RelativisticParticle := ⟨E₂', E₂', hE⟩
    let p₃ : RelativisticParticle := ⟨E₂', -E₂', hE⟩
    (p₂.sigma + p₃.sigma) * (p₂.rho + p₃.rho) = 4 * E₂' ^ 2 ∧
      0 < (p₂.sigma + p₃.sigma) * (p₂.rho + p₃.rho) ∧
      p₃.velocity < p₂.velocity ∧
      IsValidBinaryCollision p₂ p₃ ∧
      ¬ IsTachyonicBinaryCollision p₂ p₃ ∧
      (postEnergy₁ p₂ p₃, postMomentum₁ p₂ p₃, postEnergy₂ p₂ p₃, postMomentum₂ p₂ p₃) =
        (E₂', -E₂', E₂', E₂') := by
  intro p₂ p₃
  have hsr : (p₂.sigma + p₃.sigma) * (p₂.rho + p₃.rho) = 4 * E₂' ^ 2 := by
    rw [RelativisticParticle.sigma_mk, RelativisticParticle.sigma_mk,
      RelativisticParticle.rho_mk, RelativisticParticle.rho_mk]; ring
  have hpos : 0 < 4 * E₂' ^ 2 := by positivity
  have hv : IsValidBinaryCollision p₂ p₃ := by rw [isValidBinaryCollision_iff, hsr]; exact hpos.ne'
  have hnt : ¬ IsTachyonicBinaryCollision p₂ p₃ := by
    rw [isTachyonicBinaryCollision_def, hsr]; exact not_lt.mpr hpos.le
  have hvel : p₃.velocity < p₂.velocity := by
    rw [RelativisticParticle.velocity_mk, RelativisticParticle.velocity_mk, neg_div, div_self hE]
    norm_num
  have hμ_eq : p₂.sqMass = p₃.sqMass := by
    rw [RelativisticParticle.sqMass_mk, RelativisticParticle.sqMass_mk]; ring
  obtain ⟨hE₁, hP₁, hE₂, hP₂⟩ := postEnergy_postMomentum_of_sqMass_eq hμ_eq hv
  exact ⟨hsr, hsr ▸ hpos, hvel, hv, hnt, by simp [hE₁, hP₁, hE₂, hP₂, p₂, p₃]⟩

/-! ### Derivative and fixed-point classification for $\Delta \ge 0$ -/

/-- For $\sigma \neq 2 \mathcal{E}$, `mirrorMap μ ℰ` has derivative
$\mu / (2 \mathcal{E} - \sigma)^2$ at $\sigma$. -/
theorem hasDerivAt_mirrorMap {μ ℰ σ : ℝ} (hσ : σ ≠ 2 * ℰ) :
    HasDerivAt (mirrorMap μ ℰ) (μ / (2 * ℰ - σ) ^ 2) σ := by
  have hd : 2 * ℰ - σ ≠ 0 := sub_ne_zero.mpr hσ.symm
  have hsub : HasDerivAt (fun x ↦ 2 * ℰ - x) (0 - 1) σ :=
    (hasDerivAt_const σ (2 * ℰ)).sub (hasDerivAt_id σ)
  have hdiv := (hasDerivAt_const σ μ).fun_div hsub hd
  rwa [show (0 * (2 * ℰ - σ) - μ * (0 - 1)) / (2 * ℰ - σ) ^ 2 = μ / (2 * ℰ - σ) ^ 2 by ring]
    at hdiv

/-- `mirrorMap μ ℰ` is differentiable at every $\sigma \neq 2 \mathcal{E}$. -/
theorem differentiableAt_mirrorMap {μ ℰ σ : ℝ} (hσ : σ ≠ 2 * ℰ) :
    DifferentiableAt ℝ (mirrorMap μ ℰ) σ :=
  (hasDerivAt_mirrorMap hσ).differentiableAt

/-- Pointwise derivative `deriv (mirrorMap μ ℰ) σ = μ / (2 * ℰ - σ) ^ 2` away from
$\sigma = 2 \mathcal{E}$. -/
theorem deriv_mirrorMap {μ ℰ σ : ℝ} (hσ : σ ≠ 2 * ℰ) :
    deriv (mirrorMap μ ℰ) σ = μ / (2 * ℰ - σ) ^ 2 :=
  (hasDerivAt_mirrorMap hσ).deriv

/-- Away from the pole $\sigma = 2 \mathcal{E}$, fixed points of `mirrorMap μ ℰ` coincide with
roots of $\sigma^2 - 2 \mathcal{E} \sigma + \mu = 0$. -/
theorem isFixedPt_mirrorMap_iff_of_ne {μ ℰ σ : ℝ} (hσ : σ ≠ 2 * ℰ) :
    Function.IsFixedPt (mirrorMap μ ℰ) σ ↔ σ ^ 2 - 2 * ℰ * σ + μ = 0 := by
  rw [Function.IsFixedPt, mirrorMap_def, div_eq_iff (sub_ne_zero.mpr hσ.symm)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- When $\mu > 0$ and $\Delta = \mathcal{E}^2 - \mu \ge 0$, $\mathcal{E}$ is nonzero. -/
theorem energy_ne_zero_of_discriminant_nonneg {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) : ℰ ≠ 0 := by
  intro h0
  rw [mirrorDiscriminant_def, h0] at hΔ
  norm_num at hΔ; linarith

/-- When $\mu > 0$ and $\Delta \ge 0$, $\sigma$ is a fixed point of `mirrorMap μ ℰ` (for all
$\sigma \in \mathbb{R}$) if and only if $\sigma^2 - 2 \mathcal{E} \sigma + \mu = 0$. -/
theorem isFixedPt_mirrorMap_iff {μ ℰ σ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    Function.IsFixedPt (mirrorMap μ ℰ) σ ↔ σ ^ 2 - 2 * ℰ * σ + μ = 0 := by
  by_cases hσ : σ = 2 * ℰ
  · subst hσ
    have hℰ : ℰ ≠ 0 := energy_ne_zero_of_discriminant_nonneg hμ hΔ
    refine iff_of_false ?_ ?_
    · rw [Function.IsFixedPt, mirrorMap_def, sub_self, div_zero]
      exact (mul_ne_zero two_ne_zero hℰ).symm
    · rw [show (2 * ℰ) ^ 2 - 2 * ℰ * (2 * ℰ) + μ = μ by ring]; exact hμ.ne'
  · exact isFixedPt_mirrorMap_iff_of_ne hσ

/-- When $\Delta < 0$, $\sigma^2 - 2 \mathcal{E} \sigma + \mu > 0$ for all $\sigma \in \mathbb{R}$.
-/
theorem quadratic_pos_of_discriminant_neg {μ ℰ σ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    0 < σ ^ 2 - 2 * ℰ * σ + μ := by
  rw [← sub_sq_sub_mirrorDiscriminant]; linarith [sq_nonneg (σ - ℰ)]

/-- When $\Delta < 0$, `mirrorMap μ ℰ` has no real fixed points away from $\sigma = 2 \mathcal{E}$.
-/
theorem not_isFixedPt_mirrorMap_of_discriminant_neg {μ ℰ σ : ℝ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) (hσ : σ ≠ 2 * ℰ) :
    ¬ Function.IsFixedPt (mirrorMap μ ℰ) σ := by
  rw [isFixedPt_mirrorMap_iff_of_ne hσ]; exact (quadratic_pos_of_discriminant_neg hΔ).ne'

/-- Attracting fixed point $\sigma_{\mathrm{at}}$ of the mirror map for $\Delta \ge 0$, equal to
$\mathcal{E} - \sqrt{\Delta}$ when $\mathcal{E} \ge 0$ and $\mathcal{E} + \sqrt{\Delta}$ when
$\mathcal{E} < 0$. -/
noncomputable def mirrorAttractingPt (μ ℰ : ℝ) : ℝ :=
  if 0 ≤ ℰ then ℰ - √(mirrorDiscriminant μ ℰ) else ℰ + √(mirrorDiscriminant μ ℰ)

/-- Repelling fixed point $\sigma_{\mathrm{re}}$ of the mirror map for $\Delta \ge 0$, equal to
$\mathcal{E} + \sqrt{\Delta}$ when $\mathcal{E} \ge 0$ and $\mathcal{E} - \sqrt{\Delta}$ when
$\mathcal{E} < 0$. -/
noncomputable def mirrorRepellingPt (μ ℰ : ℝ) : ℝ :=
  if 0 ≤ ℰ then ℰ + √(mirrorDiscriminant μ ℰ) else ℰ - √(mirrorDiscriminant μ ℰ)

theorem mirrorAttractingPt_def (μ ℰ : ℝ) :
    mirrorAttractingPt μ ℰ =
      if 0 ≤ ℰ then ℰ - √(mirrorDiscriminant μ ℰ) else ℰ + √(mirrorDiscriminant μ ℰ) := rfl

theorem mirrorRepellingPt_def (μ ℰ : ℝ) :
    mirrorRepellingPt μ ℰ =
      if 0 ≤ ℰ then ℰ + √(mirrorDiscriminant μ ℰ) else ℰ - √(mirrorDiscriminant μ ℰ) := rfl

/-- Evaluation of `mirrorAttractingPt` when $\mathcal{E} \ge 0$. -/
theorem mirrorAttractingPt_of_nonneg {μ ℰ : ℝ} (hℰ : 0 ≤ ℰ) :
    mirrorAttractingPt μ ℰ = ℰ - √(mirrorDiscriminant μ ℰ) := by simp [mirrorAttractingPt_def, hℰ]

/-- Evaluation of `mirrorAttractingPt` when $\mathcal{E} > 0$. -/
theorem mirrorAttractingPt_of_pos {μ ℰ : ℝ} (hℰ : 0 < ℰ) :
    mirrorAttractingPt μ ℰ = ℰ - √(mirrorDiscriminant μ ℰ) := mirrorAttractingPt_of_nonneg hℰ.le

/-- Evaluation of `mirrorAttractingPt` when $\mathcal{E} < 0$. -/
theorem mirrorAttractingPt_of_neg {μ ℰ : ℝ} (hℰ : ℰ < 0) :
    mirrorAttractingPt μ ℰ = ℰ + √(mirrorDiscriminant μ ℰ) := by
  simp [mirrorAttractingPt_def, not_le.mpr hℰ]

/-- Evaluation of `mirrorRepellingPt` when $\mathcal{E} \ge 0$. -/
theorem mirrorRepellingPt_of_nonneg {μ ℰ : ℝ} (hℰ : 0 ≤ ℰ) :
    mirrorRepellingPt μ ℰ = ℰ + √(mirrorDiscriminant μ ℰ) := by simp [mirrorRepellingPt_def, hℰ]

/-- Evaluation of `mirrorRepellingPt` when $\mathcal{E} > 0$. -/
theorem mirrorRepellingPt_of_pos {μ ℰ : ℝ} (hℰ : 0 < ℰ) :
    mirrorRepellingPt μ ℰ = ℰ + √(mirrorDiscriminant μ ℰ) := mirrorRepellingPt_of_nonneg hℰ.le

/-- Evaluation of `mirrorRepellingPt` when $\mathcal{E} < 0$. -/
theorem mirrorRepellingPt_of_neg {μ ℰ : ℝ} (hℰ : ℰ < 0) :
    mirrorRepellingPt μ ℰ = ℰ - √(mirrorDiscriminant μ ℰ) := by
  simp [mirrorRepellingPt_def, not_le.mpr hℰ]

/-- When $\Delta = 0$, `mirrorAttractingPt μ ℰ` coincides with $\mathcal{E}$. -/
theorem mirrorAttractingPt_of_discriminant_eq_zero {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ = 0) :
    mirrorAttractingPt μ ℰ = ℰ := by
  rw [mirrorAttractingPt_def, hΔ, Real.sqrt_zero, sub_zero, add_zero, ite_self]

/-- When $\Delta = 0$, `mirrorRepellingPt μ ℰ` coincides with $\mathcal{E}$. -/
theorem mirrorRepellingPt_of_discriminant_eq_zero {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ = 0) :
    mirrorRepellingPt μ ℰ = ℰ := by
  rw [mirrorRepellingPt_def, hΔ, Real.sqrt_zero, add_zero, sub_zero, ite_self]

/-- Vieta sum identity $\sigma_{\mathrm{at}} + \sigma_{\mathrm{re}} = 2 \mathcal{E}$. -/
theorem mirrorAttractingPt_add_mirrorRepellingPt (μ ℰ : ℝ) :
    mirrorAttractingPt μ ℰ + mirrorRepellingPt μ ℰ = 2 * ℰ := by
  rw [mirrorAttractingPt_def, mirrorRepellingPt_def]; split_ifs <;> ring

/-- Vieta product identity $\sigma_{\mathrm{at}} \sigma_{\mathrm{re}} = \mu$ for $\Delta \ge 0$. -/
theorem mirrorAttractingPt_mul_mirrorRepellingPt {μ ℰ : ℝ} (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    mirrorAttractingPt μ ℰ * mirrorRepellingPt μ ℰ = μ := by
  have hsq : √(mirrorDiscriminant μ ℰ) ^ 2 = ℰ ^ 2 - μ :=
    (Real.sq_sqrt hΔ).trans (mirrorDiscriminant_def μ ℰ)
  rw [mirrorAttractingPt_def, mirrorRepellingPt_def]; split_ifs <;> linear_combination -hsq

/-- Factorization $(\sigma - \mathcal{E})^2 - \Delta = (\sigma - \sigma_{\mathrm{at}})
(\sigma - \sigma_{\mathrm{re}})$ for $\Delta \ge 0$. -/
theorem sub_sq_sub_mirrorDiscriminant_eq_mul {μ ℰ : ℝ} (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) (σ : ℝ) :
    (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ =
      (σ - mirrorAttractingPt μ ℰ) * (σ - mirrorRepellingPt μ ℰ) := by
  rw [sub_sq_sub_mirrorDiscriminant]
  linear_combination σ * mirrorAttractingPt_add_mirrorRepellingPt μ ℰ -
    mirrorAttractingPt_mul_mirrorRepellingPt hΔ

/-- For $\mu > 0$ and $\Delta \ge 0$, `mirrorAttractingPt μ ℰ` is nonzero. -/
theorem mirrorAttractingPt_ne_zero {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    mirrorAttractingPt μ ℰ ≠ 0 :=
  left_ne_zero_of_mul ((mirrorAttractingPt_mul_mirrorRepellingPt hΔ).symm ▸ hμ.ne')

/-- For $\mu > 0$ and $\Delta \ge 0$, `mirrorRepellingPt μ ℰ` is nonzero. -/
theorem mirrorRepellingPt_ne_zero {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    mirrorRepellingPt μ ℰ ≠ 0 :=
  right_ne_zero_of_mul ((mirrorAttractingPt_mul_mirrorRepellingPt hΔ).symm ▸ hμ.ne')

/-- For $\mu > 0$ and $\Delta \ge 0$, `mirrorAttractingPt μ ℰ` avoids the pole $2 \mathcal{E}$. -/
theorem mirrorAttractingPt_ne_two_mul {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    mirrorAttractingPt μ ℰ ≠ 2 * ℰ := fun heq ↦
  mirrorRepellingPt_ne_zero hμ hΔ (by linarith [mirrorAttractingPt_add_mirrorRepellingPt μ ℰ])

/-- For $\mu > 0$ and $\Delta \ge 0$, `mirrorRepellingPt μ ℰ` avoids the pole $2 \mathcal{E}$. -/
theorem mirrorRepellingPt_ne_two_mul {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    mirrorRepellingPt μ ℰ ≠ 2 * ℰ := fun heq ↦
  mirrorAttractingPt_ne_zero hμ hΔ (by linarith [mirrorAttractingPt_add_mirrorRepellingPt μ ℰ])

/-- For $\mu > 0$ and $\Delta \ge 0$, `mirrorAttractingPt μ ℰ` is a fixed point of
`mirrorMap μ ℰ`. -/
theorem isFixedPt_mirrorAttractingPt {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    Function.IsFixedPt (mirrorMap μ ℰ) (mirrorAttractingPt μ ℰ) := by
  rw [isFixedPt_mirrorMap_iff hμ hΔ, ← sub_sq_sub_mirrorDiscriminant,
    sub_sq_sub_mirrorDiscriminant_eq_mul hΔ, sub_self, zero_mul]

/-- For $\mu > 0$ and $\Delta \ge 0$, `mirrorRepellingPt μ ℰ` is a fixed point of
`mirrorMap μ ℰ`. -/
theorem isFixedPt_mirrorRepellingPt {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    Function.IsFixedPt (mirrorMap μ ℰ) (mirrorRepellingPt μ ℰ) := by
  rw [isFixedPt_mirrorMap_iff hμ hΔ, ← sub_sq_sub_mirrorDiscriminant,
    sub_sq_sub_mirrorDiscriminant_eq_mul hΔ, sub_self, mul_zero]

/-- For $\mu > 0$ and $\Delta \ge 0$, the derivative of `mirrorMap μ ℰ` at $\sigma_{\mathrm{at}}$
equals $\sigma_{\mathrm{at}} / \sigma_{\mathrm{re}}$. -/
theorem deriv_mirrorMap_mirrorAttractingPt {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    deriv (mirrorMap μ ℰ) (mirrorAttractingPt μ ℰ) =
      mirrorAttractingPt μ ℰ / mirrorRepellingPt μ ℰ := by
  have hsub : 2 * ℰ - mirrorAttractingPt μ ℰ = mirrorRepellingPt μ ℰ := by
    linarith [mirrorAttractingPt_add_mirrorRepellingPt μ ℰ]
  calc
    deriv (mirrorMap μ ℰ) (mirrorAttractingPt μ ℰ) = μ / (2 * ℰ - mirrorAttractingPt μ ℰ) ^ 2 :=
      deriv_mirrorMap (mirrorAttractingPt_ne_two_mul hμ hΔ)
    _ = (mirrorAttractingPt μ ℰ * mirrorRepellingPt μ ℰ) / mirrorRepellingPt μ ℰ ^ 2 := by
      rw [hsub, mirrorAttractingPt_mul_mirrorRepellingPt hΔ]
    _ = mirrorAttractingPt μ ℰ / mirrorRepellingPt μ ℰ := by
      rw [sq, mul_div_mul_right _ _ (mirrorRepellingPt_ne_zero hμ hΔ)]

/-- For $\mu > 0$ and $\Delta \ge 0$, the derivative of `mirrorMap μ ℰ` at $\sigma_{\mathrm{re}}$
equals $\sigma_{\mathrm{re}} / \sigma_{\mathrm{at}}$. -/
theorem deriv_mirrorMap_mirrorRepellingPt {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) :
    deriv (mirrorMap μ ℰ) (mirrorRepellingPt μ ℰ) =
      mirrorRepellingPt μ ℰ / mirrorAttractingPt μ ℰ := by
  have hsub : 2 * ℰ - mirrorRepellingPt μ ℰ = mirrorAttractingPt μ ℰ := by
    linarith [mirrorAttractingPt_add_mirrorRepellingPt μ ℰ]
  calc
    deriv (mirrorMap μ ℰ) (mirrorRepellingPt μ ℰ) = μ / (2 * ℰ - mirrorRepellingPt μ ℰ) ^ 2 :=
      deriv_mirrorMap (mirrorRepellingPt_ne_two_mul hμ hΔ)
    _ = (mirrorRepellingPt μ ℰ * mirrorAttractingPt μ ℰ) / mirrorAttractingPt μ ℰ ^ 2 := by
      rw [hsub, mul_comm (mirrorRepellingPt μ ℰ), mirrorAttractingPt_mul_mirrorRepellingPt hΔ]
    _ = mirrorRepellingPt μ ℰ / mirrorAttractingPt μ ℰ := by
      rw [sq, mul_div_mul_right _ _ (mirrorAttractingPt_ne_zero hμ hΔ)]

/-- When $\Delta > 0$, $\sigma_{\mathrm{at}} \neq \sigma_{\mathrm{re}}$. -/
theorem mirrorAttractingPt_ne_mirrorRepellingPt {μ ℰ : ℝ} (hΔ : 0 < mirrorDiscriminant μ ℰ) :
    mirrorAttractingPt μ ℰ ≠ mirrorRepellingPt μ ℰ := by
  have hpos : 0 < √(mirrorDiscriminant μ ℰ) := Real.sqrt_pos.mpr hΔ
  rw [mirrorAttractingPt_def, mirrorRepellingPt_def]; split_ifs <;> intro h <;> linarith

private lemma ratio_bounds {μ ℰ : ℝ} (hμ : 0 < μ) (hΔ : 0 < mirrorDiscriminant μ ℰ) :
    0 < mirrorAttractingPt μ ℰ / mirrorRepellingPt μ ℰ ∧
      mirrorAttractingPt μ ℰ / mirrorRepellingPt μ ℰ < 1 := by
  have hsq_lt : mirrorDiscriminant μ ℰ < ℰ ^ 2 := by rw [mirrorDiscriminant_def]; linarith
  have hsqrt_pos : 0 < √(mirrorDiscriminant μ ℰ) := Real.sqrt_pos.mpr hΔ
  have hsqrt_lt : √(mirrorDiscriminant μ ℰ) < |ℰ| :=
    Real.sqrt_sq_eq_abs ℰ ▸ Real.sqrt_lt_sqrt hΔ.le hsq_lt
  by_cases hℰ : 0 ≤ ℰ
  · rw [mirrorAttractingPt_of_nonneg hℰ, mirrorRepellingPt_of_nonneg hℰ]
    rw [abs_of_nonneg hℰ] at hsqrt_lt
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have hℰ_neg : ℰ < 0 := not_le.mp hℰ
    rw [mirrorAttractingPt_of_neg hℰ_neg, mirrorRepellingPt_of_neg hℰ_neg]
    rw [abs_of_neg hℰ_neg] at hsqrt_lt
    exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
      (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩

/-- When $\mu > 0$ and $\Delta > 0$, $0 < \sigma_{\mathrm{at}} / \sigma_{\mathrm{re}}$. -/
theorem mirrorAttractingPt_div_mirrorRepellingPt_pos {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < mirrorDiscriminant μ ℰ) :
    0 < mirrorAttractingPt μ ℰ / mirrorRepellingPt μ ℰ :=
  (ratio_bounds hμ hΔ).1

/-- When $\mu > 0$ and $\Delta > 0$, $\sigma_{\mathrm{at}} / \sigma_{\mathrm{re}} < 1$. -/
theorem mirrorAttractingPt_div_mirrorRepellingPt_lt_one {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < mirrorDiscriminant μ ℰ) :
    mirrorAttractingPt μ ℰ / mirrorRepellingPt μ ℰ < 1 :=
  (ratio_bounds hμ hΔ).2

/-- When $\mu > 0$ and $\Delta > 0$, `mirrorAttractingPt μ ℰ` is an attracting fixed point of
`mirrorMap μ ℰ`. -/
theorem isAttractingFixedPt_mirrorAttractingPt {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < mirrorDiscriminant μ ℰ) :
    IsAttractingFixedPt (mirrorMap μ ℰ) (mirrorAttractingPt μ ℰ) := by
  obtain ⟨hpos, hlt⟩ := ratio_bounds hμ hΔ
  rw [isAttractingFixedPt_iff]
  refine ⟨isFixedPt_mirrorAttractingPt hμ hΔ.le,
    differentiableAt_mirrorMap (mirrorAttractingPt_ne_two_mul hμ hΔ.le), ?_⟩
  rwa [deriv_mirrorMap_mirrorAttractingPt hμ hΔ.le, Real.norm_eq_abs, abs_of_pos hpos]

/-- When $\mu > 0$ and $\Delta > 0$, `mirrorRepellingPt μ ℰ` is a repelling fixed point of
`mirrorMap μ ℰ`. -/
theorem isRepellingFixedPt_mirrorRepellingPt {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < mirrorDiscriminant μ ℰ) :
    IsRepellingFixedPt (mirrorMap μ ℰ) (mirrorRepellingPt μ ℰ) := by
  obtain ⟨hpos, hlt⟩ := ratio_bounds hμ hΔ
  have hgt : 1 < mirrorRepellingPt μ ℰ / mirrorAttractingPt μ ℰ := by
    simpa only [inv_div] using one_lt_inv_iff₀.mpr ⟨hpos, hlt⟩
  rw [isRepellingFixedPt_iff]
  refine ⟨isFixedPt_mirrorRepellingPt hμ hΔ.le,
    differentiableAt_mirrorMap (mirrorRepellingPt_ne_two_mul hμ hΔ.le), ?_⟩
  rwa [deriv_mirrorMap_mirrorRepellingPt hμ hΔ.le, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hgt)]

/-- When $\mu > 0$ and $\Delta = 0$, `deriv (mirrorMap μ ℰ) ℰ = 1`. -/
theorem deriv_mirrorMap_of_discriminant_eq_zero {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) :
    deriv (mirrorMap μ ℰ) ℰ = 1 := by
  have hd := deriv_mirrorMap_mirrorAttractingPt hμ hΔ.symm.le
  rwa [mirrorAttractingPt_of_discriminant_eq_zero hΔ,
    mirrorRepellingPt_of_discriminant_eq_zero hΔ,
    div_self (energy_ne_zero_of_discriminant_nonneg hμ hΔ.symm.le)] at hd

/-- When $\mu > 0$ and $\Delta = 0$, $\mathcal{E}$ is an indifferent fixed point of `mirrorMap μ ℰ`.
-/
theorem isIndifferentFixedPt_mirrorMap_of_discriminant_eq_zero {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) :
    IsIndifferentFixedPt (mirrorMap μ ℰ) ℰ := by
  have hfix := isFixedPt_mirrorAttractingPt hμ hΔ.symm.le
  have hne2 := mirrorAttractingPt_ne_two_mul hμ hΔ.symm.le
  rw [mirrorAttractingPt_of_discriminant_eq_zero hΔ] at hfix hne2
  rw [isIndifferentFixedPt_iff]
  refine ⟨hfix, differentiableAt_mirrorMap hne2, ?_⟩
  rw [deriv_mirrorMap_of_discriminant_eq_zero hμ hΔ, norm_one]

/-- When $\mu > 0$ and $\Delta = 0$, $\mathcal{E}$ is a parabolic fixed point of `mirrorMap μ ℰ`. -/
theorem isParabolicFixedPt_mirrorMap_of_discriminant_eq_zero {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) :
    IsParabolicFixedPt (mirrorMap μ ℰ) ℰ := by
  have hind := isIndifferentFixedPt_mirrorMap_of_discriminant_eq_zero hμ hΔ
  rw [isIndifferentFixedPt_iff] at hind
  rw [isParabolicFixedPt_iff]
  exact ⟨hind.1, hind.2.1, 1, Nat.one_pos,
    by rw [deriv_mirrorMap_of_discriminant_eq_zero hμ hΔ, pow_one]⟩

/-- When $\mu > 0$ and $\Delta = 0$, $\mathcal{E}$ is not an attracting fixed point of
`mirrorMap μ ℰ`. -/
theorem not_isAttractingFixedPt_mirrorMap_of_discriminant_eq_zero {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) :
    ¬ IsAttractingFixedPt (mirrorMap μ ℰ) ℰ := by
  rw [isAttractingFixedPt_iff, deriv_mirrorMap_of_discriminant_eq_zero hμ hΔ, norm_one]
  exact fun h ↦ lt_irrefl 1 h.2.2

/-- When $\mu > 0$ and $\Delta = 0$, $\mathcal{E}$ is not a repelling fixed point of
`mirrorMap μ ℰ`. -/
theorem not_isRepellingFixedPt_mirrorMap_of_discriminant_eq_zero {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) :
    ¬ IsRepellingFixedPt (mirrorMap μ ℰ) ℰ := by
  rw [isRepellingFixedPt_iff, deriv_mirrorMap_of_discriminant_eq_zero hμ hΔ, norm_one]
  exact fun h ↦ lt_irrefl 1 h.2.2

/-! ### Möbius and parabolic conjugacies over fields, $\mathbb{R}$, and $\mathbb{C}$ -/

section FieldMobius

variable {K : Type*} [Field K]

/-- Möbius coordinate chart $h_{a, b}(\sigma) = (\sigma - a) / (b - \sigma)$ over a field $K$. -/
noncomputable def mirrorMobius (a b σ : K) : K := (σ - a) / (b - σ)

/-- Inverse Möbius chart $h_{a, b}^{-1}(z) = (a + z b) / (1 + z)$ over a field $K$. -/
noncomputable def mirrorMobiusInv (a b z : K) : K := (a + z * b) / (1 + z)

theorem mirrorMobius_def (a b σ : K) : mirrorMobius a b σ = (σ - a) / (b - σ) := rfl
theorem mirrorMobiusInv_def (a b z : K) : mirrorMobiusInv a b z = (a + z * b) / (1 + z) := rfl

@[simp, grind =]
theorem mirrorMobius_self_left (a b : K) : mirrorMobius a b a = 0 := by
  rw [mirrorMobius_def, sub_self, zero_div]

@[simp, grind =]
theorem mirrorMobiusInv_zero (a b : K) : mirrorMobiusInv a b 0 = a := by
  rw [mirrorMobiusInv_def, zero_mul, add_zero, add_zero, div_one]

/-- When $a \neq b$ and $2 \neq 0$ in $K$, `mirrorMobius a b` sends $(a + b) / 2$ to $1$. -/
theorem mirrorMobius_midpoint {a b : K} (hab : a ≠ b) (h2 : (2 : K) ≠ 0) :
    mirrorMobius a b ((a + b) / 2) = 1 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [mirrorMobius_def, show (a + b) / 2 - a = (b - a) / 2 by field_simp; ring,
    show b - (a + b) / 2 = (b - a) / 2 by field_simp; ring, div_self (div_ne_zero hba h2)]

/-- When $a \neq b$ and $\sigma \neq b$, `mirrorMobius a b σ` avoids $-1$. -/
theorem mirrorMobius_ne_neg_one {a b σ : K} (hab : a ≠ b) (hσ : σ ≠ b) :
    mirrorMobius a b σ ≠ -1 := by
  rw [mirrorMobius_def]
  intro h
  have heq : σ - a = -1 * (b - σ) := (div_eq_iff (sub_ne_zero.mpr hσ.symm)).mp h
  exact hab (by linear_combination -heq)

/-- When $a \neq b$ and $\sigma \neq b$, `mirrorMobiusInv a b` is a left inverse to
`mirrorMobius a b`. -/
theorem mirrorMobiusInv_mirrorMobius {a b σ : K} (hab : a ≠ b) (hσ : σ ≠ b) :
    mirrorMobiusInv a b (mirrorMobius a b σ) = σ := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hbs : b - σ ≠ 0 := sub_ne_zero.mpr hσ.symm
  rw [mirrorMobiusInv_def, mirrorMobius_def,
    show 1 + (σ - a) / (b - σ) = (b - a) / (b - σ) by field_simp; ring,
    show a + (σ - a) / (b - σ) * b = σ * (b - a) / (b - σ) by field_simp; ring,
    div_div_div_cancel_right₀ hbs, mul_div_cancel_right₀ _ hba]

/-- When $a \neq b$ and $z \neq -1$, `mirrorMobiusInv a b z` avoids $b$. -/
theorem mirrorMobiusInv_ne_right {a b z : K} (hab : a ≠ b) (hz : z ≠ -1) :
    mirrorMobiusInv a b z ≠ b := by
  have h1z : 1 + z ≠ 0 := fun h ↦ hz (by linear_combination h)
  rw [mirrorMobiusInv_def]
  intro h
  have heq : a + z * b = b * (1 + z) := (div_eq_iff h1z).mp h
  exact hab (by linear_combination heq)

/-- When $a \neq b$ and $z \neq -1$, `mirrorMobius a b` is a right inverse to
`mirrorMobiusInv a b`. -/
theorem mirrorMobius_mirrorMobiusInv {a b z : K} (hab : a ≠ b) (hz : z ≠ -1) :
    mirrorMobius a b (mirrorMobiusInv a b z) = z := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have h1z : 1 + z ≠ 0 := fun h ↦ hz (by linear_combination h)
  rw [mirrorMobius_def, mirrorMobiusInv_def,
    show (a + z * b) / (1 + z) - a = z * (b - a) / (1 + z) by field_simp; ring,
    show b - (a + z * b) / (1 + z) = (b - a) / (1 + z) by field_simp; ring,
    div_div_div_cancel_right₀ h1z, mul_div_cancel_right₀ _ hba]

/-- Under Vieta relations $a + b = 2 \mathcal{E}$ and $a b = \mu$ with $b \neq 0$, if
$\sigma \neq 2 \mathcal{E}$ and $\sigma \neq b$, then $\mu / (2 \mathcal{E} - \sigma) \neq b$. -/
theorem div_ne_right_of_vieta {a b μ ℰ σ : K}
    (hsum : a + b = 2 * ℰ) (hprod : a * b = μ) (hb : b ≠ 0) (hσ : σ ≠ 2 * ℰ) (hσb : σ ≠ b) :
    μ / (2 * ℰ - σ) ≠ b := by
  intro heq
  have hmul : μ = b * (2 * ℰ - σ) := (div_eq_iff (sub_ne_zero.mpr hσ.symm)).mp heq
  have hzero : b * (σ - b) = 0 := by linear_combination hmul - b * hsum + hprod
  exact hσb (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hb))

/-- Möbius linearization identity over a field $K$: when $a + b = 2 \mathcal{E}$, $a b = \mu$, and
$\sigma \neq 2 \mathcal{E}$, `mirrorMobius a b` conjugates $\sigma \mapsto \mu / (2 \mathcal{E} -
\sigma)$ to multiplication by $a / b$. -/
theorem mirrorMobius_div_eq {a b μ ℰ σ : K}
    (hsum : a + b = 2 * ℰ) (hprod : a * b = μ) (hσ : σ ≠ 2 * ℰ) :
    mirrorMobius a b (μ / (2 * ℰ - σ)) = (a / b) * mirrorMobius a b σ := by
  have hd : 2 * ℰ - σ ≠ 0 := sub_ne_zero.mpr hσ.symm
  have hnum : μ / (2 * ℰ - σ) - a = a * (σ - a) / (2 * ℰ - σ) := by
    field_simp; linear_combination -hprod + a * hsum
  have hden : b - μ / (2 * ℰ - σ) = b * (b - σ) / (2 * ℰ - σ) := by
    field_simp; linear_combination hprod - b * hsum
  rw [mirrorMobius_def, mirrorMobius_def, hnum, hden, div_div_div_cancel_right₀ hd,
    mul_div_mul_comm]

end FieldMobius

/-- Real Möbius conjugacy for $\Delta \ge 0$ away from the pole $\sigma = 2 \mathcal{E}$. -/
theorem mirrorMobius_mirrorMap {μ ℰ σ : ℝ}
    (hΔ : 0 ≤ mirrorDiscriminant μ ℰ) (hσ : σ ≠ 2 * ℰ) :
    mirrorMobius (mirrorAttractingPt μ ℰ) (mirrorRepellingPt μ ℰ) (mirrorMap μ ℰ σ) =
      (mirrorAttractingPt μ ℰ / mirrorRepellingPt μ ℰ) *
        mirrorMobius (mirrorAttractingPt μ ℰ) (mirrorRepellingPt μ ℰ) σ :=
  mirrorMap_def μ ℰ σ ▸ mirrorMobius_div_eq (mirrorAttractingPt_add_mirrorRepellingPt μ ℰ)
    (mirrorAttractingPt_mul_mirrorRepellingPt hΔ) hσ

/-- Parabolic invariance of $\sigma \neq \mathcal{E}$ for $\mu > 0$ and $\Delta = 0$ away from the
pole $\sigma = 2 \mathcal{E}$. -/
theorem mirrorMap_ne_energy_of_discriminant_eq_zero {μ ℰ σ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) (hσ : σ ≠ ℰ) (hσ2 : σ ≠ 2 * ℰ) :
    mirrorMap μ ℰ σ ≠ ℰ := by
  have hℰ : ℰ ≠ 0 := energy_ne_zero_of_discriminant_nonneg hμ hΔ.symm.le
  have hμ_eq : ℰ * ℰ = μ := by rw [mirrorDiscriminant_def] at hΔ; linarith
  rw [mirrorMap_def]
  exact div_ne_right_of_vieta (by ring) hμ_eq hℰ hσ2 hσ

/-- Parabolic reciprocal conjugacy for $\mu > 0$ and $\Delta = 0$: if $\sigma \neq \mathcal{E}$ and
$\sigma \neq 2 \mathcal{E}$, then
$1 / (\mathrm{mirrorMap}(\mu, \mathcal{E}, \sigma) - \mathcal{E}) =
1 / (\sigma - \mathcal{E}) - 1 / \mathcal{E}$. -/
theorem mirrorMap_parabolic_inv_sub {μ ℰ σ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) (hσ : σ ≠ ℰ) (hσ2 : σ ≠ 2 * ℰ) :
    1 / (mirrorMap μ ℰ σ - ℰ) = 1 / (σ - ℰ) - 1 / ℰ := by
  have hℰ : ℰ ≠ 0 := energy_ne_zero_of_discriminant_nonneg hμ hΔ.symm.le
  have hsub : σ - ℰ ≠ 0 := sub_ne_zero.mpr hσ
  have hd : 2 * ℰ - σ ≠ 0 := sub_ne_zero.mpr hσ2.symm
  have hμ_eq : μ = ℰ ^ 2 := by rw [mirrorDiscriminant_def] at hΔ; linarith
  have hdiff : mirrorMap μ ℰ σ - ℰ = ℰ * (σ - ℰ) / (2 * ℰ - σ) := by
    rw [mirrorMap_def, hμ_eq, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  rw [hdiff, one_div_div]
  field_simp; ring

/-- Normalized parabolic conjugacy for $\mu > 0$ and $\Delta = 0$: if $\sigma \neq \mathcal{E}$ and
$\sigma \neq 2 \mathcal{E}$, then
$\mathcal{E} / (\mathrm{mirrorMap}(\mu, \mathcal{E}, \sigma) - \mathcal{E}) =
\mathcal{E} / (\sigma - \mathcal{E}) - 1$. -/
theorem mirrorMap_parabolic_energy_div_sub {μ ℰ σ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) (hσ : σ ≠ ℰ) (hσ2 : σ ≠ 2 * ℰ) :
    ℰ / (mirrorMap μ ℰ σ - ℰ) = ℰ / (σ - ℰ) - 1 := by
  have hℰ : ℰ ≠ 0 := energy_ne_zero_of_discriminant_nonneg hμ hΔ.symm.le
  calc
    ℰ / (mirrorMap μ ℰ σ - ℰ) = ℰ * (1 / (mirrorMap μ ℰ σ - ℰ)) := div_eq_mul_one_div _ _
    _ = ℰ * (1 / (σ - ℰ) - 1 / ℰ) := by rw [mirrorMap_parabolic_inv_sub hμ hΔ hσ hσ2]
    _ = ℰ / (σ - ℰ) - 1 := by rw [mul_sub, mul_one_div, mul_one_div, div_self hℰ]

/-- Complex fixed point $\sigma_{\mathrm{at}} = \mathcal{E} - i \sqrt{-\Delta}$ for $\Delta < 0$. -/
noncomputable def mirrorComplexAt (μ ℰ : ℝ) : ℂ :=
  (ℰ : ℂ) - Complex.I * (√(-mirrorDiscriminant μ ℰ) : ℂ)

/-- Complex fixed point $\sigma_{\mathrm{re}} = \mathcal{E} + i \sqrt{-\Delta}$ for $\Delta < 0$. -/
noncomputable def mirrorComplexRe (μ ℰ : ℝ) : ℂ :=
  (ℰ : ℂ) + Complex.I * (√(-mirrorDiscriminant μ ℰ) : ℂ)

/-- Complex rotation multiplier $\lambda = \sigma_{\mathrm{at}} / \sigma_{\mathrm{re}}$ for
$\Delta < 0$. -/
noncomputable def mirrorComplexMultiplier (μ ℰ : ℝ) : ℂ :=
  mirrorComplexAt μ ℰ / mirrorComplexRe μ ℰ

theorem mirrorComplexAt_def (μ ℰ : ℝ) :
    mirrorComplexAt μ ℰ = (ℰ : ℂ) - Complex.I * (√(-mirrorDiscriminant μ ℰ) : ℂ) := rfl

theorem mirrorComplexRe_def (μ ℰ : ℝ) :
    mirrorComplexRe μ ℰ = (ℰ : ℂ) + Complex.I * (√(-mirrorDiscriminant μ ℰ) : ℂ) := rfl

theorem mirrorComplexMultiplier_def (μ ℰ : ℝ) :
    mirrorComplexMultiplier μ ℰ = mirrorComplexAt μ ℰ / mirrorComplexRe μ ℰ := rfl

private lemma conj_mirrorComplexRe (μ ℰ : ℝ) :
    starRingEnd ℂ (mirrorComplexRe μ ℰ) = mirrorComplexAt μ ℰ := by
  rw [mirrorComplexRe_def, mirrorComplexAt_def, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, sub_eq_add_neg]

/-- Complex Vieta sum identity $\sigma_{\mathrm{at}} + \sigma_{\mathrm{re}} = 2 \mathcal{E}$. -/
theorem mirrorComplexAt_add_mirrorComplexRe (μ ℰ : ℝ) :
    mirrorComplexAt μ ℰ + mirrorComplexRe μ ℰ = 2 * (ℰ : ℂ) := by
  rw [mirrorComplexAt_def, mirrorComplexRe_def]; ring

/-- Complex Vieta product identity $\sigma_{\mathrm{at}} \sigma_{\mathrm{re}} = \mu$ for
$\Delta < 0$. -/
theorem mirrorComplexAt_mul_mirrorComplexRe {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    mirrorComplexAt μ ℰ * mirrorComplexRe μ ℰ = (μ : ℂ) := by
  have hsq : √(-mirrorDiscriminant μ ℰ) ^ 2 = μ - ℰ ^ 2 := by
    rw [Real.sq_sqrt (neg_nonneg.mpr hΔ.le), mirrorDiscriminant_def]; ring
  calc
    mirrorComplexAt μ ℰ * mirrorComplexRe μ ℰ =
        (ℰ : ℂ) ^ 2 - Complex.I ^ 2 * (√(-mirrorDiscriminant μ ℰ) : ℂ) ^ 2 := by
      rw [mirrorComplexAt_def, mirrorComplexRe_def]; ring
    _ = ((ℰ ^ 2 + √(-mirrorDiscriminant μ ℰ) ^ 2 : ℝ) : ℂ) := by
      rw [Complex.I_sq]; push_cast; ring
    _ = (μ : ℂ) := by rw [hsq]; push_cast; ring

/-- When $\Delta < 0$, $\sigma_{\mathrm{at}} \neq \sigma_{\mathrm{re}}$ in $\mathbb{C}$. -/
theorem mirrorComplexAt_ne_mirrorComplexRe {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    mirrorComplexAt μ ℰ ≠ mirrorComplexRe μ ℰ := by
  have hpos : 0 < √(-mirrorDiscriminant μ ℰ) := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  intro heq
  have him := congrArg Complex.im heq
  simp [mirrorComplexAt_def, mirrorComplexRe_def] at him; linarith

/-- For $\Delta < 0$ and $\sigma \in \mathbb{R}$, $\sigma_{\mathrm{re}} - \sigma \neq 0$ in
$\mathbb{C}$. -/
theorem mirrorComplexRe_sub_ofReal_ne_zero {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) (σ : ℝ) :
    mirrorComplexRe μ ℰ - (σ : ℂ) ≠ 0 := by
  have hpos : 0 < √(-mirrorDiscriminant μ ℰ) := Real.sqrt_pos.mpr (neg_pos.mpr hΔ)
  intro h0
  have him := congrArg Complex.im h0
  simp [mirrorComplexRe_def] at him; linarith

/-- When $\Delta < 0$, `mirrorComplexRe μ ℰ` is nonzero. -/
theorem mirrorComplexRe_ne_zero {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    mirrorComplexRe μ ℰ ≠ 0 := by
  simpa using mirrorComplexRe_sub_ofReal_ne_zero hΔ 0

/-- When $\Delta < 0$, `mirrorComplexMultiplier μ ℰ` has unit complex norm. -/
theorem norm_mirrorComplexMultiplier {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    ‖mirrorComplexMultiplier μ ℰ‖ = 1 := by
  have hre : ‖mirrorComplexRe μ ℰ‖ ≠ 0 := norm_ne_zero_iff.mpr (mirrorComplexRe_ne_zero hΔ)
  rw [mirrorComplexMultiplier_def, ← conj_mirrorComplexRe, norm_div, Complex.norm_conj,
    div_self hre]

/-- When $\Delta < 0$, `mirrorComplexMultiplier μ ℰ` is not equal to $1$. -/
theorem mirrorComplexMultiplier_ne_one {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    mirrorComplexMultiplier μ ℰ ≠ 1 := by
  rw [mirrorComplexMultiplier_def]
  exact fun h ↦ mirrorComplexAt_ne_mirrorComplexRe hΔ
    ((div_eq_one_iff_eq (mirrorComplexRe_ne_zero hΔ)).mp h)

/-- When $\Delta < 0$, `mirrorMobius` maps $\mathbb{R}$ into the complex unit circle. -/
theorem norm_mirrorMobius_ofReal {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) (σ : ℝ) :
    ‖mirrorMobius (mirrorComplexAt μ ℰ) (mirrorComplexRe μ ℰ) (σ : ℂ)‖ = 1 := by
  have hden : ‖mirrorComplexRe μ ℰ - (σ : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mirrorComplexRe_sub_ofReal_ne_zero hΔ σ)
  have hconj :
      (σ : ℂ) - mirrorComplexAt μ ℰ = -(starRingEnd ℂ (mirrorComplexRe μ ℰ - (σ : ℂ))) := by
    rw [map_sub, conj_mirrorComplexRe, Complex.conj_ofReal, neg_sub]
  rw [mirrorMobius_def, hconj, norm_div, norm_neg, Complex.norm_conj, div_self hden]

/-- When $\Delta < 0$, `mirrorMobius` on $\mathbb{R}$ never takes the value $-1$. -/
theorem mirrorMobius_ofReal_ne_neg_one {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) (σ : ℝ) :
    mirrorMobius (mirrorComplexAt μ ℰ) (mirrorComplexRe μ ℰ) (σ : ℂ) ≠ -1 :=
  mirrorMobius_ne_neg_one (mirrorComplexAt_ne_mirrorComplexRe hΔ)
    (fun h ↦ mirrorComplexRe_sub_ofReal_ne_zero hΔ σ (sub_eq_zero.mpr h.symm))

/-- When $\Delta < 0$, `mirrorMobius` sends $\mathcal{E} \in \mathbb{R}$ to $1 \in \mathbb{C}$. -/
theorem mirrorMobius_energy_eq_one {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    mirrorMobius (mirrorComplexAt μ ℰ) (mirrorComplexRe μ ℰ) (ℰ : ℂ) = 1 := by
  have hmid : (mirrorComplexAt μ ℰ + mirrorComplexRe μ ℰ) / 2 = (ℰ : ℂ) := by
    rw [mirrorComplexAt_add_mirrorComplexRe, mul_div_cancel_left₀ _ two_ne_zero]
  rw [← hmid]
  exact mirrorMobius_midpoint (mirrorComplexAt_ne_mirrorComplexRe hΔ) two_ne_zero

/-- Complex rotation conjugacy for $\Delta < 0$ away from the pole $\sigma = 2 \mathcal{E}$. -/
theorem mirrorMobius_mirrorMap_complex {μ ℰ σ : ℝ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) (hσ : σ ≠ 2 * ℰ) :
    mirrorMobius (mirrorComplexAt μ ℰ) (mirrorComplexRe μ ℰ) ((mirrorMap μ ℰ σ : ℝ) : ℂ) =
      mirrorComplexMultiplier μ ℰ *
        mirrorMobius (mirrorComplexAt μ ℰ) (mirrorComplexRe μ ℰ) (σ : ℂ) := by
  have hσC : (σ : ℂ) ≠ 2 * (ℰ : ℂ) := fun h ↦ hσ (by exact_mod_cast h)
  have hcast : ((mirrorMap μ ℰ σ : ℝ) : ℂ) = (μ : ℂ) / (2 * (ℰ : ℂ) - (σ : ℂ)) := by
    rw [mirrorMap_def]; push_cast; rfl
  rw [hcast, mirrorComplexMultiplier_def]
  exact mirrorMobius_div_eq (mirrorComplexAt_add_mirrorComplexRe μ ℰ)
    (mirrorComplexAt_mul_mirrorComplexRe hΔ) hσC

/-! ### Bilateral $\mathbb{Z}$-iterates and existence of regular initial conditions -/

/-- Bilateral $\mathbb{Z}$-indexed iterates of `mirrorMap μ ℰ` (forward for $n \ge 0$) and
`mirrorInvMap μ ℰ` (backward for $n < 0$). -/
noncomputable def mirrorIter (μ ℰ : ℝ) : ℤ → ℝ → ℝ
  | Int.ofNat n, σ => (mirrorMap μ ℰ)^[n] σ
  | Int.negSucc n, σ => (mirrorInvMap μ ℰ)^[n + 1] σ

@[simp, grind =]
theorem mirrorIter_zero (μ ℰ σ : ℝ) : mirrorIter μ ℰ 0 σ = σ := rfl

theorem mirrorIter_ofNat (μ ℰ : ℝ) (n : ℕ) (σ : ℝ) :
    mirrorIter μ ℰ (Int.ofNat n) σ = (mirrorMap μ ℰ)^[n] σ := rfl

@[simp, grind =]
theorem mirrorIter_natCast (μ ℰ : ℝ) (n : ℕ) (σ : ℝ) :
    mirrorIter μ ℰ (n : ℤ) σ = (mirrorMap μ ℰ)^[n] σ := rfl

@[simp, grind =]
theorem mirrorIter_negSucc (μ ℰ : ℝ) (n : ℕ) (σ : ℝ) :
    mirrorIter μ ℰ (Int.negSucc n) σ = (mirrorInvMap μ ℰ)^[n + 1] σ := rfl

/-- An initial condition $\sigma_0 \in \mathbb{R}$ is regular for the bilateral mirror map when all
$\mathbb{Z}$-iterates avoid $0$ and $2 \mathcal{E}$ and $\sigma_0^2 - 2 \mathcal{E} \sigma_0 +
\mu \neq 0$. -/
def IsRegularMirrorInitial (μ ℰ σ₀ : ℝ) : Prop :=
  (∀ n : ℤ, mirrorIter μ ℰ n σ₀ ≠ 0 ∧ mirrorIter μ ℰ n σ₀ ≠ 2 * ℰ) ∧
    σ₀ ^ 2 - 2 * ℰ * σ₀ + μ ≠ 0

theorem isRegularMirrorInitial_def (μ ℰ σ₀ : ℝ) :
    IsRegularMirrorInitial μ ℰ σ₀ =
      ((∀ n : ℤ, mirrorIter μ ℰ n σ₀ ≠ 0 ∧ mirrorIter μ ℰ n σ₀ ≠ 2 * ℰ) ∧
        σ₀ ^ 2 - 2 * ℰ * σ₀ + μ ≠ 0) := rfl

@[simp, grind =]
theorem isRegularMirrorInitial_iff {μ ℰ σ₀ : ℝ} :
    IsRegularMirrorInitial μ ℰ σ₀ ↔
      (∀ n : ℤ, mirrorIter μ ℰ n σ₀ ≠ 0 ∧ mirrorIter μ ℰ n σ₀ ≠ 2 * ℰ) ∧
        σ₀ ^ 2 - 2 * ℰ * σ₀ + μ ≠ 0 := Iff.rfl

/-- Along any regular bilateral orbit with $\mu > 0$, forward stepping satisfies
$\sigma_{n + 1} = \mathrm{mirrorMap}(\mu, \mathcal{E}, \sigma_n)$ for all $n \in \mathbb{Z}$. -/
theorem mirrorIter_add_one {μ ℰ σ₀ : ℝ}
    (hμ : 0 < μ) (hreg : IsRegularMirrorInitial μ ℰ σ₀) (n : ℤ) :
    mirrorIter μ ℰ (n + 1) σ₀ = mirrorMap μ ℰ (mirrorIter μ ℰ n σ₀) := by
  cases n with
  | ofNat k =>
    change mirrorIter μ ℰ ((k + 1 : ℕ) : ℤ) σ₀ = mirrorMap μ ℰ ((mirrorMap μ ℰ)^[k] σ₀)
    rw [mirrorIter_natCast, Function.iterate_succ_apply']
  | negSucc k =>
    cases k with
    | zero =>
      have h0 : σ₀ ≠ 0 := (hreg.1 0).1
      exact ((mirrorMap_mirrorInvMap hμ h0).2).symm
    | succ m =>
      have hne0 : (mirrorInvMap μ ℰ)^[m + 1] σ₀ ≠ 0 := (hreg.1 (Int.negSucc m)).1
      calc
        mirrorIter μ ℰ (Int.negSucc (m + 1) + 1) σ₀ = (mirrorInvMap μ ℰ)^[m + 1] σ₀ := rfl
        _ = mirrorMap μ ℰ (mirrorInvMap μ ℰ ((mirrorInvMap μ ℰ)^[m + 1] σ₀)) :=
          ((mirrorMap_mirrorInvMap hμ hne0).2).symm
        _ = mirrorMap μ ℰ (mirrorIter μ ℰ (Int.negSucc (m + 1)) σ₀) := by
          rw [mirrorIter_negSucc, ← Function.iterate_succ_apply' (mirrorInvMap μ ℰ) (m + 1)]

/-- Along any regular bilateral orbit with $\mu > 0$, backward stepping satisfies
$\sigma_{n - 1} = \mathrm{mirrorInvMap}(\mu, \mathcal{E}, \sigma_n)$ for all $n \in \mathbb{Z}$. -/
theorem mirrorIter_sub_one {μ ℰ σ₀ : ℝ}
    (hμ : 0 < μ) (hreg : IsRegularMirrorInitial μ ℰ σ₀) (n : ℤ) :
    mirrorIter μ ℰ (n - 1) σ₀ = mirrorInvMap μ ℰ (mirrorIter μ ℰ n σ₀) := by
  have hstep := mirrorIter_add_one hμ hreg (n - 1)
  rw [sub_add_cancel] at hstep
  rw [hstep, (mirrorInvMap_mirrorMap hμ (hreg.1 (n - 1)).2).2]

/-- Along any regular bilateral orbit with $\mu > 0$, every iterate $\sigma_n$ avoids roots of
$\sigma^2 - 2 \mathcal{E} \sigma + \mu = 0$. -/
theorem mirrorIter_quadratic_ne_zero {μ ℰ σ₀ : ℝ}
    (hμ : 0 < μ) (hreg : IsRegularMirrorInitial μ ℰ σ₀) (n : ℤ) :
    (mirrorIter μ ℰ n σ₀) ^ 2 - 2 * ℰ * (mirrorIter μ ℰ n σ₀) + μ ≠ 0 := by
  cases n with
  | ofNat k =>
    induction k with
    | zero => exact hreg.2
    | succ k ih =>
      have hstep := mirrorIter_add_one hμ hreg (k : ℤ)
      have hidx : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      rw [Int.ofNat_eq_natCast, hidx, hstep]
      exact mt (mirrorMap_quadratic_eq_zero_iff hμ (hreg.1 (k : ℤ)).2).mp ih
  | negSucc k =>
    induction k with
    | zero =>
      have hstep := mirrorIter_sub_one hμ hreg 0
      have hidx : Int.negSucc 0 = (0 : ℤ) - 1 := rfl
      rw [hidx, hstep]
      exact mt (mirrorInvMap_quadratic_eq_zero_iff hμ (hreg.1 0).1).mp hreg.2
    | succ k ih =>
      have hstep := mirrorIter_sub_one hμ hreg (Int.negSucc k)
      have hidx : Int.negSucc (k + 1) = Int.negSucc k - 1 := rfl
      rw [hidx, hstep]
      exact mt (mirrorInvMap_quadratic_eq_zero_iff hμ (hreg.1 (Int.negSucc k)).1).mp ih

/-- Group action law $\sigma_{m + n}(\sigma_0) = \sigma_m(\sigma_n(\sigma_0))$ along any regular
bilateral orbit with $\mu > 0$. -/
theorem mirrorIter_add {μ ℰ σ₀ : ℝ}
    (hμ : 0 < μ) (hreg : IsRegularMirrorInitial μ ℰ σ₀) (m n : ℤ) :
    mirrorIter μ ℰ (m + n) σ₀ = mirrorIter μ ℰ m (mirrorIter μ ℰ n σ₀) := by
  cases m with
  | ofNat k =>
    induction k with
    | zero => simp
    | succ k ih =>
      have hidx : ((k + 1 : ℕ) : ℤ) + n = ((k : ℤ) + n) + 1 := by push_cast; ring
      rw [Int.ofNat_eq_natCast, hidx, mirrorIter_add_one hμ hreg,
        show mirrorIter μ ℰ ((k : ℤ) + n) σ₀ = (mirrorMap μ ℰ)^[k] (mirrorIter μ ℰ n σ₀) from ih,
        mirrorIter_natCast, Function.iterate_succ_apply']
  | negSucc k =>
    induction k with
    | zero =>
      rw [show Int.negSucc 0 + n = n - 1 by omega, mirrorIter_sub_one hμ hreg, mirrorIter_negSucc,
        Function.iterate_one]
    | succ k ih =>
      calc
        mirrorIter μ ℰ (Int.negSucc (k + 1) + n) σ₀ =
            mirrorIter μ ℰ ((Int.negSucc k + n) - 1) σ₀ := by
          congr 1; omega
        _ = mirrorInvMap μ ℰ ((mirrorInvMap μ ℰ)^[k + 1] (mirrorIter μ ℰ n σ₀)) := by
          rw [mirrorIter_sub_one hμ hreg, ih, mirrorIter_negSucc]
        _ = mirrorIter μ ℰ (Int.negSucc (k + 1)) (mirrorIter μ ℰ n σ₀) := by
          rw [mirrorIter_negSucc, ← Function.iterate_succ_apply' (mirrorInvMap μ ℰ) (k + 1)]

/-- Regularity of initial conditions is preserved under every bilateral shift $n \in \mathbb{Z}$. -/
theorem IsRegularMirrorInitial.iter {μ ℰ σ₀ : ℝ}
    (hμ : 0 < μ) (hreg : IsRegularMirrorInitial μ ℰ σ₀) (n : ℤ) :
    IsRegularMirrorInitial μ ℰ (mirrorIter μ ℰ n σ₀) :=
  ⟨fun m ↦ by rw [← mirrorIter_add hμ hreg m n]; exact hreg.1 (m + n),
    mirrorIter_quadratic_ne_zero hμ hreg n⟩

private lemma iterate_mirrorInvMap_mirrorMap {μ ℰ : ℝ} (hμ : 0 < μ) :
    ∀ (k : ℕ) {σ₀ : ℝ}, (∀ j < k, (mirrorMap μ ℰ)^[j] σ₀ ≠ 2 * ℰ) →
      (mirrorInvMap μ ℰ)^[k] ((mirrorMap μ ℰ)^[k] σ₀) = σ₀
  | 0, _, _ => rfl
  | k + 1, σ₀, hk => by
    rw [Function.iterate_succ_apply' (mirrorMap μ ℰ),
      Function.iterate_succ_apply (mirrorInvMap μ ℰ),
      (mirrorInvMap_mirrorMap hμ (hk k (Nat.lt_succ_self k))).2]
    exact iterate_mirrorInvMap_mirrorMap hμ k fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)

private lemma iterate_mirrorMap_mirrorInvMap {μ ℰ : ℝ} (hμ : 0 < μ) :
    ∀ (k : ℕ) {σ₀ : ℝ}, (∀ j < k, (mirrorInvMap μ ℰ)^[j] σ₀ ≠ 0) →
      (mirrorMap μ ℰ)^[k] ((mirrorInvMap μ ℰ)^[k] σ₀) = σ₀
  | 0, _, _ => rfl
  | k + 1, σ₀, hk => by
    rw [Function.iterate_succ_apply' (mirrorInvMap μ ℰ),
      Function.iterate_succ_apply (mirrorMap μ ℰ),
      (mirrorMap_mirrorInvMap hμ (hk k (Nat.lt_succ_self k))).2]
    exact iterate_mirrorMap_mirrorInvMap hμ k fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)

private lemma mem_backward_poles_of_forward_hit {μ ℰ : ℝ} (hμ : 0 < μ) :
    ∀ (k : ℕ) {σ₀ : ℝ},
      ((mirrorMap μ ℰ)^[k] σ₀ = 0 ∨ (mirrorMap μ ℰ)^[k] σ₀ = 2 * ℰ) →
      ∃ m : ℕ, σ₀ = (mirrorInvMap μ ℰ)^[m] 0 ∨ σ₀ = (mirrorInvMap μ ℰ)^[m] (2 * ℰ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro σ₀ hhit
    by_cases hsafe : ∀ j < k, (mirrorMap μ ℰ)^[j] σ₀ ≠ 2 * ℰ
    · refine ⟨k, ?_⟩
      have hinv := (iterate_mirrorInvMap_mirrorMap hμ k hsafe).symm
      rcases hhit with h0 | h2
      · exact Or.inl (hinv.trans (congrArg _ h0))
      · exact Or.inr (hinv.trans (congrArg _ h2))
    · push Not at hsafe
      obtain ⟨j, hj, hj2⟩ := hsafe
      exact ih j hj (Or.inr hj2)

private lemma mem_forward_poles_of_backward_hit {μ ℰ : ℝ} (hμ : 0 < μ) :
    ∀ (k : ℕ) {σ₀ : ℝ},
      ((mirrorInvMap μ ℰ)^[k] σ₀ = 0 ∨ (mirrorInvMap μ ℰ)^[k] σ₀ = 2 * ℰ) →
      ∃ m : ℕ, σ₀ = (mirrorMap μ ℰ)^[m] 0 ∨ σ₀ = (mirrorMap μ ℰ)^[m] (2 * ℰ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro σ₀ hhit
    by_cases hsafe : ∀ j < k, (mirrorInvMap μ ℰ)^[j] σ₀ ≠ 0
    · refine ⟨k, ?_⟩
      have hinv := (iterate_mirrorMap_mirrorInvMap hμ k hsafe).symm
      rcases hhit with h0 | h2
      · exact Or.inl (hinv.trans (congrArg _ h0))
      · exact Or.inr (hinv.trans (congrArg _ h2))
    · push Not at hsafe
      obtain ⟨j, hj, hj0⟩ := hsafe
      exact ih j hj (Or.inl hj0)

/-- For every $\mu > 0$ and $\mathcal{E} \in \mathbb{R}$, there exists a regular initial condition
$\sigma_0 \in \mathbb{R}$ whose full bilateral $\mathbb{Z}$-orbit avoids all poles and fixed
points. -/
theorem exists_isRegularMirrorInitial {μ : ℝ} (hμ : 0 < μ) (ℰ : ℝ) :
    ∃ σ₀ : ℝ, IsRegularMirrorInitial μ ℰ σ₀ := by
  let badFwd : Set ℝ :=
    ⋃ m : ℕ, ({(mirrorInvMap μ ℰ)^[m] 0, (mirrorInvMap μ ℰ)^[m] (2 * ℰ)} : Set ℝ)
  let badBwd : Set ℝ :=
    ⋃ m : ℕ, ({(mirrorMap μ ℰ)^[m] 0, (mirrorMap μ ℰ)^[m] (2 * ℰ)} : Set ℝ)
  let badQuad : Set ℝ :=
    {ℰ + √(mirrorDiscriminant μ ℰ), ℰ - √(mirrorDiscriminant μ ℰ)}
  have hbad_sub : {σ₀ : ℝ | ¬ IsRegularMirrorInitial μ ℰ σ₀} ⊆ (badFwd ∪ badBwd) ∪ badQuad := by
    intro σ₀ hnot
    rw [Set.mem_ofPred_eq, isRegularMirrorInitial_iff] at hnot
    by_cases hquad : σ₀ ^ 2 - 2 * ℰ * σ₀ + μ = 0
    · right
      have hsq : (σ₀ - ℰ) ^ 2 = mirrorDiscriminant μ ℰ := by
        linarith [sub_sq_sub_mirrorDiscriminant μ ℰ σ₀]
      have hΔ : 0 ≤ mirrorDiscriminant μ ℰ := hsq ▸ sq_nonneg (σ₀ - ℰ)
      have hsq' : (σ₀ - ℰ) ^ 2 = √(mirrorDiscriminant μ ℰ) ^ 2 := by rw [hsq, Real.sq_sqrt hΔ]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with h1 | h2
      · exact Set.mem_insert_iff.mpr (Or.inl (by linarith))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))
    · left
      have hpole : ∃ n : ℤ, mirrorIter μ ℰ n σ₀ = 0 ∨ mirrorIter μ ℰ n σ₀ = 2 * ℰ := by
        by_contra! hall; exact hnot ⟨hall, hquad⟩
      obtain ⟨n, hn⟩ := hpole
      cases n with
      | ofNat k =>
        rw [mirrorIter_ofNat] at hn
        obtain ⟨m, hm⟩ := mem_backward_poles_of_forward_hit hμ k hn
        exact Or.inl (Set.mem_iUnion.mpr ⟨m, by
          rcases hm with h0 | h2
          · exact Set.mem_insert_iff.mpr (Or.inl h0)
          · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h2))⟩)
      | negSucc k =>
        rw [mirrorIter_negSucc] at hn
        obtain ⟨m, hm⟩ := mem_forward_poles_of_backward_hit hμ (k + 1) hn
        exact Or.inr (Set.mem_iUnion.mpr ⟨m, by
          rcases hm with h0 | h2
          · exact Set.mem_insert_iff.mpr (Or.inl h0)
          · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr h2))⟩)
  have hpair_cnt : ∀ a b : ℝ, ({a, b} : Set ℝ).Countable := fun a b ↦
    ((Set.finite_singleton b).insert a).countable
  have hcnt : ((badFwd ∪ badBwd) ∪ badQuad).Countable :=
    ((Set.countable_iUnion fun m ↦ hpair_cnt _ _).union
      (Set.countable_iUnion fun m ↦ hpair_cnt _ _)).union (hpair_cnt _ _)
  by_contra! hno
  have huniv : (Set.univ : Set ℝ) ⊆ {σ₀ : ℝ | ¬ IsRegularMirrorInitial μ ℰ σ₀} :=
    fun σ₀ _ ↦ hno σ₀
  exact Cardinal.not_countable_real ((hcnt.mono hbad_sub).mono huniv)

end Papers.arxiv_2504_00166

end
