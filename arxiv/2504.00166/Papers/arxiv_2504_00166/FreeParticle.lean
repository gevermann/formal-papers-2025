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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Relativistic Free Particles, Binary Elastic Collisions, and One-Dimensional Billiard Dynamics

Formalization of Sections 2 and 3 (together with the finite-time collapse predicate of Section 4)
of Alfonso Artigue, *Relativistic one-dimensional billiards* (`arXiv:2504.00166v1`), in Lean with
standard axioms.

We formalize free one-dimensional relativistic particles with arbitrary nonzero energy and signed
squared mass $\mu = E^2 - P^2$, light-cone coordinates $(\sigma, \rho) = (E + P, E - P)$, the watch
spin $\mathcal{S} = m / E$ for particles carrying a chosen mass root $m$, binary elastic collisions
and their light-cone quadratic resolution, tachyonic binary collisions and energy sign reversal for
bradyons, the zero-energy tachyonic collision example, continuous-time $N$-particle relativistic
billiard trajectories, finite-time collapse exclusion for global trajectories, and conservation of
individual squared masses, total energy, and total momentum on preconnected open time domains.

## Main declarations

- `Papers.arxiv_2504_00166.RelativisticParticle`,
  `Papers.arxiv_2504_00166.instNontrivialRelativisticParticle`: one-dimensional relativistic
  particle state $(E, P)$ with $E \neq 0$.
- `Papers.arxiv_2504_00166.RelativisticParticle.velocity`,
  `Papers.arxiv_2504_00166.RelativisticParticle.sqMass`,
  `Papers.arxiv_2504_00166.RelativisticParticle.sigma`,
  `Papers.arxiv_2504_00166.RelativisticParticle.rho`,
  `Papers.arxiv_2504_00166.RelativisticParticle.IsMassless`,
  `Papers.arxiv_2504_00166.RelativisticParticle.IsTachyon`,
  `Papers.arxiv_2504_00166.RelativisticParticle.IsBradyon`,
  `Papers.arxiv_2504_00166.RelativisticParticle.IsMassiveBradyon`:
  kinematics, light-cone coordinates, and squared-mass regime predicates.
- `Papers.arxiv_2504_00166.momentum_eq`, `Papers.arxiv_2504_00166.sqMass_eq_energy_sq_mul`,
  `Papers.arxiv_2504_00166.isMassless_iff_abs_velocity_eq_one`,
  `Papers.arxiv_2504_00166.isTachyon_iff_one_lt_abs_velocity`,
  `Papers.arxiv_2504_00166.isBradyon_iff_abs_velocity_le_one`,
  `Papers.arxiv_2504_00166.isMassiveBradyon_iff_abs_velocity_lt_one`,
  `Papers.arxiv_2504_00166.energy_sq_eq_sqMass_div`,
  `sigma_mul_rho`, `two_mul_energy_eq_sigma_add_rho`,
  `Papers.arxiv_2504_00166.two_mul_momentum_eq_sigma_sub_rho`,
  `Papers.arxiv_2504_00166.two_mul_energy_eq_sigma_add_sqMass_div`,
  `Papers.arxiv_2504_00166.two_mul_momentum_eq_sigma_sub_sqMass_div`,
  `Papers.arxiv_2504_00166.sigma_sq_add_sqMass_ne_zero`,
  `Papers.arxiv_2504_00166.velocity_eq_sigma_sq_sub_div_add`: velocity characterizations and
  light-cone velocity formulas.
- `Papers.arxiv_2504_00166.RelativisticParticle.watchSpin`,
  `Papers.arxiv_2504_00166.freeTrajectory`, `Papers.arxiv_2504_00166.watchAngle`,
  `hasDerivAt_freeTrajectory`, `hasDerivAt_watchAngle`,
  `Papers.arxiv_2504_00166.mass_eq_watchSpin_mul_energy`,
  `Papers.arxiv_2504_00166.abs_energy_mul_sqrt_one_sub_velocity_sq`,
  `abs_watchSpin_eq_sqrt`, `energy_eq_div_watchSpin`,
  `Papers.arxiv_2504_00166.energy_eq_sign_watchSpin_mul_div_sqrt`: watch spin kinematics and signed
  energy-mass identities.
- `Papers.arxiv_2504_00166.IsLightConeCollisionSol`,
  `Papers.arxiv_2504_00166.two_mul_energy_mul_velocity_sub`,
  `Papers.arxiv_2504_00166.velocity_sub_ne_zero_iff`, `Papers.arxiv_2504_00166.lemaSudoku_orig`,
  `Papers.arxiv_2504_00166.lemaSudoku_swap`, `Papers.arxiv_2504_00166.lemaSudoku_unique`,
  `Papers.arxiv_2504_00166.lemaSudoku_ne_iff`, `Papers.arxiv_2504_00166.lemaSudoku`,
  `Papers.arxiv_2504_00166.sigma_add_mul_rho_add`,
  `equalSqMass_swap_isLightConeCollisionSol`: light-cone collision equations,
  complete algebraic solution classification, and equal-squared-mass exchange.
- `Papers.arxiv_2504_00166.IsValidBinaryCollision`,
  `Papers.arxiv_2504_00166.IsTachyonicBinaryCollision`,
  `Papers.arxiv_2504_00166.isTachyonicBinaryCollision_iff`, `Papers.arxiv_2504_00166.postSigma₁`,
  `Papers.arxiv_2504_00166.postRho₁`, `Papers.arxiv_2504_00166.postSigma₂`,
  `Papers.arxiv_2504_00166.postRho₂`, `Papers.arxiv_2504_00166.postEnergy₁`,
  `Papers.arxiv_2504_00166.postMomentum₁`, `Papers.arxiv_2504_00166.postEnergy₂`,
  `Papers.arxiv_2504_00166.postMomentum₂`, `Papers.arxiv_2504_00166.postEnergy_add_eq`,
  `Papers.arxiv_2504_00166.postMomentum_add_eq`, `Papers.arxiv_2504_00166.postSqMass₁_eq`,
  `Papers.arxiv_2504_00166.postSqMass₂_eq`, `Papers.arxiv_2504_00166.postSigma_mul_postRho_sub_eq`,
  `Papers.arxiv_2504_00166.postEnergy₁_ne_zero_of_isBradyon`,
  `Papers.arxiv_2504_00166.postEnergy₂_ne_zero_of_isBradyon`,
  `Papers.arxiv_2504_00166.propTachColi_left`, `Papers.arxiv_2504_00166.propTachColi_right`:
  post-collision state maps, conservation laws, and tachyonic energy sign reversal for bradyons.
- `Papers.arxiv_2504_00166.zeroEnergyExampleParticle₁`,
  `Papers.arxiv_2504_00166.zeroEnergyExampleParticle₂`,
  `Papers.arxiv_2504_00166.zeroEnergyExample_collision`: zero-energy tachyonic collision witness.
- `Papers.arxiv_2504_00166.IsRelativisticBilliardTrajectoryOn`,
  `Papers.arxiv_2504_00166.IsFullRelativisticBilliardTrajectory`,
  `Papers.arxiv_2504_00166.HasFiniteTimeCollapse`,
  `Papers.arxiv_2504_00166.not_hasFiniteTimeCollapse_of_full`,
  `Papers.arxiv_2504_00166.sqMass_eq_of_isRelativisticBilliardTrajectoryOn`,
  `Papers.arxiv_2504_00166.sum_energy_eq_of_isRelativisticBilliardTrajectoryOn`,
  `Papers.arxiv_2504_00166.sum_momentum_eq_of_isRelativisticBilliardTrajectoryOn`,
  `Papers.arxiv_2504_00166.exists_nontrivial_isFullRelativisticBilliardTrajectory`: $N$-particle
  continuous-time billiard dynamics, collapse freedom for global trajectories, global conservation
  laws, and an explicit $3$-particle global collision trajectory.

## Source correspondence

From `main.tex` (`arXiv:2504.00166v1`):
- Section 2 (`\label{secFreeP}`, lines 229–288):
  - Free particle kinematics and velocity regimes (lines 231–242):
    `Papers.arxiv_2504_00166.RelativisticParticle`, `Papers.arxiv_2504_00166.momentum_eq`,
    `Papers.arxiv_2504_00166.sqMass_eq_energy_sq_mul`,
    `Papers.arxiv_2504_00166.isMassless_iff_abs_velocity_eq_one`,
    `Papers.arxiv_2504_00166.isTachyon_iff_one_lt_abs_velocity`,
    `Papers.arxiv_2504_00166.isBradyon_iff_abs_velocity_le_one`,
    `Papers.arxiv_2504_00166.isMassiveBradyon_iff_abs_velocity_lt_one`.
  - Remark 1 (lines 243–247): `Papers.arxiv_2504_00166.energy_sq_eq_sqMass_div`.
  - Remark 2 (`\eqref{ecuVel}`, lines 260–268): `Papers.arxiv_2504_00166.sigma_mul_rho`,
    `Papers.arxiv_2504_00166.two_mul_energy_eq_sigma_add_sqMass_div`,
    `Papers.arxiv_2504_00166.two_mul_momentum_eq_sigma_sub_sqMass_div`,
    `Papers.arxiv_2504_00166.velocity_eq_sigma_sq_sub_div_add`.
  - Remark 3 (lines 270–287): `Papers.arxiv_2504_00166.RelativisticParticle.watchSpin`,
    `Papers.arxiv_2504_00166.freeTrajectory`, `Papers.arxiv_2504_00166.watchAngle`,
    `Papers.arxiv_2504_00166.mass_eq_watchSpin_mul_energy`,
    `Papers.arxiv_2504_00166.abs_energy_mul_sqrt_one_sub_velocity_sq`,
    `Papers.arxiv_2504_00166.abs_watchSpin_eq_sqrt`,
    `Papers.arxiv_2504_00166.energy_eq_div_watchSpin`,
    `Papers.arxiv_2504_00166.energy_eq_sign_watchSpin_mul_div_sqrt`.
- Section 3 (`\label{secDefDyn}`, lines 290–482) and Section 4 collapse definition (line 697):
  - $N$-particle billiard rules (lines 292–305, 697):
    `Papers.arxiv_2504_00166.IsRelativisticBilliardTrajectoryOn`,
    `Papers.arxiv_2504_00166.IsFullRelativisticBilliardTrajectory`,
    `Papers.arxiv_2504_00166.HasFiniteTimeCollapse`,
    `Papers.arxiv_2504_00166.not_hasFiniteTimeCollapse_of_full`,
    `Papers.arxiv_2504_00166.sqMass_eq_of_isRelativisticBilliardTrajectoryOn`,
    `Papers.arxiv_2504_00166.sum_energy_eq_of_isRelativisticBilliardTrajectoryOn`,
    `Papers.arxiv_2504_00166.sum_momentum_eq_of_isRelativisticBilliardTrajectoryOn`.
  - Remark 5 (`\eqref{ecuCondiciónChoque}`, lines 346–358):
    `Papers.arxiv_2504_00166.two_mul_energy_mul_velocity_sub`,
    `Papers.arxiv_2504_00166.velocity_sub_ne_zero_iff`.
  - Lemma 6 (`\label{lemaSudoku}`, `\eqref{ecuSudoku}`, lines 360–384):
    `Papers.arxiv_2504_00166.lemaSudoku`.
  - Remark 8 (lines 393–403): `Papers.arxiv_2504_00166.sigma_add_mul_rho_add`.
  - Remarks 9 and 10 (`\label{rmkChoqueMasasIguales}`, lines 405–427):
    `Papers.arxiv_2504_00166.equalSqMass_swap_isLightConeCollisionSol`.
  - Section 3.2, Proposition 11 (`\label{secTachCol1}`, `\label{propTachColi}`, lines 429–455):
    `Papers.arxiv_2504_00166.IsTachyonicBinaryCollision`,
    `Papers.arxiv_2504_00166.isTachyonicBinaryCollision_iff`,
    `Papers.arxiv_2504_00166.postEnergy₁_ne_zero_of_isBradyon`,
    `Papers.arxiv_2504_00166.postEnergy₂_ne_zero_of_isBradyon`,
    `Papers.arxiv_2504_00166.propTachColi_left`, `Papers.arxiv_2504_00166.propTachColi_right`.
  - Section 3.3 (`\label{secZECol}`, lines 462–471):
    `Papers.arxiv_2504_00166.zeroEnergyExampleParticle₁`,
    `Papers.arxiv_2504_00166.zeroEnergyExampleParticle₂`,
    `Papers.arxiv_2504_00166.zeroEnergyExample_collision`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2504_00166

/-! ### Free relativistic particles and light-cone coordinates -/

/-- State of a free one-dimensional relativistic particle with energy `E ≠ 0` and momentum `P`
in units where the speed of light equals `1`. -/
@[ext]
structure RelativisticParticle where
  /-- Energy $E \in \mathbb{R}$ of the particle. -/
  E : ℝ
  /-- Momentum $P \in \mathbb{R}$ of the particle. -/
  P : ℝ
  /-- Nonvanishing energy condition $E \neq 0$. -/
  energy_ne_zero : E ≠ 0

/-- `RelativisticParticle` admits distinct physical states. -/
instance instNontrivialRelativisticParticle : Nontrivial RelativisticParticle :=
  ⟨⟨⟨1, 0, one_ne_zero⟩, ⟨1, 1, one_ne_zero⟩,
    fun h ↦ zero_ne_one (congrArg RelativisticParticle.P h)⟩⟩

/-- Velocity $v = P / E$ of a one-dimensional relativistic particle. -/
noncomputable def RelativisticParticle.velocity (p : RelativisticParticle) : ℝ := p.P / p.E

/-- Squared mass $\mu = E^2 - P^2$ of a one-dimensional relativistic particle. -/
def RelativisticParticle.sqMass (p : RelativisticParticle) : ℝ := p.E ^ 2 - p.P ^ 2

/-- Forward light-cone coordinate $\sigma = E + P$ of a relativistic particle. -/
def RelativisticParticle.sigma (p : RelativisticParticle) : ℝ := p.E + p.P

/-- Backward light-cone coordinate $\rho = E - P$ of a relativistic particle. -/
def RelativisticParticle.rho (p : RelativisticParticle) : ℝ := p.E - p.P

/-- A relativistic particle is massless when $\mu = E^2 - P^2 = 0$. -/
def RelativisticParticle.IsMassless (p : RelativisticParticle) : Prop := p.sqMass = 0

/-- A relativistic particle is a tachyon when $\mu = E^2 - P^2 < 0$. -/
def RelativisticParticle.IsTachyon (p : RelativisticParticle) : Prop := p.sqMass < 0

/-- A relativistic particle is a bradyon when $0 \le \mu = E^2 - P^2$. -/
def RelativisticParticle.IsBradyon (p : RelativisticParticle) : Prop := 0 ≤ p.sqMass

/-- A relativistic particle is a massive bradyon when $0 < \mu = E^2 - P^2$. -/
def RelativisticParticle.IsMassiveBradyon (p : RelativisticParticle) : Prop := 0 < p.sqMass

theorem RelativisticParticle.velocity_def (p : RelativisticParticle) :
    p.velocity = p.P / p.E := rfl

theorem RelativisticParticle.sqMass_def (p : RelativisticParticle) :
    p.sqMass = p.E ^ 2 - p.P ^ 2 := rfl

theorem RelativisticParticle.sigma_def (p : RelativisticParticle) :
    p.sigma = p.E + p.P := rfl

theorem RelativisticParticle.rho_def (p : RelativisticParticle) :
    p.rho = p.E - p.P := rfl

theorem RelativisticParticle.isMassless_iff (p : RelativisticParticle) :
    p.IsMassless ↔ p.sqMass = 0 := Iff.rfl

theorem RelativisticParticle.isTachyon_iff (p : RelativisticParticle) :
    p.IsTachyon ↔ p.sqMass < 0 := Iff.rfl

theorem RelativisticParticle.isBradyon_iff (p : RelativisticParticle) :
    p.IsBradyon ↔ 0 ≤ p.sqMass := Iff.rfl

theorem RelativisticParticle.isMassiveBradyon_iff (p : RelativisticParticle) :
    p.IsMassiveBradyon ↔ 0 < p.sqMass := Iff.rfl

@[simp, grind =]
theorem RelativisticParticle.velocity_mk (E P : ℝ) (hE : E ≠ 0) :
    (RelativisticParticle.mk E P hE).velocity = P / E := rfl

@[simp, grind =]
theorem RelativisticParticle.sqMass_mk (E P : ℝ) (hE : E ≠ 0) :
    (RelativisticParticle.mk E P hE).sqMass = E ^ 2 - P ^ 2 := rfl

@[simp, grind =]
theorem RelativisticParticle.sigma_mk (E P : ℝ) (hE : E ≠ 0) :
    (RelativisticParticle.mk E P hE).sigma = E + P := rfl

@[simp, grind =]
theorem RelativisticParticle.rho_mk (E P : ℝ) (hE : E ≠ 0) :
    (RelativisticParticle.mk E P hE).rho = E - P := rfl

/-- The momentum of a relativistic particle satisfies $P = E v$. -/
theorem momentum_eq (p : RelativisticParticle) : p.P = p.E * p.velocity := by
  rw [RelativisticParticle.velocity_def, mul_div_cancel₀ _ p.energy_ne_zero]

/-- The squared mass factors as $\mu = E^2 (1 - v^2)$. -/
theorem sqMass_eq_energy_sq_mul (p : RelativisticParticle) :
    p.sqMass = p.E ^ 2 * (1 - p.velocity ^ 2) := by
  rw [RelativisticParticle.sqMass_def, momentum_eq p]
  ring

/-- A relativistic particle is massless if and only if $|v| = 1$. -/
theorem isMassless_iff_abs_velocity_eq_one (p : RelativisticParticle) :
    p.IsMassless ↔ |p.velocity| = 1 := by
  have hE : 0 < p.E ^ 2 := sq_pos_of_ne_zero p.energy_ne_zero
  rw [RelativisticParticle.isMassless_iff, sqMass_eq_energy_sq_mul, mul_eq_zero,
    or_iff_right hE.ne', sub_eq_zero, eq_comm, sq_eq_one_iff, abs_eq (by norm_num)]

/-- A relativistic particle is a tachyon if and only if $1 < |v|$. -/
theorem isTachyon_iff_one_lt_abs_velocity (p : RelativisticParticle) :
    p.IsTachyon ↔ 1 < |p.velocity| := by
  have hE : 0 < p.E ^ 2 := sq_pos_of_ne_zero p.energy_ne_zero
  have hneg : p.E ^ 2 * (1 - p.velocity ^ 2) < 0 ↔ 1 - p.velocity ^ 2 < 0 :=
    ⟨fun h ↦ neg_of_mul_neg_right h hE.le, mul_neg_of_pos_of_neg hE⟩
  rw [RelativisticParticle.isTachyon_iff, sqMass_eq_energy_sq_mul, hneg, sub_neg,
    one_lt_sq_iff_one_lt_abs]

/-- A relativistic particle is a bradyon if and only if $|v| \le 1$. -/
theorem isBradyon_iff_abs_velocity_le_one (p : RelativisticParticle) :
    p.IsBradyon ↔ |p.velocity| ≤ 1 := by
  have hE : 0 < p.E ^ 2 := sq_pos_of_ne_zero p.energy_ne_zero
  rw [RelativisticParticle.isBradyon_iff, sqMass_eq_energy_sq_mul,
    mul_nonneg_iff_of_pos_left hE, sub_nonneg, sq_le_one_iff_abs_le_one]

/-- A relativistic particle is a massive bradyon if and only if $|v| < 1$. -/
theorem isMassiveBradyon_iff_abs_velocity_lt_one (p : RelativisticParticle) :
    p.IsMassiveBradyon ↔ |p.velocity| < 1 := by
  have hE : 0 < p.E ^ 2 := sq_pos_of_ne_zero p.energy_ne_zero
  rw [RelativisticParticle.isMassiveBradyon_iff, sqMass_eq_energy_sq_mul,
    mul_pos_iff_of_pos_left hE, sub_pos, sq_lt_one_iff_abs_lt_one]

/-- Whenever $v^2 \neq 1$, the squared energy satisfies $E^2 = \mu / (1 - v^2)$. -/
theorem energy_sq_eq_sqMass_div (p : RelativisticParticle) (hv : p.velocity ^ 2 ≠ 1) :
    p.E ^ 2 = p.sqMass / (1 - p.velocity ^ 2) := by
  rw [sqMass_eq_energy_sq_mul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hv.symm)]

/-- Product of light-cone coordinates equals squared mass: $\sigma \rho = \mu$. -/
theorem sigma_mul_rho (p : RelativisticParticle) : p.sigma * p.rho = p.sqMass := by
  rw [RelativisticParticle.sigma_def, RelativisticParticle.rho_def, RelativisticParticle.sqMass_def]
  ring

/-- Twice the energy equals $\sigma + \rho$. -/
theorem two_mul_energy_eq_sigma_add_rho (p : RelativisticParticle) :
    2 * p.E = p.sigma + p.rho := by
  rw [RelativisticParticle.sigma_def, RelativisticParticle.rho_def]
  ring

/-- Twice the momentum equals $\sigma - \rho$. -/
theorem two_mul_momentum_eq_sigma_sub_rho (p : RelativisticParticle) :
    2 * p.P = p.sigma - p.rho := by
  rw [RelativisticParticle.sigma_def, RelativisticParticle.rho_def]
  ring

/-- Whenever $\sigma \neq 0$, twice the energy satisfies $2 E = \sigma + \mu / \sigma$. -/
theorem two_mul_energy_eq_sigma_add_sqMass_div (p : RelativisticParticle) (hσ : p.sigma ≠ 0) :
    2 * p.E = p.sigma + p.sqMass / p.sigma := by
  rw [← sigma_mul_rho, mul_div_cancel_left₀ _ hσ, two_mul_energy_eq_sigma_add_rho]

/-- Whenever $\sigma \neq 0$, twice the momentum satisfies $2 P = \sigma - \mu / \sigma$. -/
theorem two_mul_momentum_eq_sigma_sub_sqMass_div (p : RelativisticParticle) (hσ : p.sigma ≠ 0) :
    2 * p.P = p.sigma - p.sqMass / p.sigma := by
  rw [← sigma_mul_rho, mul_div_cancel_left₀ _ hσ, two_mul_momentum_eq_sigma_sub_rho]

/-- Whenever $\sigma \neq 0$, the denominator $\sigma^2 + \mu$ is nonzero. -/
theorem sigma_sq_add_sqMass_ne_zero (p : RelativisticParticle) (hσ : p.sigma ≠ 0) :
    p.sigma ^ 2 + p.sqMass ≠ 0 := by
  have hid : p.sigma ^ 2 + p.sqMass = 2 * p.sigma * p.E := by
    rw [← sigma_mul_rho]
    linear_combination p.sigma * (two_mul_energy_eq_sigma_add_rho p).symm
  rw [hid]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hσ) p.energy_ne_zero

/-- Light-cone velocity rational formula $v = (\sigma^2 - \mu) / (\sigma^2 + \mu)$ for
$\sigma \neq 0$. -/
theorem velocity_eq_sigma_sq_sub_div_add (p : RelativisticParticle) (hσ : p.sigma ≠ 0) :
    p.velocity = (p.sigma ^ 2 - p.sqMass) / (p.sigma ^ 2 + p.sqMass) := by
  have hnum : p.sigma ^ 2 - p.sqMass = (2 * p.sigma) * p.P := by
    rw [← sigma_mul_rho]
    linear_combination p.sigma * (two_mul_momentum_eq_sigma_sub_rho p).symm
  have hden : p.sigma ^ 2 + p.sqMass = (2 * p.sigma) * p.E := by
    rw [← sigma_mul_rho]
    linear_combination p.sigma * (two_mul_energy_eq_sigma_add_rho p).symm
  rw [RelativisticParticle.velocity_def, hnum, hden,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hσ)]

/-! ### Internal watch spin and free trajectories -/

/-- Watch spin velocity $\mathcal{S} = m / E$ associated to a chosen mass parameter $m$. -/
noncomputable def RelativisticParticle.watchSpin (p : RelativisticParticle) (m : ℝ) : ℝ := m / p.E

theorem RelativisticParticle.watchSpin_def (p : RelativisticParticle) (m : ℝ) :
    p.watchSpin m = m / p.E := rfl

@[simp, grind =]
theorem RelativisticParticle.watchSpin_mk (E P : ℝ) (hE : E ≠ 0) (m : ℝ) :
    (RelativisticParticle.mk E P hE).watchSpin m = m / E := rfl

/-- Free spatial trajectory $x(t) = x_0 + v t$ of a relativistic particle. -/
noncomputable def freeTrajectory (p : RelativisticParticle) (x₀ t : ℝ) : ℝ :=
  x₀ + p.velocity * t

theorem freeTrajectory_def (p : RelativisticParticle) (x₀ t : ℝ) :
    freeTrajectory p x₀ t = x₀ + p.velocity * t := rfl

/-- Watch-hand angle trajectory $\theta(t) = \theta_0 + \mathcal{S} t$ for mass parameter $m$. -/
noncomputable def watchAngle (p : RelativisticParticle) (m θ₀ t : ℝ) : ℝ :=
  θ₀ + p.watchSpin m * t

theorem watchAngle_def (p : RelativisticParticle) (m θ₀ t : ℝ) :
    watchAngle p m θ₀ t = θ₀ + p.watchSpin m * t := rfl

/-- A free particle trajectory has constant time derivative equal to `p.velocity`. -/
theorem hasDerivAt_freeTrajectory (p : RelativisticParticle) (x₀ t : ℝ) :
    HasDerivAt (freeTrajectory p x₀) p.velocity t := by
  have h := ((hasDerivAt_id' t).const_mul p.velocity).const_add x₀
  rwa [mul_one] at h

/-- The watch angle trajectory has constant time derivative equal to `p.watchSpin m`. -/
theorem hasDerivAt_watchAngle (p : RelativisticParticle) (m θ₀ t : ℝ) :
    HasDerivAt (watchAngle p m θ₀) (p.watchSpin m) t := by
  have h := ((hasDerivAt_id' t).const_mul (p.watchSpin m)).const_add θ₀
  rwa [mul_one] at h

/-- For any real parameter $m$, $m = \mathcal{S} E$. -/
theorem mass_eq_watchSpin_mul_energy (p : RelativisticParticle) (m : ℝ) :
    m = p.watchSpin m * p.E := by
  rw [RelativisticParticle.watchSpin_def, div_mul_cancel₀ _ p.energy_ne_zero]

/-- Whenever $m^2 = \mu$, $|E| \sqrt{1 - v^2} = |m|$. -/
theorem abs_energy_mul_sqrt_one_sub_velocity_sq (p : RelativisticParticle) {m : ℝ}
    (hm : m ^ 2 = p.sqMass) : |p.E| * √(1 - p.velocity ^ 2) = |m| := by
  rw [← Real.sqrt_sq_eq_abs p.E, ← Real.sqrt_sq_eq_abs m,
    ← Real.sqrt_mul (sq_nonneg p.E), ← sqMass_eq_energy_sq_mul, hm]

/-- Whenever $m^2 = \mu$, the watch spin speed satisfies $|\mathcal{S}| = \sqrt{1 - v^2}$. -/
theorem abs_watchSpin_eq_sqrt (p : RelativisticParticle) {m : ℝ} (hm : m ^ 2 = p.sqMass) :
    |p.watchSpin m| = √(1 - p.velocity ^ 2) := by
  have hE_abs : |p.E| ≠ 0 := abs_ne_zero.mpr p.energy_ne_zero
  apply mul_right_cancel₀ hE_abs
  rw [RelativisticParticle.watchSpin_def, abs_div, div_mul_cancel₀ _ hE_abs, mul_comm,
    (abs_energy_mul_sqrt_one_sub_velocity_sq p hm).symm]

/-- For nonzero mass $m \neq 0$, energy is recovered from watch spin as $E = m / \mathcal{S}$. -/
theorem energy_eq_div_watchSpin (p : RelativisticParticle) {m : ℝ} (hm_ne : m ≠ 0) :
    p.E = m / p.watchSpin m := by
  rw [RelativisticParticle.watchSpin_def, div_div_cancel₀ hm_ne]

private lemma sign_mul_abs_eq_self (x : ℝ) : Real.sign x * |x| = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx, one_mul]

/-- For $m^2 = \mu$ and $m \neq 0$, energy is expressed with explicit watch-spin sign as
$E = \mathrm{sign}(\mathcal{S}) \, m / \sqrt{1 - v^2}$. -/
theorem energy_eq_sign_watchSpin_mul_div_sqrt (p : RelativisticParticle) {m : ℝ}
    (hm : m ^ 2 = p.sqMass) (hm_ne : m ≠ 0) :
    p.E = Real.sign (p.watchSpin m) * (m / √(1 - p.velocity ^ 2)) := by
  calc
    p.E = m / p.watchSpin m := energy_eq_div_watchSpin p hm_ne
    _ = m / (Real.sign (p.watchSpin m) * |p.watchSpin m|) := by rw [sign_mul_abs_eq_self]
    _ = (Real.sign (p.watchSpin m))⁻¹ * (m / √(1 - p.velocity ^ 2)) := by
      rw [abs_watchSpin_eq_sqrt p hm, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring
    _ = Real.sign (p.watchSpin m) * (m / √(1 - p.velocity ^ 2)) := by rw [Real.inv_sign]

/-! ### Binary elastic collisions in light-cone coordinates -/

/-- Algebraic system for post-collision light-cone coordinates $(\sigma_1', \rho_1', \sigma_2',
\rho_2')$ preserving total sums $(s, r)$ and individual squared masses $(\mu_1, \mu_2)$. -/
def IsLightConeCollisionSol (s r μ₁ μ₂ σ₁' ρ₁' σ₂' ρ₂' : ℝ) : Prop :=
  σ₁' + σ₂' = s ∧ ρ₁' + ρ₂' = r ∧ σ₁' * ρ₁' = μ₁ ∧ σ₂' * ρ₂' = μ₂

theorem isLightConeCollisionSol_iff (s r μ₁ μ₂ σ₁' ρ₁' σ₂' ρ₂' : ℝ) :
    IsLightConeCollisionSol s r μ₁ μ₂ σ₁' ρ₁' σ₂' ρ₂' ↔
      σ₁' + σ₂' = s ∧ ρ₁' + ρ₂' = r ∧ σ₁' * ρ₁' = μ₁ ∧ σ₂' * ρ₂' = μ₂ := Iff.rfl

/-- Exact determinant identity $2 E_1 E_2 (v_1 - v_2) = \sigma_1 \rho_2 - \sigma_2 \rho_1$. -/
theorem two_mul_energy_mul_velocity_sub (p₁ p₂ : RelativisticParticle) :
    2 * p₁.E * p₂.E * (p₁.velocity - p₂.velocity) = p₁.sigma * p₂.rho - p₂.sigma * p₁.rho := by
  have h1 := momentum_eq p₁
  have h2 := momentum_eq p₂
  rw [RelativisticParticle.sigma_def, RelativisticParticle.rho_def,
    RelativisticParticle.sigma_def, RelativisticParticle.rho_def]
  linear_combination 2 * p₂.E * h1.symm - 2 * p₁.E * h2.symm

/-- Two relativistic particles have distinct velocities if and only if
$\sigma_1 \rho_2 - \sigma_2 \rho_1 \neq 0$. -/
theorem velocity_sub_ne_zero_iff (p₁ p₂ : RelativisticParticle) :
    p₁.velocity - p₂.velocity ≠ 0 ↔ p₁.sigma * p₂.rho - p₂.sigma * p₁.rho ≠ 0 := by
  have hE : 2 * p₁.E * p₂.E ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero p₁.energy_ne_zero) p₂.energy_ne_zero
  rw [← two_mul_energy_mul_velocity_sub, mul_ne_zero_iff, and_iff_right hE]

/-- The pre-collision state $(\sigma_1, \rho_1, \sigma_2, \rho_2)$ solves the light-cone collision
system. -/
theorem lemaSudoku_orig {s r μ₁ μ₂ σ₁ ρ₁ σ₂ ρ₂ : ℝ}
    (hs : σ₁ + σ₂ = s) (hr : ρ₁ + ρ₂ = r) (hμ₁ : σ₁ * ρ₁ = μ₁) (hμ₂ : σ₂ * ρ₂ = μ₂) :
    IsLightConeCollisionSol s r μ₁ μ₂ σ₁ ρ₁ σ₂ ρ₂ :=
  ⟨hs, hr, hμ₁, hμ₂⟩

/-- Whenever $s r \neq 0$, the rescaled light-cone state
$(\rho_1 (s / r), \sigma_1 (r / s), \rho_2 (s / r), \sigma_2 (r / s))$ solves the light-cone
collision system. -/
theorem lemaSudoku_swap {s r μ₁ μ₂ σ₁ ρ₁ σ₂ ρ₂ : ℝ}
    (hs : σ₁ + σ₂ = s) (hr : ρ₁ + ρ₂ = r) (hμ₁ : σ₁ * ρ₁ = μ₁) (hμ₂ : σ₂ * ρ₂ = μ₂)
    (hsr : s * r ≠ 0) :
    IsLightConeCollisionSol s r μ₁ μ₂
      (ρ₁ * (s / r)) (σ₁ * (r / s)) (ρ₂ * (s / r)) (σ₂ * (r / s)) := by
  have hs0 : s ≠ 0 := left_ne_zero_of_mul hsr
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hsr
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← add_mul, hr, mul_div_cancel₀ _ hr0]
  · rw [← add_mul, hs, mul_div_cancel₀ _ hs0]
  · calc
      ρ₁ * (s / r) * (σ₁ * (r / s)) = (σ₁ * ρ₁) * ((s / r) * (r / s)) := by ring
      _ = μ₁ := by rw [hμ₁, div_mul_div_cancel₀ hr0, div_self hs0, mul_one]
  · calc
      ρ₂ * (s / r) * (σ₂ * (r / s)) = (σ₂ * ρ₂) * ((s / r) * (r / s)) := by ring
      _ = μ₂ := by rw [hμ₂, div_mul_div_cancel₀ hr0, div_self hs0, mul_one]

/-- Whenever $s r \neq 0$, every solution of the light-cone collision system equals either the
pre-collision tuple or the rescaled post-collision tuple. -/
theorem lemaSudoku_unique {s r μ₁ μ₂ σ₁ ρ₁ σ₂ ρ₂ : ℝ}
    (hs : σ₁ + σ₂ = s) (hr : ρ₁ + ρ₂ = r) (hμ₁ : σ₁ * ρ₁ = μ₁) (hμ₂ : σ₂ * ρ₂ = μ₂)
    (hsr : s * r ≠ 0) :
    ∀ σ₁' ρ₁' σ₂' ρ₂', IsLightConeCollisionSol s r μ₁ μ₂ σ₁' ρ₁' σ₂' ρ₂' →
      (σ₁', ρ₁', σ₂', ρ₂') = (σ₁, ρ₁, σ₂, ρ₂) ∨
        (σ₁', ρ₁', σ₂', ρ₂') =
          (ρ₁ * (s / r), σ₁ * (r / s), ρ₂ * (s / r), σ₂ * (r / s)) := by
  have hs0 : s ≠ 0 := left_ne_zero_of_mul hsr
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hsr
  rintro σ₁' ρ₁' σ₂' ρ₂' ⟨hs', hr', hμ₁', hμ₂'⟩
  have h1 : σ₁' * ρ₁' = σ₁ * ρ₁ := hμ₁'.trans hμ₁.symm
  have hlin : r * σ₁' + s * ρ₁' = r * σ₁ + s * ρ₁ := by
    have h2 : (s - σ₁') * (r - ρ₁') = (s - σ₁) * (r - ρ₁) := by
      calc
        (s - σ₁') * (r - ρ₁') = σ₂' * ρ₂' := by congr 1 <;> linarith
        _ = σ₂ * ρ₂ := hμ₂'.trans hμ₂.symm
        _ = (s - σ₁) * (r - ρ₁) := by congr 1 <;> linarith
    linarith
  have hprod : (r * σ₁') * (s * ρ₁') = (r * σ₁) * (s * ρ₁) := by
    linear_combination (s * r) * h1
  have hfac : (r * σ₁' - r * σ₁) * (r * σ₁' - s * ρ₁) = 0 := by
    linear_combination (r * σ₁') * hlin - hprod
  rcases mul_eq_zero.mp hfac with hA | hB
  · left
    have hσ₁ : σ₁' = σ₁ := mul_left_cancel₀ hr0 (sub_eq_zero.mp hA)
    have hρ₁ : ρ₁' = ρ₁ := mul_left_cancel₀ hs0 (by linarith)
    have hσ₂ : σ₂' = σ₂ := by linarith
    have hρ₂ : ρ₂' = ρ₂ := by linarith
    simp [hσ₁, hρ₁, hσ₂, hρ₂]
  · right
    have hσ₁ : σ₁' = ρ₁ * (s / r) := by
      apply mul_left_cancel₀ hr0
      calc
        r * σ₁' = s * ρ₁ := sub_eq_zero.mp hB
        _ = ρ₁ * (r * (s / r)) := by rw [mul_div_cancel₀ _ hr0, mul_comm]
        _ = r * (ρ₁ * (s / r)) := by ring
    have hρ₁ : ρ₁' = σ₁ * (r / s) := by
      apply mul_left_cancel₀ hs0
      calc
        s * ρ₁' = r * σ₁ := by linarith
        _ = σ₁ * (s * (r / s)) := by rw [mul_div_cancel₀ _ hs0, mul_comm]
        _ = s * (σ₁ * (r / s)) := by ring
    have hσ₂ : σ₂' = ρ₂ * (s / r) := by
      have hsum : σ₁' + ρ₂ * (s / r) = s := by
        rw [hσ₁, ← add_mul, hr, mul_div_cancel₀ _ hr0]
      linarith
    have hρ₂ : ρ₂' = σ₂ * (r / s) := by
      have hsum : ρ₁' + σ₂ * (r / s) = r := by
        rw [hρ₁, ← add_mul, hs, mul_div_cancel₀ _ hs0]
      linarith
    simp [hσ₁, hρ₁, hσ₂, hρ₂]

/-- Whenever $s r \neq 0$, the rescaled post-collision tuple differs from the pre-collision tuple
if and only if $\sigma_1 \rho_2 - \sigma_2 \rho_1 \neq 0$. -/
theorem lemaSudoku_ne_iff {s r σ₁ ρ₁ σ₂ ρ₂ : ℝ}
    (hs : σ₁ + σ₂ = s) (hr : ρ₁ + ρ₂ = r) (hsr : s * r ≠ 0) :
    (ρ₁ * (s / r), σ₁ * (r / s), ρ₂ * (s / r), σ₂ * (r / s)) ≠ (σ₁, ρ₁, σ₂, ρ₂) ↔
      σ₁ * ρ₂ - σ₂ * ρ₁ ≠ 0 := by
  have hs0 : s ≠ 0 := left_ne_zero_of_mul hsr
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hsr
  have hd1 : r * (ρ₁ * (s / r) - σ₁) = -(σ₁ * ρ₂ - σ₂ * ρ₁) := by
    calc
      r * (ρ₁ * (s / r) - σ₁) = ρ₁ * (r * (s / r)) - r * σ₁ := by ring
      _ = ρ₁ * s - r * σ₁ := by rw [mul_div_cancel₀ _ hr0]
      _ = -(σ₁ * ρ₂ - σ₂ * ρ₁) := by rw [← hs, ← hr]; ring
  have hd2 : s * (σ₁ * (r / s) - ρ₁) = σ₁ * ρ₂ - σ₂ * ρ₁ := by
    calc
      s * (σ₁ * (r / s) - ρ₁) = σ₁ * (s * (r / s)) - s * ρ₁ := by ring
      _ = σ₁ * r - s * ρ₁ := by rw [mul_div_cancel₀ _ hs0]
      _ = σ₁ * ρ₂ - σ₂ * ρ₁ := by rw [← hs, ← hr]; ring
  have hd3 : r * (ρ₂ * (s / r) - σ₂) = σ₁ * ρ₂ - σ₂ * ρ₁ := by
    calc
      r * (ρ₂ * (s / r) - σ₂) = ρ₂ * (r * (s / r)) - r * σ₂ := by ring
      _ = ρ₂ * s - r * σ₂ := by rw [mul_div_cancel₀ _ hr0]
      _ = σ₁ * ρ₂ - σ₂ * ρ₁ := by rw [← hs, ← hr]; ring
  have hd4 : s * (σ₂ * (r / s) - ρ₂) = -(σ₁ * ρ₂ - σ₂ * ρ₁) := by
    calc
      s * (σ₂ * (r / s) - ρ₂) = σ₂ * (s * (r / s)) - s * ρ₂ := by ring
      _ = σ₂ * r - s * ρ₂ := by rw [mul_div_cancel₀ _ hs0]
      _ = -(σ₁ * ρ₂ - σ₂ * ρ₁) := by rw [← hs, ← hr]; ring
  refine not_iff_not.mpr ⟨fun heq ↦ ?_, fun hdet ↦ ?_⟩
  · injection heq with h1 _
    have hsub : ρ₁ * (s / r) - σ₁ = 0 := sub_eq_zero.mpr h1
    rw [hsub, mul_zero] at hd1
    linarith
  · simp only [hdet, neg_zero, mul_eq_zero, or_iff_right hr0, or_iff_right hs0,
      sub_eq_zero] at hd1 hd2 hd3 hd4
    simp [hd1, hd2, hd3, hd4]

/-- Complete classification of solutions to the binary light-cone collision system for $s r \neq 0$:
both the original and rescaled tuples solve the system, no other solutions exist in $\mathbb{R}^4$,
and the two solutions are distinct if and only if $\sigma_1 \rho_2 - \sigma_2 \rho_1 \neq 0$. -/
theorem lemaSudoku {s r μ₁ μ₂ σ₁ ρ₁ σ₂ ρ₂ : ℝ}
    (hs : σ₁ + σ₂ = s) (hr : ρ₁ + ρ₂ = r) (hμ₁ : σ₁ * ρ₁ = μ₁) (hμ₂ : σ₂ * ρ₂ = μ₂)
    (hsr : s * r ≠ 0) :
    IsLightConeCollisionSol s r μ₁ μ₂ σ₁ ρ₁ σ₂ ρ₂ ∧
      IsLightConeCollisionSol s r μ₁ μ₂
        (ρ₁ * (s / r)) (σ₁ * (r / s)) (ρ₂ * (s / r)) (σ₂ * (r / s)) ∧
      (∀ σ₁' ρ₁' σ₂' ρ₂', IsLightConeCollisionSol s r μ₁ μ₂ σ₁' ρ₁' σ₂' ρ₂' →
        (σ₁', ρ₁', σ₂', ρ₂') = (σ₁, ρ₁, σ₂, ρ₂) ∨
          (σ₁', ρ₁', σ₂', ρ₂') =
            (ρ₁ * (s / r), σ₁ * (r / s), ρ₂ * (s / r), σ₂ * (r / s))) ∧
      ((ρ₁ * (s / r), σ₁ * (r / s), ρ₂ * (s / r), σ₂ * (r / s)) ≠ (σ₁, ρ₁, σ₂, ρ₂) ↔
        σ₁ * ρ₂ - σ₂ * ρ₁ ≠ 0) :=
  ⟨lemaSudoku_orig hs hr hμ₁ hμ₂, lemaSudoku_swap hs hr hμ₁ hμ₂ hsr,
    lemaSudoku_unique hs hr hμ₁ hμ₂ hsr, lemaSudoku_ne_iff hs hr hsr⟩

/-- Total light-cone product $s r$ equals the squared rest mass $(E_1 + E_2)^2 - (P_1 + P_2)^2$
of the two-particle system. -/
theorem sigma_add_mul_rho_add (p₁ p₂ : RelativisticParticle) :
    (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) = (p₁.E + p₂.E) ^ 2 - (p₁.P + p₂.P) ^ 2 := by
  rw [RelativisticParticle.sigma_def, RelativisticParticle.sigma_def,
    RelativisticParticle.rho_def, RelativisticParticle.rho_def]
  ring

/-- When two colliding particles share the same squared mass $\mu_1 = \mu_2 = \mu$ (covering both
$m_1 = m_2$ and $m_1 = -m_2$), exchanging their light-cone coordinates always solves the collision
system without any nondegeneracy assumption on $s r$, and coincides with the rescaled post-collision
solution whenever $(\sigma_1 + \sigma_2)(\rho_1 + \rho_2) \neq 0$. -/
theorem equalSqMass_swap_isLightConeCollisionSol {μ σ₁ ρ₁ σ₂ ρ₂ : ℝ}
    (hμ₁ : σ₁ * ρ₁ = μ) (hμ₂ : σ₂ * ρ₂ = μ) :
    IsLightConeCollisionSol (σ₁ + σ₂) (ρ₁ + ρ₂) μ μ σ₂ ρ₂ σ₁ ρ₁ ∧
      ((σ₁ + σ₂) * (ρ₁ + ρ₂) ≠ 0 →
        (ρ₁ * ((σ₁ + σ₂) / (ρ₁ + ρ₂)), σ₁ * ((ρ₁ + ρ₂) / (σ₁ + σ₂)),
          ρ₂ * ((σ₁ + σ₂) / (ρ₁ + ρ₂)), σ₂ * ((ρ₁ + ρ₂) / (σ₁ + σ₂))) =
          (σ₂, ρ₂, σ₁, ρ₁)) := by
  refine ⟨⟨add_comm _ _, add_comm _ _, hμ₂, hμ₁⟩, fun hsr ↦ ?_⟩
  have hs0 : σ₁ + σ₂ ≠ 0 := left_ne_zero_of_mul hsr
  have hr0 : ρ₁ + ρ₂ ≠ 0 := right_ne_zero_of_mul hsr
  have heq : σ₁ * ρ₁ = σ₂ * ρ₂ := hμ₁.trans hμ₂.symm
  have h1 : ρ₁ * ((σ₁ + σ₂) / (ρ₁ + ρ₂)) = σ₂ := by
    rw [← mul_div_assoc, div_eq_iff hr0]; linear_combination heq
  have h2 : σ₁ * ((ρ₁ + ρ₂) / (σ₁ + σ₂)) = ρ₂ := by
    rw [← mul_div_assoc, div_eq_iff hs0]; linear_combination heq
  have h3 : ρ₂ * ((σ₁ + σ₂) / (ρ₁ + ρ₂)) = σ₁ := by
    rw [← mul_div_assoc, div_eq_iff hr0]; linear_combination -heq
  have h4 : σ₂ * ((ρ₁ + ρ₂) / (σ₁ + σ₂)) = ρ₁ := by
    rw [← mul_div_assoc, div_eq_iff hs0]; linear_combination -heq
  simp [h1, h2, h3, h4]

/-! ### Post-collision kinematics and tachyonic binary collisions -/

/-- A binary collision is nondegenerate when
$s r = (\sigma_1 + \sigma_2)(\rho_1 + \rho_2) \neq 0$. -/
def IsValidBinaryCollision (p₁ p₂ : RelativisticParticle) : Prop :=
  (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) ≠ 0

theorem isValidBinaryCollision_iff (p₁ p₂ : RelativisticParticle) :
    IsValidBinaryCollision p₁ p₂ ↔ (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) ≠ 0 := Iff.rfl

/-- Symmetry of `IsValidBinaryCollision`. -/
theorem IsValidBinaryCollision.symm {p₁ p₂ : RelativisticParticle}
    (hv : IsValidBinaryCollision p₁ p₂) : IsValidBinaryCollision p₂ p₁ := by
  rwa [isValidBinaryCollision_iff, add_comm p₂.sigma, add_comm p₂.rho]

/-- A binary collision is tachyonic when $s r = (\sigma_1 + \sigma_2)(\rho_1 + \rho_2) < 0$. -/
def IsTachyonicBinaryCollision (p₁ p₂ : RelativisticParticle) : Prop :=
  (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) < 0

theorem isTachyonicBinaryCollision_def (p₁ p₂ : RelativisticParticle) :
    IsTachyonicBinaryCollision p₁ p₂ ↔ (p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho) < 0 := Iff.rfl

/-- Symmetry of `IsTachyonicBinaryCollision`. -/
theorem IsTachyonicBinaryCollision.symm {p₁ p₂ : RelativisticParticle}
    (ht : IsTachyonicBinaryCollision p₁ p₂) : IsTachyonicBinaryCollision p₂ p₁ := by
  rwa [isTachyonicBinaryCollision_def, add_comm p₂.sigma, add_comm p₂.rho]

/-- Every tachyonic binary collision is a valid nondegenerate binary collision. -/
theorem IsTachyonicBinaryCollision.isValidBinaryCollision {p₁ p₂ : RelativisticParticle}
    (ht : IsTachyonicBinaryCollision p₁ p₂) : IsValidBinaryCollision p₁ p₂ :=
  ht.ne

/-- A binary collision is tachyonic if and only if $(E_1 + E_2)^2 < (P_1 + P_2)^2$. -/
theorem isTachyonicBinaryCollision_iff (p₁ p₂ : RelativisticParticle) :
    IsTachyonicBinaryCollision p₁ p₂ ↔ (p₁.E + p₂.E) ^ 2 < (p₁.P + p₂.P) ^ 2 := by
  rw [isTachyonicBinaryCollision_def, sigma_add_mul_rho_add, sub_neg]

/-- Post-collision forward light-cone coordinate $\sigma_1'$ of the first particle. -/
noncomputable def postSigma₁ (p₁ p₂ : RelativisticParticle) : ℝ :=
  p₁.rho * ((p₁.sigma + p₂.sigma) / (p₁.rho + p₂.rho))

/-- Post-collision backward light-cone coordinate $\rho_1'$ of the first particle. -/
noncomputable def postRho₁ (p₁ p₂ : RelativisticParticle) : ℝ :=
  p₁.sigma * ((p₁.rho + p₂.rho) / (p₁.sigma + p₂.sigma))

/-- Post-collision forward light-cone coordinate $\sigma_2'$ of the second particle. -/
noncomputable def postSigma₂ (p₁ p₂ : RelativisticParticle) : ℝ :=
  p₂.rho * ((p₁.sigma + p₂.sigma) / (p₁.rho + p₂.rho))

/-- Post-collision backward light-cone coordinate $\rho_2'$ of the second particle. -/
noncomputable def postRho₂ (p₁ p₂ : RelativisticParticle) : ℝ :=
  p₂.sigma * ((p₁.rho + p₂.rho) / (p₁.sigma + p₂.sigma))

/-- Post-collision energy $E_1' = (\sigma_1' + \rho_1') / 2$ of the first particle. -/
noncomputable def postEnergy₁ (p₁ p₂ : RelativisticParticle) : ℝ :=
  (postSigma₁ p₁ p₂ + postRho₁ p₁ p₂) / 2

/-- Post-collision momentum $P_1' = (\sigma_1' - \rho_1') / 2$ of the first particle. -/
noncomputable def postMomentum₁ (p₁ p₂ : RelativisticParticle) : ℝ :=
  (postSigma₁ p₁ p₂ - postRho₁ p₁ p₂) / 2

/-- Post-collision energy $E_2' = (\sigma_2' + \rho_2') / 2$ of the second particle. -/
noncomputable def postEnergy₂ (p₁ p₂ : RelativisticParticle) : ℝ :=
  (postSigma₂ p₁ p₂ + postRho₂ p₁ p₂) / 2

/-- Post-collision momentum $P_2' = (\sigma_2' - \rho_2') / 2$ of the second particle. -/
noncomputable def postMomentum₂ (p₁ p₂ : RelativisticParticle) : ℝ :=
  (postSigma₂ p₁ p₂ - postRho₂ p₁ p₂) / 2

theorem postSigma₁_def (p₁ p₂ : RelativisticParticle) :
    postSigma₁ p₁ p₂ = p₁.rho * ((p₁.sigma + p₂.sigma) / (p₁.rho + p₂.rho)) := rfl

theorem postRho₁_def (p₁ p₂ : RelativisticParticle) :
    postRho₁ p₁ p₂ = p₁.sigma * ((p₁.rho + p₂.rho) / (p₁.sigma + p₂.sigma)) := rfl

theorem postSigma₂_def (p₁ p₂ : RelativisticParticle) :
    postSigma₂ p₁ p₂ = p₂.rho * ((p₁.sigma + p₂.sigma) / (p₁.rho + p₂.rho)) := rfl

theorem postRho₂_def (p₁ p₂ : RelativisticParticle) :
    postRho₂ p₁ p₂ = p₂.sigma * ((p₁.rho + p₂.rho) / (p₁.sigma + p₂.sigma)) := rfl

theorem postEnergy₁_def (p₁ p₂ : RelativisticParticle) :
    postEnergy₁ p₁ p₂ = (postSigma₁ p₁ p₂ + postRho₁ p₁ p₂) / 2 := rfl

theorem postMomentum₁_def (p₁ p₂ : RelativisticParticle) :
    postMomentum₁ p₁ p₂ = (postSigma₁ p₁ p₂ - postRho₁ p₁ p₂) / 2 := rfl

theorem postEnergy₂_def (p₁ p₂ : RelativisticParticle) :
    postEnergy₂ p₁ p₂ = (postSigma₂ p₁ p₂ + postRho₂ p₁ p₂) / 2 := rfl

theorem postMomentum₂_def (p₁ p₂ : RelativisticParticle) :
    postMomentum₂ p₁ p₂ = (postSigma₂ p₁ p₂ - postRho₂ p₁ p₂) / 2 := rfl

/-- Particle-swap symmetry of post-collision forward light-cone coordinates. -/
theorem postSigma₂_eq_postSigma₁_swap (p₁ p₂ : RelativisticParticle) :
    postSigma₂ p₁ p₂ = postSigma₁ p₂ p₁ := by
  rw [postSigma₂_def, postSigma₁_def, add_comm p₁.sigma, add_comm p₁.rho]

/-- Particle-swap symmetry of post-collision backward light-cone coordinates. -/
theorem postRho₂_eq_postRho₁_swap (p₁ p₂ : RelativisticParticle) :
    postRho₂ p₁ p₂ = postRho₁ p₂ p₁ := by
  rw [postRho₂_def, postRho₁_def, add_comm p₁.sigma, add_comm p₁.rho]

/-- Particle-swap symmetry of post-collision energies. -/
theorem postEnergy₂_eq_postEnergy₁_swap (p₁ p₂ : RelativisticParticle) :
    postEnergy₂ p₁ p₂ = postEnergy₁ p₂ p₁ := by
  rw [postEnergy₂_def, postEnergy₁_def, postSigma₂_eq_postSigma₁_swap, postRho₂_eq_postRho₁_swap]

/-- Particle-swap symmetry of post-collision momenta. -/
theorem postMomentum₂_eq_postMomentum₁_swap (p₁ p₂ : RelativisticParticle) :
    postMomentum₂ p₁ p₂ = postMomentum₁ p₂ p₁ := by
  rw [postMomentum₂_def, postMomentum₁_def, postSigma₂_eq_postSigma₁_swap,
    postRho₂_eq_postRho₁_swap]

/-- Total energy conservation $E_1' + E_2' = E_1 + E_2$ in a valid binary collision. -/
theorem postEnergy_add_eq {p₁ p₂ : RelativisticParticle} (hv : IsValidBinaryCollision p₁ p₂) :
    postEnergy₁ p₁ p₂ + postEnergy₂ p₁ p₂ = p₁.E + p₂.E := by
  obtain ⟨hs, hr, -, -⟩ := lemaSudoku_swap rfl rfl (sigma_mul_rho p₁) (sigma_mul_rho p₂) hv
  have hE1 := two_mul_energy_eq_sigma_add_rho p₁
  have hE2 := two_mul_energy_eq_sigma_add_rho p₂
  rw [postEnergy₁_def, postEnergy₂_def, postSigma₁_def, postRho₁_def, postSigma₂_def, postRho₂_def]
  linarith

/-- Total momentum conservation $P_1' + P_2' = P_1 + P_2$ in a valid binary collision. -/
theorem postMomentum_add_eq {p₁ p₂ : RelativisticParticle} (hv : IsValidBinaryCollision p₁ p₂) :
    postMomentum₁ p₁ p₂ + postMomentum₂ p₁ p₂ = p₁.P + p₂.P := by
  obtain ⟨hs, hr, -, -⟩ := lemaSudoku_swap rfl rfl (sigma_mul_rho p₁) (sigma_mul_rho p₂) hv
  have hP1 := two_mul_momentum_eq_sigma_sub_rho p₁
  have hP2 := two_mul_momentum_eq_sigma_sub_rho p₂
  rw [postMomentum₁_def, postMomentum₂_def, postSigma₁_def, postRho₁_def, postSigma₂_def,
    postRho₂_def]
  linarith

/-- Preservation of the first particle's squared mass $E_1'^2 - P_1'^2 = \mu_1$ in a valid binary
collision. -/
theorem postSqMass₁_eq {p₁ p₂ : RelativisticParticle} (hv : IsValidBinaryCollision p₁ p₂) :
    postEnergy₁ p₁ p₂ ^ 2 - postMomentum₁ p₁ p₂ ^ 2 = p₁.sqMass := by
  obtain ⟨-, -, hμ₁, -⟩ := lemaSudoku_swap rfl rfl (sigma_mul_rho p₁) (sigma_mul_rho p₂) hv
  calc
    postEnergy₁ p₁ p₂ ^ 2 - postMomentum₁ p₁ p₂ ^ 2 =
        postSigma₁ p₁ p₂ * postRho₁ p₁ p₂ := by
      rw [postEnergy₁_def, postMomentum₁_def]; ring
    _ = p₁.sqMass := hμ₁

/-- Preservation of the second particle's squared mass $E_2'^2 - P_2'^2 = \mu_2$ in a valid binary
collision. -/
theorem postSqMass₂_eq {p₁ p₂ : RelativisticParticle} (hv : IsValidBinaryCollision p₁ p₂) :
    postEnergy₂ p₁ p₂ ^ 2 - postMomentum₂ p₁ p₂ ^ 2 = p₂.sqMass := by
  rw [postEnergy₂_eq_postEnergy₁_swap, postMomentum₂_eq_postMomentum₁_swap]
  exact postSqMass₁_eq hv.symm

/-- Reversal of the light-cone collision determinant
$\sigma_1' \rho_2' - \sigma_2' \rho_1' = -(\sigma_1 \rho_2 - \sigma_2 \rho_1)$ in a valid binary
collision. -/
theorem postSigma_mul_postRho_sub_eq {p₁ p₂ : RelativisticParticle}
    (hv : IsValidBinaryCollision p₁ p₂) :
    postSigma₁ p₁ p₂ * postRho₂ p₁ p₂ - postSigma₂ p₁ p₂ * postRho₁ p₁ p₂ =
      -(p₁.sigma * p₂.rho - p₂.sigma * p₁.rho) := by
  have hs0 : p₁.sigma + p₂.sigma ≠ 0 := left_ne_zero_of_mul hv
  have hr0 : p₁.rho + p₂.rho ≠ 0 := right_ne_zero_of_mul hv
  have hscale :
      ((p₁.sigma + p₂.sigma) / (p₁.rho + p₂.rho)) *
        ((p₁.rho + p₂.rho) / (p₁.sigma + p₂.sigma)) = 1 := by
    rw [div_mul_div_cancel₀ hr0, div_self hs0]
  calc
    postSigma₁ p₁ p₂ * postRho₂ p₁ p₂ - postSigma₂ p₁ p₂ * postRho₁ p₁ p₂ =
        (p₂.sigma * p₁.rho - p₁.sigma * p₂.rho) *
          (((p₁.sigma + p₂.sigma) / (p₁.rho + p₂.rho)) *
            ((p₁.rho + p₂.rho) / (p₁.sigma + p₂.sigma))) := by
      rw [postSigma₁_def, postRho₂_def, postSigma₂_def, postRho₁_def]; ring
    _ = -(p₁.sigma * p₂.rho - p₂.sigma * p₁.rho) := by rw [hscale]; ring

/-- Equal-squared-mass binary collisions exchange the two particles' energies and momenta. -/
theorem postEnergy_postMomentum_of_sqMass_eq {p₁ p₂ : RelativisticParticle}
    (hμ : p₁.sqMass = p₂.sqMass) (hv : IsValidBinaryCollision p₁ p₂) :
    postEnergy₁ p₁ p₂ = p₂.E ∧ postMomentum₁ p₁ p₂ = p₂.P ∧
      postEnergy₂ p₁ p₂ = p₁.E ∧ postMomentum₂ p₁ p₂ = p₁.P := by
  have hswap := (equalSqMass_swap_isLightConeCollisionSol (sigma_mul_rho p₁)
    ((sigma_mul_rho p₂).trans hμ.symm)).2 hv
  injection hswap with h1 hrest
  injection hrest with h2 hrest'
  injection hrest' with h3 h4
  have hE1 := two_mul_energy_eq_sigma_add_rho p₁
  have hP1 := two_mul_momentum_eq_sigma_sub_rho p₁
  have hE2 := two_mul_energy_eq_sigma_add_rho p₂
  have hP2 := two_mul_momentum_eq_sigma_sub_rho p₂
  rw [postEnergy₁_def, postMomentum₁_def, postEnergy₂_def, postMomentum₂_def,
    postSigma₁_def, postRho₁_def, postSigma₂_def, postRho₂_def, h1, h2, h3, h4]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma four_mul_energy_mul_postEnergy₁_mul_sr {p₁ p₂ : RelativisticParticle}
    (hb : p₁.IsBradyon) (hv : IsValidBinaryCollision p₁ p₂) :
    0 < 4 * (p₁.E * postEnergy₁ p₁ p₂) * ((p₁.sigma + p₂.sigma) * (p₁.rho + p₂.rho)) := by
  set s := p₁.sigma + p₂.sigma
  set r := p₁.rho + p₂.rho
  have hs0 : s ≠ 0 := left_ne_zero_of_mul hv
  have hr0 : r ≠ 0 := right_ne_zero_of_mul hv
  have htwo_post : 2 * postEnergy₁ p₁ p₂ * (s * r) = p₁.rho * s ^ 2 + p₁.sigma * r ^ 2 := by
    rw [postEnergy₁_def, postSigma₁_def, postRho₁_def]
    calc
      2 * ((p₁.rho * (s / r) + p₁.sigma * (r / s)) / 2) * (s * r) =
          p₁.rho * (r * (s / r)) * s + p₁.sigma * (s * (r / s)) * r := by ring
      _ = p₁.rho * s ^ 2 + p₁.sigma * r ^ 2 := by
        rw [mul_div_cancel₀ _ hr0, mul_div_cancel₀ _ hs0]; ring
  have hid :
      4 * (p₁.E * postEnergy₁ p₁ p₂) * (s * r) =
        p₁.rho ^ 2 * s ^ 2 + p₁.sigma ^ 2 * r ^ 2 + p₁.sqMass * (s ^ 2 + r ^ 2) := by
    have hE1 := two_mul_energy_eq_sigma_add_rho p₁
    have hμ1 := sigma_mul_rho p₁
    calc
      4 * (p₁.E * postEnergy₁ p₁ p₂) * (s * r) =
          (2 * p₁.E) * (2 * postEnergy₁ p₁ p₂ * (s * r)) := by ring
      _ = (p₁.sigma + p₁.rho) * (p₁.rho * s ^ 2 + p₁.sigma * r ^ 2) := by rw [hE1, htwo_post]
      _ = p₁.rho ^ 2 * s ^ 2 + p₁.sigma ^ 2 * r ^ 2 + (p₁.sigma * p₁.rho) * (s ^ 2 + r ^ 2) := by
        ring
      _ = p₁.rho ^ 2 * s ^ 2 + p₁.sigma ^ 2 * r ^ 2 + p₁.sqMass * (s ^ 2 + r ^ 2) := by rw [hμ1]
  rw [hid]
  have hnonneg3 : 0 ≤ p₁.sqMass * (s ^ 2 + r ^ 2) :=
    mul_nonneg hb (add_nonneg (sq_nonneg s) (sq_nonneg r))
  have hsum_pos : 0 < p₁.rho ^ 2 * s ^ 2 + p₁.sigma ^ 2 * r ^ 2 := by
    by_contra! hle
    have hρ0 : p₁.rho ^ 2 * s ^ 2 = 0 :=
      le_antisymm (by linarith [mul_nonneg (sq_nonneg p₁.sigma) (sq_nonneg r)])
        (mul_nonneg (sq_nonneg p₁.rho) (sq_nonneg s))
    have hσ0 : p₁.sigma ^ 2 * r ^ 2 = 0 :=
      le_antisymm (by linarith [mul_nonneg (sq_nonneg p₁.rho) (sq_nonneg s)])
        (mul_nonneg (sq_nonneg p₁.sigma) (sq_nonneg r))
    have hρ : p₁.rho = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hρ0).resolve_right (pow_ne_zero 2 hs0))
    have hσ : p₁.sigma = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hσ0).resolve_right (pow_ne_zero 2 hr0))
    exact p₁.energy_ne_zero (by linarith [two_mul_energy_eq_sigma_add_rho p₁])
  linarith

/-- If the first particle is a bradyon ($\mu_1 \ge 0$), its post-collision energy in any valid
binary collision is nonzero. -/
theorem postEnergy₁_ne_zero_of_isBradyon {p₁ p₂ : RelativisticParticle}
    (hb : p₁.IsBradyon) (hv : IsValidBinaryCollision p₁ p₂) :
    postEnergy₁ p₁ p₂ ≠ 0 := by
  intro h0
  have hpos := four_mul_energy_mul_postEnergy₁_mul_sr hb hv
  rw [h0] at hpos
  norm_num at hpos

/-- If the second particle is a bradyon ($\mu_2 \ge 0$), its post-collision energy in any valid
binary collision is nonzero. -/
theorem postEnergy₂_ne_zero_of_isBradyon {p₁ p₂ : RelativisticParticle}
    (hb : p₂.IsBradyon) (hv : IsValidBinaryCollision p₁ p₂) :
    postEnergy₂ p₁ p₂ ≠ 0 := by
  rw [postEnergy₂_eq_postEnergy₁_swap]
  exact postEnergy₁_ne_zero_of_isBradyon hb hv.symm

/-- For a bradyon $p_1$ ($\mu_1 \ge 0$) in a valid binary collision, its energy reverses sign
($E_1 E_1' < 0$) if and only if the collision is tachyonic. -/
theorem propTachColi_left {p₁ p₂ : RelativisticParticle}
    (hb : p₁.IsBradyon) (hv : IsValidBinaryCollision p₁ p₂) :
    p₁.E * postEnergy₁ p₁ p₂ < 0 ↔ IsTachyonicBinaryCollision p₁ p₂ := by
  have hpos := four_mul_energy_mul_postEnergy₁_mul_sr hb hv
  rw [isTachyonicBinaryCollision_def]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hge
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 4 * (p₁.E * postEnergy₁ p₁ p₂) ≤ 0) hge]
  · by_contra! hge
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 4 * (p₁.E * postEnergy₁ p₁ p₂))
      hlt.le]

/-- For a bradyon $p_2$ ($\mu_2 \ge 0$) in a valid binary collision, its energy reverses sign
($E_2 E_2' < 0$) if and only if the collision is tachyonic. -/
theorem propTachColi_right {p₁ p₂ : RelativisticParticle}
    (hb : p₂.IsBradyon) (hv : IsValidBinaryCollision p₁ p₂) :
    p₂.E * postEnergy₂ p₁ p₂ < 0 ↔ IsTachyonicBinaryCollision p₁ p₂ := by
  rw [postEnergy₂_eq_postEnergy₁_swap]
  exact (propTachColi_left hb hv.symm).trans
    ⟨IsTachyonicBinaryCollision.symm, IsTachyonicBinaryCollision.symm⟩

/-! ### Example of a zero-energy tachyonic binary collision -/

/-- Stationary unit-mass particle $(E_1, P_1) = (1, 0)$ in the zero-energy tachyonic collision
example. -/
def zeroEnergyExampleParticle₁ : RelativisticParticle := ⟨1, 0, one_ne_zero⟩

/-- Left-moving negative-energy massless particle $(E_2, P_2) = (-1, 1)$ in the zero-energy
tachyonic collision example. -/
def zeroEnergyExampleParticle₂ : RelativisticParticle := ⟨-1, 1, by norm_num⟩

@[simp, grind =] theorem zeroEnergyExampleParticle₁_E : zeroEnergyExampleParticle₁.E = 1 := rfl
@[simp, grind =] theorem zeroEnergyExampleParticle₁_P : zeroEnergyExampleParticle₁.P = 0 := rfl
@[simp, grind =] theorem zeroEnergyExampleParticle₂_E : zeroEnergyExampleParticle₂.E = -1 := rfl
@[simp, grind =] theorem zeroEnergyExampleParticle₂_P : zeroEnergyExampleParticle₂.P = 1 := rfl

/-- Verification of the zero-energy tachyonic collision between `zeroEnergyExampleParticle₁` and
`zeroEnergyExampleParticle₂`: the total energy vanishes, the collision is tachyonic, the first
particle remains at rest while its energy flips from $+1$ to $-1$, and the massless particle
rebounds with $(E_2', P_2') = (1, 1)$. -/
theorem zeroEnergyExample_collision :
    zeroEnergyExampleParticle₁.sqMass = 1 ∧
      zeroEnergyExampleParticle₂.sqMass = 0 ∧
      zeroEnergyExampleParticle₁.E + zeroEnergyExampleParticle₂.E = 0 ∧
      IsValidBinaryCollision zeroEnergyExampleParticle₁ zeroEnergyExampleParticle₂ ∧
      IsTachyonicBinaryCollision zeroEnergyExampleParticle₁ zeroEnergyExampleParticle₂ ∧
      postEnergy₁ zeroEnergyExampleParticle₁ zeroEnergyExampleParticle₂ = -1 ∧
      postMomentum₁ zeroEnergyExampleParticle₁ zeroEnergyExampleParticle₂ = 0 ∧
      postEnergy₂ zeroEnergyExampleParticle₁ zeroEnergyExampleParticle₂ = 1 ∧
      postMomentum₂ zeroEnergyExampleParticle₁ zeroEnergyExampleParticle₂ = 1 := by
  simp only [zeroEnergyExampleParticle₁, zeroEnergyExampleParticle₂,
    isValidBinaryCollision_iff, isTachyonicBinaryCollision_def,
    postEnergy₁_def, postMomentum₁_def, postEnergy₂_def, postMomentum₂_def,
    postSigma₁_def, postRho₁_def, postSigma₂_def, postRho₂_def,
    RelativisticParticle.sqMass_mk, RelativisticParticle.sigma_mk, RelativisticParticle.rho_mk]
  norm_num

/-! ### Continuous-time $N$-particle relativistic billiard trajectories and collapse -/

/-- Continuous-time $N$-particle one-dimensional relativistic billiard trajectory on an open time
domain $I \subseteq \mathbb{R}$ with collision-time set $S \subseteq I$:
1. $I$ is open, $S \subseteq I$, and $S \cap [a, b]$ is finite for every compact subinterval
   $[a, b] \subseteq I$;
2. each trajectory $t \mapsto x(t, i)$ is continuous on $I$ and $i \mapsto x(t, i)$ is monotone for
   all $t \in I$;
3. at every collision-free time $t \in I \setminus S$, particle positions are strictly ordered and
   each particle moves freely with locally constant state $p(t, i)$ and velocity
   $\dot{x}_i(t) = v_i(t)$;
4. at every collision time $t \in S$, at least one coincidence occurs, no three particles occupy
   the same spatial point, states are piecewise constant on left and right neighborhoods of $t$
   with pre-collision limit `pMinus` and post-collision state `p t`, non-colliding particles keep
   their states, and every colliding adjacent pair $(i, j)$ satisfies $v_j^- < v_i^-$, nondegenerate
   light-cone sum product, and the binary elastic transition law. -/
def IsRelativisticBilliardTrajectoryOn (N : ℕ) (I S : Set ℝ) (x : ℝ → Fin N → ℝ)
    (p : ℝ → Fin N → RelativisticParticle) : Prop :=
  (IsOpen I ∧ S ⊆ I) ∧
    (∀ a b : ℝ, Set.Icc a b ⊆ I → (S ∩ Set.Icc a b).Finite) ∧
    ((∀ i : Fin N, ContinuousOn (fun t ↦ x t i) I) ∧ (∀ t ∈ I, Monotone (x t))) ∧
    (∀ t ∈ I \ S, StrictMono (x t) ∧
      ∀ i : Fin N, ((fun s ↦ p s i) =ᶠ[𝓝 t] fun _ ↦ p t i) ∧
        HasDerivAt (fun s ↦ x s i) (p t i).velocity t) ∧
    (∀ t ∈ S, ¬ StrictMono (x t) ∧ (∀ y : ℝ, {i : Fin N | x t i = y}.ncard ≤ 2) ∧
      ∃ pMinus : Fin N → RelativisticParticle,
        (∀ i : Fin N, (fun s ↦ p s i) =ᶠ[𝓝[<] t] fun _ ↦ pMinus i) ∧
        (∀ i : Fin N, (fun s ↦ p s i) =ᶠ[𝓝[>] t] fun _ ↦ p t i) ∧
        (∀ i : Fin N, (∀ j : Fin N, j ≠ i → x t j ≠ x t i) → p t i = pMinus i) ∧
        (∀ (i j : Fin N), i.val + 1 = j.val → x t i = x t j →
          (pMinus j).velocity < (pMinus i).velocity ∧
            IsValidBinaryCollision (pMinus i) (pMinus j) ∧
            (p t i).E = postEnergy₁ (pMinus i) (pMinus j) ∧
            (p t i).P = postMomentum₁ (pMinus i) (pMinus j) ∧
            (p t j).E = postEnergy₂ (pMinus i) (pMinus j) ∧
            (p t j).P = postMomentum₂ (pMinus i) (pMinus j)))

theorem isRelativisticBilliardTrajectoryOn_def (N : ℕ) (I S : Set ℝ) (x : ℝ → Fin N → ℝ)
    (p : ℝ → Fin N → RelativisticParticle) :
    IsRelativisticBilliardTrajectoryOn N I S x p ↔
      (IsOpen I ∧ S ⊆ I) ∧
        (∀ a b : ℝ, Set.Icc a b ⊆ I → (S ∩ Set.Icc a b).Finite) ∧
        ((∀ i : Fin N, ContinuousOn (fun t ↦ x t i) I) ∧ (∀ t ∈ I, Monotone (x t))) ∧
        (∀ t ∈ I \ S, StrictMono (x t) ∧
          ∀ i : Fin N, ((fun s ↦ p s i) =ᶠ[𝓝 t] fun _ ↦ p t i) ∧
            HasDerivAt (fun s ↦ x s i) (p t i).velocity t) ∧
        (∀ t ∈ S, ¬ StrictMono (x t) ∧ (∀ y : ℝ, {i : Fin N | x t i = y}.ncard ≤ 2) ∧
          ∃ pMinus : Fin N → RelativisticParticle,
            (∀ i : Fin N, (fun s ↦ p s i) =ᶠ[𝓝[<] t] fun _ ↦ pMinus i) ∧
            (∀ i : Fin N, (fun s ↦ p s i) =ᶠ[𝓝[>] t] fun _ ↦ p t i) ∧
            (∀ i : Fin N, (∀ j : Fin N, j ≠ i → x t j ≠ x t i) → p t i = pMinus i) ∧
            (∀ (i j : Fin N), i.val + 1 = j.val → x t i = x t j →
              (pMinus j).velocity < (pMinus i).velocity ∧
                IsValidBinaryCollision (pMinus i) (pMinus j) ∧
                (p t i).E = postEnergy₁ (pMinus i) (pMinus j) ∧
                (p t i).P = postMomentum₁ (pMinus i) (pMinus j) ∧
                (p t j).E = postEnergy₂ (pMinus i) (pMinus j) ∧
                (p t j).P = postMomentum₂ (pMinus i) (pMinus j))) := Iff.rfl

/-- Global continuous-time $N$-particle relativistic billiard trajectory defined for all
$t \in \mathbb{R}$. -/
def IsFullRelativisticBilliardTrajectory (N : ℕ) (S : Set ℝ) (x : ℝ → Fin N → ℝ)
    (p : ℝ → Fin N → RelativisticParticle) : Prop :=
  IsRelativisticBilliardTrajectoryOn N Set.univ S x p

theorem isFullRelativisticBilliardTrajectory_iff (N : ℕ) (S : Set ℝ) (x : ℝ → Fin N → ℝ)
    (p : ℝ → Fin N → RelativisticParticle) :
    IsFullRelativisticBilliardTrajectory N S x p ↔
      IsRelativisticBilliardTrajectoryOn N Set.univ S x p := Iff.rfl

/-- A collision-time set $S \subseteq \mathbb{R}$ exhibits finite-time collapse if infinitely many
collision times occur inside some bounded closed interval $[a, b]$. -/
def HasFiniteTimeCollapse (S : Set ℝ) : Prop :=
  ∃ a b : ℝ, (S ∩ Set.Icc a b).Infinite

theorem hasFiniteTimeCollapse_iff (S : Set ℝ) :
    HasFiniteTimeCollapse S ↔ ∃ a b : ℝ, (S ∩ Set.Icc a b).Infinite := Iff.rfl

/-- Every global relativistic billiard trajectory defined on all of $\mathbb{R}$ is free of
finite-time collapse. -/
theorem not_hasFiniteTimeCollapse_of_full {N : ℕ} {S : Set ℝ} {x : ℝ → Fin N → ℝ}
    {p : ℝ → Fin N → RelativisticParticle}
    (h : IsFullRelativisticBilliardTrajectory N S x p) :
    ¬ HasFiniteTimeCollapse S := by
  rintro ⟨a, b, hinf⟩
  exact hinf (h.2.1 a b (Set.subset_univ _))

private lemma not_three_coincident {N : ℕ} {pos : Fin N → ℝ}
    (hcard : ∀ y : ℝ, {i : Fin N | pos i = y}.ncard ≤ 2)
    {a b c : Fin N} (hab : a < b) (hbc : b < c)
    (ha : pos a = pos b) (hc : pos c = pos b) : False := by
  classical
  let T : Finset (Fin N) := {a, b, c}
  have hT_card : T.card = 3 := by simp [T, hab.ne, hbc.ne, (hab.trans hbc).ne]
  have hsub : (T : Set (Fin N)) ⊆ {i : Fin N | pos i = pos b} := by
    intro k hk
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, T] at hk
    rcases hk with rfl | rfl | rfl
    · exact ha
    · rfl
    · exact hc
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hT_card] at hle
  linarith [hcard (pos b)]

private lemma adj_of_lt_of_pos_eq {N : ℕ} {pos : Fin N → ℝ}
    (hmono : Monotone pos) (hcard : ∀ y : ℝ, {i : Fin N | pos i = y}.ncard ≤ 2)
    {i j : Fin N} (hij : i < j) (heq : pos i = pos j) :
    i.val + 1 = j.val := by
  by_contra hne
  have hlt : i.val + 1 < j.val := by omega
  let m : Fin N := ⟨i.val + 1, lt_trans hlt j.isLt⟩
  have him : i < m := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
  have hmj : m < j := Fin.lt_def.mpr hlt
  have hpos_im : pos i = pos m := le_antisymm (hmono him.le) (heq ▸ hmono hmj.le)
  exact not_three_coincident hcard him hmj hpos_im (heq.symm.trans hpos_im)

private lemma sum_eq_of_binary_collision_step {N : ℕ} {pos : Fin N → ℝ}
    {pPost pMinus : Fin N → RelativisticParticle} (qty : RelativisticParticle → ℝ)
    (hmono : Monotone pos) (hcard : ∀ y : ℝ, {i : Fin N | pos i = y}.ncard ≤ 2)
    (hstay : ∀ i : Fin N, (∀ j : Fin N, j ≠ i → pos j ≠ pos i) → pPost i = pMinus i)
    (hpair : ∀ i j : Fin N, i.val + 1 = j.val → pos i = pos j →
      qty (pPost i) + qty (pPost j) = qty (pMinus i) + qty (pMinus j)) :
    ∑ i : Fin N, qty (pPost i) = ∑ i : Fin N, qty (pMinus i) := by
  classical
  let Δ : Fin N → ℝ := fun i ↦ qty (pPost i) - qty (pMinus i)
  let δ : ℕ → ℝ := fun k ↦
    if hk : k + 1 < N then
      if pos ⟨k, Nat.lt_of_succ_lt hk⟩ = pos ⟨k + 1, hk⟩ then
        Δ ⟨k, Nat.lt_of_succ_lt hk⟩
      else 0
    else 0
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else δ (k - 1)
  have hg_succ : ∀ k : ℕ, g (k + 1) = δ k := fun k ↦ by simp [g]
  have hg_N : g N = 0 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rfl
    · simp [g, hN.ne', δ, show ¬ (N - 1 + 1 < N) by omega]
  have htele : ∀ i : Fin N, Δ i = g (i.val + 1) - g i.val := by
    intro i
    rw [hg_succ]
    by_cases hex : ∃ j : Fin N, j ≠ i ∧ pos j = pos i
    · obtain ⟨j, hj_ne, hj_eq⟩ := hex
      rcases hj_ne.lt_or_gt with hji | hij
      · have hadj : j.val + 1 = i.val := adj_of_lt_of_pos_eq hmono hcard hji hj_eq
        have hipos : 0 < i.val := by omega
        have hi_ne : i.val ≠ 0 := hipos.ne'
        have hi_pred : i.val - 1 = j.val := by omega
        have hk_lt : i.val - 1 + 1 < N := (Nat.sub_add_cancel hipos).symm ▸ i.isLt
        have hj_fin : (⟨i.val - 1, Nat.lt_of_succ_lt hk_lt⟩ : Fin N) = j := Fin.ext hi_pred
        have hi_fin : (⟨i.val - 1 + 1, hk_lt⟩ : Fin N) = i := Fin.ext (Nat.sub_add_cancel hipos)
        have hg_i : g i.val = Δ j := by
          simp only [g, hi_ne, ↓reduceIte, δ, hk_lt, ↓reduceDIte, hj_fin, hi_fin, hj_eq]
        have hδ_i : δ i.val = 0 := by
          simp only [δ]
          split_ifs with hk hpos_eq
          · exfalso
            let j' : Fin N := ⟨i.val + 1, hk⟩
            have hij' : i < j' := Fin.lt_def.mpr (Nat.lt_succ_self i.val)
            exact not_three_coincident hcard hji hij' hj_eq hpos_eq.symm
          · rfl
          · rfl
        have hsum_ij := hpair j i hadj hj_eq
        rw [hδ_i, hg_i]; dsimp only [Δ]; linarith
      · have hadj : i.val + 1 = j.val := adj_of_lt_of_pos_eq hmono hcard hij hj_eq.symm
        have hk_lt : i.val + 1 < N := hadj.symm ▸ j.isLt
        have hj_fin : (⟨i.val + 1, hk_lt⟩ : Fin N) = j := Fin.ext hadj
        have hδ_i : δ i.val = Δ i := by
          have hi_self : (⟨i.val, Nat.lt_of_succ_lt hk_lt⟩ : Fin N) = i := rfl
          simp only [δ, hk_lt, ↓reduceDIte, hj_fin, hi_self, hj_eq.symm, ↓reduceIte]
        have hg_i : g i.val = 0 := by
          rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
          · simp [g, hi0]
          · have hi_ne : i.val ≠ 0 := hipos.ne'
            have hk_pred : i.val - 1 + 1 < N := (Nat.sub_add_cancel hipos).symm ▸ i.isLt
            simp only [g, hi_ne, ↓reduceIte, δ, hk_pred, ↓reduceDIte]
            split_ifs with hpos_eq
            · exfalso
              let j' : Fin N := ⟨i.val - 1, Nat.lt_of_succ_lt hk_pred⟩
              have hj'i : j' < i := Fin.lt_def.mpr (Nat.sub_lt hipos Nat.one_pos)
              have hi_fin : (⟨i.val - 1 + 1, hk_pred⟩ : Fin N) = i :=
                Fin.ext (Nat.sub_add_cancel hipos)
              rw [hi_fin] at hpos_eq
              exact not_three_coincident hcard hj'i hij hpos_eq hj_eq
            · rfl
        rw [hδ_i, hg_i, sub_zero]
    · push Not at hex
      have hΔ0 : Δ i = 0 := by dsimp only [Δ]; rw [hstay i hex, sub_self]
      have hδ_i : δ i.val = 0 := by
        simp only [δ]
        split_ifs with hk hpos_eq
        · exfalso
          let j' : Fin N := ⟨i.val + 1, hk⟩
          have hj'_ne : j' ≠ i := Fin.ne_of_val_ne (Nat.succ_ne_self i.val)
          exact hex j' hj'_ne hpos_eq.symm
        · rfl
        · rfl
      have hg_i : g i.val = 0 := by
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · simp [g, hi0]
        · have hi_ne : i.val ≠ 0 := hipos.ne'
          have hk_pred : i.val - 1 + 1 < N := (Nat.sub_add_cancel hipos).symm ▸ i.isLt
          simp only [g, hi_ne, ↓reduceIte, δ, hk_pred, ↓reduceDIte]
          split_ifs with hpos_eq
          · exfalso
            let j' : Fin N := ⟨i.val - 1, Nat.lt_of_succ_lt hk_pred⟩
            have hj'_ne : j' ≠ i := Fin.ne_of_val_ne (Nat.sub_lt hipos Nat.one_pos).ne
            have hi_fin : (⟨i.val - 1 + 1, hk_pred⟩ : Fin N) = i :=
              Fin.ext (Nat.sub_add_cancel hipos)
            rw [hi_fin] at hpos_eq
            exact hex j' hj'_ne hpos_eq
          · rfl
      rw [hΔ0, hδ_i, hg_i, sub_zero]
  have hsum_zero : ∑ i : Fin N, Δ i = 0 := by
    calc
      ∑ i : Fin N, Δ i = ∑ i : Fin N, (g (i.val + 1) - g i.val) :=
        Finset.sum_congr rfl fun i _ ↦ htele i
      _ = ∑ k ∈ Finset.range N, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) N
      _ = g N - g 0 := Finset.sum_range_sub g N
      _ = 0 := by rw [hg_N]; exact sub_self 0
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  exact hsum_zero

private lemma constant_on_preconnected_of_trajectory_invariant {N : ℕ} {I S : Set ℝ}
    {x : ℝ → Fin N → ℝ} {p : ℝ → Fin N → RelativisticParticle}
    (h : IsRelativisticBilliardTrajectoryOn N I S x p) (hI : IsPreconnected I)
    (obs : (Fin N → RelativisticParticle) → ℝ)
    (hstep : ∀ t ∈ S, ∀ pMinus : Fin N → RelativisticParticle,
      (∀ i : Fin N, (∀ j : Fin N, j ≠ i → x t j ≠ x t i) → p t i = pMinus i) →
      (∀ i j : Fin N, i.val + 1 = j.val → x t i = x t j →
        (pMinus j).velocity < (pMinus i).velocity ∧
          IsValidBinaryCollision (pMinus i) (pMinus j) ∧
          (p t i).E = postEnergy₁ (pMinus i) (pMinus j) ∧
          (p t i).P = postMomentum₁ (pMinus i) (pMinus j) ∧
          (p t j).E = postEnergy₂ (pMinus i) (pMinus j) ∧
          (p t j).P = postMomentum₂ (pMinus i) (pMinus j)) →
      obs (p t) = obs pMinus)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    obs (p t₁) = obs (p t₂) := by
  have hI_open : IsOpen I := h.1.1
  have hloc : ∀ t ∈ I, ∀ᶠ s in 𝓝 t, obs (p s) = obs (p t) := by
    intro t ht
    by_cases htS : t ∈ S
    · obtain ⟨-, -, pMinus, hleft, hright, hstay, hcol⟩ := h.2.2.2.2 t htS
      have hobs_eq : obs (p t) = obs pMinus := hstep t htS pMinus hstay hcol
      have hL : ∀ᶠ s in 𝓝[<] t, p s = pMinus := by
        filter_upwards [Filter.eventually_all.mpr hleft] with s hs
        exact funext hs
      have hR : ∀ᶠ s in 𝓝[>] t, p s = p t := by
        filter_upwards [Filter.eventually_all.mpr hright] with s hs
        exact funext hs
      rw [eventually_nhdsWithin_iff] at hL hR
      filter_upwards [hL, hR] with s hsL hsR
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · rw [hsL hlt, hobs_eq]
      · rfl
      · rw [hsR hgt]
    · have hfree := (h.2.2.2.1 t ⟨ht, htS⟩).2
      have hall : ∀ i : Fin N, ∀ᶠ s in 𝓝 t, p s i = p t i := fun i ↦ (hfree i).1
      filter_upwards [Filter.eventually_all.mpr hall] with s hs
      rw [funext hs]
  let U : Set ℝ := {t ∈ I | obs (p t) = obs (p t₁)}
  let V : Set ℝ := {t ∈ I | obs (p t) ≠ obs (p t₁)}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht, hval⟩
    filter_upwards [hI_open.mem_nhds ht, hloc t ht] with s hsI hseq
    exact ⟨hsI, hseq.trans hval⟩
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro t ⟨ht, hne⟩
    filter_upwards [hI_open.mem_nhds ht, hloc t ht] with s hsI hseq
    exact ⟨hsI, fun hval ↦ hne (hseq.symm.trans hval)⟩
  have hcov : I ⊆ U ∪ V := fun t ht ↦
    (eq_or_ne (obs (p t)) (obs (p t₁))).imp (fun heq ↦ ⟨ht, heq⟩) (fun hne ↦ ⟨ht, hne⟩)
  have hU_nonempty : (I ∩ U).Nonempty := ⟨t₁, ht₁, ht₁, rfl⟩
  by_contra hne
  have hV_nonempty : (I ∩ V).Nonempty := ⟨t₂, ht₂, ht₂, Ne.symm hne⟩
  obtain ⟨t, -, ⟨-, heq⟩, ⟨-, hneq⟩⟩ := hI U V hU_open hV_open hcov hU_nonempty hV_nonempty
  exact hneq heq

/-- Along any continuous-time relativistic billiard trajectory on a preconnected open time domain
$I \subseteq \mathbb{R}$, each particle's squared mass $\mu_i(t) = E_i(t)^2 - P_i(t)^2$ is
constant. -/
theorem sqMass_eq_of_isRelativisticBilliardTrajectoryOn {N : ℕ} {I S : Set ℝ}
    {x : ℝ → Fin N → ℝ} {p : ℝ → Fin N → RelativisticParticle}
    (h : IsRelativisticBilliardTrajectoryOn N I S x p) (hI : IsPreconnected I)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (i : Fin N) :
    (p t₁ i).sqMass = (p t₂ i).sqMass := by
  refine constant_on_preconnected_of_trajectory_invariant h hI (fun q ↦ (q i).sqMass) ?_ ht₁ ht₂
  intro t htS pMinus hstay hcol
  have hmono : Monotone (x t) := h.2.2.1.2 t (h.1.2 htS)
  have hcard : ∀ y : ℝ, {k : Fin N | x t k = y}.ncard ≤ 2 := (h.2.2.2.2 t htS).2.1
  by_cases hex : ∃ j : Fin N, j ≠ i ∧ x t j = x t i
  · obtain ⟨j, hj_ne, hj_eq⟩ := hex
    rcases hj_ne.lt_or_gt with hji | hij
    · have hadj : j.val + 1 = i.val := adj_of_lt_of_pos_eq hmono hcard hji hj_eq
      obtain ⟨-, hv, -, -, hEj, hPj⟩ := hcol j i hadj hj_eq
      rw [RelativisticParticle.sqMass_def, hEj, hPj, postSqMass₂_eq hv]
    · have hadj : i.val + 1 = j.val := adj_of_lt_of_pos_eq hmono hcard hij hj_eq.symm
      obtain ⟨-, hv, hEi, hPi, -, -⟩ := hcol i j hadj hj_eq.symm
      rw [RelativisticParticle.sqMass_def, hEi, hPi, postSqMass₁_eq hv]
  · push Not at hex
    rw [hstay i hex]

/-- Along any continuous-time relativistic billiard trajectory on a preconnected open time domain
$I \subseteq \mathbb{R}$, the total energy $\sum_i E_i(t)$ is conserved. -/
theorem sum_energy_eq_of_isRelativisticBilliardTrajectoryOn {N : ℕ} {I S : Set ℝ}
    {x : ℝ → Fin N → ℝ} {p : ℝ → Fin N → RelativisticParticle}
    (h : IsRelativisticBilliardTrajectoryOn N I S x p) (hI : IsPreconnected I)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ∑ i : Fin N, (p t₁ i).E = ∑ i : Fin N, (p t₂ i).E := by
  refine constant_on_preconnected_of_trajectory_invariant h hI
    (fun q ↦ ∑ i : Fin N, (q i).E) ?_ ht₁ ht₂
  intro t htS pMinus hstay hcol
  have hmono : Monotone (x t) := h.2.2.1.2 t (h.1.2 htS)
  have hcard : ∀ y : ℝ, {k : Fin N | x t k = y}.ncard ≤ 2 := (h.2.2.2.2 t htS).2.1
  exact sum_eq_of_binary_collision_step RelativisticParticle.E hmono hcard hstay
    fun i j hadj heq ↦ by
      obtain ⟨-, hv, hEi, -, hEj, -⟩ := hcol i j hadj heq
      rw [hEi, hEj, postEnergy_add_eq hv]

/-- Along any continuous-time relativistic billiard trajectory on a preconnected open time domain
$I \subseteq \mathbb{R}$, the total momentum $\sum_i P_i(t)$ is conserved. -/
theorem sum_momentum_eq_of_isRelativisticBilliardTrajectoryOn {N : ℕ} {I S : Set ℝ}
    {x : ℝ → Fin N → ℝ} {p : ℝ → Fin N → RelativisticParticle}
    (h : IsRelativisticBilliardTrajectoryOn N I S x p) (hI : IsPreconnected I)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ∑ i : Fin N, (p t₁ i).P = ∑ i : Fin N, (p t₂ i).P := by
  refine constant_on_preconnected_of_trajectory_invariant h hI
    (fun q ↦ ∑ i : Fin N, (q i).P) ?_ ht₁ ht₂
  intro t htS pMinus hstay hcol
  have hmono : Monotone (x t) := h.2.2.1.2 t (h.1.2 htS)
  have hcard : ∀ y : ℝ, {k : Fin N | x t k = y}.ncard ≤ 2 := (h.2.2.2.2 t htS).2.1
  exact sum_eq_of_binary_collision_step RelativisticParticle.P hmono hcard hstay
    fun i j hadj heq ↦ by
      obtain ⟨-, hv, -, hPi, -, hPj⟩ := hcol i j hadj heq
      rw [hPi, hPj, postMomentum_add_eq hv]

/-- Conservation of individual squared masses along a global relativistic billiard trajectory. -/
theorem sqMass_eq_of_full {N : ℕ} {S : Set ℝ} {x : ℝ → Fin N → ℝ}
    {p : ℝ → Fin N → RelativisticParticle}
    (h : IsFullRelativisticBilliardTrajectory N S x p) (t₁ t₂ : ℝ) (i : Fin N) :
    (p t₁ i).sqMass = (p t₂ i).sqMass :=
  sqMass_eq_of_isRelativisticBilliardTrajectoryOn h isPreconnected_univ (Set.mem_univ t₁)
    (Set.mem_univ t₂) i

/-- Conservation of total energy along a global relativistic billiard trajectory. -/
theorem sum_energy_eq_of_full {N : ℕ} {S : Set ℝ} {x : ℝ → Fin N → ℝ}
    {p : ℝ → Fin N → RelativisticParticle}
    (h : IsFullRelativisticBilliardTrajectory N S x p) (t₁ t₂ : ℝ) :
    ∑ i : Fin N, (p t₁ i).E = ∑ i : Fin N, (p t₂ i).E :=
  sum_energy_eq_of_isRelativisticBilliardTrajectoryOn h isPreconnected_univ (Set.mem_univ t₁)
    (Set.mem_univ t₂)

/-- Conservation of total momentum along a global relativistic billiard trajectory. -/
theorem sum_momentum_eq_of_full {N : ℕ} {S : Set ℝ} {x : ℝ → Fin N → ℝ}
    {p : ℝ → Fin N → RelativisticParticle}
    (h : IsFullRelativisticBilliardTrajectory N S x p) (t₁ t₂ : ℝ) :
    ∑ i : Fin N, (p t₁ i).P = ∑ i : Fin N, (p t₂ i).P :=
  sum_momentum_eq_of_isRelativisticBilliardTrajectoryOn h isPreconnected_univ (Set.mem_univ t₁)
    (Set.mem_univ t₂)

/-- Explicit $3$-particle global relativistic billiard trajectory on $\mathbb{R}$ with a nonempty
collision set $S = \{0\}$ (realizing a tachyonic collision between a negative-energy massless
particle and a stationary massive bradyon at $t = 0$, alongside a stationary third particle). -/
theorem exists_nontrivial_isFullRelativisticBilliardTrajectory :
    ∃ (S : Set ℝ) (x : ℝ → Fin 3 → ℝ) (p : ℝ → Fin 3 → RelativisticParticle),
      S.Nonempty ∧ IsFullRelativisticBilliardTrajectory 3 S x p := by
  let pPre0 : RelativisticParticle := ⟨-1, -1, by norm_num⟩
  let pPost0 : RelativisticParticle := ⟨1, -1, one_ne_zero⟩
  let pPre1 : RelativisticParticle := ⟨1, 0, one_ne_zero⟩
  let pPost1 : RelativisticParticle := ⟨-1, 0, by norm_num⟩
  let pSpec : RelativisticParticle := ⟨1, 0, one_ne_zero⟩
  let pMinus : Fin 3 → RelativisticParticle := fun i ↦
    if i.val = 0 then pPre0 else if i.val = 1 then pPre1 else pSpec
  let pPlus : Fin 3 → RelativisticParticle := fun i ↦
    if i.val = 0 then pPost0 else if i.val = 1 then pPost1 else pSpec
  let x : ℝ → Fin 3 → ℝ := fun t i ↦
    if i.val = 0 then -|t| else if i.val = 1 then 0 else 1
  let p : ℝ → Fin 3 → RelativisticParticle := fun t ↦ if t < 0 then pMinus else pPlus
  refine ⟨{0}, x, p, Set.singleton_nonempty 0, ?_⟩
  refine ⟨⟨isOpen_univ, Set.subset_univ _⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b _
    exact (Set.finite_singleton 0).subset Set.inter_subset_left
  · intro i
    fin_cases i
    · exact continuous_abs.neg.continuousOn
    · exact continuousOn_const
    · exact continuousOn_const
  · intro t _ i j hij
    have habs : 0 ≤ |t| := abs_nonneg t
    fin_cases i <;> fin_cases j <;> dsimp [x] at hij ⊢ <;>
      first | omega | linarith
  · intro t ht
    have ht0 : t ≠ 0 := ht.2
    refine ⟨?_, ?_⟩
    · intro i j hij
      have habs : 0 < |t| := abs_pos.mpr ht0
      fin_cases i <;> fin_cases j <;>
        (try exact (lt_irrefl _ hij).elim) <;>
        (try exact (Nat.not_lt_zero _ hij).elim) <;>
        (try { change (2 : ℕ) < 1 at hij; omega }) <;>
        dsimp [x] <;> linarith
    · rcases ht0.lt_or_gt with hlt | hgt
      · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 t := Iio_mem_nhds hlt
        intro i
        have hp_ev : (fun s ↦ p s i) =ᶠ[𝓝 t] fun _ ↦ p t i := by
          filter_upwards [hmem] with s hs
          simp [p, Set.mem_Iio.mp hs, hlt]
        refine ⟨hp_ev, ?_⟩
        fin_cases i <;> dsimp only
        · rw [show (p t ⟨0, by decide⟩).velocity = 1 by simp [p, hlt, pMinus, pPre0]]
          refine (hasDerivAt_id' t).congr_of_eventuallyEq ?_
          filter_upwards [hmem] with s hs
          change -|s| = s
          rw [abs_of_neg (Set.mem_Iio.mp hs), neg_neg]
        · rw [show (p t ⟨1, by decide⟩).velocity = 0 by simp [p, hlt, pMinus, pPre1]]
          exact hasDerivAt_const t (0 : ℝ)
        · rw [show (p t ⟨2, by decide⟩).velocity = 0 by simp [p, hlt, pMinus, pSpec]]
          exact hasDerivAt_const t (1 : ℝ)
      · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hgt
        have ht' : ¬ t < 0 := not_lt.mpr hgt.le
        intro i
        have hp_ev : (fun s ↦ p s i) =ᶠ[𝓝 t] fun _ ↦ p t i := by
          filter_upwards [hmem] with s hs
          have hs' : ¬ s < 0 := not_lt.mpr (Set.mem_Ioi.mp hs).le
          simp [p, hs', ht']
        refine ⟨hp_ev, ?_⟩
        fin_cases i <;> dsimp only
        · rw [show (p t ⟨0, by decide⟩).velocity = -1 by simp [p, ht', pPlus, pPost0]]
          refine (hasDerivAt_id' t).neg.congr_of_eventuallyEq ?_
          filter_upwards [hmem] with s hs
          change -|s| = -s
          rw [abs_of_pos (Set.mem_Ioi.mp hs)]
        · rw [show (p t ⟨1, by decide⟩).velocity = 0 by simp [p, ht', pPlus, pPost1]]
          exact hasDerivAt_const t (0 : ℝ)
        · rw [show (p t ⟨2, by decide⟩).velocity = 0 by simp [p, ht', pPlus, pSpec]]
          exact hasDerivAt_const t (1 : ℝ)
  · intro t ht
    rw [Set.mem_singleton_iff] at ht
    subst ht
    refine ⟨?_, ?_, pMinus, ?_, ?_, ?_, ?_⟩
    · intro hsm
      have hlt : x 0 0 < x 0 1 := hsm (by decide : (0 : Fin 3) < 1)
      simp [x] at hlt
    · intro y
      have hsub : {i : Fin 3 | x 0 i = y} ⊆ ({0, 1} : Set (Fin 3)) ∨
          {i : Fin 3 | x 0 i = y} ⊆ ({2} : Set (Fin 3)) := by
        by_cases hy : y = 0
        · left
          intro i hi
          fin_cases i
          · simp
          · simp
          · simp [x, hy] at hi
        · right
          intro i hi
          fin_cases i
          · exfalso; apply hy; simpa [x] using hi.symm
          · exfalso; apply hy; simpa [x] using hi.symm
          · simp
      rcases hsub with h01 | h2
      · refine (Set.ncard_le_ncard h01 (Set.toFinite _)).trans ?_
        rw [show ({0, 1} : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) by simp,
          Set.ncard_coe_finset]
        decide
      · exact (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (by simp)
    · intro i
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards with s hs
      simp [p, Set.mem_Iio.mp hs]
    · intro i
      rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards with s hs
      have hs' : ¬ s < 0 := not_lt.mpr (Set.mem_Ioi.mp hs).le
      simp [p, hs']
    · intro i hno
      fin_cases i
      · exact (hno 1 (by decide) (by simp [x])).elim
      · exact (hno 0 (by decide) (by simp [x])).elim
      · simp [p, pPlus, pMinus]
    · intro i j hadj hxij
      have hij01 : i = 0 ∧ j = 1 := by
        fin_cases i <;> fin_cases j <;> simp [x] at hadj hxij ⊢
      rcases hij01 with ⟨rfl, rfl⟩
      simp only [p, lt_irrefl, ↓reduceIte, pPlus, pMinus, Fin.val_zero, Fin.val_one,
        one_ne_zero, pPre0, pPre1, pPost0, pPost1, isValidBinaryCollision_iff,
        postEnergy₁_def, postMomentum₁_def, postEnergy₂_def, postMomentum₂_def,
        postSigma₁_def, postRho₁_def, postSigma₂_def, postRho₂_def,
        RelativisticParticle.velocity_mk, RelativisticParticle.sigma_mk,
        RelativisticParticle.rho_mk]
      norm_num

end Papers.arxiv_2504_00166

end
