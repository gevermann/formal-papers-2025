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

public import Papers.arxiv_2504_00166.MirrorMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Bilateral Mirror System Orbits, Conservation Laws, and Continuous-Time Billiard Embedding

Formalization of the bilateral ($\mathbb{Z}$-indexed) mirror system dynamics, the discrete constant
of motion, the position rational function $L(\sigma)$, the universal dwell-time lower bound across
all discriminant regimes, global continuous-time $4$-particle billiard trajectories, finite-time
collapse exclusion, and canonical initial-value constructors from Section 4 (and the scaling ratio
of Section 5) of Alfonso Artigue, *Relativistic one-dimensional billiards* (`arXiv:2504.00166v1`),
under standard Lean axioms.

For a symmetric $4$-particle relativistic billiard with outer squared mass $\mu > 0$, massless
middle particles $\mu_2 = \mu_3 = 0$, conserved half-energy $\mathcal{E} = E_1 + E_2$, and spatial
reflection symmetry $x_1 = -x_4 < 0$, $x_2 = -x_3$, each simultaneous $1$-$2$ and $3$-$4$ collision
followed by the central $2$-$3$ momentum exchange at $x = 0$ induces the one-dimensional recurrence
$\sigma_1^{n + 1} = f(\sigma_1^n) = \mu / (2 \mathcal{E} - \sigma_1^n)$ coupled to
$x_1^{n + 1} = x_1^n (\mu / (\sigma_1^n)^2)$ and $t_{n + 1} = t_n - x_1^n - x_1^{n + 1}$.

## Main declarations

- `MirrorOrbit`, `instNontrivialMirrorOrbit`: bundled
  bilateral $4$-particle mirror orbit over $\mathbb{Z}$ together with derived observables
  (`discriminant`, `rho₁`, `E₁`, `P₁`, `v₁`, `E₂`, `x₄`, `tau`, `tMid`).
- `Papers.arxiv_2504_00166.MirrorOrbit.constOfMotion`, `Papers.arxiv_2504_00166.MirrorOrbit.kappa`,
  `Papers.arxiv_2504_00166.MirrorOrbit.lemSuperRecurrencia`, `Papers.arxiv_2504_00166.mirrorPosFun`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_eq_mirrorPosFun`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_div_x₁_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_succ_div_x₁_zero`: invariance of
  $x_1^n E_2^n / \sigma_1^n$ over $n \in \mathbb{Z}$ and rational recovery of $x_1^n$ from
  $\sigma_1^n$.
- `Papers.arxiv_2504_00166.abs_quadratic_le_mul_add_sq`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tau_lower_bound_pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.le_tau`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tCol_strictMono`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_tCol_atTop`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tendsto_tCol_atBot`,
  `Papers.arxiv_2504_00166.MirrorOrbit.existsUnique_tCol_Ico`,
  `Papers.arxiv_2504_00166.MirrorOrbit.stepIndex`: uniform positive lower bound on inter-collision
  dwell times $\tau_n$ for arbitrary discriminant $\Delta \in \mathbb{R}$, bi-infinite divergence of
  $t_n$, and half-open collision-interval indexing.
- `Papers.arxiv_2504_00166.MirrorOrbit.collisionSet`, `Papers.arxiv_2504_00166.MirrorOrbit.pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.particle`,
  `Papers.arxiv_2504_00166.MirrorOrbit.isFullRelativisticBilliardTrajectory`,
  `Papers.arxiv_2504_00166.MirrorOrbit.not_hasFiniteTimeCollapse`: continuous-time $4$-particle
  relativistic billiard embedding on all of $\mathbb{R}$ and global absence of finite-time collapse.
- `Papers.arxiv_2504_00166.MirrorOrbit.ofInitial`, `Papers.arxiv_2504_00166.exists_mirrorOrbit`,
  `Papers.arxiv_2504_00166.MirrorOrbit.zeroEnergyNegDiscr`,
  `Papers.arxiv_2504_00166.isRegularMirrorInitial_of_sub_sq_lt_discriminant`,
  `Papers.arxiv_2504_00166.isRegularMirrorInitial_energy_of_discriminant_pos`,
  `Papers.arxiv_2504_00166.isRegularMirrorInitial_three_mul_of_discriminant_eq_zero`: canonical
  initial-value orbit constructor and explicit regular witnesses across $\Delta < 0$, $\Delta = 0$,
  and $\Delta > 0$.

## Source correspondence

From `main.tex` (`arXiv:2504.00166v1`):
- Section 4.1 (`\label{secMirrorSystem}`, `\label{secReductionOneDim}`, `\eqref{ecuE2Espejo}`,
  `\eqref{ecuSimpliSigma}`, `\eqref{ecuReduc1Dim}`, `\eqref{ecuVdeSigma}`, lines 488–546, 660–661):
  `Papers.arxiv_2504_00166.MirrorOrbit`, `Papers.arxiv_2504_00166.MirrorOrbit.v₁_eq_P₁_div_E₁`,
  `Papers.arxiv_2504_00166.MirrorOrbit.E₁_add_E₂`, `Papers.arxiv_2504_00166.MirrorOrbit.E₂_succ`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_sub_div_tau_eq_v₁`.
- Section 4.1.2, Lemma 12 (`\label{lemSuperRecurrencia}`, lines 548–585) and Section 5 scaling
  parameter $\kappa$ (lines 960–971): `Papers.arxiv_2504_00166.MirrorOrbit.constOfMotion`,
  `Papers.arxiv_2504_00166.MirrorOrbit.kappa`,
  `Papers.arxiv_2504_00166.MirrorOrbit.lemSuperRecurrencia`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_mul_E₂_div_sigma₁`.
- Section 4.2 finite-time collapse freedom (lines 697–702):
  `Papers.arxiv_2504_00166.MirrorOrbit.isFullRelativisticBilliardTrajectory`,
  `Papers.arxiv_2504_00166.MirrorOrbit.not_hasFiniteTimeCollapse`.
- Section 4.3 position formula (`\eqref{ecuXnRecu}`, `\eqref{ecuFuncionL}`, lines 795–816):
  `Papers.arxiv_2504_00166.mirrorPosFun`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_eq_constOfMotion_mul_sigma₁_div_E₂`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_eq_mirrorPosFun`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_div_x₁_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.x₁_succ_div_x₁_zero`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2504_00166

/-! ### Bundled bilateral mirror system orbits and discrete observables -/

/-- Full bilateral ($\mathbb{Z}$-indexed) orbit of a symmetric $4$-particle relativistic mirror
system with outer squared mass $\mu > 0$, massless inner particles, and conserved half-system
energy $\mathcal{E} = E_1 + E_2$. -/
@[ext]
structure MirrorOrbit where
  /-- Common squared mass $\mu > 0$ of the outer particles $1$ and $4$. -/
  μ : ℝ
  /-- Conserved half-system energy $\mathcal{E} = E_1 + E_2$. -/
  ℰ : ℝ
  /-- Forward light-cone coordinate $\sigma_1^n$ of particle $1$ on step $n$. -/
  sigma₁ : ℤ → ℝ
  /-- Spatial position $x_1^n < 0$ of particle $1$ at its $n$-th collision with particle $2$. -/
  x₁ : ℤ → ℝ
  /-- Time $t_n$ of the $n$-th simultaneous $1$-$2$ and $3$-$4$ collision. -/
  tCol : ℤ → ℝ
  /-- Positivity of the outer particle squared mass $\mu > 0$. -/
  sqMass_pos : 0 < μ
  /-- Particle $1$ lies strictly on the negative half-line at every collision: $x_1^n < 0$. -/
  x₁_neg : ∀ n : ℤ, x₁ n < 0
  /-- Nonvanishing forward light-cone coordinate $\sigma_1^n \neq 0$ for all $n \in \mathbb{Z}$. -/
  sigma₁_ne_zero : ∀ n : ℤ, sigma₁ n ≠ 0
  /-- Avoidance of the pole $\sigma_1^n \neq 2 \mathcal{E}$ for all $n \in \mathbb{Z}$. -/
  sigma₁_ne_two_mul : ∀ n : ℤ, sigma₁ n ≠ 2 * ℰ
  /-- Fixed-point avoidance $(\sigma_1^n)^2 - 2 \mathcal{E} \sigma_1^n + \mu \neq 0$ for all $n$. -/
  quadratic_ne_zero : ∀ n : ℤ, sigma₁ n ^ 2 - 2 * ℰ * sigma₁ n + μ ≠ 0
  /-- Forward light-cone collision recurrence $\sigma_1^{n + 1} = f(\sigma_1^n)$. -/
  sigma₁_succ : ∀ n : ℤ, sigma₁ (n + 1) = mirrorMap μ ℰ (sigma₁ n)
  /-- Spatial collision recurrence $x_1^{n + 1} = x_1^n (\mu / (\sigma_1^n)^2)$. -/
  x₁_succ : ∀ n : ℤ, x₁ (n + 1) = x₁ n * (μ / sigma₁ n ^ 2)
  /-- Collision-time recurrence $t_{n + 1} = t_n - x_1^n - x_1^{n + 1}$. -/
  tCol_succ : ∀ n : ℤ, tCol (n + 1) = tCol n - x₁ n - x₁ (n + 1)

namespace MirrorOrbit

/-- Discriminant $\Delta = \mathcal{E}^2 - \mu$ of a bilateral mirror orbit. -/
def discriminant (M : MirrorOrbit) : ℝ := mirrorDiscriminant M.μ M.ℰ

/-- Backward light-cone coordinate $\rho_1^n = \mu / \sigma_1^n$ of particle $1$ on step $n$. -/
noncomputable def rho₁ (M : MirrorOrbit) (n : ℤ) : ℝ := M.μ / M.sigma₁ n

/-- Energy $E_1^n = (\sigma_1^n + \rho_1^n) / 2$ of particle $1$ on step $n$. -/
noncomputable def E₁ (M : MirrorOrbit) (n : ℤ) : ℝ := (M.sigma₁ n + M.rho₁ n) / 2

/-- Momentum $P_1^n = (\sigma_1^n - \rho_1^n) / 2$ of particle $1$ on step $n$. -/
noncomputable def P₁ (M : MirrorOrbit) (n : ℤ) : ℝ := (M.sigma₁ n - M.rho₁ n) / 2

/-- Velocity $v_1^n = ((\sigma_1^n)^2 - \mu) / ((\sigma_1^n)^2 + \mu)$ of particle $1$ on step
$n$. -/
noncomputable def v₁ (M : MirrorOrbit) (n : ℤ) : ℝ :=
  (M.sigma₁ n ^ 2 - M.μ) / (M.sigma₁ n ^ 2 + M.μ)

/-- Energy $E_2^n = (2 \mathcal{E} - \sigma_1^n - \mu / \sigma_1^n) / 2$ of the middle massless
particles on step $n$. -/
noncomputable def E₂ (M : MirrorOrbit) (n : ℤ) : ℝ :=
  (2 * M.ℰ - M.sigma₁ n - M.μ / M.sigma₁ n) / 2

/-- Spatial position $x_4^n = -x_1^n > 0$ of particle $4$ at its $n$-th collision. -/
def x₄ (M : MirrorOrbit) (n : ℤ) : ℝ := -M.x₁ n

/-- Dwell time $\tau_n = -x_1^n - x_1^{n + 1} > 0$ elapsed between collisions $n$ and $n + 1$. -/
def tau (M : MirrorOrbit) (n : ℤ) : ℝ := -M.x₁ n - M.x₁ (n + 1)

/-- Time $t_{\mathrm{mid}, n} = t_n - x_1^n$ of the $n$-th central $2$-$3$ collision at $x = 0$. -/
def tMid (M : MirrorOrbit) (n : ℤ) : ℝ := M.tCol n - M.x₁ n

theorem discriminant_def (M : MirrorOrbit) : M.discriminant = mirrorDiscriminant M.μ M.ℰ := rfl
theorem rho₁_def (M : MirrorOrbit) (n : ℤ) : M.rho₁ n = M.μ / M.sigma₁ n := rfl
theorem E₁_def (M : MirrorOrbit) (n : ℤ) : M.E₁ n = (M.sigma₁ n + M.rho₁ n) / 2 := rfl
theorem P₁_def (M : MirrorOrbit) (n : ℤ) : M.P₁ n = (M.sigma₁ n - M.rho₁ n) / 2 := rfl
theorem v₁_def (M : MirrorOrbit) (n : ℤ) :
    M.v₁ n = (M.sigma₁ n ^ 2 - M.μ) / (M.sigma₁ n ^ 2 + M.μ) := rfl
theorem E₂_def (M : MirrorOrbit) (n : ℤ) :
    M.E₂ n = (2 * M.ℰ - M.sigma₁ n - M.μ / M.sigma₁ n) / 2 := rfl
theorem x₄_def (M : MirrorOrbit) (n : ℤ) : M.x₄ n = -M.x₁ n := rfl
theorem tau_def (M : MirrorOrbit) (n : ℤ) : M.tau n = -M.x₁ n - M.x₁ (n + 1) := rfl
theorem tMid_def (M : MirrorOrbit) (n : ℤ) : M.tMid n = M.tCol n - M.x₁ n := rfl

/-- The backward light-cone coordinate $\rho_1^n$ is nonzero for all $n \in \mathbb{Z}$. -/
theorem rho₁_ne_zero (M : MirrorOrbit) (n : ℤ) : M.rho₁ n ≠ 0 :=
  div_ne_zero M.sqMass_pos.ne' (M.sigma₁_ne_zero n)

/-- Light-cone product identity $\sigma_1^n \rho_1^n = \mu$ along a mirror orbit. -/
theorem sigma₁_mul_rho₁ (M : MirrorOrbit) (n : ℤ) : M.sigma₁ n * M.rho₁ n = M.μ := by
  rw [rho₁_def, mul_div_cancel₀ _ (M.sigma₁_ne_zero n)]

/-- Squared-mass identity $(E_1^n)^2 - (P_1^n)^2 = \mu$ for particle $1$ on every step $n$. -/
theorem E₁_sq_sub_P₁_sq (M : MirrorOrbit) (n : ℤ) : M.E₁ n ^ 2 - M.P₁ n ^ 2 = M.μ :=
  (show M.E₁ n ^ 2 - M.P₁ n ^ 2 = M.sigma₁ n * M.rho₁ n by rw [E₁_def, P₁_def]; ring).trans
    (M.sigma₁_mul_rho₁ n)

/-- Polynomial identity $2 E_1^n \sigma_1^n = (\sigma_1^n)^2 + \mu$. -/
theorem two_mul_E₁_mul_sigma₁ (M : MirrorOrbit) (n : ℤ) :
    2 * M.E₁ n * M.sigma₁ n = M.sigma₁ n ^ 2 + M.μ := by
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  rw [E₁_def, rho₁_def]; field_simp

/-- Particle $1$ has nonvanishing energy $E_1^n \neq 0$ for all $n \in \mathbb{Z}$. -/
theorem E₁_ne_zero (M : MirrorOrbit) (n : ℤ) : M.E₁ n ≠ 0 := by
  intro h0
  have hid := M.two_mul_E₁_mul_sigma₁ n; rw [h0, mul_zero, zero_mul] at hid
  exact (add_pos_of_nonneg_of_pos (sq_nonneg _) M.sqMass_pos).ne hid

/-- The velocity of massive particle $1$ satisfies $|v_1^n| < 1$ for all $n \in \mathbb{Z}$. -/
theorem abs_v₁_lt_one (M : MirrorOrbit) (n : ℤ) : |M.v₁ n| < 1 := by
  have hσ_pos : 0 < M.sigma₁ n ^ 2 := sq_pos_of_ne_zero (M.sigma₁_ne_zero n)
  have hden : 0 < M.sigma₁ n ^ 2 + M.μ := add_pos hσ_pos M.sqMass_pos
  rw [v₁_def, abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  exact ⟨by linarith, by linarith [M.sqMass_pos]⟩

/-- Strict lower bound $-1 < v_1^n$ on the velocity of particle $1$. -/
theorem neg_one_lt_v₁ (M : MirrorOrbit) (n : ℤ) : -1 < M.v₁ n := (abs_lt.mp (M.abs_v₁_lt_one n)).1

/-- Strict upper bound $v_1^n < 1$ on the velocity of particle $1$. -/
theorem v₁_lt_one (M : MirrorOrbit) (n : ℤ) : M.v₁ n < 1 := (abs_lt.mp (M.abs_v₁_lt_one n)).2

/-- Compatibility of the light-cone velocity formula with $v_1^n = P_1^n / E_1^n$. -/
theorem v₁_eq_P₁_div_E₁ (M : MirrorOrbit) (n : ℤ) : M.v₁ n = M.P₁ n / M.E₁ n := by
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  have hP : M.sigma₁ n ^ 2 - M.μ = (2 * M.sigma₁ n) * M.P₁ n := by rw [P₁_def, rho₁_def]; field_simp
  have hE : M.sigma₁ n ^ 2 + M.μ = (2 * M.sigma₁ n) * M.E₁ n := by
    linear_combination (M.two_mul_E₁_mul_sigma₁ n).symm
  rw [v₁_def, hP, hE, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hσ)]

/-- Half-system energy conservation $E_1^n + E_2^n = \mathcal{E}$ on every step $n$. -/
theorem E₁_add_E₂ (M : MirrorOrbit) (n : ℤ) : M.E₁ n + M.E₂ n = M.ℰ := by
  rw [E₁_def, rho₁_def, E₂_def]; ring

/-- Quadratic identity $2 E_2^n \sigma_1^n = -((\sigma_1^n)^2 - 2 \mathcal{E} \sigma_1^n + \mu)$. -/
theorem two_mul_E₂_mul_sigma₁ (M : MirrorOrbit) (n : ℤ) :
    2 * M.E₂ n * M.sigma₁ n = -(M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ) := by
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  rw [E₂_def]; field_simp; ring

/-- Discriminant form $2 E_2^n \sigma_1^n = \Delta - (\sigma_1^n - \mathcal{E})^2$ of $E_2^n$. -/
theorem two_mul_E₂_mul_sigma₁_eq_sub (M : MirrorOrbit) (n : ℤ) :
    2 * M.E₂ n * M.sigma₁ n = M.discriminant - (M.sigma₁ n - M.ℰ) ^ 2 := by
  rw [M.two_mul_E₂_mul_sigma₁ n, discriminant_def, ← sub_sq_sub_mirrorDiscriminant]; ring

/-- The middle massless particle energy $E_2^n$ is nonzero for all $n \in \mathbb{Z}$. -/
theorem E₂_ne_zero (M : MirrorOrbit) (n : ℤ) : M.E₂ n ≠ 0 := fun h0 ↦
  M.quadratic_ne_zero n <| neg_eq_zero.mp <| by simpa [h0, eq_comm] using M.two_mul_E₂_mul_sigma₁ n

/-- Collision recurrence $E_2^{n + 1} = E_2^n (\sigma_1^n / (2 \mathcal{E} - \sigma_1^n))$. -/
theorem E₂_succ (M : MirrorOrbit) (n : ℤ) :
    M.E₂ (n + 1) = M.E₂ n * (M.sigma₁ n / (2 * M.ℰ - M.sigma₁ n)) := by
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  have hd : 2 * M.ℰ - M.sigma₁ n ≠ 0 := sub_ne_zero.mpr (M.sigma₁_ne_two_mul n).symm
  rw [E₂_def, E₂_def, M.sigma₁_succ n, mirrorMap_def, div_div_cancel₀ M.sqMass_pos.ne']
  field_simp; ring

/-- Particle $4$ lies strictly on the positive half-line at every collision: $0 < x_4^n$. -/
theorem x₄_pos (M : MirrorOrbit) (n : ℤ) : 0 < M.x₄ n := neg_pos.mpr (M.x₁_neg n)

/-- Every inter-collision dwell time $\tau_n$ is strictly positive. -/
theorem tau_pos (M : MirrorOrbit) (n : ℤ) : 0 < M.tau n := by
  rw [tau_def]; linarith [M.x₁_neg n, M.x₁_neg (n + 1)]

/-- Increment identity $t_{n + 1} - t_n = \tau_n$ for collision times. -/
theorem tCol_sub_eq_tau (M : MirrorOrbit) (n : ℤ) : M.tCol (n + 1) - M.tCol n = M.tau n := by
  rw [M.tCol_succ n, tau_def]; ring

/-- The central $2$-$3$ collision occurs strictly after $t_n$: $t_n < t_{\mathrm{mid}, n}$. -/
theorem tCol_lt_tMid (M : MirrorOrbit) (n : ℤ) : M.tCol n < M.tMid n := by
  rw [tMid_def]; linarith [M.x₁_neg n]

/-- The central $2$-$3$ collision occurs strictly before $t_{n + 1}$:
$t_{\mathrm{mid}, n} < t_{n + 1}$. -/
theorem tMid_lt_tCol_succ (M : MirrorOrbit) (n : ℤ) : M.tMid n < M.tCol (n + 1) := by
  rw [tMid_def, M.tCol_succ n]; linarith [M.x₁_neg (n + 1)]

/-- Kinematic compatibility $(x_1^{n + 1} - x_1^n) / \tau_n = v_1^n$. -/
theorem x₁_sub_div_tau_eq_v₁ (M : MirrorOrbit) (n : ℤ) :
    (M.x₁ (n + 1) - M.x₁ n) / M.tau n = M.v₁ n := by
  have hx : M.x₁ n ≠ 0 := (M.x₁_neg n).ne
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  have hnum : M.x₁ (n + 1) - M.x₁ n = (-M.x₁ n / M.sigma₁ n ^ 2) * (M.sigma₁ n ^ 2 - M.μ) := by
    rw [M.x₁_succ n]; field_simp; ring
  have hden : M.tau n = (-M.x₁ n / M.sigma₁ n ^ 2) * (M.sigma₁ n ^ 2 + M.μ) := by
    rw [tau_def, M.x₁_succ n]; field_simp; ring
  rw [hnum, hden, mul_div_mul_left _ _ (div_ne_zero (neg_ne_zero.mpr hx) (pow_ne_zero 2 hσ)),
    v₁_def]

/-- Free-flight endpoint relation $x_1^{n + 1} = x_1^n + v_1^n \tau_n$. -/
theorem x₁_succ_eq_add_v₁_mul_tau (M : MirrorOrbit) (n : ℤ) :
    M.x₁ (n + 1) = M.x₁ n + M.v₁ n * M.tau n := by
  rw [← M.x₁_sub_div_tau_eq_v₁ n, div_mul_cancel₀ _ (M.tau_pos n).ne']; ring

/-- Backward recurrence $\sigma_1^{n - 1} = f^{-1}(\sigma_1^n)$ along a bilateral mirror orbit. -/
theorem sigma₁_pred (M : MirrorOrbit) (n : ℤ) :
    M.sigma₁ (n - 1) = mirrorInvMap M.μ M.ℰ (M.sigma₁ n) := by
  have hstep := M.sigma₁_succ (n - 1); rw [sub_add_cancel] at hstep
  rw [hstep, (mirrorInvMap_mirrorMap M.sqMass_pos (M.sigma₁_ne_two_mul (n - 1))).2]

/-- Identification $\sigma_1^n = \mathrm{mirrorIter}(\mu, \mathcal{E}, n, \sigma_1^0)$ for all
$n \in \mathbb{Z}$. -/
theorem sigma₁_eq_mirrorIter (M : MirrorOrbit) (n : ℤ) :
    M.sigma₁ n = mirrorIter M.μ M.ℰ n (M.sigma₁ 0) := by
  cases n with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (M.sigma₁_succ (Int.ofNat k)).trans <| by
        rw [ih, mirrorIter_ofNat, mirrorIter_ofNat, Function.iterate_succ_apply']
  | negSucc k =>
    induction k with
    | zero => exact (M.sigma₁_pred 0).trans <| by rw [mirrorIter_negSucc, Function.iterate_one]
    | succ k ih =>
      exact (M.sigma₁_pred (Int.negSucc k)).trans <| by
        rw [ih, mirrorIter_negSucc, mirrorIter_negSucc, Function.iterate_succ_apply' _ (k + 1)]

/-- Every state $\sigma_1^n$ along a bilateral mirror orbit is a regular initial condition for
`mirrorMap M.μ M.ℰ`. -/
theorem isRegularMirrorInitial (M : MirrorOrbit) (n : ℤ) :
    IsRegularMirrorInitial M.μ M.ℰ (M.sigma₁ n) := by
  have hreg₀ : IsRegularMirrorInitial M.μ M.ℰ (M.sigma₁ 0) :=
    isRegularMirrorInitial_iff.mpr
      ⟨fun m ↦ M.sigma₁_eq_mirrorIter m ▸ ⟨M.sigma₁_ne_zero m, M.sigma₁_ne_two_mul m⟩,
        M.quadratic_ne_zero 0⟩
  exact M.sigma₁_eq_mirrorIter n ▸ hreg₀.iter M.sqMass_pos n

end MirrorOrbit

/-! ### Discrete constant of motion, position function $L(\sigma)$, and dwell-time lower bound -/

/-- Rational position function $L(\sigma) = -2 k \sigma^2 / ((\sigma - \mathcal{E})^2 - \Delta)$
governing the collision positions $x_1^n = L(\sigma_1^n)$ of a mirror system. -/
noncomputable def mirrorPosFun (μ ℰ k σ : ℝ) : ℝ :=
  -2 * k * σ ^ 2 / ((σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ)

theorem mirrorPosFun_def (μ ℰ k σ : ℝ) :
    mirrorPosFun μ ℰ k σ = -2 * k * σ ^ 2 / ((σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ) := rfl

/-- Universal quadratic bound $|\sigma^2 - 2 \mathcal{E} \sigma + \mu| \le
(1 + |\mathcal{E}| / \sqrt{\mu}) (\sigma^2 + \mu)$ valid for all $\mu > 0$ and
$\mathcal{E}, \sigma \in \mathbb{R}$. -/
theorem abs_quadratic_le_mul_add_sq {μ : ℝ} (hμ : 0 < μ) (ℰ σ : ℝ) :
    |σ ^ 2 - 2 * ℰ * σ + μ| ≤ (1 + |ℰ| / √μ) * (σ ^ 2 + μ) := by
  have hsqrt_pos : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hsq : 2 * √μ * |σ| ≤ σ ^ 2 + μ := by
    have hexp : (|σ| - √μ) ^ 2 = σ ^ 2 - 2 * √μ * |σ| + μ := by
      rw [sub_sq, sq_abs, Real.sq_sqrt hμ.le]; ring
    linarith [sq_nonneg (|σ| - √μ)]
  have hdiv : 2 * |σ| ≤ (σ ^ 2 + μ) / √μ := (le_div_iff₀ hsqrt_pos).mpr (by linarith)
  have hlin : 2 * |ℰ| * |σ| ≤ (|ℰ| / √μ) * (σ ^ 2 + μ) := by
    calc
      2 * |ℰ| * |σ| = |ℰ| * (2 * |σ|) := by ring
      _ ≤ |ℰ| * ((σ ^ 2 + μ) / √μ) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg ℰ)
      _ = (|ℰ| / √μ) * (σ ^ 2 + μ) := by ring
  have hpos : 0 < σ ^ 2 + μ := add_pos_of_nonneg_of_pos (sq_nonneg σ) hμ
  calc
    |σ ^ 2 - 2 * ℰ * σ + μ| = |(σ ^ 2 + μ) + (-2 * ℰ * σ)| := by ring_nf
    _ ≤ |σ ^ 2 + μ| + |-2 * ℰ * σ| := abs_add_le _ _
    _ = (σ ^ 2 + μ) + 2 * |ℰ| * |σ| := by
      rw [abs_of_pos hpos, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
    _ ≤ (1 + |ℰ| / √μ) * (σ ^ 2 + μ) := by linarith

namespace MirrorOrbit

/-- Discrete constant of motion $k = x_1^0 E_2^0 / \sigma_1^0$ of a mirror orbit. -/
noncomputable def constOfMotion (M : MirrorOrbit) : ℝ := M.x₁ 0 * M.E₂ 0 / M.sigma₁ 0

/-- Dimensionless scaling constant $\kappa = -2 E_2^0 / \sigma_1^0$ of a mirror orbit. -/
noncomputable def kappa (M : MirrorOrbit) : ℝ := -2 * M.E₂ 0 / M.sigma₁ 0

theorem constOfMotion_def (M : MirrorOrbit) :
    M.constOfMotion = M.x₁ 0 * M.E₂ 0 / M.sigma₁ 0 := rfl
theorem kappa_def (M : MirrorOrbit) : M.kappa = -2 * M.E₂ 0 / M.sigma₁ 0 := rfl

/-- The constant of motion $k = x_1^0 E_2^0 / \sigma_1^0$ is nonzero. -/
theorem constOfMotion_ne_zero (M : MirrorOrbit) : M.constOfMotion ≠ 0 :=
  div_ne_zero (mul_ne_zero (M.x₁_neg 0).ne (M.E₂_ne_zero 0)) (M.sigma₁_ne_zero 0)

/-- The scaling constant $\kappa = -2 E_2^0 / \sigma_1^0$ is nonzero. -/
theorem kappa_ne_zero (M : MirrorOrbit) : M.kappa ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) (M.E₂_ne_zero 0)) (M.sigma₁_ne_zero 0)

/-- Relation $k = -x_1^0 \kappa / 2$ between `constOfMotion` and `kappa`. -/
theorem constOfMotion_eq_neg_x₁_mul_kappa_div_two (M : MirrorOrbit) :
    M.constOfMotion = -M.x₁ 0 * M.kappa / 2 := by rw [constOfMotion_def, kappa_def]; ring

private lemma x₁_mul_E₂_div_sigma₁_succ (M : MirrorOrbit) (n : ℤ) :
    M.x₁ (n + 1) * M.E₂ (n + 1) / M.sigma₁ (n + 1) = M.x₁ n * M.E₂ n / M.sigma₁ n := by
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  have hd : 2 * M.ℰ - M.sigma₁ n ≠ 0 := sub_ne_zero.mpr (M.sigma₁_ne_two_mul n).symm
  have hμ : M.μ ≠ 0 := M.sqMass_pos.ne'
  rw [M.x₁_succ n, M.E₂_succ n, M.sigma₁_succ n, mirrorMap_def]; field_simp

/-- At every step $n \in \mathbb{Z}$, $x_1^n E_2^n / \sigma_1^n$ equals `M.constOfMotion`. -/
theorem x₁_mul_E₂_div_sigma₁ (M : MirrorOrbit) (n : ℤ) :
    M.x₁ n * M.E₂ n / M.sigma₁ n = M.constOfMotion := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => exact (M.x₁_mul_E₂_div_sigma₁_succ k).trans ih
  | pred k ih =>
    exact (M.x₁_mul_E₂_div_sigma₁_succ (-k - 1)).symm.trans (by rwa [sub_add_cancel])

/-- The quantity $x_1^n E_2^n / \sigma_1^n$ is independent of $n \in \mathbb{Z}$. -/
theorem lemSuperRecurrencia (M : MirrorOrbit) (m n : ℤ) :
    M.x₁ m * M.E₂ m / M.sigma₁ m = M.x₁ n * M.E₂ n / M.sigma₁ n :=
  (M.x₁_mul_E₂_div_sigma₁ m).trans (M.x₁_mul_E₂_div_sigma₁ n).symm

/-- Product form $x_1^n E_2^n = k \sigma_1^n$ of the discrete constant of motion. -/
theorem x₁_mul_E₂ (M : MirrorOrbit) (n : ℤ) :
    M.x₁ n * M.E₂ n = M.constOfMotion * M.sigma₁ n :=
  (div_eq_iff (M.sigma₁_ne_zero n)).mp (M.x₁_mul_E₂_div_sigma₁ n)

/-- Cross-step identity $E_2^n x_1^{n + 1} = k \mu / \sigma_1^n$. -/
theorem E₂_mul_x₁_succ (M : MirrorOrbit) (n : ℤ) :
    M.E₂ n * M.x₁ (n + 1) = M.constOfMotion * M.μ / M.sigma₁ n := by
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  calc
    M.E₂ n * M.x₁ (n + 1) = (M.x₁ n * M.E₂ n) * (M.μ / M.sigma₁ n ^ 2) := by
      rw [M.x₁_succ n]; ring
    _ = (M.constOfMotion * M.sigma₁ n) * (M.μ / M.sigma₁ n ^ 2) := by rw [M.x₁_mul_E₂ n]
    _ = M.constOfMotion * M.μ / M.sigma₁ n := by field_simp

/-- Recovery of the collision position $x_1^n = k \sigma_1^n / E_2^n$. -/
theorem x₁_eq_constOfMotion_mul_sigma₁_div_E₂ (M : MirrorOrbit) (n : ℤ) :
    M.x₁ n = M.constOfMotion * M.sigma₁ n / M.E₂ n :=
  eq_div_of_mul_eq (M.E₂_ne_zero n) (M.x₁_mul_E₂ n)

/-- Explicit rational representation $x_1^n = L(\sigma_1^n)$ via `mirrorPosFun`. -/
theorem x₁_eq_mirrorPosFun (M : MirrorOrbit) (n : ℤ) :
    M.x₁ n = mirrorPosFun M.μ M.ℰ M.constOfMotion (M.sigma₁ n) := by
  have hE₂ : M.E₂ n ≠ 0 := M.E₂_ne_zero n
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  have hden : (M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant = -(2 * M.E₂ n * M.sigma₁ n) := by
    linarith [M.two_mul_E₂_mul_sigma₁_eq_sub n]
  rw [M.x₁_eq_constOfMotion_mul_sigma₁_div_E₂ n, mirrorPosFun_def, ← discriminant_def, hden]
  field_simp

/-- Dimensionless position ratio
$x_1^n / x_1^0 = \kappa ((\sigma_1^n)^2 / ((\sigma_1^n - \mathcal{E})^2 - \Delta))$. -/
theorem x₁_div_x₁_zero (M : MirrorOrbit) (n : ℤ) :
    M.x₁ n / M.x₁ 0 = M.kappa * (M.sigma₁ n ^ 2 / ((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant)) := by
  have hx₀ : M.x₁ 0 ≠ 0 := (M.x₁_neg 0).ne
  rw [M.x₁_eq_mirrorPosFun n, mirrorPosFun_def, ← discriminant_def,
    M.constOfMotion_eq_neg_x₁_mul_kappa_div_two]
  field_simp

/-- Shifted dimensionless position ratio
$x_1^{n + 1} / x_1^0 = \kappa (\mu / ((\sigma_1^n - \mathcal{E})^2 - \Delta))$. -/
theorem x₁_succ_div_x₁_zero (M : MirrorOrbit) (n : ℤ) :
    M.x₁ (n + 1) / M.x₁ 0 = M.kappa * (M.μ / ((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant)) := by
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  calc
    M.x₁ (n + 1) / M.x₁ 0 = (M.x₁ n / M.x₁ 0) * (M.μ / M.sigma₁ n ^ 2) := by
      rw [M.x₁_succ n]; ring
    _ = M.kappa * (M.sigma₁ n ^ 2 / ((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant)) *
          (M.μ / M.sigma₁ n ^ 2) := by rw [M.x₁_div_x₁_zero n]
    _ = M.kappa * (M.μ / ((M.sigma₁ n - M.ℰ) ^ 2 - M.discriminant)) := by field_simp

/-- Exact absolute-value representation
$\tau_n = 2 |k| ((\sigma_1^n)^2 + \mu) / |(\sigma_1^n)^2 - 2 \mathcal{E} \sigma_1^n + \mu|$. -/
theorem tau_eq_two_mul_abs_constOfMotion_mul_div (M : MirrorOrbit) (n : ℤ) :
    M.tau n =
      2 * |M.constOfMotion| * (M.sigma₁ n ^ 2 + M.μ) /
        |M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ| := by
  have hq : M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ ≠ 0 := M.quadratic_ne_zero n
  have hσ : M.sigma₁ n ≠ 0 := M.sigma₁_ne_zero n
  have htau_alg :
      M.tau n =
        2 * M.constOfMotion * (M.sigma₁ n ^ 2 + M.μ) /
          (M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ) := by
    rw [tau_def, M.x₁_succ n, M.x₁_eq_mirrorPosFun n, mirrorPosFun_def,
      sub_sq_sub_mirrorDiscriminant]
    field_simp; ring
  have hsum_pos : 0 < M.sigma₁ n ^ 2 + M.μ := add_pos_of_nonneg_of_pos (sq_nonneg _) M.sqMass_pos
  calc
    M.tau n = |M.tau n| := (abs_of_pos (M.tau_pos n)).symm
    _ = 2 * |M.constOfMotion| * (M.sigma₁ n ^ 2 + M.μ) /
          |M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ| := by
      rw [htau_alg, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hsum_pos]

/-- Positivity of $2 |k| \sqrt{\mu} / (\sqrt{\mu} + |\mathcal{E}|) > 0$. -/
theorem tau_lower_bound_pos (M : MirrorOrbit) :
    0 < 2 * |M.constOfMotion| * √M.μ / (√M.μ + |M.ℰ|) := by
  have hk : 0 < |M.constOfMotion| := abs_pos.mpr M.constOfMotion_ne_zero
  have hsqrt : 0 < √M.μ := Real.sqrt_pos.mpr M.sqMass_pos
  exact div_pos (mul_pos (mul_pos two_pos hk) hsqrt) (add_pos_of_pos_of_nonneg hsqrt (abs_nonneg _))

/-- Uniform positive lower bound $2 |k| \sqrt{\mu} / (\sqrt{\mu} + |\mathcal{E}|) \le \tau_n$
holding for all $n \in \mathbb{Z}$ and every discriminant sign $\Delta \in \mathbb{R}$. -/
theorem le_tau (M : MirrorOrbit) (n : ℤ) :
    2 * |M.constOfMotion| * √M.μ / (√M.μ + |M.ℰ|) ≤ M.tau n := by
  have hsqrt : 0 < √M.μ := Real.sqrt_pos.mpr M.sqMass_pos
  have hden : 0 < √M.μ + |M.ℰ| := add_pos_of_pos_of_nonneg hsqrt (abs_nonneg M.ℰ)
  have hq_pos : 0 < |M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ| :=
    abs_pos.mpr (M.quadratic_ne_zero n)
  have hquad := abs_quadratic_le_mul_add_sq M.sqMass_pos M.ℰ (M.sigma₁ n)
  rw [show 1 + |M.ℰ| / √M.μ = (√M.μ + |M.ℰ|) / √M.μ by field_simp] at hquad
  rw [M.tau_eq_two_mul_abs_constOfMotion_mul_div n, div_le_div_iff₀ hden hq_pos]
  calc
    2 * |M.constOfMotion| * √M.μ * |M.sigma₁ n ^ 2 - 2 * M.ℰ * M.sigma₁ n + M.μ| ≤
        2 * |M.constOfMotion| * √M.μ *
          (((√M.μ + |M.ℰ|) / √M.μ) * (M.sigma₁ n ^ 2 + M.μ)) := by gcongr
    _ = 2 * |M.constOfMotion| * (M.sigma₁ n ^ 2 + M.μ) * (√M.μ + |M.ℰ|) := by field_simp

/-- The simultaneous $1$-$2$ and $3$-$4$ collision times $t_n$ are strictly increasing with $n$. -/
theorem tCol_strictMono (M : MirrorOrbit) : StrictMono M.tCol :=
  strictMono_int_of_lt_succ fun n ↦ by linarith [M.tCol_sub_eq_tau n, M.tau_pos n]

/-- The central $2$-$3$ collision times $t_{\mathrm{mid}, n}$ are strictly increasing with $n$. -/
theorem tMid_strictMono (M : MirrorOrbit) : StrictMono M.tMid :=
  strictMono_int_of_lt_succ fun n ↦ (M.tMid_lt_tCol_succ n).trans (M.tCol_lt_tMid (n + 1))

private lemma tCol_add_nat_mul_le (M : MirrorOrbit) (m : ℤ) (k : ℕ) :
    M.tCol m + (k : ℝ) * (2 * |M.constOfMotion| * √M.μ / (√M.μ + |M.ℰ|)) ≤
      M.tCol (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := M.le_tau (m + k); rw [← M.tCol_sub_eq_tau] at hstep
    rw [show m + ((k + 1 : ℕ) : ℤ) = (m + k) + 1 by push_cast; ring]; push_cast; linarith

/-- Collision times $t_n$ diverge to $+\infty$ as $n \to +\infty$. -/
theorem tendsto_tCol_atTop (M : MirrorOrbit) : Tendsto M.tCol atTop atTop := by
  set δ := 2 * |M.constOfMotion| * √M.μ / (√M.μ + |M.ℰ|)
  have hδ : 0 < δ := M.tau_lower_bound_pos
  refine tendsto_atTop_atTop.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - M.tCol 0) / δ)
  refine ⟨(N : ℤ), fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg N) hn)
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn
  have hstep := M.tCol_add_nat_mul_le 0 k; rw [zero_add] at hstep
  linarith [(div_lt_iff₀ hδ).mp hN, mul_le_mul_of_nonneg_right hNk hδ.le]

/-- Collision times $t_n$ diverge to $-\infty$ as $n \to -\infty$. -/
theorem tendsto_tCol_atBot (M : MirrorOrbit) : Tendsto M.tCol atBot atBot := by
  set δ := 2 * |M.constOfMotion| * √M.μ / (√M.μ + |M.ℰ|)
  have hδ : 0 < δ := M.tau_lower_bound_pos
  refine tendsto_atBot_atBot.mpr fun b ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((M.tCol 0 - b) / δ)
  refine ⟨-(N : ℤ), fun n hn ↦ ?_⟩
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le
    (neg_nonneg.mpr (hn.trans (neg_nonpos.mpr (Int.natCast_nonneg N))))
  obtain rfl : n = -(k : ℤ) := by omega
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast (neg_le_neg_iff.mp hn)
  have hstep := M.tCol_add_nat_mul_le (-(k : ℤ)) k; rw [neg_add_cancel] at hstep
  linarith [(div_lt_iff₀ hδ).mp hN, mul_le_mul_of_nonneg_right hNk hδ.le]

/-- Central collision times $t_{\mathrm{mid}, n}$ diverge to $+\infty$ as $n \to +\infty$. -/
theorem tendsto_tMid_atTop (M : MirrorOrbit) : Tendsto M.tMid atTop atTop :=
  tendsto_atTop_mono (fun n ↦ (M.tCol_lt_tMid n).le) M.tendsto_tCol_atTop

/-- Central collision times $t_{\mathrm{mid}, n}$ diverge to $-\infty$ as $n \to -\infty$. -/
theorem tendsto_tMid_atBot (M : MirrorOrbit) : Tendsto M.tMid atBot atBot :=
  tendsto_atBot_mono (fun n ↦ (M.tMid_lt_tCol_succ n).le) <|
    tendsto_atBot_atBot.mpr fun b ↦
      let ⟨N, hN⟩ := tendsto_atBot_atBot.mp M.tendsto_tCol_atBot b
      ⟨N - 1, fun n hn ↦ hN (n + 1) (by omega)⟩

private lemma exists_Ico_of_le_of_lt {f : ℤ → ℝ} {t : ℝ} (a : ℤ) :
    ∀ k : ℕ, f a ≤ t → t < f (a + (k + 1 : ℕ)) → ∃ n : ℤ, f n ≤ t ∧ t < f (n + 1)
  | 0, hlo, hhi => ⟨a, hlo, by simpa using hhi⟩
  | k + 1, hlo, hhi =>
    if hmid : t < f (a + (k + 1 : ℕ)) then exists_Ico_of_le_of_lt a k hlo hmid
    else ⟨a + (k + 1 : ℕ), not_lt.mp hmid, by convert hhi using 2; push_cast; ring⟩

/-- Every real time $t \in \mathbb{R}$ belongs to a unique half-open collision interval
$[t_n, t_{n + 1})$. -/
theorem existsUnique_tCol_Ico (M : MirrorOrbit) (t : ℝ) :
    ∃! n : ℤ, M.tCol n ≤ t ∧ t < M.tCol (n + 1) := by
  obtain ⟨L, hL⟩ := tendsto_atBot_atBot.mp M.tendsto_tCol_atBot t
  obtain ⟨U, hU⟩ := tendsto_atTop_atTop.mp M.tendsto_tCol_atTop (t + 1)
  have ha : M.tCol L ≤ t := hL L le_rfl
  have hb : t < M.tCol U := by linarith [hU U le_rfl]
  have hLU : L < U := M.tCol_strictMono.lt_iff_lt.mp (ha.trans_lt hb)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ U - L - 1)
  rw [show U = L + (k + 1 : ℕ) by omega] at hb
  obtain ⟨n, hn⟩ := exists_Ico_of_le_of_lt L k ha hb
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · linarith [M.tCol_strictMono.monotone (by omega : m + 1 ≤ n), hm.2, hn.1]
  · rfl
  · linarith [M.tCol_strictMono.monotone (by omega : n + 1 ≤ m), hn.2, hm.1]

/-- Unique collision-step index $n \in \mathbb{Z}$ satisfying $t_n \le t < t_{n + 1}$. -/
noncomputable def stepIndex (M : MirrorOrbit) (t : ℝ) : ℤ := (M.existsUnique_tCol_Ico t).choose

theorem stepIndex_def (M : MirrorOrbit) (t : ℝ) :
    M.stepIndex t = (M.existsUnique_tCol_Ico t).choose := rfl

/-- Defining interval bounds $t_{\mathrm{stepIndex}(t)} \le t < t_{\mathrm{stepIndex}(t) + 1}$. -/
theorem stepIndex_spec (M : MirrorOrbit) (t : ℝ) :
    M.tCol (M.stepIndex t) ≤ t ∧ t < M.tCol (M.stepIndex t + 1) :=
  (M.existsUnique_tCol_Ico t).choose_spec.1

/-- Lower bound $t_{\mathrm{stepIndex}(t)} \le t$. -/
theorem tCol_stepIndex_le (M : MirrorOrbit) (t : ℝ) : M.tCol (M.stepIndex t) ≤ t :=
  (M.stepIndex_spec t).1

/-- Strict upper bound $t < t_{\mathrm{stepIndex}(t) + 1}$. -/
theorem lt_tCol_stepIndex_succ (M : MirrorOrbit) (t : ℝ) : t < M.tCol (M.stepIndex t + 1) :=
  (M.stepIndex_spec t).2

/-- Characterization `M.stepIndex t = n ↔ M.tCol n ≤ t ∧ t < M.tCol (n + 1)`. -/
theorem stepIndex_eq_iff (M : MirrorOrbit) {t : ℝ} {n : ℤ} :
    M.stepIndex t = n ↔ M.tCol n ≤ t ∧ t < M.tCol (n + 1) :=
  ⟨fun h ↦ h ▸ M.stepIndex_spec t, fun h ↦ ((M.existsUnique_tCol_Ico t).choose_spec.2 n h).symm⟩

@[simp, grind =] theorem stepIndex_tCol (M : MirrorOrbit) (n : ℤ) : M.stepIndex (M.tCol n) = n :=
  M.stepIndex_eq_iff.mpr ⟨le_rfl, M.tCol_strictMono (lt_add_one n)⟩

@[simp, grind =] theorem stepIndex_tMid (M : MirrorOrbit) (n : ℤ) : M.stepIndex (M.tMid n) = n :=
  M.stepIndex_eq_iff.mpr ⟨(M.tCol_lt_tMid n).le, M.tMid_lt_tCol_succ n⟩

/-- `M.stepIndex` is monotone on $\mathbb{R}$. -/
theorem stepIndex_monotone (M : MirrorOrbit) : Monotone M.stepIndex := fun s t _ ↦ by
  by_contra! hlt
  linarith [M.tCol_strictMono.monotone (by omega : M.stepIndex t + 1 ≤ M.stepIndex s),
    M.tCol_stepIndex_le s, M.lt_tCol_stepIndex_succ t]

/-- `M.stepIndex t` tends to $+\infty$ as $t \to +\infty$. -/
theorem tendsto_stepIndex_atTop (M : MirrorOrbit) : Tendsto M.stepIndex atTop atTop :=
  tendsto_atTop_atTop.mpr fun N ↦ ⟨M.tCol N, fun _ ht ↦ by simpa using M.stepIndex_monotone ht⟩

/-- `M.stepIndex t` tends to $-\infty$ as $t \to -\infty$. -/
theorem tendsto_stepIndex_atBot (M : MirrorOrbit) : Tendsto M.stepIndex atBot atBot :=
  tendsto_atBot_atBot.mpr fun N ↦ ⟨M.tCol N, fun _ ht ↦ by simpa using M.stepIndex_monotone ht⟩

/-! ### Continuous-time $4$-particle relativistic billiard embedding and collapse freedom -/

/-- Set of all collision times $\{t_n : n \in \mathbb{Z}\} \cup \{t_{\mathrm{mid}, n} : n \in
\mathbb{Z}\}$ of the $4$-particle mirror system. -/
def collisionSet (M : MirrorOrbit) : Set ℝ := Set.range M.tCol ∪ Set.range M.tMid

theorem collisionSet_def (M : MirrorOrbit) :
    M.collisionSet = Set.range M.tCol ∪ Set.range M.tMid := rfl

/-- Outer $1$-$2$/$3$-$4$ collision times and central $2$-$3$ collision times are disjoint. -/
theorem disjoint_range_tCol_range_tMid (M : MirrorOrbit) :
    Disjoint (Set.range M.tCol) (Set.range M.tMid) := by
  rw [Set.disjoint_left]
  rintro _ ⟨m, rfl⟩ ⟨n, hmid⟩
  have h := congrArg M.stepIndex hmid; rw [M.stepIndex_tMid, M.stepIndex_tCol] at h
  exact (M.tCol_lt_tMid n).ne (h ▸ hmid.symm)

/-- Continuous-time spatial trajectories $x_i(t)$ ($i \in \mathrm{Fin}\, 4$) of the $4$-particle
mirror system. -/
noncomputable def pos (M : MirrorOrbit) (t : ℝ) : Fin 4 → ℝ
  | ⟨0, _⟩ => M.x₁ (M.stepIndex t) + M.v₁ (M.stepIndex t) * (t - M.tCol (M.stepIndex t))
  | ⟨1, _⟩ => -|t - M.tMid (M.stepIndex t)|
  | ⟨2, _⟩ => |t - M.tMid (M.stepIndex t)|
  | ⟨3, _⟩ => -(M.x₁ (M.stepIndex t) + M.v₁ (M.stepIndex t) * (t - M.tCol (M.stepIndex t)))

/-- Continuous-time relativistic particle states $p_i(t)$ ($i \in \mathrm{Fin}\, 4$) of the
$4$-particle mirror system, right-continuous at every collision time. -/
noncomputable def particle (M : MirrorOrbit) (t : ℝ) : Fin 4 → RelativisticParticle
  | ⟨0, _⟩ => ⟨M.E₁ (M.stepIndex t), M.P₁ (M.stepIndex t), M.E₁_ne_zero (M.stepIndex t)⟩
  | ⟨1, _⟩ =>
    let n := M.stepIndex t
    if t < M.tMid n then ⟨M.E₂ n, M.E₂ n, M.E₂_ne_zero n⟩ else ⟨M.E₂ n, -M.E₂ n, M.E₂_ne_zero n⟩
  | ⟨2, _⟩ =>
    let n := M.stepIndex t
    if t < M.tMid n then ⟨M.E₂ n, -M.E₂ n, M.E₂_ne_zero n⟩ else ⟨M.E₂ n, M.E₂ n, M.E₂_ne_zero n⟩
  | ⟨3, _⟩ => ⟨M.E₁ (M.stepIndex t), -M.P₁ (M.stepIndex t), M.E₁_ne_zero (M.stepIndex t)⟩

theorem pos_zero (M : MirrorOrbit) (t : ℝ) :
    M.pos t 0 = M.x₁ (M.stepIndex t) + M.v₁ (M.stepIndex t) * (t - M.tCol (M.stepIndex t)) := rfl
theorem pos_one (M : MirrorOrbit) (t : ℝ) : M.pos t 1 = -|t - M.tMid (M.stepIndex t)| := rfl
theorem pos_two (M : MirrorOrbit) (t : ℝ) : M.pos t 2 = |t - M.tMid (M.stepIndex t)| := rfl
theorem pos_three (M : MirrorOrbit) (t : ℝ) :
    M.pos t 3 =
      -(M.x₁ (M.stepIndex t) + M.v₁ (M.stepIndex t) * (t - M.tCol (M.stepIndex t))) := rfl

theorem particle_zero (M : MirrorOrbit) (t : ℝ) :
    M.particle t 0 = ⟨M.E₁ (M.stepIndex t), M.P₁ (M.stepIndex t), M.E₁_ne_zero _⟩ := rfl
theorem particle_one (M : MirrorOrbit) (t : ℝ) :
    M.particle t 1 =
      if t < M.tMid (M.stepIndex t) then
        ⟨M.E₂ (M.stepIndex t), M.E₂ (M.stepIndex t), M.E₂_ne_zero _⟩
      else ⟨M.E₂ (M.stepIndex t), -M.E₂ (M.stepIndex t), M.E₂_ne_zero _⟩ := rfl
theorem particle_two (M : MirrorOrbit) (t : ℝ) :
    M.particle t 2 =
      if t < M.tMid (M.stepIndex t) then
        ⟨M.E₂ (M.stepIndex t), -M.E₂ (M.stepIndex t), M.E₂_ne_zero _⟩
      else ⟨M.E₂ (M.stepIndex t), M.E₂ (M.stepIndex t), M.E₂_ne_zero _⟩ := rfl
theorem particle_three (M : MirrorOrbit) (t : ℝ) :
    M.particle t 3 = ⟨M.E₁ (M.stepIndex t), -M.P₁ (M.stepIndex t), M.E₁_ne_zero _⟩ := rfl

/-- Outer spatial reflection symmetry $x_1(t) = -x_4(t)$ for all $t \in \mathbb{R}$. -/
theorem pos_zero_eq_neg_pos_three (M : MirrorOrbit) (t : ℝ) : M.pos t 0 = -M.pos t 3 := by
  rw [pos_zero, pos_three, neg_neg]

/-- Inner spatial reflection symmetry $x_2(t) = -x_3(t)$ for all $t \in \mathbb{R}$. -/
theorem pos_one_eq_neg_pos_two (M : MirrorOrbit) (t : ℝ) : M.pos t 1 = -M.pos t 2 := by
  rw [pos_one, pos_two]

/-- Particle $1$ has constant squared mass $\mu$ for all $t \in \mathbb{R}$. -/
theorem particle_zero_sqMass (M : MirrorOrbit) (t : ℝ) : (M.particle t 0).sqMass = M.μ := by
  rw [particle_zero, RelativisticParticle.sqMass_mk, M.E₁_sq_sub_P₁_sq]

/-- Particle $4$ has constant squared mass $\mu$ for all $t \in \mathbb{R}$. -/
theorem particle_three_sqMass (M : MirrorOrbit) (t : ℝ) : (M.particle t 3).sqMass = M.μ := by
  rw [particle_three, RelativisticParticle.sqMass_mk, neg_sq, M.E₁_sq_sub_P₁_sq]

/-- Particle $2$ is massless for all $t \in \mathbb{R}$. -/
theorem particle_one_isMassless (M : MirrorOrbit) (t : ℝ) : (M.particle t 1).IsMassless := by
  rw [RelativisticParticle.isMassless_iff, particle_one]; split_ifs <;> simp

/-- Particle $3$ is massless for all $t \in \mathbb{R}$. -/
theorem particle_two_isMassless (M : MirrorOrbit) (t : ℝ) : (M.particle t 2).IsMassless := by
  rw [RelativisticParticle.isMassless_iff, particle_two]; split_ifs <;> simp

/-- Outer energy symmetry $E_1(t) = E_4(t)$ for all $t \in \mathbb{R}$. -/
theorem particle_zero_E_eq_particle_three_E (M : MirrorOrbit) (t : ℝ) :
    (M.particle t 0).E = (M.particle t 3).E := rfl

/-- Outer momentum antisymmetry $P_1(t) = -P_4(t)$ for all $t \in \mathbb{R}$. -/
theorem particle_zero_P_eq_neg_particle_three_P (M : MirrorOrbit) (t : ℝ) :
    (M.particle t 0).P = -(M.particle t 3).P := by rw [particle_zero, particle_three, neg_neg]

/-- Inner energy symmetry $E_2(t) = E_3(t)$ for all $t \in \mathbb{R}$. -/
theorem particle_one_E_eq_particle_two_E (M : MirrorOrbit) (t : ℝ) :
    (M.particle t 1).E = (M.particle t 2).E := by rw [particle_one, particle_two]; split_ifs <;> rfl

/-- Inner momentum antisymmetry $P_2(t) = -P_3(t)$ for all $t \in \mathbb{R}$. -/
theorem particle_one_P_eq_neg_particle_two_P (M : MirrorOrbit) (t : ℝ) :
    (M.particle t 1).P = -(M.particle t 2).P := by
  rw [particle_one, particle_two]; split_ifs <;> simp

/-- Half-system energy conservation $E_1(t) + E_2(t) = \mathcal{E}$ for all $t \in \mathbb{R}$. -/
theorem particle_zero_E_add_particle_one_E (M : MirrorOrbit) (t : ℝ) :
    (M.particle t 0).E + (M.particle t 1).E = M.ℰ := by
  have hE₂ : (M.particle t 1).E = M.E₂ (M.stepIndex t) := by rw [particle_one]; split_ifs <;> rfl
  rw [particle_zero, hE₂, M.E₁_add_E₂]

/-- Position of particle $1$ on the half-open collision interval $[t_n, t_{n + 1})$. -/
theorem pos_zero_of_mem_Ico (M : MirrorOrbit) {n : ℤ} {t : ℝ}
    (hlo : M.tCol n ≤ t) (hhi : t < M.tCol (n + 1)) :
    M.pos t 0 = M.x₁ n + M.v₁ n * (t - M.tCol n) := by
  rw [pos_zero, M.stepIndex_eq_iff.mpr ⟨hlo, hhi⟩]

/-- Forward light-cone coordinate $\sigma_1(t) = \sigma_1^n$ on $[t_n, t_{n + 1})$. -/
theorem particle_zero_sigma_of_mem_Ico (M : MirrorOrbit) {n : ℤ} {t : ℝ}
    (hlo : M.tCol n ≤ t) (hhi : t < M.tCol (n + 1)) :
    (M.particle t 0).sigma = M.sigma₁ n := by
  rw [particle_zero, M.stepIndex_eq_iff.mpr ⟨hlo, hhi⟩, RelativisticParticle.sigma_mk, E₁_def,
    P₁_def]
  ring

/-- Energy $E_1(t) = E_1^n$ of particle $1$ on $[t_n, t_{n + 1})$. -/
theorem particle_zero_E_of_mem_Ico (M : MirrorOrbit) {n : ℤ} {t : ℝ}
    (hlo : M.tCol n ≤ t) (hhi : t < M.tCol (n + 1)) : (M.particle t 0).E = M.E₁ n := by
  rw [particle_zero, M.stepIndex_eq_iff.mpr ⟨hlo, hhi⟩]

/-- Velocity $v_1(t) = v_1^n$ of particle $1$ on $[t_n, t_{n + 1})$. -/
theorem particle_zero_velocity_of_mem_Ico (M : MirrorOrbit) {n : ℤ} {t : ℝ}
    (hlo : M.tCol n ≤ t) (hhi : t < M.tCol (n + 1)) : (M.particle t 0).velocity = M.v₁ n := by
  rw [particle_zero, M.stepIndex_eq_iff.mpr ⟨hlo, hhi⟩, RelativisticParticle.velocity_mk,
    ← M.v₁_eq_P₁_div_E₁ n]

/-- Energy $E_2(t) = E_2^n$ of particle $2$ on $[t_n, t_{n + 1})$. -/
theorem particle_one_E_of_mem_Ico (M : MirrorOrbit) {n : ℤ} {t : ℝ}
    (hlo : M.tCol n ≤ t) (hhi : t < M.tCol (n + 1)) : (M.particle t 1).E = M.E₂ n := by
  rw [particle_one, M.stepIndex_eq_iff.mpr ⟨hlo, hhi⟩]; split_ifs <;> rfl

@[simp, grind =] theorem pos_tCol_zero (M : MirrorOrbit) (n : ℤ) : M.pos (M.tCol n) 0 = M.x₁ n := by
  rw [pos_zero, stepIndex_tCol, sub_self, mul_zero, add_zero]

@[simp, grind =] theorem pos_tCol_one (M : MirrorOrbit) (n : ℤ) : M.pos (M.tCol n) 1 = M.x₁ n := by
  rw [pos_one, stepIndex_tCol, tMid_def, sub_sub_cancel, abs_of_neg (M.x₁_neg n), neg_neg]

@[simp, grind =] theorem pos_tCol_two (M : MirrorOrbit) (n : ℤ) : M.pos (M.tCol n) 2 = -M.x₁ n := by
  rw [pos_two, stepIndex_tCol, tMid_def, sub_sub_cancel, abs_of_neg (M.x₁_neg n)]

@[simp, grind =]
theorem pos_tCol_three (M : MirrorOrbit) (n : ℤ) : M.pos (M.tCol n) 3 = -M.x₁ n := by
  rw [pos_three, stepIndex_tCol, sub_self, mul_zero, add_zero]

@[simp, grind =] theorem pos_tMid_one (M : MirrorOrbit) (n : ℤ) : M.pos (M.tMid n) 1 = 0 := by
  rw [pos_one, stepIndex_tMid, sub_self, abs_zero, neg_zero]

@[simp, grind =] theorem pos_tMid_two (M : MirrorOrbit) (n : ℤ) : M.pos (M.tMid n) 2 = 0 := by
  rw [pos_two, stepIndex_tMid, sub_self, abs_zero]

private lemma fin4_eq : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3
  | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl)) | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))

private lemma fin4_adj_cases {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h12 : P 1 2) (h23 : P 2 3) (i j : Fin 4) (hadj : i.val + 1 = j.val) : P i j := by
  fin_cases i <;> fin_cases j <;>
    first | exact h01 | exact h12 | exact h23 | (exfalso; simp at hadj)

private lemma finite_range_inter_Icc {f : ℤ → ℝ}
    (hbot : Tendsto f atBot atBot) (htop : Tendsto f atTop atTop) (a b : ℝ) :
    (Set.range f ∩ Set.Icc a b).Finite := by
  obtain ⟨L, hL⟩ := tendsto_atBot_atBot.mp hbot (a - 1)
  obtain ⟨U, hU⟩ := tendsto_atTop_atTop.mp htop (b + 1)
  refine ((Finset.Icc L U).finite_toSet.image f).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hab⟩
  refine ⟨n, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), rfl⟩
  · by_contra! hlt; linarith [hL n hlt.le, hab.1]
  · by_contra! hgt; linarith [hU n hgt.le, hab.2]

private lemma continuous_of_step_family (M : MirrorOrbit) {g : ℝ → ℝ} {F : ℤ → ℝ → ℝ}
    (hcont : ∀ m, Continuous (F m))
    (hIco : ∀ m s, M.tCol m ≤ s → s < M.tCol (m + 1) → g s = F m s)
    (hend : ∀ m, F m (M.tCol (m + 1)) = g (M.tCol (m + 1))) : Continuous g := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases ht : t ∈ Set.range M.tCol
  · obtain ⟨n, rfl⟩ := ht
    have hL : F (n - 1) (M.tCol n) = g (M.tCol n) := by simpa [sub_add_cancel] using hend (n - 1)
    have hR : g (M.tCol n) = F n (M.tCol n) :=
      hIco n (M.tCol n) le_rfl (M.tCol_strictMono (lt_add_one n))
    rw [continuousAt_iff_continuous_left_right]
    refine ⟨(hcont (n - 1)).continuousWithinAt.congr_of_eventuallyEq ?_ hL.symm,
      (hcont n).continuousWithinAt.congr_of_eventuallyEq ?_ hR⟩
    · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (M.tCol_strictMono (by omega : n - 1 < n))] with s hsgt hsle
      rcases hsle.eq_or_lt with rfl | hslt
      · exact hL.symm
      · exact hIco (n - 1) s (Set.mem_Ioi.mp hsgt).le (by simpa [sub_add_cancel] using hslt)
    · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (M.tCol_strictMono (lt_add_one n))] with s hsit hsge
      exact hIco n s hsge (Set.mem_Iio.mp hsit)
  · let n := M.stepIndex t
    have hgt : M.tCol n < t := lt_of_le_of_ne (M.tCol_stepIndex_le t) fun heq ↦ ht ⟨n, heq⟩
    refine (hcont n).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hgt (M.lt_tCol_stepIndex_succ t)] with s hs
    exact hIco n s hs.1.le hs.2

private lemma continuous_pos (M : MirrorOrbit) (i : Fin 4) : Continuous (fun t ↦ M.pos t i) := by
  have hc0 : Continuous (fun t ↦ M.pos t 0) :=
    M.continuous_of_step_family (F := fun m s ↦ M.x₁ m + M.v₁ m * (s - M.tCol m))
      (fun _ ↦ continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      (fun _ _ hlo hhi ↦ M.pos_zero_of_mem_Ico hlo hhi)
      (fun m ↦ by rw [M.tCol_sub_eq_tau m, ← M.x₁_succ_eq_add_v₁_mul_tau m, M.pos_tCol_zero])
  have hc1 : Continuous (fun t ↦ M.pos t 1) :=
    M.continuous_of_step_family (F := fun m s ↦ -|s - M.tMid m|)
      (fun _ ↦ (continuous_id.sub continuous_const).abs.neg)
      (fun m s hlo hhi ↦ by rw [pos_one, M.stepIndex_eq_iff.mpr ⟨hlo, hhi⟩])
      (fun m ↦ by
        rw [show M.tCol (m + 1) - M.tMid m = -M.x₁ (m + 1) by rw [M.tCol_succ m, tMid_def]; ring,
          abs_of_pos (neg_pos.mpr (M.x₁_neg (m + 1))), neg_neg, M.pos_tCol_one])
  rcases fin4_eq i with rfl | rfl | rfl | rfl
  · exact hc0
  · exact hc1
  · rw [show (fun t ↦ M.pos t 2) = fun t ↦ -M.pos t 1 from
      funext fun t ↦ by linarith [M.pos_one_eq_neg_pos_two t]]
    exact hc1.neg
  · rw [show (fun t ↦ M.pos t 3) = fun t ↦ -M.pos t 0 from
      funext fun t ↦ by linarith [M.pos_zero_eq_neg_pos_three t]]
    exact hc0.neg

private lemma pos_one_sub_pos_zero_eq (M : MirrorOrbit) (t : ℝ) :
    M.pos t 1 - M.pos t 0 =
      if t ≤ M.tMid (M.stepIndex t) then
        (1 - M.v₁ (M.stepIndex t)) * (t - M.tCol (M.stepIndex t))
      else (1 + M.v₁ (M.stepIndex t)) * (M.tCol (M.stepIndex t + 1) - t) := by
  set n := M.stepIndex t; rw [pos_one, pos_zero]; split_ifs with hmid
  · rw [abs_of_nonpos (sub_nonpos.mpr hmid), neg_neg, tMid_def]; ring
  · rw [abs_of_pos (sub_pos.mpr (not_le.mp hmid))]
    have htau := M.x₁_succ_eq_add_v₁_mul_tau n; rw [← M.tCol_sub_eq_tau n] at htau
    rw [show M.tMid n = M.tCol (n + 1) + M.x₁ (n + 1) by rw [M.tCol_succ n, tMid_def]; ring]
    linarith

private lemma pos_zero_le_pos_one (M : MirrorOrbit) (t : ℝ) : M.pos t 0 ≤ M.pos t 1 := by
  have hdiff := M.pos_one_sub_pos_zero_eq t; set n := M.stepIndex t
  split_ifs at hdiff with hmid
  · linarith [mul_nonneg (sub_pos.mpr (M.v₁_lt_one n)).le (sub_nonneg.mpr (M.tCol_stepIndex_le t))]
  · linarith [mul_pos (by linarith [M.neg_one_lt_v₁ n] : 0 < 1 + M.v₁ n)
      (sub_pos.mpr (M.lt_tCol_stepIndex_succ t))]

private lemma pos_zero_lt_pos_one_of_ne_tCol (M : MirrorOrbit) {t : ℝ}
    (hne : t ≠ M.tCol (M.stepIndex t)) : M.pos t 0 < M.pos t 1 := by
  have hdiff := M.pos_one_sub_pos_zero_eq t; set n := M.stepIndex t
  have hgt : M.tCol n < t := lt_of_le_of_ne (M.tCol_stepIndex_le t) hne.symm
  split_ifs at hdiff with hmid
  · linarith [mul_pos (sub_pos.mpr (M.v₁_lt_one n)) (sub_pos.mpr hgt)]
  · linarith [mul_pos (by linarith [M.neg_one_lt_v₁ n] : 0 < 1 + M.v₁ n)
      (sub_pos.mpr (M.lt_tCol_stepIndex_succ t))]

private lemma monotone_pos (M : MirrorOrbit) (t : ℝ) : Monotone (M.pos t) := by
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  fin_cases i
  · exact M.pos_zero_le_pos_one t
  · change M.pos t 1 ≤ M.pos t 2
    rw [pos_one, pos_two]; linarith [abs_nonneg (t - M.tMid (M.stepIndex t))]
  · change M.pos t 2 ≤ M.pos t 3
    linarith [M.pos_zero_le_pos_one t, M.pos_zero_eq_neg_pos_three t, M.pos_one_eq_neg_pos_two t]

private lemma strictMono_pos_of_notMem (M : MirrorOrbit) {t : ℝ} (ht : t ∉ M.collisionSet) :
    StrictMono (M.pos t) := by
  have h01 : M.pos t 0 < M.pos t 1 := M.pos_zero_lt_pos_one_of_ne_tCol
    fun h ↦ ht (Or.inl ⟨M.stepIndex t, h.symm⟩)
  have hne_mid : t ≠ M.tMid (M.stepIndex t) := fun h ↦ ht (Or.inr ⟨M.stepIndex t, h.symm⟩)
  refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
  fin_cases i
  · exact h01
  · change M.pos t 1 < M.pos t 2
    rw [pos_one, pos_two]; linarith [abs_pos.mpr (sub_ne_zero.mpr hne_mid)]
  · change M.pos t 2 < M.pos t 3
    linarith [h01, M.pos_zero_eq_neg_pos_three t, M.pos_one_eq_neg_pos_two t]

private lemma particle_eq_tCol_of_lt_tMid (M : MirrorOrbit) {n : ℤ} {s : ℝ}
    (hlo : M.tCol n ≤ s) (hhi : s < M.tMid n) : M.particle s = M.particle (M.tCol n) := by
  funext i
  have hsn : M.stepIndex s = n := M.stepIndex_eq_iff.mpr ⟨hlo, hhi.trans (M.tMid_lt_tCol_succ n)⟩
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    simp [particle_zero, particle_one, particle_two, particle_three, hsn, hhi, M.tCol_lt_tMid]

private lemma particle_eq_tMid_of_tMid_le (M : MirrorOrbit) {n : ℤ} {s : ℝ}
    (hlo : M.tMid n ≤ s) (hhi : s < M.tCol (n + 1)) : M.particle s = M.particle (M.tMid n) := by
  funext i
  have hsn : M.stepIndex s = n :=
    M.stepIndex_eq_iff.mpr ⟨((M.tCol_lt_tMid n).trans_le hlo).le, hhi⟩
  rcases fin4_eq i with rfl | rfl | rfl | rfl <;>
    simp [particle_zero, particle_one, particle_two, particle_three, hsn, not_lt.mpr hlo]

private lemma free_motion_of_notMem (M : MirrorOrbit) {t : ℝ} (ht : t ∉ M.collisionSet)
    (i : Fin 4) :
    ((fun s ↦ M.particle s i) =ᶠ[𝓝 t] fun _ ↦ M.particle t i) ∧
      HasDerivAt (fun s ↦ M.pos s i) (M.particle t i).velocity t := by
  let n := M.stepIndex t
  have hgt_col : M.tCol n < t :=
    lt_of_le_of_ne (M.tCol_stepIndex_le t) fun h ↦ ht (Or.inl ⟨n, h⟩)
  have hlt_col : t < M.tCol (n + 1) := M.lt_tCol_stepIndex_succ t
  have hne_mid : t ≠ M.tMid n := fun h ↦ ht (Or.inr ⟨n, h.symm⟩)
  refine ⟨?_, ?_⟩
  · rcases hne_mid.lt_or_gt with hlt_mid | hgt_mid
    · filter_upwards [Ioo_mem_nhds hgt_col hlt_mid] with s hs
      rw [M.particle_eq_tCol_of_lt_tMid hs.1.le hs.2,
        M.particle_eq_tCol_of_lt_tMid hgt_col.le hlt_mid]
    · filter_upwards [Ioo_mem_nhds hgt_mid hlt_col] with s hs
      rw [M.particle_eq_tMid_of_tMid_le hs.1.le hs.2,
        M.particle_eq_tMid_of_tMid_le hgt_mid.le hlt_col]
  · have hd0 : HasDerivAt (fun s ↦ M.pos s 0) (M.particle t 0).velocity t := by
      rw [M.particle_zero_velocity_of_mem_Ico hgt_col.le hlt_col]
      have hd : HasDerivAt (fun s ↦ M.x₁ n + M.v₁ n * (s - M.tCol n)) (M.v₁ n) t := by
        simpa using (((hasDerivAt_id' t).sub_const (M.tCol n)).const_mul (M.v₁ n)).const_add
          (M.x₁ n)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt_col hlt_col] with s hs
      exact M.pos_zero_of_mem_Ico hs.1.le hs.2
    have hd1 : HasDerivAt (fun s ↦ M.pos s 1) (M.particle t 1).velocity t := by
      rcases hne_mid.lt_or_gt with hlt_mid | hgt_mid
      · have hv : (M.particle t 1).velocity = 1 := by
          rw [particle_one]; split_ifs with hlt
          · exact div_self (M.E₂_ne_zero n)
          · exact (hlt hlt_mid).elim
        rw [hv]
        refine ((hasDerivAt_id' t).sub_const (M.tMid n)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt_col hlt_mid] with s hs
        rw [pos_one, M.stepIndex_eq_iff.mpr ⟨hs.1.le, hs.2.trans (M.tMid_lt_tCol_succ n)⟩,
          abs_of_neg (sub_neg.mpr hs.2), neg_neg]
      · have ht_nlt : ¬ t < M.tMid n := not_lt.mpr hgt_mid.le
        have hv : (M.particle t 1).velocity = -1 := by
          rw [particle_one]; split_ifs with hlt
          · exact (ht_nlt hlt).elim
          · rw [RelativisticParticle.velocity_mk, neg_div, div_self (M.E₂_ne_zero n)]
        rw [hv]
        refine (((hasDerivAt_id' t).sub_const (M.tMid n)).neg).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hgt_mid hlt_col] with s hs
        rw [pos_one, M.stepIndex_eq_iff.mpr ⟨((M.tCol_lt_tMid n).trans hs.1).le, hs.2⟩,
          abs_of_pos (sub_pos.mpr hs.1)]
        rfl
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact hd0
    · exact hd1
    · rw [show (M.particle t 2).velocity = -(M.particle t 1).velocity by
          rw [RelativisticParticle.velocity_def, RelativisticParticle.velocity_def,
            ← M.particle_one_E_eq_particle_two_E t, M.particle_one_P_eq_neg_particle_two_P t,
            neg_div, neg_neg],
        show (fun s ↦ M.pos s 2) = fun s ↦ -M.pos s 1 from
          funext fun s ↦ by linarith [M.pos_one_eq_neg_pos_two s]]
      exact hd1.neg
    · rw [show (M.particle t 3).velocity = -(M.particle t 0).velocity by
          rw [RelativisticParticle.velocity_def, RelativisticParticle.velocity_def,
            ← M.particle_zero_E_eq_particle_three_E t, M.particle_zero_P_eq_neg_particle_three_P t,
            neg_div, neg_neg],
        show (fun s ↦ M.pos s 3) = fun s ↦ -M.pos s 0 from
          funext fun s ↦ by linarith [M.pos_zero_eq_neg_pos_three s]]
      exact hd0.neg

private lemma ncard_le_two_of_pair {f : Fin 4 → ℝ} {y : ℝ} (a b : Fin 4)
    (h : ∀ i : Fin 4, f i = y → i = a ∨ i = b) : {i : Fin 4 | f i = y}.ncard ≤ 2 := by
  have hsub : {i : Fin 4 | f i = y} ⊆ (({a, b} : Finset (Fin 4)) : Set (Fin 4)) := fun i hi ↦ by
    rcases h i (Set.mem_ofPred_eq.mp hi) with rfl | rfl <;> simp
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
    ((Set.ncard_coe_finset _).trans_le (Finset.card_insert_le a {b}))

private lemma ncard_le_two_at_tCol (M : MirrorOrbit) (n : ℤ) (y : ℝ) :
    {i : Fin 4 | M.pos (M.tCol n) i = y}.ncard ≤ 2 := by
  have hx_ne : M.x₁ n ≠ -M.x₁ n := fun h ↦ (M.x₁_neg n).ne (by linarith)
  by_cases hy : y = M.x₁ n
  · refine ncard_le_two_of_pair 0 1 fun i hi ↦ ?_
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hx_ne (by simpa [hy] using hi.symm)).elim
    · exact (hx_ne (by simpa [hy] using hi.symm)).elim
  · refine ncard_le_two_of_pair 2 3 fun i hi ↦ ?_
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact (hy (by simpa using hi.symm)).elim
    · exact (hy (by simpa using hi.symm)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma ncard_le_two_at_tMid (M : MirrorOrbit) (n : ℤ) (y : ℝ) :
    {i : Fin 4 | M.pos (M.tMid n) i = y}.ncard ≤ 2 := by
  have h0_neg : M.pos (M.tMid n) 0 < 0 := by
    have hlt := M.pos_zero_lt_pos_one_of_ne_tCol
      (by rw [M.stepIndex_tMid]; exact (M.tCol_lt_tMid n).ne')
    rwa [M.pos_tMid_one] at hlt
  have h3_pos : 0 < M.pos (M.tMid n) 3 := by linarith [M.pos_zero_eq_neg_pos_three (M.tMid n)]
  by_cases hy : y = 0
  · refine ncard_le_two_of_pair 1 2 fun i hi ↦ ?_
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact (h0_neg.ne (hy ▸ hi)).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (h3_pos.ne' (hy ▸ hi)).elim
  · refine ncard_le_two_of_pair 0 3 fun i hi ↦ ?_
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (hy (by simpa using hi.symm)).elim
    · exact (hy (by simpa using hi.symm)).elim
    · exact Or.inr rfl

private def IsColStepAt (M : MirrorOrbit) (t : ℝ) : Prop :=
  ¬ StrictMono (M.pos t) ∧ (∀ y : ℝ, {i : Fin 4 | M.pos t i = y}.ncard ≤ 2) ∧
    ∃ pMinus : Fin 4 → RelativisticParticle,
      (∀ i : Fin 4, (fun s ↦ M.particle s i) =ᶠ[𝓝[<] t] fun _ ↦ pMinus i) ∧
      (∀ i : Fin 4, (fun s ↦ M.particle s i) =ᶠ[𝓝[>] t] fun _ ↦ M.particle t i) ∧
      (∀ i : Fin 4, (∀ j : Fin 4, j ≠ i → M.pos t j ≠ M.pos t i) → M.particle t i = pMinus i) ∧
      (∀ (i j : Fin 4), i.val + 1 = j.val → M.pos t i = M.pos t j →
        (pMinus j).velocity < (pMinus i).velocity ∧ IsValidBinaryCollision (pMinus i) (pMinus j) ∧
          (M.particle t i).E = postEnergy₁ (pMinus i) (pMinus j) ∧
          (M.particle t i).P = postMomentum₁ (pMinus i) (pMinus j) ∧
          (M.particle t j).E = postEnergy₂ (pMinus i) (pMinus j) ∧
          (M.particle t j).P = postMomentum₂ (pMinus i) (pMinus j))

private lemma collision_step_at_tCol (M : MirrorOrbit) (n : ℤ) : M.IsColStepAt (M.tCol n) := by
  let pMinus := M.particle (M.tMid (n - 1))
  refine ⟨fun hsm ↦ lt_irrefl (M.x₁ n) (by simpa using hsm (by decide : (0 : Fin 4) < 1)),
    M.ncard_le_two_at_tCol n, pMinus, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [Ioo_mem_nhdsLT (by simpa [sub_add_cancel] using M.tMid_lt_tCol_succ (n - 1))]
      with s hs
    exact congrFun (M.particle_eq_tMid_of_tMid_le hs.1.le (by simpa [sub_add_cancel] using hs.2)) i
  · intro i
    filter_upwards [Ioo_mem_nhdsGT (M.tCol_lt_tMid n)] with s hs
    exact congrFun (M.particle_eq_tCol_of_lt_tMid hs.1.le hs.2) i
  · intro i hno
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · exact (hno 1 (by decide) (by simp)).elim
    · exact (hno 0 (by decide) (by simp)).elim
    · exact (hno 3 (by decide) (by simp)).elim
    · exact (hno 2 (by decide) (by simp)).elim
  · set p₁ := pMinus 0; set p₂ := pMinus 1
    have hp₁_def : p₁ = ⟨M.E₁ (n - 1), M.P₁ (n - 1), M.E₁_ne_zero (n - 1)⟩ := by
      simp [p₁, pMinus, particle_zero]
    have hp₂_def : p₂ = ⟨M.E₂ (n - 1), -M.E₂ (n - 1), M.E₂_ne_zero (n - 1)⟩ := by
      simp [p₂, pMinus, particle_one]
    have hμ₁ : p₁.sqMass = M.μ := M.particle_zero_sqMass (M.tMid (n - 1))
    have hv₂ : p₂.velocity = -1 := by
      rw [hp₂_def, RelativisticParticle.velocity_mk, neg_div, div_self (M.E₂_ne_zero (n - 1))]
    have hℰ : M.ℰ = p₁.E + p₂.E := (M.particle_zero_E_add_particle_one_E (M.tMid (n - 1))).symm
    have hp₁_sigma : p₁.sigma = M.sigma₁ (n - 1) := by
      rw [hp₁_def, RelativisticParticle.sigma_mk, E₁_def, P₁_def]; ring
    have hσ_ne : p₁.sigma ≠ 2 * M.ℰ := hp₁_sigma ▸ M.sigma₁_ne_two_mul (n - 1)
    obtain ⟨hval12, -, -, hpost_σ₁, hpost_ρ₁, hpost_E₂, hpost_P₂⟩ :=
      mirrorCollision12_state hμ₁ M.sqMass_pos hv₂ hℰ hσ_ne
    have hσ_succ : mirrorMap M.μ M.ℰ p₁.sigma = M.sigma₁ n := by
      rw [hp₁_sigma, ← M.sigma₁_succ (n - 1), sub_add_cancel]
    have hpost_E₁ : postEnergy₁ p₁ p₂ = M.E₁ n := by
      rw [postEnergy₁_def, hpost_σ₁, hpost_ρ₁, hσ_succ, ← rho₁_def, ← E₁_def]
    have hpost_P₁ : postMomentum₁ p₁ p₂ = M.P₁ n := by
      rw [postMomentum₁_def, hpost_σ₁, hpost_ρ₁, hσ_succ, ← rho₁_def, ← P₁_def]
    have hpost_E₂' : postEnergy₂ p₁ p₂ = M.E₂ n := by
      rw [hpost_E₂, hp₁_sigma, show p₂.E = M.E₂ (n - 1) by simp [hp₂_def]]
      have hstep := M.E₂_succ (n - 1); rw [sub_add_cancel] at hstep
      linarith [mul_div_assoc (M.E₂ (n - 1)) (M.sigma₁ (n - 1)) (2 * M.ℰ - M.sigma₁ (n - 1))]
    have hpost_P₂' : postMomentum₂ p₁ p₂ = M.E₂ n := hpost_P₂.trans hpost_E₂'
    refine fin4_adj_cases ?_ ?_ ?_
    · intro _
      refine ⟨mirrorCollision12_velocity_lt (hμ₁ ▸ M.sqMass_pos) hv₂, hval12, ?_, ?_, ?_, ?_⟩ <;>
        simp [particle_zero, particle_one, M.tCol_lt_tMid n, hpost_E₁, hpost_P₁, hpost_E₂',
          hpost_P₂', p₁, p₂]
    · intro hx12
      rw [M.pos_tCol_one, M.pos_tCol_two] at hx12
      linarith [M.x₁_neg n]
    · intro _
      obtain ⟨-, hval34, -, hvel34, hpost34⟩ := mirrorCollision34_state hμ₁ M.sqMass_pos hv₂ hℰ
      have hp₃_eq : (⟨p₂.E, -p₂.P, p₂.energy_ne_zero⟩ : RelativisticParticle) = pMinus 2 := by
        ext <;> simp [hp₂_def, pMinus, particle_two]
      have hp₄_eq : (⟨p₁.E, -p₁.P, p₁.energy_ne_zero⟩ : RelativisticParticle) = pMinus 3 := by
        ext <;> simp [hp₁_def, pMinus, particle_three]
      rw [hp₃_eq, hp₄_eq] at hval34 hvel34 hpost34
      injection hpost34 with hE₃ hrest; injection hrest with hP₃ hrest'
      injection hrest' with hE₄ hP₄
      refine ⟨hvel34, hval34.mpr hσ_ne, ?_, ?_, ?_, ?_⟩ <;>
        simp [particle_two, particle_three, M.tCol_lt_tMid n, hE₃, hP₃, hE₄, hP₄, hpost_E₁,
          hpost_P₁, hpost_E₂', hpost_P₂']

private lemma collision_step_at_tMid (M : MirrorOrbit) (n : ℤ) : M.IsColStepAt (M.tMid n) := by
  let pMinus := M.particle (M.tCol n)
  refine ⟨fun hsm ↦ lt_irrefl (0 : ℝ) (by simpa using hsm (by decide : (1 : Fin 4) < 2)),
    M.ncard_le_two_at_tMid n, pMinus, ?_, ?_, ?_, ?_⟩
  · intro i
    filter_upwards [Ioo_mem_nhdsLT (M.tCol_lt_tMid n)] with s hs
    exact congrFun (M.particle_eq_tCol_of_lt_tMid hs.1.le hs.2) i
  · intro i
    filter_upwards [Ioo_mem_nhdsGT (M.tMid_lt_tCol_succ n)] with s hs
    exact congrFun (M.particle_eq_tMid_of_tMid_le hs.1.le hs.2) i
  · intro i hno
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · simp [pMinus, particle_zero]
    · exact (hno 2 (by decide) (by simp)).elim
    · exact (hno 1 (by decide) (by simp)).elim
    · simp [pMinus, particle_three]
  · have h0_neg : M.pos (M.tMid n) 0 < 0 := by
      have hlt := M.pos_zero_lt_pos_one_of_ne_tCol
        (by rw [M.stepIndex_tMid]; exact (M.tCol_lt_tMid n).ne')
      rwa [M.pos_tMid_one] at hlt
    have h3_pos : 0 < M.pos (M.tMid n) 3 := by linarith [M.pos_zero_eq_neg_pos_three (M.tMid n)]
    refine fin4_adj_cases (fun hx01 ↦ ?_) (fun _ ↦ ?_) (fun hx23 ↦ ?_)
    · rw [M.pos_tMid_one] at hx01; linarith
    · obtain ⟨-, -, hvel23, hval23, -, hpost23⟩ := mirrorCollision23_central (M.E₂_ne_zero n)
      have hp₁_eq : (⟨M.E₂ n, M.E₂ n, M.E₂_ne_zero n⟩ : RelativisticParticle) = pMinus 1 := by
        simp [pMinus, particle_one, M.tCol_lt_tMid n]
      have hp₂_eq : (⟨M.E₂ n, -M.E₂ n, M.E₂_ne_zero n⟩ : RelativisticParticle) = pMinus 2 := by
        simp [pMinus, particle_two, M.tCol_lt_tMid n]
      rw [hp₁_eq, hp₂_eq] at hvel23 hval23 hpost23
      injection hpost23 with hE₁ hrest; injection hrest with hP₁ hrest'
      injection hrest' with hE₂ hP₂
      exact ⟨hvel23, hval23, by simp [particle_one, hE₁], by simp [particle_one, hP₁],
        by simp [particle_two, hE₂], by simp [particle_two, hP₂]⟩
    · rw [M.pos_tMid_two] at hx23; linarith

/-- Every bilateral `MirrorOrbit` embeds as a global continuous-time $4$-particle relativistic
billiard trajectory defined for all $t \in \mathbb{R}$. -/
theorem isFullRelativisticBilliardTrajectory (M : MirrorOrbit) :
    IsFullRelativisticBilliardTrajectory 4 M.collisionSet M.pos M.particle := by
  rw [isFullRelativisticBilliardTrajectory_iff, isRelativisticBilliardTrajectoryOn_def]
  refine ⟨⟨isOpen_univ, Set.subset_univ _⟩, ?_, ⟨fun i ↦ (M.continuous_pos i).continuousOn,
    fun t _ ↦ M.monotone_pos t⟩, ?_, ?_⟩
  · intro a b _
    rw [collisionSet_def, Set.union_inter_distrib_right]
    exact (finite_range_inter_Icc M.tendsto_tCol_atBot M.tendsto_tCol_atTop a b).union
      (finite_range_inter_Icc M.tendsto_tMid_atBot M.tendsto_tMid_atTop a b)
  · exact fun _ ⟨_, ht⟩ ↦ ⟨M.strictMono_pos_of_notMem ht, M.free_motion_of_notMem ht⟩
  · rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact M.collision_step_at_tCol n
    · exact M.collision_step_at_tMid n

/-- No bilateral $4$-particle mirror system exhibits finite-time collapse (regardless of the sign
of the discriminant $\Delta$). -/
theorem not_hasFiniteTimeCollapse (M : MirrorOrbit) : ¬ HasFiniteTimeCollapse M.collisionSet :=
  not_hasFiniteTimeCollapse_of_full M.isFullRelativisticBilliardTrajectory

end MirrorOrbit

/-! ### Canonical initial-value constructor and explicit witnesses across $\Delta < 0, = 0, > 0$ -/

/-- Canonical bilateral `MirrorOrbit` constructed from initial collision time $t_0 \in \mathbb{R}$,
outer squared mass $\mu > 0$, initial collision position $x_0 < 0$, and regular initial light-cone
coordinate $\sigma_0$. -/
noncomputable def MirrorOrbit.ofInitial {μ ℰ σ₀ x₀ : ℝ} (t₀ : ℝ)
    (hμ : 0 < μ) (hx₀ : x₀ < 0) (hreg : IsRegularMirrorInitial μ ℰ σ₀) : MirrorOrbit :=
  let σ : ℤ → ℝ := fun n ↦ mirrorIter μ ℰ n σ₀
  let r : ℤ → ℝ := fun n ↦ μ / (σ n) ^ 2
  have hr : ∀ n : ℤ, 0 < r n := fun n ↦
    div_pos hμ (sq_pos_of_ne_zero ((isRegularMirrorInitial_iff.mp hreg).1 n).1)
  let x : ℤ → ℝ
    | Int.ofNat k => x₀ * ∏ j ∈ Finset.range k, r (j : ℤ)
    | Int.negSucc k => x₀ / ∏ j ∈ Finset.range (k + 1), r (Int.negSucc j)
  let τ : ℤ → ℝ := fun n ↦ -x n - x (n + 1)
  let tSeq : ℤ → ℝ
    | Int.ofNat k => t₀ + ∑ j ∈ Finset.range k, τ (j : ℤ)
    | Int.negSucc k => t₀ - ∑ j ∈ Finset.range (k + 1), τ (Int.negSucc j)
  { μ := μ, ℰ := ℰ, sigma₁ := σ, x₁ := x, tCol := tSeq, sqMass_pos := hμ
    x₁_neg := fun
      | Int.ofNat k => mul_neg_of_neg_of_pos hx₀ (Finset.prod_pos fun j _ ↦ hr (j : ℤ))
      | Int.negSucc k => div_neg_of_neg_of_pos hx₀ (Finset.prod_pos fun j _ ↦ hr (Int.negSucc j))
    sigma₁_ne_zero := fun n ↦ ((isRegularMirrorInitial_iff.mp hreg).1 n).1
    sigma₁_ne_two_mul := fun n ↦ ((isRegularMirrorInitial_iff.mp hreg).1 n).2
    quadratic_ne_zero := mirrorIter_quadratic_ne_zero hμ hreg
    sigma₁_succ := mirrorIter_add_one hμ hreg
    x₁_succ := fun
      | Int.ofNat k => by
        rw [show Int.ofNat k + 1 = Int.ofNat (k + 1) from rfl]; dsimp only [x]
        rw [Finset.prod_range_succ, mul_assoc]; rfl
      | Int.negSucc 0 => by
        rw [show Int.negSucc 0 + 1 = Int.ofNat 0 from rfl]; dsimp only [x]
        rw [Finset.prod_range_zero, mul_one, Finset.prod_range_one, div_mul_cancel₀ _ (hr _).ne']
      | Int.negSucc (m + 1) => by
        rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m from rfl]; dsimp only [x]
        rw [Finset.prod_range_succ _ (m + 1), ← div_div, div_mul_cancel₀ _ (hr _).ne']
    tCol_succ := fun n ↦ by
      have hsum : tSeq (n + 1) = tSeq n + τ n := match n with
        | Int.ofNat k => by
          rw [show Int.ofNat k + 1 = Int.ofNat (k + 1) from rfl]; dsimp only [tSeq]
          rw [Finset.sum_range_succ, add_assoc]; rfl
        | Int.negSucc 0 => by
          rw [show Int.negSucc 0 + 1 = Int.ofNat 0 from rfl]; dsimp only [tSeq]
          rw [Finset.sum_range_zero, add_zero, Finset.sum_range_one, sub_add_cancel]
        | Int.negSucc (m + 1) => by
          rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m from rfl]; dsimp only [tSeq]
          rw [Finset.sum_range_succ _ (m + 1)]; ring
      rw [hsum]; dsimp only [τ]; ring }

@[simp, grind =]
theorem MirrorOrbit.ofInitial_μ {μ ℰ σ₀ x₀ : ℝ} (t₀ : ℝ)
    (hμ : 0 < μ) (hx₀ : x₀ < 0) (hreg : IsRegularMirrorInitial μ ℰ σ₀) :
    (MirrorOrbit.ofInitial t₀ hμ hx₀ hreg).μ = μ := rfl

@[simp, grind =]
theorem MirrorOrbit.ofInitial_ℰ {μ ℰ σ₀ x₀ : ℝ} (t₀ : ℝ)
    (hμ : 0 < μ) (hx₀ : x₀ < 0) (hreg : IsRegularMirrorInitial μ ℰ σ₀) :
    (MirrorOrbit.ofInitial t₀ hμ hx₀ hreg).ℰ = ℰ := rfl

@[simp, grind =]
theorem MirrorOrbit.ofInitial_sigma₁ {μ ℰ σ₀ x₀ : ℝ} (t₀ : ℝ)
    (hμ : 0 < μ) (hx₀ : x₀ < 0) (hreg : IsRegularMirrorInitial μ ℰ σ₀) (n : ℤ) :
    (MirrorOrbit.ofInitial t₀ hμ hx₀ hreg).sigma₁ n = mirrorIter μ ℰ n σ₀ := rfl

/-- Evaluation `(MirrorOrbit.ofInitial t₀ hμ hx₀ hreg).sigma₁ 0 = σ₀`. -/
theorem MirrorOrbit.ofInitial_sigma₁_zero {μ ℰ σ₀ x₀ : ℝ} (t₀ : ℝ)
    (hμ : 0 < μ) (hx₀ : x₀ < 0) (hreg : IsRegularMirrorInitial μ ℰ σ₀) :
    (MirrorOrbit.ofInitial t₀ hμ hx₀ hreg).sigma₁ 0 = σ₀ := rfl

@[simp, grind =]
theorem MirrorOrbit.ofInitial_x₁_zero {μ ℰ σ₀ x₀ : ℝ} (t₀ : ℝ)
    (hμ : 0 < μ) (hx₀ : x₀ < 0) (hreg : IsRegularMirrorInitial μ ℰ σ₀) :
    (MirrorOrbit.ofInitial t₀ hμ hx₀ hreg).x₁ 0 = x₀ := by simp [MirrorOrbit.ofInitial]

@[simp, grind =]
theorem MirrorOrbit.ofInitial_tCol_zero {μ ℰ σ₀ x₀ : ℝ} (t₀ : ℝ)
    (hμ : 0 < μ) (hx₀ : x₀ < 0) (hreg : IsRegularMirrorInitial μ ℰ σ₀) :
    (MirrorOrbit.ofInitial t₀ hμ hx₀ hreg).tCol 0 = t₀ := by simp [MirrorOrbit.ofInitial]

/-- For every $\mu > 0$ and $\mathcal{E} \in \mathbb{R}$, there exists a full bilateral
`MirrorOrbit` with outer squared mass $\mu$ and half-system energy $\mathcal{E}$. -/
theorem exists_mirrorOrbit {μ : ℝ} (hμ : 0 < μ) (ℰ : ℝ) :
    ∃ M : MirrorOrbit, M.μ = μ ∧ M.ℰ = ℰ := by
  obtain ⟨σ₀, hreg⟩ := exists_isRegularMirrorInitial hμ ℰ
  exact ⟨MirrorOrbit.ofInitial 0 hμ (by norm_num : (-1 : ℝ) < 0) hreg, rfl, rfl⟩

/-- Explicit regularity of $\sigma_0 = 2$ for $\mu = 1$, $\mathcal{E} = 0$ ($\Delta = -1 < 0$),
where $f(\sigma) = -1 / \sigma$ alternates between $2$ and $-1 / 2$. -/
theorem isRegularMirrorInitial_zeroEnergyNegDiscr : IsRegularMirrorInitial 1 0 2 := by
  have hfwd : ∀ k : ℕ, (mirrorMap 1 0)^[k] 2 = 2 ∨ (mirrorMap 1 0)^[k] 2 = -1 / 2 := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hk | hk <;> rw [hk, mirrorMap_def] <;> [right; left] <;> norm_num
  have hbwd :
      ∀ k : ℕ, (mirrorInvMap 1 0)^[k] 2 = 2 ∨ (mirrorInvMap 1 0)^[k] 2 = -1 / 2 := fun k ↦ by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hk | hk <;> rw [hk, mirrorInvMap_def] <;> [right; left] <;> norm_num
  refine isRegularMirrorInitial_iff.mpr ⟨fun n ↦ ?_, by norm_num⟩
  cases n with
  | ofNat k => rw [mirrorIter_ofNat]; rcases hfwd k with hk | hk <;> rw [hk] <;> norm_num
  | negSucc k => rw [mirrorIter_negSucc]; rcases hbwd (k + 1) with hk | hk <;> rw [hk] <;> norm_num

/-- Explicit rational negative-discriminant `MirrorOrbit` with $\mu = 1$, $\mathcal{E} = 0$
($\Delta = -1 < 0$), $\sigma_0 = 2$, $x_0 = -1$, and $t_0 = 0$. -/
noncomputable def MirrorOrbit.zeroEnergyNegDiscr : MirrorOrbit :=
  MirrorOrbit.ofInitial 0 one_pos (by norm_num : (-1 : ℝ) < 0)
    isRegularMirrorInitial_zeroEnergyNegDiscr

@[simp, grind =] theorem MirrorOrbit.zeroEnergyNegDiscr_μ : MirrorOrbit.zeroEnergyNegDiscr.μ = 1 :=
  rfl
@[simp, grind =] theorem MirrorOrbit.zeroEnergyNegDiscr_ℰ : MirrorOrbit.zeroEnergyNegDiscr.ℰ = 0 :=
  rfl
@[simp, grind =] theorem MirrorOrbit.zeroEnergyNegDiscr_sigma₁_zero :
    MirrorOrbit.zeroEnergyNegDiscr.sigma₁ 0 = 2 := rfl
@[simp, grind =] theorem MirrorOrbit.zeroEnergyNegDiscr_x₁_zero :
    MirrorOrbit.zeroEnergyNegDiscr.x₁ 0 = -1 := by simp [MirrorOrbit.zeroEnergyNegDiscr]
@[simp, grind =] theorem MirrorOrbit.zeroEnergyNegDiscr_tCol_zero :
    MirrorOrbit.zeroEnergyNegDiscr.tCol 0 = 0 := by simp [MirrorOrbit.zeroEnergyNegDiscr]
@[simp, grind =] theorem MirrorOrbit.zeroEnergyNegDiscr_discriminant :
    MirrorOrbit.zeroEnergyNegDiscr.discriminant = -1 := by
  rw [MirrorOrbit.discriminant_def, MirrorOrbit.zeroEnergyNegDiscr_μ,
    MirrorOrbit.zeroEnergyNegDiscr_ℰ, mirrorDiscriminant_def]; norm_num

/-- `MirrorOrbit` admits distinct physical trajectories (e.g. by rescaling $x_0 < 0$). -/
instance instNontrivialMirrorOrbit : Nontrivial MirrorOrbit := by
  refine ⟨⟨MirrorOrbit.zeroEnergyNegDiscr,
    MirrorOrbit.ofInitial 0 one_pos (by norm_num : (-2 : ℝ) < 0)
      isRegularMirrorInitial_zeroEnergyNegDiscr, fun h ↦ ?_⟩⟩
  have hx := congrArg (fun M ↦ M.x₁ 0) h; simp at hx

/-- Every initial condition $\sigma_0$ strictly inside the open interval between
$\sigma_{\mathrm{at}}$ and $\sigma_{\mathrm{re}}$ (i.e. $(\sigma_0 - \mathcal{E})^2 < \Delta$) with
$\mu > 0$ is automatically regular for the bilateral mirror map. -/
theorem isRegularMirrorInitial_of_sub_sq_lt_discriminant {μ ℰ σ₀ : ℝ}
    (hμ : 0 < μ) (hσ₀ : (σ₀ - ℰ) ^ 2 < mirrorDiscriminant μ ℰ) :
    IsRegularMirrorInitial μ ℰ σ₀ := by
  have hquad_neg : σ₀ ^ 2 - 2 * ℰ * σ₀ + μ < 0 := by
    linarith [sub_sq_sub_mirrorDiscriminant μ ℰ σ₀]
  have hpoles : ∀ {σ : ℝ}, σ ^ 2 - 2 * ℰ * σ + μ < 0 → σ ≠ 0 ∧ σ ≠ 2 * ℰ := fun {σ} hneg ↦
    ⟨fun h0 ↦ by subst h0; linarith, fun h2 ↦ by subst h2; linarith⟩
  have hfwd :
      ∀ k : ℕ, ((mirrorMap μ ℰ)^[k] σ₀) ^ 2 - 2 * ℰ * ((mirrorMap μ ℰ)^[k] σ₀) + μ < 0 := fun k ↦ by
    induction k with
    | zero => exact hquad_neg
    | succ k ih =>
      have hne2 := (hpoles ih).2
      rw [Function.iterate_succ_apply', mirrorMap_quadratic_eq hne2]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ ih)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr hne2.symm))
  have hbwd :
      ∀ k : ℕ, ((mirrorInvMap μ ℰ)^[k] σ₀) ^ 2 - 2 * ℰ * ((mirrorInvMap μ ℰ)^[k] σ₀) + μ < 0 :=
    fun k ↦ by
      induction k with
      | zero => exact hquad_neg
      | succ k ih =>
        have hne0 := (hpoles ih).1
        rw [Function.iterate_succ_apply', mirrorInvMap_quadratic_eq hne0]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ ih) (sq_pos_of_ne_zero hne0)
  refine isRegularMirrorInitial_iff.mpr ⟨fun n ↦ ?_, hquad_neg.ne⟩
  cases n with
  | ofNat k => rw [mirrorIter_ofNat]; exact hpoles (hfwd k)
  | negSucc k => rw [mirrorIter_negSucc]; exact hpoles (hbwd (k + 1))

/-- Whenever $\mu > 0$ and $\Delta > 0$, the midpoint $\sigma_0 = \mathcal{E}$ is a regular
initial condition for the bilateral mirror map. -/
theorem isRegularMirrorInitial_energy_of_discriminant_pos {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : 0 < mirrorDiscriminant μ ℰ) : IsRegularMirrorInitial μ ℰ ℰ :=
  isRegularMirrorInitial_of_sub_sq_lt_discriminant hμ (by simpa using hΔ)

/-- In the parabolic zero-discriminant regime $\Delta = 0$ with $\mu > 0$, $\sigma_0 = 3
\mathcal{E}$ is regular, with iterates $\sigma_n = \mathcal{E} (3 - 2 n) / (1 - 2 n)$. -/
theorem isRegularMirrorInitial_three_mul_of_discriminant_eq_zero {μ ℰ : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ = 0) : IsRegularMirrorInitial μ ℰ (3 * ℰ) := by
  have hℰ : ℰ ≠ 0 := energy_ne_zero_of_discriminant_nonneg hμ hΔ.symm.le
  have hμ_eq : μ = ℰ ^ 2 := by rw [mirrorDiscriminant_def] at hΔ; linarith
  let seq : ℤ → ℝ := fun n ↦ ℰ + 2 * ℰ / (1 - 2 * (n : ℝ))
  have hodd : ∀ n : ℤ, (1 : ℝ) - 2 * (n : ℝ) ≠ 0 := fun n h ↦ by
    have hc : (1 - 2 * n : ℤ) = 0 := by exact_mod_cast h
    omega
  have hseq_ne : ∀ n : ℤ, seq n ≠ 0 ∧ seq n ≠ 2 * ℰ := fun n ↦ by
    have hd : (1 : ℝ) - 2 * (n : ℝ) ≠ 0 := hodd n
    refine ⟨fun h0 ↦ ?_, fun h2 ↦ ?_⟩
    · have hmul : ℰ * (3 - 2 * (n : ℝ)) = 0 := by
        calc
          ℰ * (3 - 2 * (n : ℝ)) = seq n * (1 - 2 * (n : ℝ)) := by dsimp [seq]; field_simp; ring
          _ = 0 := by rw [h0, zero_mul]
      have hc : (3 - 2 * n : ℤ) = 0 := by exact_mod_cast (mul_eq_zero.mp hmul).resolve_left hℰ
      omega
    · have hdiv : 2 * ℰ / (1 - 2 * (n : ℝ)) = ℰ := by dsimp only [seq] at h2; linarith
      have hr : 1 - 2 * (n : ℝ) = 2 := mul_left_cancel₀ hℰ (by linarith [(div_eq_iff hd).mp hdiv])
      have hc : (1 - 2 * n : ℤ) = 2 := by exact_mod_cast hr
      omega
  have hmap : ∀ n : ℤ, mirrorMap μ ℰ (seq n) = seq (n + 1) := fun n ↦ by
    have hd1 : (1 : ℝ) - 2 * (n : ℝ) ≠ 0 := hodd n
    have hd2 : (-1 : ℝ) - 2 * (n : ℝ) ≠ 0 := fun h ↦ by
      have hc : (-1 - 2 * n : ℤ) = 0 := by exact_mod_cast h
      omega
    rw [mirrorMap_def, hμ_eq]; dsimp only [seq]; push_cast
    rw [show 2 * ℰ - (ℰ + 2 * ℰ / (1 - 2 * (n : ℝ))) =
          ℰ * (-1 - 2 * (n : ℝ)) / (1 - 2 * (n : ℝ)) by field_simp; ring,
      show 1 - 2 * ((n : ℝ) + 1) = -1 - 2 * (n : ℝ) by ring,
      show ℰ + 2 * ℰ / (-1 - 2 * (n : ℝ)) =
          ℰ * (1 - 2 * (n : ℝ)) / (-1 - 2 * (n : ℝ)) by field_simp; ring]
    field_simp
  have hinv : ∀ n : ℤ, mirrorInvMap μ ℰ (seq n) = seq (n - 1) := fun n ↦ by
    have hstep := hmap (n - 1); rw [sub_add_cancel] at hstep
    rw [← hstep, (mirrorInvMap_mirrorMap hμ (hseq_ne (n - 1)).2).2]
  have hiter : ∀ n : ℤ, mirrorIter μ ℰ n (3 * ℰ) = seq n := by
    have h0 : 3 * ℰ = seq 0 := by dsimp [seq]; ring
    intro n; cases n with
    | ofNat k =>
      induction k with
      | zero => simpa using h0
      | succ k ih =>
        rw [mirrorIter_ofNat, Function.iterate_succ_apply']
        rw [mirrorIter_ofNat] at ih; rw [ih]; exact hmap (Int.ofNat k)
    | negSucc k =>
      induction k with
      | zero => rw [mirrorIter_negSucc, Function.iterate_one, h0]; exact hinv 0
      | succ k ih =>
        rw [mirrorIter_negSucc, Function.iterate_succ_apply']
        rw [mirrorIter_negSucc] at ih; rw [ih]; exact hinv (Int.negSucc k)
  refine isRegularMirrorInitial_iff.mpr ⟨fun n ↦ hiter n ▸ hseq_ne n, ?_⟩
  rw [← sub_sq_sub_mirrorDiscriminant, hΔ, sub_zero]
  exact pow_ne_zero 2 fun h ↦ hℰ (by linarith)

end Papers.arxiv_2504_00166

end
