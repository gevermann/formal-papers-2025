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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2504_00166.MirrorSystem

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Negative-Discriminant Mirror Orbits: Spatial Boundedness and Periodic Solutions

Formalization of Section 4.3 (`\Delta < 0`) of Alfonso Artigue, *Relativistic one-dimensional
billiards* (`arXiv:2504.00166v1`), under standard Lean axioms.

When the mirror system discriminant $\Delta = \mathcal{E}^2 - \mu$ is strictly negative, the
fixed points $\sigma_{\mathrm{at}}, \sigma_{\mathrm{re}} = \mathcal{E} \mp i \sqrt{-\Delta}$ of the
one-dimensional collision map $f(\sigma) = \mu / (2 \mathcal{E} - \sigma)$ lie off the real line,
and the Möbius chart $h(\sigma) = (\sigma - \sigma_{\mathrm{at}}) / (\sigma_{\mathrm{re}} - \sigma)$
conjugates $f$ on $\mathbb{R}$ to multiplication by the unit-modulus multiplier
$\lambda = \sigma_{\mathrm{at}} / \sigma_{\mathrm{re}} = e^{i \theta}$ on the complex unit circle.
We establish global spatial boundedness of all four continuous-time particle trajectories whenever
$\Delta < 0$, topological density of rational-rotation periodic parameters in the
negative-discriminant region, minimal discrete period $b$ when $\theta = (a / b) 2 \pi$ with
coprime positive integers $a, b$, exact cycle-time summation via vanishing geometric sums of
primitive roots of unity, and full continuous-time periodicity of positions and particle states with
period $T = 2 k b \mu / (\mu - \mathcal{E}^2)$.

## Main declarations

- `Papers.arxiv_2504_00166.sqMass_pos_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.abs_energy_lt_sqrt_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.sqrt_sub_abs_energy_pos_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.mirrorComplexMultiplier_sqrt_mul_cos`,
  `Papers.arxiv_2504_00166.mirrorComplexMultiplier_eq_exp_arccos`: parameter inequalities and angle
  formula $\lambda = e^{i (2 \pi - 2 \arccos(\mathcal{E} / \sqrt{\mu}))}$ for $\Delta < 0$.
- `Papers.arxiv_2504_00166.MirrorOrbit.constOfMotion_pos_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.kappa_pos_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.unitCircleCoord`,
  `Papers.arxiv_2504_00166.MirrorOrbit.norm_unitCircleCoord`,
  `Papers.arxiv_2504_00166.MirrorOrbit.unitCircleCoord_eq_zpow_mul`,
  `Papers.arxiv_2504_00166.MirrorOrbit.ofReal_sigma₁_eq_mirrorMobiusInv`,
  `Papers.arxiv_2504_00166.MirrorOrbit.ofReal_x₁_eq_unitCircleCoord`: positivity of invariants,
  unit-circle iterates $z_n = \lambda^n z_0$, inverse Möbius recovery of $\sigma_1^n$, and complex
  rational expansion of $x_1^n$.
- `Papers.arxiv_2504_00166.mul_add_sq_le_quadratic_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.abs_mirrorPosFun_le_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.abs_x₁_le_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.abs_x₄_le_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.abs_pos_le_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.bounded_pos_of_discriminant_neg`: uniform rational bound on
  $L(\sigma)$ and global spatial boundedness of all four continuous-time trajectories for
  $\Delta < 0$.
- `Papers.arxiv_2504_00166.IsPeriodicMirrorParam`,
  `Papers.arxiv_2504_00166.exists_periodicMirrorParam_near`,
  `Papers.arxiv_2504_00166.exists_periodicMirrorOrbit_near`,
  `Papers.arxiv_2504_00166.subset_closure_isPeriodicMirrorParam`,
  `Papers.arxiv_2504_00166.subset_closure_isPeriodicMirrorParam_prod`: rational-angle periodic
  parameter predicate and density in the negative-discriminant parameter domain.
- `Papers.arxiv_2504_00166.isPrimitiveRoot_mirrorComplexMultiplier`,
  `Papers.arxiv_2504_00166.two_le_of_mirrorComplexMultiplier_eq_exp`,
  `Papers.arxiv_2504_00166.MirrorOrbit.mirrorPeriod`,
  `Papers.arxiv_2504_00166.MirrorOrbit.sigma₁_periodic`,
  `Papers.arxiv_2504_00166.MirrorOrbit.minimalPeriod_mirrorMap_sigma₁_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.sum_range_x₁_eq_neg_mirrorPeriod_div_two`,
  `Papers.arxiv_2504_00166.MirrorOrbit.sum_Icc_x₁_eq_neg_mirrorPeriod_div_two`,
  `Papers.arxiv_2504_00166.MirrorOrbit.sum_range_tau_eq_mirrorPeriod`,
  `Papers.arxiv_2504_00166.MirrorOrbit.tCol_add_period`,
  `Papers.arxiv_2504_00166.MirrorOrbit.stepIndex_add_mirrorPeriod`,
  `Papers.arxiv_2504_00166.MirrorOrbit.periodic_pos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.periodic_particle`,
  `Papers.arxiv_2504_00166.MirrorOrbit.periodic_pos_and_particle`,
  `Papers.arxiv_2504_00166.MirrorOrbit.thmNegDiscriminant`: primitive root structure, minimal period
  $b$, exact cycle-time sum $T = 2 k b \mu / (\mu - \mathcal{E}^2)$, and continuous-time
  periodicity.
- `Papers.arxiv_2504_00166.isPeriodicMirrorParam_one_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.zeroEnergyNegDiscr_mirrorPeriod`,
  `Papers.arxiv_2504_00166.MirrorOrbit.zeroEnergyNegDiscr_periodic`: concrete verification on the
  zero-energy negative-discriminant orbit ($\mu = 1$, $\mathcal{E} = 0$, $a = 1$, $b = 2$,
  $T = 5 / 2$).

## Source correspondence

From `main.tex` (`arXiv:2504.00166v1`):
- Section 4.3 complex rotation conjugacy (`\label{secSmallSP}`, lines 757–784, 831–838):
  `Papers.arxiv_2504_00166.mirrorComplexMultiplier_eq_exp_arccos`,
  `Papers.arxiv_2504_00166.MirrorOrbit.unitCircleCoord`,
  `Papers.arxiv_2504_00166.MirrorOrbit.norm_unitCircleCoord`,
  `Papers.arxiv_2504_00166.MirrorOrbit.unitCircleCoord_eq_zpow_mul`,
  `Papers.arxiv_2504_00166.MirrorOrbit.ofReal_sigma₁_eq_mirrorMobiusInv`,
  `Papers.arxiv_2504_00166.MirrorOrbit.ofReal_sigma₁_eq_div_unitCircleCoord`.
- Section 4.3 density of periodic parameters (line 785):
  `Papers.arxiv_2504_00166.IsPeriodicMirrorParam`,
  `Papers.arxiv_2504_00166.exists_periodicMirrorParam_near`,
  `Papers.arxiv_2504_00166.exists_periodicMirrorOrbit_near`,
  `Papers.arxiv_2504_00166.subset_closure_isPeriodicMirrorParam`,
  `Papers.arxiv_2504_00166.subset_closure_isPeriodicMirrorParam_prod`.
- Section 4.3 spatial boundedness and periodic solutions (`\eqref{ecuXnRecu}`,
  `\eqref{ecuFuncionL}`, lines 788–872):
  `Papers.arxiv_2504_00166.abs_mirrorPosFun_le_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.abs_pos_le_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.bounded_pos_of_discriminant_neg`,
  `Papers.arxiv_2504_00166.MirrorOrbit.ofReal_x₁_eq_unitCircleCoord`,
  `Papers.arxiv_2504_00166.MirrorOrbit.mirrorPeriod`,
  `Papers.arxiv_2504_00166.MirrorOrbit.minimalPeriod_mirrorMap_sigma₁_zero`,
  `Papers.arxiv_2504_00166.MirrorOrbit.sum_Icc_x₁_eq_neg_mirrorPeriod_div_two`,
  `Papers.arxiv_2504_00166.MirrorOrbit.sum_range_tau_eq_mirrorPeriod`,
  `Papers.arxiv_2504_00166.MirrorOrbit.periodic_pos_and_particle`,
  `Papers.arxiv_2504_00166.MirrorOrbit.thmNegDiscriminant`.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2504_00166

/-! ### Parameter inequalities and trigonometric multiplier representation for $\Delta < 0$ -/

/-- Whenever $\Delta = \mathcal{E}^2 - \mu < 0$, the squared mass $\mu$ is strictly positive. -/
theorem sqMass_pos_of_discriminant_neg {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) : 0 < μ := by
  rw [mirrorDiscriminant_def] at hΔ; linarith [sq_nonneg ℰ]

/-- Whenever $\Delta = \mathcal{E}^2 - \mu < 0$, $\mu - \mathcal{E}^2 = -\Delta$ is positive. -/
theorem sqMass_sub_energy_sq_pos_of_discriminant_neg {μ ℰ : ℝ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) : 0 < μ - ℰ ^ 2 := by
  rw [mirrorDiscriminant_def] at hΔ; linarith

/-- Whenever $\Delta = \mathcal{E}^2 - \mu < 0$, $|\mathcal{E}| < \sqrt{\mu}$. -/
theorem abs_energy_lt_sqrt_of_discriminant_neg {μ ℰ : ℝ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) : |ℰ| < √μ := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg ℰ) (by rw [mirrorDiscriminant_def] at hΔ; linarith)

/-- Whenever $\Delta = \mathcal{E}^2 - \mu < 0$, $\sqrt{\mu} - |\mathcal{E}| > 0$. -/
theorem sqrt_sub_abs_energy_pos_of_discriminant_neg {μ ℰ : ℝ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) : 0 < √μ - |ℰ| :=
  sub_pos.mpr (abs_energy_lt_sqrt_of_discriminant_neg hΔ)

/-- When $\Delta < 0$, the complex rotation multiplier $\lambda = \sigma_{\mathrm{at}} /
\sigma_{\mathrm{re}}$ is nonzero. -/
theorem mirrorComplexMultiplier_ne_zero {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    mirrorComplexMultiplier μ ℰ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_mirrorComplexMultiplier hΔ]; exact one_ne_zero

/-- For $\mu > 0$ and $\varphi \in (0, \pi)$, $\mathcal{E} = \sqrt{\mu} \cos \varphi$ has strictly
negative discriminant $\Delta = -\mu \sin^2 \varphi < 0$. -/
theorem mirrorDiscriminant_sqrt_mul_cos_neg {μ φ : ℝ} (hμ : 0 < μ)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    mirrorDiscriminant μ (√μ * Real.cos φ) = -μ * Real.sin φ ^ 2 ∧
      mirrorDiscriminant μ (√μ * Real.cos φ) < 0 := by
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have heq : mirrorDiscriminant μ (√μ * Real.cos φ) = -μ * Real.sin φ ^ 2 := by
    rw [mirrorDiscriminant_def, mul_pow, Real.sq_sqrt hμ.le]
    linear_combination μ * Real.sin_sq_add_cos_sq φ
  refine ⟨heq, ?_⟩
  rw [heq, neg_mul, neg_lt_zero]
  exact mul_pos hμ (sq_pos_of_pos hsin)

/-- For $\mu > 0$ and $\varphi \in (0, \pi)$, the complex multiplier at
$\mathcal{E} = \sqrt{\mu} \cos \varphi$ equals $e^{i (2 \pi - 2 \varphi)}$. -/
theorem mirrorComplexMultiplier_sqrt_mul_cos {μ φ : ℝ} (hμ : 0 < μ)
    (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    mirrorComplexMultiplier μ (√μ * Real.cos φ) =
      Complex.exp (↑(2 * Real.pi - 2 * φ) * Complex.I) := by
  have hsin_nonneg : 0 ≤ Real.sin φ := (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2).le
  have hsqrt_pos : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hsqrtC : (√μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hrad : √(-mirrorDiscriminant μ (√μ * Real.cos φ)) = √μ * Real.sin φ := by
    rw [(mirrorDiscriminant_sqrt_mul_cos_neg hμ hφ).1,
      show -(-μ * Real.sin φ ^ 2) = (√μ * Real.sin φ) ^ 2 by rw [mul_pow, Real.sq_sqrt hμ.le]; ring,
      Real.sqrt_sq (mul_nonneg hsqrt_pos.le hsin_nonneg)]
  have hat : mirrorComplexAt μ (√μ * Real.cos φ) =
      (√μ : ℂ) * Complex.exp (↑(-φ) * Complex.I) := by
    rw [mirrorComplexAt_def, hrad, Complex.exp_mul_I]; push_cast
    rw [Complex.cos_neg, Complex.sin_neg]; ring
  have hre : mirrorComplexRe μ (√μ * Real.cos φ) =
      (√μ : ℂ) * Complex.exp (↑φ * Complex.I) := by
    rw [mirrorComplexRe_def, hrad, Complex.exp_mul_I]; push_cast; ring
  calc
    mirrorComplexMultiplier μ (√μ * Real.cos φ)
      = ((√μ : ℂ) * Complex.exp (↑(-φ) * Complex.I)) /
          ((√μ : ℂ) * Complex.exp (↑φ * Complex.I)) := by rw [mirrorComplexMultiplier_def, hat, hre]
    _ = Complex.exp (↑(-φ) * Complex.I - ↑φ * Complex.I) := by
        rw [mul_div_mul_left _ _ hsqrtC, ← Complex.exp_sub]
    _ = Complex.exp (↑(-2 * φ) * Complex.I) * Complex.exp (2 * ↑Real.pi * Complex.I) := by
        rw [Complex.exp_two_pi_mul_I, mul_one]; congr 1; push_cast; ring
    _ = Complex.exp (↑(2 * Real.pi - 2 * φ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Whenever $\Delta < 0$, $\arccos(\mathcal{E} / \sqrt{\mu})$ lies strictly inside $(0, \pi)$. -/
theorem arccos_div_sqrt_mem_Ioo {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    Real.arccos (ℰ / √μ) ∈ Set.Ioo 0 Real.pi := by
  have hsqrt : 0 < √μ := Real.sqrt_pos.mpr (sqMass_pos_of_discriminant_neg hΔ)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp (abs_energy_lt_sqrt_of_discriminant_neg hΔ)
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hsqrt).mpr hhi),
    Real.arccos_lt_pi.mpr ((lt_div_iff₀ hsqrt).mpr (by linarith))⟩

/-- Trigonometric representation $\lambda = e^{i (2 \pi - 2 \arccos(\mathcal{E} / \sqrt{\mu}))}$
of the complex rotation multiplier in the negative-discriminant regime $\Delta < 0$. -/
theorem mirrorComplexMultiplier_eq_exp_arccos {μ ℰ : ℝ} (hΔ : mirrorDiscriminant μ ℰ < 0) :
    mirrorComplexMultiplier μ ℰ =
      Complex.exp (↑(2 * Real.pi - 2 * Real.arccos (ℰ / √μ)) * Complex.I) := by
  have hμ : 0 < μ := sqMass_pos_of_discriminant_neg hΔ
  have hsqrt : 0 < √μ := Real.sqrt_pos.mpr hμ
  have habs : |ℰ / √μ| ≤ 1 := by
    rw [abs_div, abs_of_pos hsqrt]
    exact (div_le_one hsqrt).mpr (abs_energy_lt_sqrt_of_discriminant_neg hΔ).le
  obtain ⟨hlo, hhi⟩ := abs_le.mp habs
  have hcos : √μ * Real.cos (Real.arccos (ℰ / √μ)) = ℰ := by
    rw [Real.cos_arccos hlo hhi, mul_div_cancel₀ _ hsqrt.ne']
  conv_lhs => rw [← hcos]
  exact mirrorComplexMultiplier_sqrt_mul_cos hμ (arccos_div_sqrt_mem_Ioo hΔ)

/-! ### Invariants, unit-circle rotation conjugacy, and complex position formula on `MirrorOrbit` -/

namespace MirrorOrbit

/-- On any negative-discriminant mirror orbit, $|\mathcal{E}| < \sqrt{\mu}$. -/
theorem abs_energy_lt_sqrt_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    |M.ℰ| < √M.μ :=
  Papers.arxiv_2504_00166.abs_energy_lt_sqrt_of_discriminant_neg (M.discriminant_def ▸ hΔ)

/-- On any negative-discriminant mirror orbit, $0 < \sqrt{\mu} - |\mathcal{E}|$. -/
theorem sqrt_sub_abs_energy_pos_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    0 < √M.μ - |M.ℰ| :=
  Papers.arxiv_2504_00166.sqrt_sub_abs_energy_pos_of_discriminant_neg (M.discriminant_def ▸ hΔ)

/-- On any negative-discriminant mirror orbit, $0 < \mu - \mathcal{E}^2$. -/
theorem sqMass_sub_energy_sq_pos_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    0 < M.μ - M.ℰ ^ 2 :=
  Papers.arxiv_2504_00166.sqMass_sub_energy_sq_pos_of_discriminant_neg (M.discriminant_def ▸ hΔ)

/-- On any negative-discriminant mirror orbit, $E_2^n \sigma_1^n < 0$ for all $n \in \mathbb{Z}$. -/
theorem E₂_mul_sigma₁_neg_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0)
    (n : ℤ) : M.E₂ n * M.sigma₁ n < 0 := by
  linarith [M.two_mul_E₂_mul_sigma₁_eq_sub n, sq_nonneg (M.sigma₁ n - M.ℰ)]

/-- On any negative-discriminant mirror orbit, $E_2^n / \sigma_1^n < 0$ for all $n \in \mathbb{Z}$.
-/
theorem E₂_div_sigma₁_neg_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0)
    (n : ℤ) : M.E₂ n / M.sigma₁ n < 0 := by
  rw [show M.E₂ n / M.sigma₁ n = (M.E₂ n * M.sigma₁ n) / M.sigma₁ n ^ 2 by
    rw [sq, mul_div_mul_right _ _ (M.sigma₁_ne_zero n)]]
  exact div_neg_of_neg_of_pos (M.E₂_mul_sigma₁_neg_of_discriminant_neg hΔ n)
    (sq_pos_of_ne_zero (M.sigma₁_ne_zero n))

/-- On any negative-discriminant mirror orbit, $k = x_1^0 E_2^0 / \sigma_1^0 > 0$. -/
theorem constOfMotion_pos_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    0 < M.constOfMotion := by
  rw [M.constOfMotion_def, mul_div_assoc]
  exact mul_pos_of_neg_of_neg (M.x₁_neg 0) (M.E₂_div_sigma₁_neg_of_discriminant_neg hΔ 0)

/-- On any negative-discriminant mirror orbit, $\kappa = -2 E_2^0 / \sigma_1^0 > 0$. -/
theorem kappa_pos_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    0 < M.kappa := by
  rw [M.kappa_def, mul_div_assoc]
  exact mul_pos_of_neg_of_neg (by norm_num) (M.E₂_div_sigma₁_neg_of_discriminant_neg hΔ 0)

/-- Complex unit-circle Möbius coordinate $z_n = h(\sigma_1^n)$ along a mirror orbit. -/
noncomputable def unitCircleCoord (M : MirrorOrbit) (n : ℤ) : ℂ :=
  mirrorMobius (mirrorComplexAt M.μ M.ℰ) (mirrorComplexRe M.μ M.ℰ) (M.sigma₁ n : ℂ)

theorem unitCircleCoord_def (M : MirrorOrbit) (n : ℤ) :
    M.unitCircleCoord n =
      mirrorMobius (mirrorComplexAt M.μ M.ℰ) (mirrorComplexRe M.μ M.ℰ) (M.sigma₁ n : ℂ) := rfl

/-- When $\Delta < 0$, every Möbius coordinate $z_n$ has unit complex norm $\|z_n\| = 1$. -/
theorem norm_unitCircleCoord (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    ‖M.unitCircleCoord n‖ = 1 :=
  norm_mirrorMobius_ofReal (M.discriminant_def ▸ hΔ) (M.sigma₁ n)

/-- When $\Delta < 0$, every Möbius coordinate $z_n$ is nonzero. -/
theorem unitCircleCoord_ne_zero (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    M.unitCircleCoord n ≠ 0 := by
  rw [← norm_ne_zero_iff, M.norm_unitCircleCoord hΔ n]; exact one_ne_zero

/-- When $\Delta < 0$, every Möbius coordinate $z_n$ avoids $-1$. -/
theorem unitCircleCoord_ne_neg_one (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    M.unitCircleCoord n ≠ -1 :=
  mirrorMobius_ofReal_ne_neg_one (M.discriminant_def ▸ hΔ) (M.sigma₁ n)

/-- One-step complex rotation recurrence $z_{n + 1} = \lambda z_n$ for $\Delta < 0$. -/
theorem unitCircleCoord_succ (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    M.unitCircleCoord (n + 1) = mirrorComplexMultiplier M.μ M.ℰ * M.unitCircleCoord n := by
  rw [unitCircleCoord_def, M.sigma₁_succ n,
    mirrorMobius_mirrorMap_complex (M.discriminant_def ▸ hΔ) (M.sigma₁_ne_two_mul n),
    ← unitCircleCoord_def]

/-- Bilateral shift law $z_{n + m} = \lambda^m z_n$ along any negative-discriminant mirror orbit. -/
theorem unitCircleCoord_add (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n m : ℤ) :
    M.unitCircleCoord (n + m) = (mirrorComplexMultiplier M.μ M.ℰ) ^ m * M.unitCircleCoord n := by
  have hmult0 : mirrorComplexMultiplier M.μ M.ℰ ≠ 0 :=
    mirrorComplexMultiplier_ne_zero (M.discriminant_def ▸ hΔ)
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, M.unitCircleCoord_succ hΔ, ih, zpow_add_one₀ hmult0]
    ring
  | pred k ih =>
    have hstep := M.unitCircleCoord_succ hΔ (n + (-↑k - 1))
    rw [show n + (-↑k - 1) + 1 = n + -↑k by ring, ih] at hstep
    apply mul_left_cancel₀ hmult0
    rw [← hstep, zpow_sub_one₀ hmult0]
    calc
      (mirrorComplexMultiplier M.μ M.ℰ) ^ (-(k : ℤ)) * M.unitCircleCoord n
        = (mirrorComplexMultiplier M.μ M.ℰ * (mirrorComplexMultiplier M.μ M.ℰ)⁻¹) *
            ((mirrorComplexMultiplier M.μ M.ℰ) ^ (-(k : ℤ)) * M.unitCircleCoord n) := by
          rw [mul_inv_cancel₀ hmult0, one_mul]
      _ = mirrorComplexMultiplier M.μ M.ℰ *
            ((mirrorComplexMultiplier M.μ M.ℰ) ^ (-(k : ℤ)) *
              (mirrorComplexMultiplier M.μ M.ℰ)⁻¹ * M.unitCircleCoord n) := by ring

/-- Explicit rotation iterate formula $z_n = \lambda^n z_0$ for all $n \in \mathbb{Z}$ when
$\Delta < 0$. -/
theorem unitCircleCoord_eq_zpow_mul (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    M.unitCircleCoord n = (mirrorComplexMultiplier M.μ M.ℰ) ^ n * M.unitCircleCoord 0 := by
  simpa using M.unitCircleCoord_add hΔ 0 n

/-- Inverse Möbius recovery $\sigma_1^n = h^{-1}(z_n)$ of the forward light-cone coordinate from
its unit-circle coordinate $z_n$ when $\Delta < 0$. -/
theorem ofReal_sigma₁_eq_mirrorMobiusInv (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    (M.sigma₁ n : ℂ) =
      mirrorMobiusInv (mirrorComplexAt M.μ M.ℰ) (mirrorComplexRe M.μ M.ℰ)
        (M.unitCircleCoord n) := by
  have hΔ' : mirrorDiscriminant M.μ M.ℰ < 0 := M.discriminant_def ▸ hΔ
  have hne : (M.sigma₁ n : ℂ) ≠ mirrorComplexRe M.μ M.ℰ := fun h ↦
    mirrorComplexRe_sub_ofReal_ne_zero hΔ' (M.sigma₁ n) (sub_eq_zero.mpr h.symm)
  exact (mirrorMobiusInv_mirrorMobius (mirrorComplexAt_ne_mirrorComplexRe hΔ') hne).symm

/-- Rational recovery $\sigma_1^n = (\sigma_{\mathrm{at}} + z_n \sigma_{\mathrm{re}}) / (1 + z_n)$
in $\mathbb{C}$ for $\Delta < 0$. -/
theorem ofReal_sigma₁_eq_div_unitCircleCoord (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    (M.sigma₁ n : ℂ) =
      (mirrorComplexAt M.μ M.ℰ + M.unitCircleCoord n * mirrorComplexRe M.μ M.ℰ) /
        (1 + M.unitCircleCoord n) := by
  rw [M.ofReal_sigma₁_eq_mirrorMobiusInv hΔ n, mirrorMobiusInv_def]

/-- Exact complex rational identity expressing the collision position $x_1^n$ as a Laurent linear
combination of $z_n^{-1}$, $z_n$, and $1$ when $\Delta < 0$:
$$x_1^n = \frac{-k (\sigma_{\mathrm{at}}^2 z_n^{-1} + \sigma_{\mathrm{re}}^2 z_n + 2 \mu)}
{2 (-\Delta)}.$$ -/
theorem ofReal_x₁_eq_unitCircleCoord (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    (M.x₁ n : ℂ) =
      -(M.constOfMotion : ℂ) *
        ((mirrorComplexAt M.μ M.ℰ) ^ 2 * (M.unitCircleCoord n)⁻¹ +
          (mirrorComplexRe M.μ M.ℰ) ^ 2 * M.unitCircleCoord n + 2 * (M.μ : ℂ)) /
        (2 * (-(M.discriminant : ℂ))) := by
  have hΔ' : mirrorDiscriminant M.μ M.ℰ < 0 := M.discriminant_def ▸ hΔ
  set a := mirrorComplexAt M.μ M.ℰ
  set b := mirrorComplexRe M.μ M.ℰ
  set z := M.unitCircleCoord n
  have hz0 : z ≠ 0 := M.unitCircleCoord_ne_zero hΔ n
  have h1z : 1 + z ≠ 0 := fun h ↦ M.unitCircleCoord_ne_neg_one hΔ n (by linear_combination h)
  have hΔC : (-(M.discriminant : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hΔ.ne)
  have hsum : a + b = 2 * (M.ℰ : ℂ) := mirrorComplexAt_add_mirrorComplexRe M.μ M.ℰ
  have hprod : a * b = (M.μ : ℂ) := mirrorComplexAt_mul_mirrorComplexRe hΔ'
  have hℰ_eq : (M.ℰ : ℂ) = (a + b) / 2 := by linear_combination -hsum / 2
  have hΔ_eq : (M.discriminant : ℂ) = (a - b) ^ 2 / 4 := by
    rw [M.discriminant_def, mirrorDiscriminant_def]; push_cast; rw [hℰ_eq, ← hprod]; ring
  have hden_real : 0 < (M.sigma₁ n - M.ℰ) ^ 2 - mirrorDiscriminant M.μ M.ℰ := by
    rw [sub_sq_sub_mirrorDiscriminant]; exact quadratic_pos_of_discriminant_neg hΔ'
  have hdenC : ((M.sigma₁ n : ℂ) - (M.ℰ : ℂ)) ^ 2 - (M.discriminant : ℂ) ≠ 0 := by
    rw [M.discriminant_def]; exact_mod_cast hden_real.ne'
  have hcast :
      (M.x₁ n : ℂ) =
        -2 * (M.constOfMotion : ℂ) * (M.sigma₁ n : ℂ) ^ 2 /
          (((M.sigma₁ n : ℂ) - (M.ℰ : ℂ)) ^ 2 - (M.discriminant : ℂ)) := by
    rw [M.x₁_eq_mirrorPosFun n, mirrorPosFun_def, ← M.discriminant_def]; push_cast; rfl
  rw [hcast, M.ofReal_sigma₁_eq_div_unitCircleCoord hΔ n]
  change -2 * (M.constOfMotion : ℂ) * ((a + z * b) / (1 + z)) ^ 2 /
      (((a + z * b) / (1 + z) - (M.ℰ : ℂ)) ^ 2 - (M.discriminant : ℂ)) =
    -(M.constOfMotion : ℂ) * (a ^ 2 * z⁻¹ + b ^ 2 * z + 2 * (M.μ : ℂ)) /
      (2 * -(M.discriminant : ℂ))
  have hquad_z :
      ((a + z * b) / (1 + z) - (M.ℰ : ℂ)) ^ 2 - (M.discriminant : ℂ) =
        -(a - b) ^ 2 * z / (1 + z) ^ 2 := by
    rw [hℰ_eq, hΔ_eq]; field_simp; ring
  rw [hquad_z, hΔ_eq, ← hprod]
  have hab_ne : (a - b) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (sub_ne_zero.mpr (mirrorComplexAt_ne_mirrorComplexRe hΔ'))
  field_simp; ring

end MirrorOrbit

/-! ### Global spatial boundedness for $\Delta < 0$ -/

/-- Lower bound $((\sqrt{\mu} - |\mathcal{E}|) / \sqrt{\mu}) (\sigma^2 + \mu) \le
(\sigma - \mathcal{E})^2 - \Delta$ valid for all $\sigma \in \mathbb{R}$ when $\Delta < 0$. -/
theorem mul_add_sq_le_quadratic_of_discriminant_neg {μ ℰ : ℝ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) (σ : ℝ) :
    ((√μ - |ℰ|) / √μ) * (σ ^ 2 + μ) ≤ (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ := by
  have hμ : 0 < μ := sqMass_pos_of_discriminant_neg hΔ
  have hsqrt : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hsq : 2 * √μ * |σ| ≤ σ ^ 2 + μ := by
    have hexp : (|σ| - √μ) ^ 2 = σ ^ 2 - 2 * √μ * |σ| + μ := by
      rw [sub_sq, sq_abs, Real.sq_sqrt hμ.le]; ring
    linarith [sq_nonneg (|σ| - √μ)]
  have hdiv : 2 * |σ| ≤ (σ ^ 2 + μ) / √μ := (le_div_iff₀ hsqrt).mpr (by linarith)
  have hlin : 2 * ℰ * σ ≤ (|ℰ| / √μ) * (σ ^ 2 + μ) := by
    calc
      2 * ℰ * σ ≤ 2 * |ℰ * σ| := by linarith [le_abs_self (ℰ * σ)]
      _ = |ℰ| * (2 * |σ|) := by rw [abs_mul]; ring
      _ ≤ |ℰ| * ((σ ^ 2 + μ) / √μ) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg ℰ)
      _ = (|ℰ| / √μ) * (σ ^ 2 + μ) := by ring
  rw [sub_sq_sub_mirrorDiscriminant,
    show (√μ - |ℰ|) / √μ = 1 - |ℰ| / √μ by rw [sub_div, div_self hsqrt.ne']]
  linarith

/-- Uniform rational bound $|L(\sigma)| \le 2 |k| \sqrt{\mu} / (\sqrt{\mu} - |\mathcal{E}|)$ on
`mirrorPosFun` across all $\sigma \in \mathbb{R}$ whenever $\Delta < 0$. -/
theorem abs_mirrorPosFun_le_of_discriminant_neg {μ ℰ : ℝ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) (k σ : ℝ) :
    |mirrorPosFun μ ℰ k σ| ≤ 2 * |k| * √μ / (√μ - |ℰ|) := by
  have hμ : 0 < μ := sqMass_pos_of_discriminant_neg hΔ
  have hsqrt : 0 < √μ := Real.sqrt_pos.mpr hμ
  have hsub : 0 < √μ - |ℰ| := sqrt_sub_abs_energy_pos_of_discriminant_neg hΔ
  have hD_pos : 0 < (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ := by
    rw [sub_sq_sub_mirrorDiscriminant]
    exact quadratic_pos_of_discriminant_neg hΔ
  set D := (σ - ℰ) ^ 2 - mirrorDiscriminant μ ℰ
  have hlow : (√μ - |ℰ|) * σ ^ 2 ≤ √μ * D := by
    have h1 := mul_add_sq_le_quadratic_of_discriminant_neg hΔ σ
    have h2 : ((√μ - |ℰ|) / √μ) * σ ^ 2 ≤ ((√μ - |ℰ|) / √μ) * (σ ^ 2 + μ) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos hsub hsqrt).le
    have h3 : ((√μ - |ℰ|) / √μ) * σ ^ 2 ≤ D := h2.trans h1
    calc
      (√μ - |ℰ|) * σ ^ 2 = √μ * (((√μ - |ℰ|) / √μ) * σ ^ 2) := by field_simp
      _ ≤ √μ * D := mul_le_mul_of_nonneg_left h3 hsqrt.le
  rw [mirrorPosFun_def, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
    abs_of_nonneg (sq_nonneg σ), abs_of_pos hD_pos, div_le_div_iff₀ hD_pos hsub]
  calc
    2 * |k| * σ ^ 2 * (√μ - |ℰ|) = 2 * |k| * ((√μ - |ℰ|) * σ ^ 2) := by ring
    _ ≤ 2 * |k| * (√μ * D) := mul_le_mul_of_nonneg_left hlow (by positivity)
    _ = 2 * |k| * √μ * D := by ring

namespace MirrorOrbit

/-- Positivity of $2 k \sqrt{\mu} / (\sqrt{\mu} - |\mathcal{E}|) > 0$ when $\Delta < 0$. -/
theorem pos_bound_pos_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    0 < 2 * M.constOfMotion * √M.μ / (√M.μ - |M.ℰ|) :=
  div_pos (mul_pos (mul_pos two_pos (M.constOfMotion_pos_of_discriminant_neg hΔ))
    (Real.sqrt_pos.mpr M.sqMass_pos)) (M.sqrt_sub_abs_energy_pos_of_discriminant_neg hΔ)

/-- Uniform discrete bound $|x_1^n| \le 2 k \sqrt{\mu} / (\sqrt{\mu} - |\mathcal{E}|)$ for
$\Delta < 0$. -/
theorem abs_x₁_le_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    |M.x₁ n| ≤ 2 * M.constOfMotion * √M.μ / (√M.μ - |M.ℰ|) := by
  rw [M.x₁_eq_mirrorPosFun n]
  refine (abs_mirrorPosFun_le_of_discriminant_neg (M.discriminant_def ▸ hΔ) M.constOfMotion
    (M.sigma₁ n)).trans_eq (by rw [abs_of_pos (M.constOfMotion_pos_of_discriminant_neg hΔ)])

/-- Uniform discrete bound $|x_4^n| \le 2 k \sqrt{\mu} / (\sqrt{\mu} - |\mathcal{E}|)$ for
$\Delta < 0$. -/
theorem abs_x₄_le_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) (n : ℤ) :
    |M.x₄ n| ≤ 2 * M.constOfMotion * √M.μ / (√M.μ - |M.ℰ|) := by
  rw [M.x₄_def, abs_neg]; exact M.abs_x₁_le_of_discriminant_neg hΔ n

/-- At every time $t \in \mathbb{R}$, $|x_i(t)| \le |x_1(t)|$ for all $i \in \mathrm{Fin}\, 4$. -/
theorem abs_pos_le_abs_pos_zero (M : MirrorOrbit) (t : ℝ) (i : Fin 4) :
    |M.pos t i| ≤ |M.pos t 0| := by
  have hmono : Monotone (M.pos t) :=
    M.isFullRelativisticBilliardTrajectory.2.2.1.2 t (Set.mem_univ t)
  have hlo : M.pos t 0 ≤ M.pos t i := hmono (Fin.zero_le i)
  have hhi : M.pos t i ≤ -M.pos t 0 := by
    have hlast : M.pos t i ≤ M.pos t (Fin.last 3) := hmono (Fin.le_last i)
    have h3 : M.pos t (Fin.last 3) = M.pos t 3 := rfl
    linarith [M.pos_zero_eq_neg_pos_three t]
  have hn : -|M.pos t 0| ≤ M.pos t 0 := neg_abs_le (M.pos t 0)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On $[t_n, t_{n + 1})$, particle $1$ moves affinely between $x_1^n$ and $x_1^{n + 1}$, hence
$|x_1(t)| \le \max(|x_1^n|, |x_1^{n + 1}|)$. -/
theorem abs_pos_zero_le_max (M : MirrorOrbit) (t : ℝ) :
    |M.pos t 0| ≤ max |M.x₁ (M.stepIndex t)| |M.x₁ (M.stepIndex t + 1)| := by
  set n := M.stepIndex t
  have hτ_pos : 0 < M.tau n := M.tau_pos n
  set s := (t - M.tCol n) / M.tau n
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr (M.tCol_stepIndex_le t)) hτ_pos.le
  have hs1 : 0 ≤ 1 - s := by
    linarith [(div_lt_one hτ_pos).mpr (by linarith [M.lt_tCol_stepIndex_succ t, M.tCol_sub_eq_tau n]
      : t - M.tCol n < M.tau n)]
  have hconv : M.pos t 0 = (1 - s) * M.x₁ n + s * M.x₁ (n + 1) := by
    rw [M.pos_zero]
    have hvτ : M.v₁ n * M.tau n = M.x₁ (n + 1) - M.x₁ n := by
      linarith [M.x₁_succ_eq_add_v₁_mul_tau n]
    calc
      M.x₁ n + M.v₁ n * (t - M.tCol n)
        = M.x₁ n + (M.v₁ n * M.tau n) * s := by dsimp only [s]; field_simp [hτ_pos.ne']
      _ = (1 - s) * M.x₁ n + s * M.x₁ (n + 1) := by rw [hvτ]; ring
  set B := max |M.x₁ n| |M.x₁ (n + 1)|
  calc
    |M.pos t 0| = |(1 - s) * M.x₁ n + s * M.x₁ (n + 1)| := by rw [hconv]
    _ ≤ |(1 - s) * M.x₁ n| + |s * M.x₁ (n + 1)| := abs_add_le _ _
    _ = (1 - s) * |M.x₁ n| + s * |M.x₁ (n + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs1, abs_of_nonneg hs0]
    _ ≤ (1 - s) * B + s * B := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hs1)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)
    _ = B := by ring

/-- Continuous-time uniform spatial bound $|x_i(t)| \le 2 k \sqrt{\mu} / (\sqrt{\mu} -
|\mathcal{E}|)$ across all $t \in \mathbb{R}$ and all four particles when $\Delta < 0$. -/
theorem abs_pos_le_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0)
    (t : ℝ) (i : Fin 4) :
    |M.pos t i| ≤ 2 * M.constOfMotion * √M.μ / (√M.μ - |M.ℰ|) :=
  (M.abs_pos_le_abs_pos_zero t i).trans <| (M.abs_pos_zero_le_max t).trans <|
    max_le (M.abs_x₁_le_of_discriminant_neg hΔ _) (M.abs_x₁_le_of_discriminant_neg hΔ _)

/-- Every negative-discriminant `MirrorOrbit` has globally bounded continuous-time trajectories for
all four particles on $\mathbb{R}$. -/
theorem bounded_pos_of_discriminant_neg (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    ∃ B > 0, ∀ (t : ℝ) (i : Fin 4), |M.pos t i| ≤ B :=
  ⟨2 * M.constOfMotion * √M.μ / (√M.μ - |M.ℰ|), M.pos_bound_pos_of_discriminant_neg hΔ,
    M.abs_pos_le_of_discriminant_neg hΔ⟩

end MirrorOrbit

/-! ### Density of periodic parameters in the negative-discriminant region -/

/-- A parameter pair $(\mu, \mathcal{E})$ is a periodic mirror parameter when $\mu > 0$,
$\Delta = \mathcal{E}^2 - \mu < 0$, and the complex rotation multiplier
$\lambda = \sigma_{\mathrm{at}} / \sigma_{\mathrm{re}}$ equals $e^{i (a / b) 2 \pi}$ for coprime
positive integers $a, b$. -/
def IsPeriodicMirrorParam (μ ℰ : ℝ) : Prop :=
  0 < μ ∧ mirrorDiscriminant μ ℰ < 0 ∧
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      mirrorComplexMultiplier μ ℰ =
        Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I)

theorem isPeriodicMirrorParam_def (μ ℰ : ℝ) :
    IsPeriodicMirrorParam μ ℰ =
      (0 < μ ∧ mirrorDiscriminant μ ℰ < 0 ∧
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
          mirrorComplexMultiplier μ ℰ =
            Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I)) := rfl

@[simp, grind =]
theorem isPeriodicMirrorParam_iff {μ ℰ : ℝ} :
    IsPeriodicMirrorParam μ ℰ ↔
      0 < μ ∧ mirrorDiscriminant μ ℰ < 0 ∧
        ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
          mirrorComplexMultiplier μ ℰ =
            Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I) := Iff.rfl

private lemma isPeriodicMirrorParam_of_rat {μ : ℝ} (hμ : 0 < μ) {q : ℚ}
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    IsPeriodicMirrorParam μ (√μ * Real.cos (Real.pi * (1 - (q : ℝ)))) := by
  set φ : ℝ := Real.pi * (1 - (q : ℝ))
  have hφ : φ ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos Real.pi_pos (sub_pos.mpr hq1),
      by simpa using mul_lt_mul_of_pos_left (sub_lt_self (1 : ℝ) hq0) Real.pi_pos⟩
  have hΔ : mirrorDiscriminant μ (√μ * Real.cos φ) < 0 :=
    (mirrorDiscriminant_sqrt_mul_cos_neg hμ hφ).2
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq0
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  let a : ℕ := q.num.toNat
  let b : ℕ := q.den
  have ha_pos : 0 < a := Int.lt_toNat.mpr (by simpa using hnum_pos)
  have ha_cast : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hcop : Nat.Coprime a b := by
    have hnatAbs : q.num.natAbs = a :=
      Int.ofNat_inj.mp (by rw [Int.natCast_natAbs, abs_of_pos hnum_pos, ha_cast])
    exact hnatAbs ▸ q.reduced
  have hdiv : (a : ℝ) / (b : ℝ) = (q : ℝ) := by rw [Rat.cast_def, ← ha_cast]; push_cast; rfl
  refine ⟨hμ, hΔ, a, b, ha_pos, q.den_pos, hcop, ?_⟩
  rw [mirrorComplexMultiplier_sqrt_mul_cos hμ hφ, hdiv]
  congr 1; rw [show 2 * Real.pi - 2 * φ = (q : ℝ) * (2 * Real.pi) by dsimp [φ]; ring]

/-- Periodic mirror parameters are dense in the negative-discriminant energy interval for every
fixed $\mu > 0$: given $\Delta = \mathcal{E}^2 - \mu < 0$ and $\varepsilon > 0$, there exists
$\mathcal{E}'$ with $|\mathcal{E}' - \mathcal{E}| < \varepsilon$ and `IsPeriodicMirrorParam μ ℰ'`.
-/
theorem exists_periodicMirrorParam_near {μ ℰ ε : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ < 0) (hε : 0 < ε) :
    ∃ ℰ' : ℝ, |ℰ' - ℰ| < ε ∧ IsPeriodicMirrorParam μ ℰ' := by
  have hsqrt : 0 < √μ := Real.sqrt_pos.mpr hμ
  set φ₀ := Real.arccos (ℰ / √μ)
  have hφ₀ : φ₀ ∈ Set.Ioo 0 Real.pi := arccos_div_sqrt_mem_Ioo hΔ
  set u₀ := 1 - φ₀ / Real.pi
  have hu₀0 : 0 < u₀ := sub_pos.mpr ((div_lt_one Real.pi_pos).mpr hφ₀.2)
  have hu₀1 : u₀ < 1 := sub_lt_self 1 (div_pos hφ₀.1 Real.pi_pos)
  let g : ℝ → ℝ := fun u ↦ √μ * Real.cos (Real.pi * (1 - u))
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_const.sub
      continuous_id)))
  have hg_u₀ : g u₀ = ℰ := by
    have harg : Real.pi * (1 - u₀) = φ₀ := by dsimp only [u₀]; field_simp [Real.pi_ne_zero]; ring
    have habs : |ℰ / √μ| ≤ 1 := by
      rw [abs_div, abs_of_pos hsqrt]
      exact (div_le_one hsqrt).mpr (abs_energy_lt_sqrt_of_discriminant_neg hΔ).le
    obtain ⟨hlo, hhi⟩ := abs_le.mp habs
    dsimp only [g]; rw [harg, Real.cos_arccos hlo hhi, mul_div_cancel₀ _ hsqrt.ne']
  obtain ⟨δ, _, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt ε hε
  set lo := max 0 (u₀ - δ)
  set hi := min 1 (u₀ + δ)
  have hlo_lt_hi : lo < hi := (max_lt hu₀0 (by linarith)).trans (lt_min hu₀1 (by linarith))
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hq0 : 0 < (q : ℝ) := (le_max_left 0 (u₀ - δ)).trans_lt hq_lo
  have hq1 : (q : ℝ) < 1 := hq_hi.trans_le (min_le_left 1 (u₀ + δ))
  have hdist_q : dist (q : ℝ) u₀ < δ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right 0 (u₀ - δ)], by linarith [min_le_right 1 (u₀ + δ)]⟩
  refine ⟨g (q : ℝ), ?_, isPeriodicMirrorParam_of_rat hμ hq0 hq1⟩
  have hdist_g := hδ hdist_q; rwa [hg_u₀, Real.dist_eq] at hdist_g

/-- Near any negative-discriminant parameter pair $(\mu, \mathcal{E})$ ($\mu > 0$, $\Delta < 0$),
there exists a full bilateral `MirrorOrbit` with the same squared mass $\mu$, perturbed half-energy
$|\mathcal{E}' - \mathcal{E}| < \varepsilon$, and periodic parameter `IsPeriodicMirrorParam`. -/
theorem exists_periodicMirrorOrbit_near {μ ℰ ε : ℝ}
    (hμ : 0 < μ) (hΔ : mirrorDiscriminant μ ℰ < 0) (hε : 0 < ε) :
    ∃ M : MirrorOrbit, M.μ = μ ∧ |M.ℰ - ℰ| < ε ∧ IsPeriodicMirrorParam M.μ M.ℰ := by
  obtain ⟨ℰ', hℰ', hper⟩ := exists_periodicMirrorParam_near hμ hΔ hε
  obtain ⟨M, hMμ, hMℰ⟩ := exists_mirrorOrbit hμ ℰ'
  exact ⟨M, hMμ, hMℰ ▸ hℰ', hMμ ▸ hMℰ ▸ hper⟩

/-- For any fixed $\mu > 0$, the negative-discriminant energy domain
$\{\mathcal{E} \in \mathbb{R} \mid \Delta(\mu, \mathcal{E}) < 0\}$ is contained in the topological
closure of $\{\mathcal{E} \in \mathbb{R} \mid \mathrm{IsPeriodicMirrorParam}(\mu, \mathcal{E})\}$.
-/
theorem subset_closure_isPeriodicMirrorParam {μ : ℝ} (hμ : 0 < μ) :
    {ℰ : ℝ | mirrorDiscriminant μ ℰ < 0} ⊆ closure {ℰ : ℝ | IsPeriodicMirrorParam μ ℰ} := by
  intro ℰ hΔ; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨ℰ', hdist, hper⟩ := exists_periodicMirrorParam_near hμ hΔ hε
  exact ⟨ℰ', hper, by rwa [Real.dist_eq, abs_sub_comm]⟩

/-- In the joint two-parameter plane $\mathbb{R}^2$, the open negative-discriminant region
$\{(\mu, \mathcal{E}) \mid \mu > 0 \wedge \Delta(\mu, \mathcal{E}) < 0\}$ is contained in the
closure of the periodic parameter set $\{(\mu, \mathcal{E}) \mid
\mathrm{IsPeriodicMirrorParam}(\mu, \mathcal{E})\}$. -/
theorem subset_closure_isPeriodicMirrorParam_prod :
    {p : ℝ × ℝ | 0 < p.1 ∧ mirrorDiscriminant p.1 p.2 < 0} ⊆
      closure {p : ℝ × ℝ | IsPeriodicMirrorParam p.1 p.2} := by
  rintro ⟨μ, ℰ⟩ ⟨hμ, hΔ⟩; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨ℰ', hdist, hper⟩ := exists_periodicMirrorParam_near hμ hΔ hε
  refine ⟨(μ, ℰ'), hper, ?_⟩
  rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm]; exact max_lt hε hdist

/-! ### Primitive-root multiplier, discrete minimal period, and continuous-time periodicity -/

/-- When $\Delta < 0$ and $\lambda = e^{i (a / b) 2 \pi}$ with $b > 0$ and $\gcd(a, b) = 1$,
$\lambda$ is a primitive $b$-th root of unity in $\mathbb{C}$. -/
theorem isPrimitiveRoot_mirrorComplexMultiplier {μ ℰ : ℝ} {a b : ℕ}
    (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hmult : mirrorComplexMultiplier μ ℰ =
      Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I)) :
    IsPrimitiveRoot (mirrorComplexMultiplier μ ℰ) b := by
  rw [hmult, show (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I =
      2 * ↑Real.pi * Complex.I * ((a : ℂ) / (b : ℂ)) by push_cast; ring]
  exact Complex.isPrimitiveRoot_exp_of_coprime a b hb.ne' hcop

/-- Under rational rotation $\lambda = e^{i (a / b) 2 \pi}$ with $b > 0$, $\lambda^b = 1$. -/
theorem mirrorComplexMultiplier_pow_eq_one {μ ℰ : ℝ} {a b : ℕ} (hb : 0 < b)
    (hmult : mirrorComplexMultiplier μ ℰ =
      Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I)) :
    (mirrorComplexMultiplier μ ℰ) ^ b = 1 := by
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [hmult, ← Complex.exp_nat_mul]
  have hexp : (b : ℂ) * (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I) =
      (a : ℤ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp
  rw [hexp, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

/-- When $\Delta < 0$ and $\lambda = e^{i (a / b) 2 \pi}$, necessarily $0 < a$ and $2 \le b$
(since $\lambda \neq 1$). -/
theorem two_le_of_mirrorComplexMultiplier_eq_exp {μ ℰ : ℝ} {a b : ℕ}
    (hΔ : mirrorDiscriminant μ ℰ < 0)
    (hmult : mirrorComplexMultiplier μ ℰ =
      Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I)) :
    0 < a ∧ 2 ≤ b := by
  have hne1 : mirrorComplexMultiplier μ ℰ ≠ 1 := mirrorComplexMultiplier_ne_one hΔ
  refine ⟨?_, ?_⟩
  · by_contra! ha0
    obtain rfl : a = 0 := Nat.le_zero.mp ha0
    exact hne1 (by simp [hmult])
  · by_contra! hlt2
    interval_cases b
    · exact hne1 (by simp [hmult])
    · exact hne1 (by simpa using mirrorComplexMultiplier_pow_eq_one Nat.one_pos hmult)

/-- Vanishing geometric sum $\sum_{j = 0}^{b - 1} \lambda^j = 0$ for $\Delta < 0$ and coprime
rational rotation angle $(a / b) 2 \pi$. -/
theorem geom_sum_mirrorComplexMultiplier_eq_zero {μ ℰ : ℝ} {a b : ℕ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hmult : mirrorComplexMultiplier μ ℰ =
      Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I)) :
    ∑ j ∈ Finset.range b, (mirrorComplexMultiplier μ ℰ) ^ j = 0 :=
  (isPrimitiveRoot_mirrorComplexMultiplier hb hcop hmult).geom_sum_eq_zero
    (two_le_of_mirrorComplexMultiplier_eq_exp hΔ hmult).2

/-- Vanishing inverse geometric sum $\sum_{j = 0}^{b - 1} (\lambda^{-1})^j = 0$ for $\Delta < 0$
and coprime rational rotation angle $(a / b) 2 \pi$. -/
theorem geom_sum_mirrorComplexMultiplier_inv_eq_zero {μ ℰ : ℝ} {a b : ℕ}
    (hΔ : mirrorDiscriminant μ ℰ < 0) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hmult : mirrorComplexMultiplier μ ℰ =
      Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I)) :
    ∑ j ∈ Finset.range b, ((mirrorComplexMultiplier μ ℰ)⁻¹) ^ j = 0 :=
  (isPrimitiveRoot_mirrorComplexMultiplier hb hcop hmult).inv.geom_sum_eq_zero
    (two_le_of_mirrorComplexMultiplier_eq_exp hΔ hmult).2

namespace MirrorOrbit

/-- Continuous-time period $T = 2 k b \mu / (\mu - \mathcal{E}^2)$ associated to discrete collision
period $b \in \mathbb{N}$ on a negative-discriminant mirror orbit. -/
noncomputable def mirrorPeriod (M : MirrorOrbit) (b : ℕ) : ℝ :=
  2 * M.constOfMotion * (b : ℝ) * M.μ / (M.μ - M.ℰ ^ 2)

theorem mirrorPeriod_def (M : MirrorOrbit) (b : ℕ) :
    M.mirrorPeriod b = 2 * M.constOfMotion * (b : ℝ) * M.μ / (M.μ - M.ℰ ^ 2) := rfl

/-- Equivalent discriminant denominator form $T = 2 k b \mu / (-\Delta)$ of `mirrorPeriod`. -/
theorem mirrorPeriod_eq_div_neg_discriminant (M : MirrorOrbit) (b : ℕ) :
    M.mirrorPeriod b = 2 * M.constOfMotion * (b : ℝ) * M.μ / (-M.discriminant) := by
  rw [mirrorPeriod_def, M.discriminant_def, mirrorDiscriminant_def]; ring_nf

/-- When $\Delta < 0$ and $b > 0$, the period $T = 2 k b \mu / (\mu - \mathcal{E}^2)$ is strictly
positive. -/
theorem mirrorPeriod_pos (M : MirrorOrbit) (hΔ : M.discriminant < 0) {b : ℕ} (hb : 0 < b) :
    0 < M.mirrorPeriod b := by
  rw [mirrorPeriod_def]
  exact div_pos
    (mul_pos (mul_pos (mul_pos two_pos (M.constOfMotion_pos_of_discriminant_neg hΔ))
      (Nat.cast_pos.mpr hb)) M.sqMass_pos)
    (M.sqMass_sub_energy_sq_pos_of_discriminant_neg hΔ)

private lemma tCol_add_natCast_eq_add_sum_tau (M : MirrorOrbit) (n : ℤ) (k : ℕ) :
    M.tCol (n + (k : ℤ)) = M.tCol n + ∑ j ∈ Finset.range k, M.tau (n + (j : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := M.tCol_sub_eq_tau (n + (k : ℤ))
    rw [show n + ((k + 1 : ℕ) : ℤ) = n + (k : ℤ) + 1 by push_cast; ring, Finset.sum_range_succ]
    linarith

section MultiplierPeriod

variable (M : MirrorOrbit) (hΔ : M.discriminant < 0) {a b : ℕ} (hb : 0 < b)
  (hmult : mirrorComplexMultiplier M.μ M.ℰ =
    Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I))
include hΔ hb hmult

/-- Periodicity $z_{n + b} = z_n$ of the unit-circle Möbius coordinates along a rational-angle
orbit. -/
theorem unitCircleCoord_periodic (n : ℤ) :
    M.unitCircleCoord (n + (b : ℤ)) = M.unitCircleCoord n := by
  rw [M.unitCircleCoord_add hΔ n (b : ℤ), zpow_natCast,
    mirrorComplexMultiplier_pow_eq_one hb hmult, one_mul]

/-- Discrete periodicity $\sigma_1^{n + b} = \sigma_1^n$ of the forward light-cone coordinate. -/
theorem sigma₁_periodic (n : ℤ) : M.sigma₁ (n + (b : ℤ)) = M.sigma₁ n := by
  apply Complex.ofReal_injective
  rw [M.ofReal_sigma₁_eq_mirrorMobiusInv hΔ (n + (b : ℤ)), M.ofReal_sigma₁_eq_mirrorMobiusInv hΔ n,
    M.unitCircleCoord_periodic hΔ hb hmult n]

/-- Discrete periodicity $x_1^{n + b} = x_1^n$ of the collision positions of particle $1$. -/
theorem x₁_periodic (n : ℤ) : M.x₁ (n + (b : ℤ)) = M.x₁ n := by
  rw [M.x₁_eq_mirrorPosFun, M.x₁_eq_mirrorPosFun, M.sigma₁_periodic hΔ hb hmult n]

/-- Discrete periodicity $x_4^{n + b} = x_4^n$ of the collision positions of particle $4$. -/
theorem x₄_periodic (n : ℤ) : M.x₄ (n + (b : ℤ)) = M.x₄ n := by
  rw [M.x₄_def, M.x₄_def, M.x₁_periodic hΔ hb hmult n]

/-- Discrete periodicity $\rho_1^{n + b} = \rho_1^n$ of the backward light-cone coordinate. -/
theorem rho₁_periodic (n : ℤ) : M.rho₁ (n + (b : ℤ)) = M.rho₁ n := by
  rw [M.rho₁_def, M.rho₁_def, M.sigma₁_periodic hΔ hb hmult n]

/-- Discrete periodicity $E_1^{n + b} = E_1^n$ of the energy of particle $1$. -/
theorem E₁_periodic (n : ℤ) : M.E₁ (n + (b : ℤ)) = M.E₁ n := by
  rw [M.E₁_def, M.E₁_def, M.sigma₁_periodic hΔ hb hmult n, M.rho₁_periodic hΔ hb hmult n]

/-- Discrete periodicity $P_1^{n + b} = P_1^n$ of the momentum of particle $1$. -/
theorem P₁_periodic (n : ℤ) : M.P₁ (n + (b : ℤ)) = M.P₁ n := by
  rw [M.P₁_def, M.P₁_def, M.sigma₁_periodic hΔ hb hmult n, M.rho₁_periodic hΔ hb hmult n]

/-- Discrete periodicity $v_1^{n + b} = v_1^n$ of the velocity of particle $1$. -/
theorem v₁_periodic (n : ℤ) : M.v₁ (n + (b : ℤ)) = M.v₁ n := by
  rw [M.v₁_def, M.v₁_def, M.sigma₁_periodic hΔ hb hmult n]

/-- Discrete periodicity $E_2^{n + b} = E_2^n$ of the middle massless particle energy. -/
theorem E₂_periodic (n : ℤ) : M.E₂ (n + (b : ℤ)) = M.E₂ n := by
  rw [M.E₂_def, M.E₂_def, M.sigma₁_periodic hΔ hb hmult n]

/-- Discrete periodicity $\tau_{n + b} = \tau_n$ of the inter-collision dwell times. -/
theorem tau_periodic (n : ℤ) : M.tau (n + (b : ℤ)) = M.tau n := by
  rw [M.tau_def, M.tau_def, M.x₁_periodic hΔ hb hmult n,
    show n + (b : ℤ) + 1 = (n + 1) + (b : ℤ) by ring, M.x₁_periodic hΔ hb hmult (n + 1)]

end MultiplierPeriod

section CoprimePeriod

variable (M : MirrorOrbit) (hΔ : M.discriminant < 0) {a b : ℕ} (hb : 0 < b)
  (hcop : Nat.Coprime a b)
  (hmult : mirrorComplexMultiplier M.μ M.ℰ =
    Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I))
include hΔ hb hcop hmult

/-- Every collision state $\sigma_1^n$ has exact minimal discrete period $b$ under
`mirrorMap M.μ M.ℰ`. -/
theorem minimalPeriod_mirrorMap_sigma₁ (n : ℤ) :
    Function.minimalPeriod (mirrorMap M.μ M.ℰ) (M.sigma₁ n) = b := by
  have hprim : IsPrimitiveRoot (mirrorComplexMultiplier M.μ M.ℰ) b :=
    isPrimitiveRoot_mirrorComplexMultiplier hb hcop hmult
  have hiter_eq : ∀ k : ℕ, (mirrorMap M.μ M.ℰ)^[k] (M.sigma₁ n) = M.sigma₁ (n + (k : ℤ)) := by
    intro k
    rw [M.sigma₁_eq_mirrorIter (n + (k : ℤ)), M.sigma₁_eq_mirrorIter n, add_comm n,
      mirrorIter_add M.sqMass_pos (M.isRegularMirrorInitial 0) (k : ℤ) n, mirrorIter_natCast]
  have hper_b : Function.IsPeriodicPt (mirrorMap M.μ M.ℰ) b (M.sigma₁ n) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, hiter_eq b]
    exact M.sigma₁_periodic hΔ hb hmult n
  set p := Function.minimalPeriod (mirrorMap M.μ M.ℰ) (M.sigma₁ n)
  have hp_pos : 0 < p := hper_b.minimalPeriod_pos hb
  have hp_le_b : p ≤ b := hper_b.minimalPeriod_le hb
  have hσ_p : M.sigma₁ (n + (p : ℤ)) = M.sigma₁ n := by
    rw [← hiter_eq p]; exact Function.iterate_minimalPeriod
  have hz_p : M.unitCircleCoord (n + (p : ℤ)) = M.unitCircleCoord n := by
    rw [unitCircleCoord_def, unitCircleCoord_def, hσ_p]
  have hpow_p : (mirrorComplexMultiplier M.μ M.ℰ) ^ p = 1 := by
    rw [M.unitCircleCoord_add hΔ n (p : ℤ), zpow_natCast] at hz_p
    exact mul_right_cancel₀ (M.unitCircleCoord_ne_zero hΔ n) (hz_p.trans (one_mul _).symm)
  exact le_antisymm hp_le_b (Nat.le_of_dvd hp_pos (hprim.dvd_of_pow_eq_one p hpow_p))

/-- The initial forward light-cone coordinate $\sigma_1^0$ has exact minimal discrete period $b$
under `mirrorMap M.μ M.ℰ`. -/
theorem minimalPeriod_mirrorMap_sigma₁_zero :
    Function.minimalPeriod (mirrorMap M.μ M.ℰ) (M.sigma₁ 0) = b :=
  M.minimalPeriod_mirrorMap_sigma₁ hΔ hb hcop hmult 0

/-- Vanishing cycle sum $\sum_{j = 0}^{b - 1} z_{n + j} = 0$ of the unit-circle coordinates. -/
theorem sum_range_unitCircleCoord_eq_zero (n : ℤ) :
    ∑ j ∈ Finset.range b, M.unitCircleCoord (n + (j : ℤ)) = 0 := by
  have hterm : ∀ j : ℕ,
      M.unitCircleCoord (n + (j : ℤ)) =
        (mirrorComplexMultiplier M.μ M.ℰ) ^ j * M.unitCircleCoord n := fun j ↦ by
    rw [M.unitCircleCoord_add hΔ n (j : ℤ), zpow_natCast]
  simp_rw [hterm, ← Finset.sum_mul,
    geom_sum_mirrorComplexMultiplier_eq_zero (M.discriminant_def ▸ hΔ) hb hcop hmult, zero_mul]

/-- Vanishing cycle sum $\sum_{j = 0}^{b - 1} z_{n + j}^{-1} = 0$ of the reciprocal coordinates. -/
theorem sum_range_unitCircleCoord_inv_eq_zero (n : ℤ) :
    ∑ j ∈ Finset.range b, (M.unitCircleCoord (n + (j : ℤ)))⁻¹ = 0 := by
  have hterm : ∀ j : ℕ,
      (M.unitCircleCoord (n + (j : ℤ)))⁻¹ =
        ((mirrorComplexMultiplier M.μ M.ℰ)⁻¹) ^ j * (M.unitCircleCoord n)⁻¹ := fun j ↦ by
    rw [M.unitCircleCoord_add hΔ n (j : ℤ), zpow_natCast, mul_inv, inv_pow]
  simp_rw [hterm, ← Finset.sum_mul,
    geom_sum_mirrorComplexMultiplier_inv_eq_zero (M.discriminant_def ▸ hΔ) hb hcop hmult, zero_mul]

/-- Exact cycle position sum $\sum_{j = 0}^{b - 1} x_1^{n + j} = -T / 2$ over $b$ collisions. -/
theorem sum_range_x₁_eq_neg_mirrorPeriod_div_two (n : ℤ) :
    ∑ j ∈ Finset.range b, M.x₁ (n + (j : ℤ)) = -M.mirrorPeriod b / 2 := by
  apply Complex.ofReal_injective; push_cast
  simp_rw [M.ofReal_x₁_eq_unitCircleCoord hΔ]
  set kC := (M.constOfMotion : ℂ)
  set cAt := mirrorComplexAt M.μ M.ℰ
  set cRe := mirrorComplexRe M.μ M.ℰ
  set dC := 2 * (-(M.discriminant : ℂ))
  have hsplit : ∀ j : ℕ,
      -kC * (cAt ^ 2 * (M.unitCircleCoord (n + (j : ℤ)))⁻¹ +
          cRe ^ 2 * M.unitCircleCoord (n + (j : ℤ)) + 2 * (M.μ : ℂ)) / dC =
        (-kC * cAt ^ 2 / dC) * (M.unitCircleCoord (n + (j : ℤ)))⁻¹ +
          (-kC * cRe ^ 2 / dC) * M.unitCircleCoord (n + (j : ℤ)) +
          (-kC * (2 * (M.μ : ℂ)) / dC) := fun _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    M.sum_range_unitCircleCoord_inv_eq_zero hΔ hb hcop hmult n,
    M.sum_range_unitCircleCoord_eq_zero hΔ hb hcop hmult n,
    mul_zero, mul_zero, zero_add, zero_add, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    M.mirrorPeriod_eq_div_neg_discriminant b]
  push_cast; dsimp only [kC, dC]
  have hd : (-(M.discriminant : ℂ)) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hΔ.ne)
  field_simp

/-- One-indexed cycle position sum $\sum_{j = 1}^{b} x_1^{n + j} = -T / 2$. -/
theorem sum_Icc_x₁_eq_neg_mirrorPeriod_div_two (n : ℤ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) b, M.x₁ (n + (j : ℤ)) = -M.mirrorPeriod b / 2 := by
  have hIcc : Finset.Icc (1 : ℕ) b = Finset.Ico 1 (b + 1) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hbij :
      ∑ j ∈ Finset.Icc (1 : ℕ) b, M.x₁ (n + (j : ℤ)) =
        ∑ i ∈ Finset.range b, M.x₁ ((n + 1) + (i : ℤ)) := by
    rw [hIcc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; push_cast; ring
  rw [hbij, M.sum_range_x₁_eq_neg_mirrorPeriod_div_two hΔ hb hcop hmult (n + 1)]

/-- Exact cycle dwell-time sum $\sum_{j = 0}^{b - 1} \tau_{n + j} = T$. -/
theorem sum_range_tau_eq_mirrorPeriod (n : ℤ) :
    ∑ j ∈ Finset.range b, M.tau (n + (j : ℤ)) = M.mirrorPeriod b := by
  have htau : ∀ j : ℕ,
      M.tau (n + (j : ℤ)) = -M.x₁ (n + (j : ℤ)) - M.x₁ ((n + 1) + (j : ℤ)) := fun j ↦ by
    rw [M.tau_def, show n + (j : ℤ) + 1 = (n + 1) + (j : ℤ) by ring]
  simp_rw [htau, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    M.sum_range_x₁_eq_neg_mirrorPeriod_div_two hΔ hb hcop hmult n,
    M.sum_range_x₁_eq_neg_mirrorPeriod_div_two hΔ hb hcop hmult (n + 1)]
  ring

/-- Collision-time shift $t_{n + b} = t_n + T$ after one full discrete period $b$. -/
theorem tCol_add_period (n : ℤ) : M.tCol (n + (b : ℤ)) = M.tCol n + M.mirrorPeriod b := by
  rw [M.tCol_add_natCast_eq_add_sum_tau n b, M.sum_range_tau_eq_mirrorPeriod hΔ hb hcop hmult n]

/-- Central $2$-$3$ collision-time shift $t_{\mathrm{mid}, n + b} = t_{\mathrm{mid}, n} + T$. -/
theorem tMid_add_period (n : ℤ) : M.tMid (n + (b : ℤ)) = M.tMid n + M.mirrorPeriod b := by
  rw [M.tMid_def, M.tMid_def, M.tCol_add_period hΔ hb hcop hmult n, M.x₁_periodic hΔ hb hmult n]
  ring

/-- Translating continuous time by $T$ shifts `stepIndex` by $+b$. -/
theorem stepIndex_add_mirrorPeriod (t : ℝ) :
    M.stepIndex (t + M.mirrorPeriod b) = M.stepIndex t + (b : ℤ) := by
  rw [M.stepIndex_eq_iff, M.tCol_add_period hΔ hb hcop hmult (M.stepIndex t),
    show M.stepIndex t + (b : ℤ) + 1 = (M.stepIndex t + 1) + (b : ℤ) by ring,
    M.tCol_add_period hΔ hb hcop hmult (M.stepIndex t + 1)]
  exact ⟨by linarith [M.tCol_stepIndex_le t], by linarith [M.lt_tCol_stepIndex_succ t]⟩

/-- Continuous-time periodicity $x(t + T) = x(t)$ of all four particle trajectories with period
$T = 2 k b \mu / (\mu - \mathcal{E}^2)$. -/
theorem periodic_pos : Function.Periodic M.pos (M.mirrorPeriod b) := by
  intro t; funext i
  set T := M.mirrorPeriod b
  have hstep : M.stepIndex (t + T) = M.stepIndex t + (b : ℤ) :=
    M.stepIndex_add_mirrorPeriod hΔ hb hcop hmult t
  have htCol : (t + T) - M.tCol (M.stepIndex t + (b : ℤ)) = t - M.tCol (M.stepIndex t) := by
    rw [M.tCol_add_period hΔ hb hcop hmult]; ring
  have htMid : (t + T) - M.tMid (M.stepIndex t + (b : ℤ)) = t - M.tMid (M.stepIndex t) := by
    rw [M.tMid_add_period hΔ hb hcop hmult]; ring
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl
  · rw [M.pos_zero, M.pos_zero, hstep, M.x₁_periodic hΔ hb hmult, M.v₁_periodic hΔ hb hmult, htCol]
  · rw [M.pos_one, M.pos_one, hstep, htMid]
  · rw [M.pos_two, M.pos_two, hstep, htMid]
  · rw [M.pos_three, M.pos_three, hstep, M.x₁_periodic hΔ hb hmult, M.v₁_periodic hΔ hb hmult,
      htCol]

/-- Continuous-time periodicity $p(t + T) = p(t)$ of all four relativistic particle states with
period $T = 2 k b \mu / (\mu - \mathcal{E}^2)$. -/
theorem periodic_particle : Function.Periodic M.particle (M.mirrorPeriod b) := by
  intro t; funext i
  set T := M.mirrorPeriod b
  have hstep : M.stepIndex (t + T) = M.stepIndex t + (b : ℤ) :=
    M.stepIndex_add_mirrorPeriod hΔ hb hcop hmult t
  have hlt_iff : t + T < M.tMid (M.stepIndex t + (b : ℤ)) ↔ t < M.tMid (M.stepIndex t) := by
    rw [M.tMid_add_period hΔ hb hcop hmult]; exact add_lt_add_iff_right T
  have hE₁ := M.E₁_periodic hΔ hb hmult (M.stepIndex t)
  have hP₁ := M.P₁_periodic hΔ hb hmult (M.stepIndex t)
  have hE₂ := M.E₂_periodic hΔ hb hmult (M.stepIndex t)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with rfl | rfl | rfl | rfl
  · rw [M.particle_zero, M.particle_zero, hstep]; ext <;> simp [hE₁, hP₁]
  · rw [M.particle_one, M.particle_one, hstep]
    simp only [hlt_iff]
    split_ifs <;> ext <;> simp [hE₂]
  · rw [M.particle_two, M.particle_two, hstep]
    simp only [hlt_iff]
    split_ifs <;> ext <;> simp [hE₂]
  · rw [M.particle_three, M.particle_three, hstep]; ext <;> simp [hE₁, hP₁]

/-- Joint continuous-time periodicity of spatial trajectories and relativistic particle states with
period $T = 2 k b \mu / (\mu - \mathcal{E}^2)$. -/
theorem periodic_pos_and_particle :
    Function.Periodic M.pos (M.mirrorPeriod b) ∧
      Function.Periodic M.particle (M.mirrorPeriod b) :=
  ⟨M.periodic_pos hΔ hb hcop hmult, M.periodic_particle hΔ hb hcop hmult⟩

end CoprimePeriod

/-- Every `MirrorOrbit` whose parameters satisfy `IsPeriodicMirrorParam` is periodic in both
discrete collision steps (minimal period $b \ge 2$) and continuous time (positive period
$T = 2 k b \mu / (\mu - \mathcal{E}^2)$). -/
theorem periodic_of_isPeriodicMirrorParam (M : MirrorOrbit)
    (hper : IsPeriodicMirrorParam M.μ M.ℰ) :
    ∃ b : ℕ, 2 ≤ b ∧ 0 < M.mirrorPeriod b ∧
      Function.minimalPeriod (mirrorMap M.μ M.ℰ) (M.sigma₁ 0) = b ∧
      Function.Periodic M.pos (M.mirrorPeriod b) ∧
      Function.Periodic M.particle (M.mirrorPeriod b) := by
  obtain ⟨_, hΔ', a, b, _, hb, hcop, hmult⟩ := isPeriodicMirrorParam_iff.mp hper
  have hΔ : M.discriminant < 0 := M.discriminant_def.symm ▸ hΔ'
  exact ⟨b, (two_le_of_mirrorComplexMultiplier_eq_exp hΔ' hmult).2, M.mirrorPeriod_pos hΔ hb,
    M.minimalPeriod_mirrorMap_sigma₁_zero hΔ hb hcop hmult,
    M.periodic_pos hΔ hb hcop hmult, M.periodic_particle hΔ hb hcop hmult⟩

/-- Global dynamics of a $4$-particle relativistic mirror system with negative discriminant
$\Delta = \mathcal{E}^2 - \mu < 0$:
1. All four continuous-time particle trajectories are globally bounded on $\mathbb{R}$;
2. Whenever $\lambda = e^{i (a / b) 2 \pi}$ for coprime positive integers $a, b$, the discrete
   collision map has minimal period $b$ at $\sigma_1^0$, the cycle period
   $T = 2 k b \mu / (\mu - \mathcal{E}^2)$ is strictly positive, and both `M.pos` and `M.particle`
   are periodic with period $T$. -/
theorem thmNegDiscriminant (M : MirrorOrbit) (hΔ : M.discriminant < 0) :
    (∃ B > 0, ∀ (t : ℝ) (i : Fin 4), |M.pos t i| ≤ B) ∧
      ∀ {a b : ℕ}, 0 < a → 0 < b → Nat.Coprime a b →
        mirrorComplexMultiplier M.μ M.ℰ =
          Complex.exp (↑((a : ℝ) / (b : ℝ) * (2 * Real.pi)) * Complex.I) →
        Function.minimalPeriod (mirrorMap M.μ M.ℰ) (M.sigma₁ 0) = b ∧
          0 < M.mirrorPeriod b ∧
          Function.Periodic M.pos (M.mirrorPeriod b) ∧
          Function.Periodic M.particle (M.mirrorPeriod b) :=
  ⟨M.bounded_pos_of_discriminant_neg hΔ, fun _ hb hcop hmult ↦
    ⟨M.minimalPeriod_mirrorMap_sigma₁_zero hΔ hb hcop hmult,
      M.mirrorPeriod_pos hΔ hb,
      M.periodic_pos hΔ hb hcop hmult,
      M.periodic_particle hΔ hb hcop hmult⟩⟩

end MirrorOrbit

/-! ### Concrete verification on `MirrorOrbit.zeroEnergyNegDiscr` ($\mu = 1, \mathcal{E} = 0$) -/

/-- At $\mu = 1$ and $\mathcal{E} = 0$, the complex rotation multiplier equals $-1$. -/
theorem mirrorComplexMultiplier_one_zero : mirrorComplexMultiplier 1 0 = -1 := by
  have hrad : √(-mirrorDiscriminant 1 0) = 1 := by rw [mirrorDiscriminant_def]; norm_num
  rw [mirrorComplexMultiplier_def, mirrorComplexAt_def, mirrorComplexRe_def, hrad]; push_cast
  rw [mul_one, zero_sub, zero_add, neg_div, div_self Complex.I_ne_zero]

/-- The zero-energy parameter pair $(\mu, \mathcal{E}) = (1, 0)$ satisfies `IsPeriodicMirrorParam`
with rational rotation fraction $a / b = 1 / 2$. -/
theorem isPeriodicMirrorParam_one_zero : IsPeriodicMirrorParam 1 0 := by
  refine isPeriodicMirrorParam_iff.mpr ⟨one_pos, by rw [mirrorDiscriminant_def]; norm_num,
    1, 2, Nat.one_pos, Nat.two_pos, by decide, ?_⟩
  rw [mirrorComplexMultiplier_one_zero,
    show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (2 * Real.pi) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I]

namespace MirrorOrbit

/-- Discrete constant of motion $k = 5 / 8$ of `zeroEnergyNegDiscr`. -/
@[simp, grind =]
theorem zeroEnergyNegDiscr_constOfMotion : zeroEnergyNegDiscr.constOfMotion = 5 / 8 := by
  rw [constOfMotion_def, E₂_def, zeroEnergyNegDiscr_x₁_zero, zeroEnergyNegDiscr_ℰ,
    zeroEnergyNegDiscr_sigma₁_zero, zeroEnergyNegDiscr_μ]; norm_num

/-- Continuous-time period $T = 5 / 2$ of `zeroEnergyNegDiscr` for discrete period $b = 2$. -/
@[simp, grind =]
theorem zeroEnergyNegDiscr_mirrorPeriod : zeroEnergyNegDiscr.mirrorPeriod 2 = 5 / 2 := by
  rw [mirrorPeriod_def, zeroEnergyNegDiscr_constOfMotion, zeroEnergyNegDiscr_μ,
    zeroEnergyNegDiscr_ℰ]; norm_num

/-- Joint verification of the hypotheses and conclusions of negative-discriminant periodicity on
`MirrorOrbit.zeroEnergyNegDiscr` ($\mu = 1$, $\mathcal{E} = 0$, $a = 1$, $b = 2$, $T = 5 / 2$). -/
theorem zeroEnergyNegDiscr_periodic :
    zeroEnergyNegDiscr.discriminant < 0 ∧ Nat.Coprime 1 2 ∧
      mirrorComplexMultiplier zeroEnergyNegDiscr.μ zeroEnergyNegDiscr.ℰ =
        Complex.exp (↑(((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (2 * Real.pi)) * Complex.I) ∧
      Function.minimalPeriod (mirrorMap 1 0) (zeroEnergyNegDiscr.sigma₁ 0) = 2 ∧
      zeroEnergyNegDiscr.mirrorPeriod 2 = 5 / 2 ∧
      Function.Periodic zeroEnergyNegDiscr.pos (5 / 2) ∧
      Function.Periodic zeroEnergyNegDiscr.particle (5 / 2) := by
  have hΔ : zeroEnergyNegDiscr.discriminant < 0 := by rw [zeroEnergyNegDiscr_discriminant]; norm_num
  have hcop : Nat.Coprime 1 2 := by decide
  have hmult : mirrorComplexMultiplier zeroEnergyNegDiscr.μ zeroEnergyNegDiscr.ℰ =
      Complex.exp (↑(((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (2 * Real.pi)) * Complex.I) := by
    rw [zeroEnergyNegDiscr_μ, zeroEnergyNegDiscr_ℰ, mirrorComplexMultiplier_one_zero,
      show ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * (2 * Real.pi) = Real.pi by push_cast; ring,
      Complex.exp_pi_mul_I]
  obtain ⟨_, hper⟩ := zeroEnergyNegDiscr.thmNegDiscriminant hΔ
  obtain ⟨hmin, _, hpos_per, hpart_per⟩ := hper Nat.one_pos Nat.two_pos hcop hmult
  rw [zeroEnergyNegDiscr_μ, zeroEnergyNegDiscr_ℰ] at hmin
  rw [zeroEnergyNegDiscr_mirrorPeriod] at hpos_per hpart_per
  exact ⟨hΔ, hcop, hmult, hmin, zeroEnergyNegDiscr_mirrorPeriod, hpos_per, hpart_per⟩

end MirrorOrbit

end Papers.arxiv_2504_00166

end
