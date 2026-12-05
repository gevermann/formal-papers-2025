module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Mamun Miah, Ryuhei Wakida, Masato
   Kimura, "Energy-consistent dynamic fracture phase field models: unilateral constraints and
   finite element simulations", arXiv:2506.14788 (v1), https://arxiv.org/abs/2506.14788.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14788.TimeDiscretization

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Implicit Time Discretization for Unilateral DF-PFM

Formalizes the divergence sign indicator `\xi[u]`, linearized unilateral damaged stress
`\tilde{\sigma}^\dagger[u, \xi, z]`, repaired linearized unilateral driving energy density
`\tilde{W}_+(u, \xi)`, effective bulk modulus `\eta` decomposition, repaired weak displacement
formulation, and Lax--Milgram existence and uniqueness of Section 4.2 of Miah, Wakida, and
Kimura (`arXiv:2506.14788v1`).

## Main declarations

* `Papers.«arxiv-2506.14788».pointwiseDivSignIndicator`,
  `Papers.«arxiv-2506.14788».divSignIndicator`,
  `Papers.«arxiv-2506.14788».posPart_eq_indicator_mul`,
  `Papers.«arxiv-2506.14788».negPart_eq_neg_one_sub_indicator_mul`: divergence sign indicator
  `\xi[u]` and exact Jordan part factorizations.
* `Papers.«arxiv-2506.14788».linearizedUnilateralStress`,
  `Papers.«arxiv-2506.14788».linearizedUnilateralStress_self_eq`,
  `Papers.«arxiv-2506.14788».repairedLinearizedUnilateralEnergy`,
  `Papers.«arxiv-2506.14788».repairedLinearizedUnilateralEnergy_self_eq`: linearized unilateral
  stress `\tilde{\sigma}^\dagger[u, \xi, z]`, repaired energy density `\tilde{W}_+(u, \xi)`,
  and consistency with `\sigma^\dagger[u, z]` and `W_+(u)` at `\xi = \xi[u]`.
* `Papers.«arxiv-2506.14788».unilateralBulkCoeff`,
  `Papers.«arxiv-2506.14788».linearizedUnilateralStress_eq_eta_add_strain`,
  `Papers.«arxiv-2506.14788».frobenius_inner_linearizedUnilateralStress`: volumetric-shear
  decomposition
  `\tilde{\sigma}^\dagger[u, \xi, z] = \eta (\mathrm{div}\, u) I + 2 \mu (1 - z)^2 e[u]`.
* `Papers.«arxiv-2506.14788».unilateralStepBilin`,
  `Papers.«arxiv-2506.14788».IsRepairedWeakUnilateralDispStep`,
  `Papers.«arxiv-2506.14788».existsUnique_repairedWeakUnilateralDispStep`: repaired weak
  displacement formulation for `\eqref{d-DFU}` and Lax--Milgram existence and uniqueness.

## Source correspondence

* `Wave_NP-F-PFM-arXiv-v3.tex`:
  Section 4.2 (lines 588--672, `\eqref{d-DFU}`, repaired `\eqref{uk2}`).

## Formalization notes

Repairs three algebraic typos in Section 4.2 of `arXiv:2506.14788v1` (disproved in
`BenchmarkAndErrata.lean`):
1. Line 598 writes `(\mathrm{div}\, u)_- = (1 - \xi[u]) \mathrm{div}\, u` instead of
   `-(1 - \xi[u]) \mathrm{div}\, u`.
2. Line 607 writes `\tilde{W}_+(u, \xi) = \lambda^* \xi (\mathrm{div}\, u)^2 + \mu |e_D[u]|^2`
   instead of `2 \mu |e_D[u]|^2`.
3. Eq. `\eqref{uk2}` (line 663) omits the prefactor `2 \mu (1 - z^{k-1})^2` multiplying
   `e[u^k] : e[v]` derived on line 630.
-/

@[expose] public section

namespace Papers.arxiv_2506_14788

open Elasticity Matrix MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Section 4.2: Unilateral Contact Linearization and Repaired Weak Form -/

section UnilateralTimeStep

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Pointwise divergence sign indicator `\xi(s) = 1` if `s \ge 0` else `0`. -/
noncomputable def pointwiseDivSignIndicator (s : ℝ) : ℝ :=
  if 0 ≤ s then 1 else 0

theorem pointwiseDivSignIndicator_def (s : ℝ) :
    pointwiseDivSignIndicator s = if 0 ≤ s then 1 else 0 := rfl

@[simp]
theorem pointwiseDivSignIndicator_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    pointwiseDivSignIndicator s = 1 := by
  simp [pointwiseDivSignIndicator_def, hs]

@[simp]
theorem pointwiseDivSignIndicator_of_neg {s : ℝ} (hs : s < 0) :
    pointwiseDivSignIndicator s = 0 := by
  simp [pointwiseDivSignIndicator_def, not_le.mpr hs]

/-- Spatial divergence sign indicator `\xi[u](x) = 1` if `\mathrm{div}\, u(x) \ge 0` else `0`
(Section 4.2). -/
noncomputable def divSignIndicator (u : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  pointwiseDivSignIndicator (sobolevDivL u x)

theorem divSignIndicator_def (u : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    divSignIndicator u x = pointwiseDivSignIndicator (sobolevDivL u x) := rfl

/-- Positive part factorization `(s)_+ = \xi(s) s`. -/
theorem posPart_eq_indicator_mul (s : ℝ) :
    posPart s = pointwiseDivSignIndicator s * s := by
  rw [posPart_def, pointwiseDivSignIndicator_def]
  rcases le_or_gt 0 s with hs | hs
  · simp [hs]
  · simp [max_eq_right hs.le, not_le.mpr hs]

/-- **Repaired negative part factorization** (fixing the sign in line 598 of `arXiv:2506.14788v1`):
`(s)_- = -(1 - \xi(s)) s`. -/
theorem negPart_eq_neg_one_sub_indicator_mul (s : ℝ) :
    negPart s = -(1 - pointwiseDivSignIndicator s) * s := by
  rw [negPart_def, pointwiseDivSignIndicator_def]
  rcases le_or_gt 0 s with hs | hs
  · simp [hs]
  · simp [max_eq_left (by linarith : 0 ≤ -s), not_le.mpr hs]

/-- Linearized unilateral damaged stress tensor (Section 4.2):
`\tilde{\sigma}^\dagger[e, \xi, z] =`
`(1 - z)^2 (\lambda^* \xi (\mathrm{tr}\, e) I + 2 \mu e_D)`
`+ \lambda^* (1 - \xi) (\mathrm{tr}\, e) I`. -/
noncomputable def linearizedUnilateralStress (d : ℕ) (lam mu xi z : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - z) ^ 2 • ((bulkModulus d lam mu * xi * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
    (2 * mu) • deviatoric e) +
  (bulkModulus d lam mu * (1 - xi) * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem linearizedUnilateralStress_def (d : ℕ) (lam mu xi z : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    linearizedUnilateralStress d lam mu xi z e =
      (1 - z) ^ 2 • ((bulkModulus d lam mu * xi * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * mu) • deviatoric e) +
      (bulkModulus d lam mu * (1 - xi) * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

/-- Exact agreement `\tilde{\sigma}^\dagger[e, \xi(\mathrm{tr}\, e), z] = \sigma^\dagger[e, z]`. -/
theorem linearizedUnilateralStress_self_eq (lam mu z : ℝ) (e : Matrix (Fin d) (Fin d) ℝ) :
    linearizedUnilateralStress d lam mu (pointwiseDivSignIndicator e.trace) z e =
      unilateralDamagedStress d lam mu z e := by
  rw [linearizedUnilateralStress_def, unilateralDamagedStress_def, expansionShearStress_def,
    compressiveStress_def, posPart_eq_indicator_mul e.trace,
    negPart_eq_neg_one_sub_indicator_mul e.trace]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Repaired linearized unilateral driving energy density** (fixing the missing factor `2` in
line 607 of `arXiv:2506.14788v1`):
`\tilde{W}_+(e, \xi) = \lambda^* \xi (\mathrm{tr}\, e)^2 + 2 \mu \|e_D\|^2`. -/
noncomputable def repairedLinearizedUnilateralEnergy (d : ℕ) (lam mu xi : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  bulkModulus d lam mu * xi * e.trace ^ 2 + 2 * mu * ‖deviatoric e‖ ^ 2

theorem repairedLinearizedUnilateralEnergy_def (d : ℕ) (lam mu xi : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    repairedLinearizedUnilateralEnergy d lam mu xi e =
      bulkModulus d lam mu * xi * e.trace ^ 2 + 2 * mu * ‖deviatoric e‖ ^ 2 := rfl

/-- Exact consistency `\tilde{W}_+(e, \xi(\mathrm{tr}\, e)) = W_+(e)` (`d > 0`). -/
theorem repairedLinearizedUnilateralEnergy_self_eq (hd : 0 < d) (lam mu : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    repairedLinearizedUnilateralEnergy d lam mu (pointwiseDivSignIndicator e.trace) e =
      unilateralEnergyDensity d lam mu e := by
  rw [repairedLinearizedUnilateralEnergy_def, unilateralEnergyDensity_eq hd,
    posPart_eq_indicator_mul e.trace]
  have hind_sq : (pointwiseDivSignIndicator e.trace * e.trace) ^ 2 =
      pointwiseDivSignIndicator e.trace * e.trace ^ 2 := by
    rw [pointwiseDivSignIndicator_def]
    split_ifs <;> ring
  rw [hind_sq]
  ring

/-- Effective volumetric modulus
`\eta = (1 - z)^2 (\lambda^* \xi - 2 \mu / d) + \lambda^* (1 - \xi)` (Section 4.2, line 622). -/
noncomputable def unilateralBulkCoeff (d : ℕ) (lam mu xi z : ℝ) : ℝ :=
  (1 - z) ^ 2 * (bulkModulus d lam mu * xi - (2 * mu) / (d : ℝ)) +
    bulkModulus d lam mu * (1 - xi)

theorem unilateralBulkCoeff_def (d : ℕ) (lam mu xi z : ℝ) :
    unilateralBulkCoeff d lam mu xi z =
      (1 - z) ^ 2 * (bulkModulus d lam mu * xi - (2 * mu) / (d : ℝ)) +
        bulkModulus d lam mu * (1 - xi) := rfl

/-- Exact decomposition
`\tilde{\sigma}^\dagger[e, \xi, z] = \eta (\mathrm{tr}\, e) I + 2 \mu (1 - z)^2 e`
(`d > 0`, Section 4.2, line 620). -/
theorem linearizedUnilateralStress_eq_eta_add_strain (hd : 0 < d) (lam mu xi z : ℝ)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    linearizedUnilateralStress d lam mu xi z e =
      (unilateralBulkCoeff d lam mu xi z * e.trace) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 * mu * (1 - z) ^ 2) • e := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  ext i j
  simp only [linearizedUnilateralStress_def, unilateralBulkCoeff_def, deviatoric_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
  field_simp [hd0]
  ring

/-- Pointwise variational contraction identity (Section 4.2, line 630):
`\langle \tilde{\sigma}^\dagger[e_U, \xi, z], e_V \rangle =`
`\eta (\mathrm{tr}\, e_U)(\mathrm{tr}\, e_V) + 2 \mu (1 - z)^2 \langle e_U, e_V \rangle`. -/
theorem frobenius_inner_linearizedUnilateralStress (hd : 0 < d) (lam mu xi z : ℝ)
    (eU eV : Matrix (Fin d) (Fin d) ℝ) :
    ⟪linearizedUnilateralStress d lam mu xi z eU, eV⟫_ℝ =
      unilateralBulkCoeff d lam mu xi z * eU.trace * eV.trace +
        2 * mu * (1 - z) ^ 2 * ⟪eU, eV⟫_ℝ := by
  rw [linearizedUnilateralStress_eq_eta_add_strain hd, inner_add_left,
    frobenius_inner_smul_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have h1 : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), eV⟫_ℝ = eV.trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1]

/-- Pointwise bilinear integrand for the **repaired** unilateral weak displacement step
(including the factor `2 \mu (1 - z^{k-1})^2` derived on line 630):
`\eta^{k-1}(x) (\mathrm{tr}\, e[u](x))(\mathrm{tr}\, e[v](x))`
`+ 2 \mu (1 - z^{k-1}(x))^2 \langle e[u](x), e[v](x) \rangle`
`+ (\rho / \tau^2) \langle u(x), v(x) \rangle`. -/
noncomputable def unilateralStepIntegrand
    (lam mu : ℝ)
    (xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ)
    (u v : SobolevH1Vec Ω)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
      (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
    2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ +
    (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x

/-- Pointwise equivalence between `unilateralStepIntegrand` and
`\langle \tilde{\sigma}^\dagger[e[u], \xi^{k-1}, z^{k-1}], e[v] \rangle`
`+ (\rho / \tau^2) \langle u, v \rangle` (`d > 0`). -/
theorem unilateralStepIntegrand_eq_inner_stress (hd : 0 < d) (lam mu : ℝ)
    (xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ) (rho tau : ℝ)
    (u v : SobolevH1Vec Ω) (x : EuclideanSpace ℝ (Fin d)) :
    unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x =
      ⟪linearizedUnilateralStress d lam mu (xiPrev x) (zPrev x) (sobolevStrainMatrix u x),
          sobolevStrainMatrix v x⟫_ℝ +
        (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x := by
  rw [unilateralStepIntegrand, frobenius_inner_linearizedUnilateralStress hd]

/-- Pointwise coercivity of the diagonal unilateral stress pairing for `\xi \in \{0, 1\}`,
`\mu > 0`, `\lambda^* > 0`, and `0 < \delta \le (1 - z)^2`, `\delta \le 1`. -/
theorem unilateral_diagonal_coercive_pointwise (hd : 0 < d)
    {lam mu : ℝ} (hmu : 0 < mu) (hlamstar : 0 < bulkModulus d lam mu)
    {xi z delta : ℝ} (hxi : xi = 0 ∨ xi = 1)
    (hdelta : 0 < delta) (hdelta_le_one : delta ≤ 1) (hz : delta ≤ (1 - z) ^ 2)
    (e : Matrix (Fin d) (Fin d) ℝ) :
    delta * min ((d : ℝ) * bulkModulus d lam mu) (2 * mu) * ‖e‖ ^ 2 ≤
      ⟪linearizedUnilateralStress d lam mu xi z e, e⟫_ℝ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hid : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), e⟫_ℝ = e.trace := by
    rw [frobenius_real_inner_eq_sum_mul, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hcontr : ⟪linearizedUnilateralStress d lam mu xi z e, e⟫_ℝ =
      (1 - z) ^ 2 * (bulkModulus d lam mu * xi * e.trace ^ 2 + 2 * mu * ‖deviatoric e‖ ^ 2) +
        bulkModulus d lam mu * (1 - xi) * e.trace ^ 2 := by
    rw [linearizedUnilateralStress_def, inner_add_left, frobenius_inner_smul_left,
      inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
      frobenius_inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      RCLike.conj_to_real, RCLike.conj_to_real, frobenius_inner_deviatoric_left,
      real_inner_self_eq_norm_sq, hid]
    ring
  have hpyth : ‖e‖ ^ 2 = (d : ℝ)⁻¹ * e.trace ^ 2 + ‖deviatoric e‖ ^ 2 := by
    simpa only [Fintype.card_fin] using frobenius_norm_sq_eq_trace_add_deviatoric e
  let c0 : ℝ := min ((d : ℝ) * bulkModulus d lam mu) (2 * mu)
  have hc0_pos : 0 < c0 := lt_min (mul_pos (Nat.cast_pos.mpr hd) hlamstar) (by linarith)
  have hc0_tr : c0 * (d : ℝ)⁻¹ ≤ bulkModulus d lam mu := by
    have h1 : c0 ≤ (d : ℝ) * bulkModulus d lam mu := min_le_left _ _
    calc c0 * (d : ℝ)⁻¹ ≤ ((d : ℝ) * bulkModulus d lam mu) * (d : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = bulkModulus d lam mu := by rw [mul_comm (d : ℝ), mul_assoc, mul_inv_cancel₀ hd0, mul_one]
  have hc0_dev : c0 ≤ 2 * mu := min_le_right _ _
  rw [hcontr]
  rcases hxi with rfl | rfl
  · simp only [mul_zero, zero_mul, zero_add, sub_zero, mul_one]
    have h1 : delta * c0 * ‖e‖ ^ 2 ≤
        delta * (bulkModulus d lam mu * e.trace ^ 2 + 2 * mu * ‖deviatoric e‖ ^ 2) := by
      rw [hpyth]
      have htr_le : c0 * ((d : ℝ)⁻¹ * e.trace ^ 2) ≤ bulkModulus d lam mu * e.trace ^ 2 := by
        calc c0 * ((d : ℝ)⁻¹ * e.trace ^ 2) = (c0 * (d : ℝ)⁻¹) * e.trace ^ 2 := by ring
          _ ≤ bulkModulus d lam mu * e.trace ^ 2 :=
              mul_le_mul_of_nonneg_right hc0_tr (sq_nonneg _)
      have hdev_le : c0 * ‖deviatoric e‖ ^ 2 ≤ 2 * mu * ‖deviatoric e‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc0_dev (sq_nonneg _)
      nlinarith
    have h2 : delta * (bulkModulus d lam mu * e.trace ^ 2) ≤
        1 * (bulkModulus d lam mu * e.trace ^ 2) :=
      mul_le_mul_of_nonneg_right hdelta_le_one (by positivity)
    have h3 : delta * (2 * mu * ‖deviatoric e‖ ^ 2) ≤
        (1 - z) ^ 2 * (2 * mu * ‖deviatoric e‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    linarith
  · simp only [mul_one, sub_self, mul_zero, zero_mul, add_zero]
    have h1 : c0 * ‖e‖ ^ 2 ≤
        bulkModulus d lam mu * e.trace ^ 2 + 2 * mu * ‖deviatoric e‖ ^ 2 := by
      rw [hpyth]
      have htr_le : c0 * ((d : ℝ)⁻¹ * e.trace ^ 2) ≤ bulkModulus d lam mu * e.trace ^ 2 := by
        calc c0 * ((d : ℝ)⁻¹ * e.trace ^ 2) = (c0 * (d : ℝ)⁻¹) * e.trace ^ 2 := by ring
          _ ≤ bulkModulus d lam mu * e.trace ^ 2 :=
              mul_le_mul_of_nonneg_right hc0_tr (sq_nonneg _)
      have hdev_le : c0 * ‖deviatoric e‖ ^ 2 ≤ 2 * mu * ‖deviatoric e‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hc0_dev (sq_nonneg _)
      linarith
    calc delta * c0 * ‖e‖ ^ 2 = delta * (c0 * ‖e‖ ^ 2) := by ring
      _ ≤ (1 - z) ^ 2 * (bulkModulus d lam mu * e.trace ^ 2 + 2 * mu * ‖deviatoric e‖ ^ 2) :=
          mul_le_mul hz h1 (mul_nonneg hc0_pos.le (sq_nonneg _)) (sq_nonneg _)

theorem abs_matrix_trace_le_sqrt_dim_mul_norm (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
    |M.trace| ≤ √(d : ℝ) * ‖M‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpyth := frobenius_norm_sq_eq_trace_add_deviatoric M
  simp only [Fintype.card_fin] at hpyth
  have hsq : M.trace ^ 2 ≤ (d : ℝ) * ‖M‖ ^ 2 := by
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have h1 : (d : ℝ)⁻¹ * M.trace ^ 2 ≤ ‖M‖ ^ 2 := by linarith [sq_nonneg ‖deviatoric M‖]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg d)
    rwa [← mul_assoc, mul_inv_cancel₀ hd0, one_mul] at h2
  have hsq2 : |M.trace| ^ 2 ≤ (√(d : ℝ) * ‖M‖) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    exact hsq
  exact (sq_le_sq₀ (abs_nonneg M.trace) (by positivity)).mp hsq2

theorem abs_unilateralBulkCoeff_le (lam mu Mxi Mz xi z : ℝ)
    (hxi : |xi| ≤ Mxi) (hz : (1 - z) ^ 2 ≤ Mz) :
    |unilateralBulkCoeff d lam mu xi z| ≤
      max Mz 0 * (|bulkModulus d lam mu| * max Mxi 0 + |2 * mu / (d : ℝ)|) +
        |bulkModulus d lam mu| * (1 + max Mxi 0) := by
  rw [unilateralBulkCoeff_def]
  have h1 : |(1 - z) ^ 2 * (bulkModulus d lam mu * xi - 2 * mu / (d : ℝ))| ≤
      max Mz 0 * (|bulkModulus d lam mu| * max Mxi 0 + |2 * mu / (d : ℝ)|) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul (hz.trans (le_max_left _ _)) ?_ (abs_nonneg _) (by positivity)
    calc |bulkModulus d lam mu * xi - 2 * mu / (d : ℝ)|
        ≤ |bulkModulus d lam mu * xi| + |2 * mu / (d : ℝ)| := by
          simpa using abs_sub_le (bulkModulus d lam mu * xi) 0 (2 * mu / (d : ℝ))
      _ = |bulkModulus d lam mu| * |xi| + |2 * mu / (d : ℝ)| := by rw [abs_mul]
      _ ≤ |bulkModulus d lam mu| * max Mxi 0 + |2 * mu / (d : ℝ)| := by
          gcongr; exact hxi.trans (le_max_left _ _)
  have h2 : |bulkModulus d lam mu * (1 - xi)| ≤ |bulkModulus d lam mu| * (1 + max Mxi 0) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |1 - xi| ≤ |(1 : ℝ)| + |xi| := by simpa using abs_sub_le (1 : ℝ) 0 xi
      _ ≤ 1 + max Mxi 0 := by simp [hxi.trans (le_max_left _ _)]
  calc |(1 - z) ^ 2 * (bulkModulus d lam mu * xi - 2 * mu / (d : ℝ)) +
        bulkModulus d lam mu * (1 - xi)|
      ≤ |(1 - z) ^ 2 * (bulkModulus d lam mu * xi - 2 * mu / (d : ℝ))| +
        |bulkModulus d lam mu * (1 - xi)| := abs_add_le _ _
    _ ≤ _ := add_le_add h1 h2

theorem integrable_unilateralElasticPart
    (hd : 0 < d) (lam mu : ℝ)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mxi Mz : ℝ}
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |xiPrev x| ≤ Mxi)
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (u v : SobolevH1Vec Ω) :
    Integrable (fun x ↦
        unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
          (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
        2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let Meta : ℝ := max Mz 0 * (|bulkModulus d lam mu| * max Mxi 0 + |2 * mu / (d : ℝ)|) +
    |bulkModulus d lam mu| * (1 + max Mxi 0)
  let C_tr : ℝ := (d : ℝ) * Meta + 2 * |mu| * max Mz 0
  have hdom : Integrable (fun x ↦
      C_tr * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖)) μ := by
    simpa only [Pi.mul_apply] using
      ((memLp_norm_sobolevStrainMatrix u).integrable_mul
        (memLp_norm_sobolevStrainMatrix v)).const_mul C_tr
  have hmeas_el : AEStronglyMeasurable (fun x ↦
      unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
        (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
      2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) μ := by
    have hs : ∀ i j : Fin d, AEStronglyMeasurable (fun x ↦ sobolevStrainMatrix u x i j) μ :=
      fun _ _ ↦ Lp.aestronglyMeasurable _
    have hs2 : ∀ i j : Fin d, AEStronglyMeasurable (fun x ↦ sobolevStrainMatrix v x i j) μ :=
      fun _ _ ↦ Lp.aestronglyMeasurable _
    simp only [unilateralBulkCoeff_def, Matrix.trace, Matrix.diag,
      frobenius_real_inner_eq_sum_mul]
    fun_prop
  refine hdom.mono' hmeas_el ?_
  filter_upwards [hxi_le, hMz] with x hxi hxMz
  have heta : |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x)| ≤ Meta :=
    abs_unilateralBulkCoeff_le lam mu Mxi Mz _ _ hxi hxMz
  rw [Real.norm_eq_abs]
  have htU := abs_matrix_trace_le_sqrt_dim_mul_norm hd (sobolevStrainMatrix u x)
  have htV := abs_matrix_trace_le_sqrt_dim_mul_norm hd (sobolevStrainMatrix v x)
  have hterm1 : |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
      (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace| ≤
      (d : ℝ) * Meta * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
    rw [abs_mul, abs_mul]
    calc |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x)| *
          |(sobolevStrainMatrix u x).trace| * |(sobolevStrainMatrix v x).trace|
        ≤ Meta * (√(d : ℝ) * ‖sobolevStrainMatrix u x‖) *
            (√(d : ℝ) * ‖sobolevStrainMatrix v x‖) := by gcongr
      _ = (√(d : ℝ) * √(d : ℝ)) * Meta *
            (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by ring
      _ = (d : ℝ) * Meta * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
  have hterm2 : |2 * mu * (1 - zPrev x) ^ 2 *
      ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ| ≤
      2 * |mu| * max Mz 0 * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg (1 - zPrev x))]
    gcongr
    · exact hxMz.trans (le_max_left _ _)
    · exact abs_real_inner_le_norm _ _
  calc |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
          (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
        2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ|
      ≤ |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
          (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace| +
        |2 * mu * (1 - zPrev x) ^ 2 *
          ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ| := abs_add_le _ _
    _ ≤ C_tr * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
        dsimp only [C_tr]; linarith

/-- Integrability of `unilateralStepIntegrand` under `L^\infty` bounds on `\xi^{k-1}` and
`(1 - z^{k-1})^2`. -/
theorem integrable_unilateralStepIntegrand
    (hd : 0 < d) (lam mu : ℝ)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mxi Mz : ℝ}
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |xiPrev x| ≤ Mxi)
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u v : SobolevH1Vec Ω) :
    Integrable (unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h1 := integrable_unilateralElasticPart hd lam mu hxi_meas hz_meas hxi_le hMz u v
  have h2 : Integrable (fun x ↦ (rho / tau ^ 2) *
      ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_finsetSum Finset.univ
      (fun a _ ↦
        (Lp.memLp (W1p.value (u a))).integrable_mul (Lp.memLp (W1p.value (v a))))).const_mul _
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only [Pi.add_apply]
    rw [unilateralStepIntegrand, add_assoc])

theorem unilateralStepIntegrand_add_right_ae
    (lam mu : ℝ) (xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ) (u v1 v2 : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      unilateralStepIntegrand lam mu xiPrev zPrev rho tau u (v1 + v2) x =
        unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v1 x +
          unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v2 x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((v1 + v2) a) x = W1p.value (v1 a) x + W1p.value (v2 a) x := fun a ↦ by
    rw [PiLp.add_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [sobolevStrainMatrix_add_ae v1 v2, ae_all_iff.mpr hval] with x hstr hv
  simp only [unilateralStepIntegrand, hstr, trace_add, inner_add_right, hv, mul_add,
    Finset.sum_add_distrib]
  ring

theorem unilateralStepIntegrand_smul_right_ae
    (lam mu : ℝ) (xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau c : ℝ) (u v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      unilateralStepIntegrand lam mu xiPrev zPrev rho tau u (c • v) x =
        c * unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((c • v) a) x = c * W1p.value (v a) x := fun a ↦ by
    rw [PiLp.smul_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]
    exact Lp.coeFn_smul c _
  filter_upwards [sobolevStrainMatrix_smul_ae c v, ae_all_iff.mpr hval] with x hstr hv
  simp only [unilateralStepIntegrand, hstr, trace_smul, smul_eq_mul,
    frobenius_inner_smul_right_real, hv]
  have hsum : (∑ a : Fin d, W1p.value (u a) x * (c * W1p.value (v a) x)) =
      c * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  ring

theorem unilateralStepIntegrand_add_left_ae
    (lam mu : ℝ) (xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ) (u1 u2 v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      unilateralStepIntegrand lam mu xiPrev zPrev rho tau (u1 + u2) v x =
        unilateralStepIntegrand lam mu xiPrev zPrev rho tau u1 v x +
          unilateralStepIntegrand lam mu xiPrev zPrev rho tau u2 v x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((u1 + u2) a) x = W1p.value (u1 a) x + W1p.value (u2 a) x := fun a ↦ by
    rw [PiLp.add_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [sobolevStrainMatrix_add_ae u1 u2, ae_all_iff.mpr hval] with x hstr hv
  simp only [unilateralStepIntegrand, hstr, trace_add, inner_add_left, hv, add_mul,
    Finset.sum_add_distrib]
  ring

theorem unilateralStepIntegrand_smul_left_ae
    (lam mu : ℝ) (xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau c : ℝ) (u v : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      unilateralStepIntegrand lam mu xiPrev zPrev rho tau (c • u) v x =
        c * unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x := by
  have hval : ∀ a : Fin d,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value ((c • u) a) x = c * W1p.value (u a) x := fun a ↦ by
    rw [PiLp.smul_apply, ← W1p.valueL_apply, ← W1p.valueL_apply, map_smul]
    exact Lp.coeFn_smul c _
  filter_upwards [sobolevStrainMatrix_smul_ae c u, ae_all_iff.mpr hval] with x hstr hv
  simp only [unilateralStepIntegrand, hstr, trace_smul, smul_eq_mul,
    frobenius_inner_smul_left, RCLike.conj_to_real, hv]
  have hsum : (∑ a : Fin d, c * W1p.value (u a) x * W1p.value (v a) x) =
      c * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hsum]
  ring

theorem unilateralStepIntegral_bound
    (hd : 0 < d) (lam mu : ℝ)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mxi Mz : ℝ}
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |xiPrev x| ≤ Mxi)
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u v : SobolevH1Vec Ω) :
    ‖∫ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))‖ ≤
      (((d : ℝ) * (max Mz 0 * (|bulkModulus d lam mu| * max Mxi 0 + |2 * mu / (d : ℝ)|) +
          |bulkModulus d lam mu| * (1 + max Mxi 0)) + 2 * |mu| * max Mz 0) +
        |rho / tau ^ 2|) * ‖u‖ * ‖v‖ := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let Meta : ℝ := max Mz 0 * (|bulkModulus d lam mu| * max Mxi 0 + |2 * mu / (d : ℝ)|) +
    |bulkModulus d lam mu| * (1 + max Mxi 0)
  let C_tr : ℝ := (d : ℝ) * Meta + 2 * |mu| * max Mz 0
  have hint1 := integrable_unilateralElasticPart hd lam mu hxi_meas hz_meas hxi_le hMz u v
  have hint2 : Integrable (fun x ↦ (rho / tau ^ 2) *
      ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x) μ :=
    (integrable_finsetSum Finset.univ
      (fun a _ ↦
        (Lp.memLp (W1p.value (u a))).integrable_mul (Lp.memLp (W1p.value (v a))))).const_mul _
  have hsplit : ∫ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x ∂μ =
      (∫ x, (unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
          (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
        2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) ∂μ) +
      ∫ x, (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ := by
    have hpt_eq : ∀ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x =
        (unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
          (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
        2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) +
        (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x := fun x ↦ by
      simp [unilateralStepIntegrand, add_assoc]
    simp_rw [hpt_eq]
    exact integral_add hint1 hint2
  have hb1 : |∫ x, (unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
        (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
      2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) ∂μ| ≤
      C_tr * ‖u‖ * ‖v‖ := by
    have hCtr_nn : 0 ≤ C_tr := by positivity
    have hstrain_u : ‖sobolevSymmStrainL u‖ ≤ ‖u‖ := norm_sobolevSymmStrainL_le_self u
    have hstrain_v : ‖sobolevSymmStrainL v‖ ≤ ‖v‖ := norm_sobolevSymmStrainL_le_self v
    have hmono : |∫ x, (unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
          (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
        2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) ∂μ| ≤
        ∫ x, C_tr * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) ∂μ := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hint1.abs ?_ ?_)
      · simpa only [Pi.mul_apply] using
          ((memLp_norm_sobolevStrainMatrix u).integrable_mul
            (memLp_norm_sobolevStrainMatrix v)).const_mul C_tr
      · filter_upwards [hxi_le, hMz] with x hxi hxMz
        have heta : |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x)| ≤ Meta :=
          abs_unilateralBulkCoeff_le lam mu Mxi Mz _ _ hxi hxMz
        have htU := abs_matrix_trace_le_sqrt_dim_mul_norm hd (sobolevStrainMatrix u x)
        have htV := abs_matrix_trace_le_sqrt_dim_mul_norm hd (sobolevStrainMatrix v x)
        have hterm1 : |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
            (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace| ≤
            (d : ℝ) * Meta * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
          rw [abs_mul, abs_mul]
          calc |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x)| *
                |(sobolevStrainMatrix u x).trace| * |(sobolevStrainMatrix v x).trace|
              ≤ Meta * (√(d : ℝ) * ‖sobolevStrainMatrix u x‖) *
                  (√(d : ℝ) * ‖sobolevStrainMatrix v x‖) := by gcongr
            _ = (√(d : ℝ) * √(d : ℝ)) * Meta *
                  (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by ring
            _ = (d : ℝ) * Meta * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg d)]
        have hterm2 : |2 * mu * (1 - zPrev x) ^ 2 *
            ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ| ≤
            2 * |mu| * max Mz 0 * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_of_nonneg (sq_nonneg (1 - zPrev x))]
          gcongr
          · exact hxMz.trans (le_max_left _ _)
          · exact abs_real_inner_le_norm _ _
        calc |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
                (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
              2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ|
            ≤ |unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
                (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace| +
              |2 * mu * (1 - zPrev x) ^ 2 *
                ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ| := abs_add_le _ _
          _ ≤ C_tr * (‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖) := by
              dsimp only [C_tr]; linarith
    rw [integral_const_mul] at hmono
    calc |∫ x, (unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
            (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
          2 * mu * (1 - zPrev x) ^ 2 * ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) ∂μ|
        ≤ C_tr * ∫ x, ‖sobolevStrainMatrix u x‖ * ‖sobolevStrainMatrix v x‖ ∂μ := hmono
      _ ≤ C_tr * (‖sobolevSymmStrainL u‖ * ‖sobolevSymmStrainL v‖) :=
          mul_le_mul_of_nonneg_left (integral_mul_norm_sobolevStrainMatrix_le u v) hCtr_nn
      _ ≤ C_tr * (‖u‖ * ‖v‖) := by gcongr
      _ = C_tr * ‖u‖ * ‖v‖ := by ring
  have hb2 : |∫ x, (rho / tau ^ 2) *
      ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ| ≤
      |rho / tau ^ 2| * ‖u‖ * ‖v‖ := by
    rw [integral_const_mul, abs_mul, integral_sum_value_mul_eq_inner]
    calc |rho / tau ^ 2| * |⟪sobolevH1VecValueL u, sobolevH1VecValueL v⟫_ℝ|
        ≤ |rho / tau ^ 2| * (‖sobolevH1VecValueL u‖ * ‖sobolevH1VecValueL v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |rho / tau ^ 2| * (‖u‖ * ‖v‖) := by
          gcongr
          · exact norm_sobolevH1VecValueL_le u
          · exact norm_sobolevH1VecValueL_le v
      _ = |rho / tau ^ 2| * ‖u‖ * ‖v‖ := by ring
  rw [Real.norm_eq_abs, hsplit]
  calc |(∫ x, (unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
            (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
          2 * mu * (1 - zPrev x) ^ 2 *
            ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) ∂μ) +
        ∫ x, (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ|
      ≤ |∫ x, (unilateralBulkCoeff d lam mu (xiPrev x) (zPrev x) *
            (sobolevStrainMatrix u x).trace * (sobolevStrainMatrix v x).trace +
          2 * mu * (1 - zPrev x) ^ 2 *
            ⟪sobolevStrainMatrix u x, sobolevStrainMatrix v x⟫_ℝ) ∂μ| +
        |∫ x, (rho / tau ^ 2) * ∑ a : Fin d, W1p.value (u a) x * W1p.value (v a) x ∂μ| :=
        abs_add_le _ _
    _ ≤ C_tr * ‖u‖ * ‖v‖ + |rho / tau ^ 2| * ‖u‖ * ‖v‖ := add_le_add hb1 hb2
    _ = (C_tr + |rho / tau ^ 2|) * ‖u‖ * ‖v‖ := by ring

/-- Continuous bilinear form on `H^1(\Omega; \mathbb{R}^d)` for the repaired unilateral
displacement step. -/
noncomputable def unilateralStepBilin
    (hd : 0 < d) (lam mu : ℝ)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mxi Mz : ℝ}
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |xiPrev x| ≤ Mxi)
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) : SobolevH1Vec Ω →L[ℝ] SobolevH1Vec Ω →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ∫ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x
              ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
          map_add' := fun v1 v2 ↦
            (integral_congr_ae
              (unilateralStepIntegrand_add_right_ae lam mu xiPrev zPrev rho tau u v1 v2)).trans
              (integral_add
                (integrable_unilateralStepIntegrand
                  hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u v1)
                (integrable_unilateralStepIntegrand
                  hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u v2))
          map_smul' := fun c v ↦
            (integral_congr_ae
              (unilateralStepIntegrand_smul_right_ae lam mu xiPrev zPrev rho tau c u v)).trans
              (integral_const_mul c _) }
      map_add' := fun u1 u2 ↦ LinearMap.ext fun v ↦
        (integral_congr_ae
          (unilateralStepIntegrand_add_left_ae lam mu xiPrev zPrev rho tau u1 u2 v)).trans
          (integral_add
            (integrable_unilateralStepIntegrand hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u1 v)
            (integrable_unilateralStepIntegrand hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u2 v))
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦
        (integral_congr_ae
          (unilateralStepIntegrand_smul_left_ae lam mu xiPrev zPrev rho tau c u v)).trans
          (integral_const_mul c _) }
    (((d : ℝ) * (max Mz 0 * (|bulkModulus d lam mu| * max Mxi 0 + |2 * mu / (d : ℝ)|) +
        |bulkModulus d lam mu| * (1 + max Mxi 0)) + 2 * |mu| * max Mz 0) +
      |rho / tau ^ 2|)
    (unilateralStepIntegral_bound hd lam mu hxi_meas hz_meas hxi_le hMz rho tau)

theorem unilateralStepBilin_apply
    (hd : 0 < d) (lam mu : ℝ)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mxi Mz : ℝ}
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |xiPrev x| ≤ Mxi)
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u v : SobolevH1Vec Ω) :
    unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u v =
      ∫ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau u v x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := rfl

theorem unilateralStepBilin_add_left
    (hd : 0 < d) (lam mu : ℝ)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mxi Mz : ℝ}
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |xiPrev x| ≤ Mxi)
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u1 u2 v : SobolevH1Vec Ω) :
    unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau (u1 + u2) v =
      unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u1 v +
        unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u2 v := by
  rw [unilateralStepBilin_apply, unilateralStepBilin_apply, unilateralStepBilin_apply]
  exact (integral_congr_ae
    (unilateralStepIntegrand_add_left_ae lam mu xiPrev zPrev rho tau u1 u2 v)).trans
    (integral_add
      (integrable_unilateralStepIntegrand hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u1 v)
      (integrable_unilateralStepIntegrand hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u2 v))

theorem unilateralStepBilin_sub_left
    (hd : 0 < d) (lam mu : ℝ)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {Mxi Mz : ℝ}
    (hxi_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |xiPrev x| ≤ Mxi)
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (rho tau : ℝ) (u1 u2 v : SobolevH1Vec Ω) :
    unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau (u1 - u2) v =
      unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u1 v -
        unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau u2 v := by
  have h := unilateralStepBilin_add_left
    hd lam mu hxi_meas hz_meas hxi_le hMz rho tau (u1 - u2) u2 v
  rw [sub_add_cancel] at h
  linarith

/-- Repaired weak formulation for the unilateral DF-PFM displacement `u^k` at step
`k \in \{2, \dots, m\}` (incorporating the prefactor `2 \mu (1 - z^{k-1})^2` on `e[u^k] : e[v]`,
repairing Eq. `\eqref{uk2}`). -/
def IsRepairedWeakUnilateralDispStep
    (hd : 0 < d)
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (ΓD : Set (EuclideanSpace ℝ (Fin d)))
    (lam mu : ℝ)
    (xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (rho tau : ℝ)
    (gk uPrev uPrev2 uk : SobolevH1Vec Ω) : Prop :=
  IsInAffineDirichletSpace hd hLip ΓD gk uk ∧
    ∀ v : MixedDirichletH1Vec hd hLip ΓD,
      ∫ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau uk (v : SobolevH1Vec Ω) x
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) =
        (rho / tau ^ 2) *
          ⟪sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2),
            sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ

/-- **Lax--Milgram Existence and Uniqueness for the Repaired Unilateral Weak Formulation**:
on a connected bounded Lipschitz domain `\Omega` with positive Dirichlet clamping measure
`\sigma_\partial(\Gamma_D) > 0`, thermodynamic Lamé moduli `\mu > 0` and `\lambda^* > 0`,
indicator `\xi^{k-1}(x) \in \{0, 1\}` a.e., non-degenerate previous damage
`0 < \delta \le (1 - z^{k-1})^2` (`\delta \le 1`), and `\rho \ge 0`, there exists a unique weak
displacement `u^k \in V(g^k)`. -/
theorem existsUnique_repairedWeakUnilateralDispStep
    (hd : 0 < d)
    (hLip : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ΓD : Set (EuclideanSpace ℝ (Fin d))}
    (hΓD_meas : MeasurableSet ΓD)
    (hΓD_sub : ΓD ⊆ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΓD_pos : 0 < euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) ΓD)
    {lam mu : ℝ} (hmu : 0 < mu) (hlamstar : 0 < bulkModulus d lam mu)
    {xiPrev zPrev : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxi_meas : AEStronglyMeasurable xiPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hz_meas : AEStronglyMeasurable zPrev
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hxi_val : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      xiPrev x = 0 ∨ xiPrev x = 1)
    {Mz delta : ℝ}
    (hMz : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), (1 - zPrev x) ^ 2 ≤ Mz)
    (hdelta : 0 < delta) (hdelta_le_one : delta ≤ 1)
    (hdeg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), delta ≤ (1 - zPrev x) ^ 2)
    {rho : ℝ} (hrho : 0 ≤ rho) (tau : ℝ)
    (gk uPrev uPrev2 : SobolevH1Vec Ω) :
    ∃! uk : SobolevH1Vec Ω,
      IsRepairedWeakUnilateralDispStep
        hd hLip ΓD lam mu xiPrev zPrev rho tau gk uPrev uPrev2 uk := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hxi_le : ∀ᵐ x ∂μ, |xiPrev x| ≤ 1 := by
    filter_upwards [hxi_val] with x hx
    rcases hx with h0 | h1
    · simp [h0]
    · simp [h1]
  obtain ⟨CK, hCK, hKorn⟩ := korn_first_clamped_inequality hd hLip hconn hΓD_meas hΓD_sub hΓD_pos
  let c_uni : ℝ := delta * min ((d : ℝ) * bulkModulus d lam mu) (2 * mu)
  have hc_uni : 0 < c_uni :=
    mul_pos hdelta (lt_min (mul_pos (Nat.cast_pos.mpr hd) hlamstar) (by linarith))
  have hB : IsCoercive
      ((unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau).bilinearComp
        (mixedDirichletSubmodule hd hLip ΓD).subtypeL
        (mixedDirichletSubmodule hd hLip ΓD).subtypeL) := by
    refine ⟨c_uni * CK, mul_pos hc_uni hCK, fun v ↦ ?_⟩
    change unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
      (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) ≥ _
    rw [unilateralStepBilin_apply]
    have hpt : ∀ᵐ x ∂μ,
        c_uni * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2 ≤
          unilateralStepIntegrand lam mu xiPrev zPrev rho tau
            (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) x := by
      filter_upwards [hxi_val, hdeg] with x hx_xi hx_z
      rw [unilateralStepIntegrand_eq_inner_stress hd]
      have h1 := unilateral_diagonal_coercive_pointwise hd hmu hlamstar hx_xi
        hdelta hdelta_le_one hx_z (sobolevStrainMatrix (v : SobolevH1Vec Ω) x)
      have h2 : 0 ≤ (rho / tau ^ 2) *
          ∑ a : Fin d,
            W1p.value ((v : SobolevH1Vec Ω) a) x * W1p.value ((v : SobolevH1Vec Ω) a) x := by
        have hsq : 0 ≤ ∑ a : Fin d,
            W1p.value ((v : SobolevH1Vec Ω) a) x * W1p.value ((v : SobolevH1Vec Ω) a) x :=
          Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _
        exact mul_nonneg (div_nonneg hrho (sq_nonneg tau)) hsq
      dsimp only [c_uni]; linarith
    have hint_lhs : Integrable (fun x ↦
        c_uni * ‖sobolevStrainMatrix (v : SobolevH1Vec Ω) x‖ ^ 2) μ := by
      simp_rw [norm_sobolevStrainMatrix_sq]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((Lp.memLp (sobolevSymmStrainL (v : SobolevH1Vec Ω) i j)).norm.integrable_sq).congr
            (Filter.Eventually.of_forall fun _ ↦ by simp [Real.norm_eq_abs, sq_abs])).const_mul _
    have hint_rhs := integrable_unilateralStepIntegrand hd lam mu hxi_meas hz_meas hxi_le hMz
      rho tau (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω)
    have hmono := integral_mono_ae hint_lhs hint_rhs hpt
    rw [integral_const_mul, integral_norm_sobolevStrainMatrix_sq] at hmono
    have hk := hKorn v
    calc c_uni * CK * ‖v‖ * ‖v‖ = c_uni * (CK * ‖v‖ ^ 2) := by ring
      _ ≤ c_uni * ‖sobolevSymmStrainL (v : SobolevH1Vec Ω)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hk hc_uni.le
      _ ≤ ∫ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau
            (v : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) x ∂μ := hmono
  let ℓ : StrongDual ℝ (MixedDirichletH1Vec hd hLip ΓD) :=
    ((rho / tau ^ 2) •
      ((innerSL ℝ (sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2))).comp sobolevH1VecValueL) -
      unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau gk).comp
      (mixedDirichletSubmodule hd hLip ΓD).subtypeL
  obtain ⟨w, hw_eq, hw_uniq⟩ := hB.existsUnique_forall_eq ℓ
  refine ⟨(w : SobolevH1Vec Ω) + gk, ⟨?_, fun v ↦ ?_⟩, fun uk ⟨huk_mem, huk_eq⟩ ↦ ?_⟩
  · rw [isInAffineDirichletSpace_iff, add_sub_cancel_right]
    exact w.2
  · have hwv : unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
        (w : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) = ℓ v := hw_eq v
    calc ∫ x, unilateralStepIntegrand lam mu xiPrev zPrev rho tau
            ((w : SobolevH1Vec Ω) + gk) (v : SobolevH1Vec Ω) x
          ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
        = unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
            ((w : SobolevH1Vec Ω) + gk) (v : SobolevH1Vec Ω) := rfl
      _ = unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
            (w : SobolevH1Vec Ω) (v : SobolevH1Vec Ω) +
          unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
            gk (v : SobolevH1Vec Ω) :=
          unilateralStepBilin_add_left hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
            (w : SobolevH1Vec Ω) gk (v : SobolevH1Vec Ω)
      _ = ℓ v + unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
            gk (v : SobolevH1Vec Ω) :=
          congrArg (· + unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
            gk (v : SobolevH1Vec Ω)) hwv
      _ = (rho / tau ^ 2) *
            ⟪sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2),
              sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ :=
          sub_add_cancel _ _
  · have heq := hw_uniq ⟨uk - gk, huk_mem⟩ fun v ↦ by
      calc ((unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau).bilinearComp
            (mixedDirichletSubmodule hd hLip ΓD).subtypeL
            (mixedDirichletSubmodule hd hLip ΓD).subtypeL) ⟨uk - gk, huk_mem⟩ v
          = unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
              (uk - gk) (v : SobolevH1Vec Ω) := rfl
        _ = unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
              uk (v : SobolevH1Vec Ω) -
            unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
              gk (v : SobolevH1Vec Ω) :=
            unilateralStepBilin_sub_left hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
              uk gk (v : SobolevH1Vec Ω)
        _ = (rho / tau ^ 2) *
              ⟪sobolevH1VecValueL (extrapolatedDisp uPrev uPrev2),
                sobolevH1VecValueL (v : SobolevH1Vec Ω)⟫_ℝ -
            unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
              gk (v : SobolevH1Vec Ω) :=
            congrArg (· - unilateralStepBilin hd lam mu hxi_meas hz_meas hxi_le hMz rho tau
              gk (v : SobolevH1Vec Ω)) (huk_eq v)
        _ = ℓ v := rfl
    have hval : uk - gk = (w : SobolevH1Vec Ω) := congrArg Subtype.val heq
    exact eq_add_of_sub_eq hval

end UnilateralTimeStep

end Papers.arxiv_2506_14788
