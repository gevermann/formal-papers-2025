module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.FunctionSpaces

import Papers.arxiv_2503_09818.SphericalModeODE

/-!
# Bounded Zero-Mean Drift-Perturbation Operators for Continuation in `t ≥ 0`

This module constructs the bounded linear radial-drift difference operators corresponding to
`L_t^κ - L_{t'}^κ` between nonnegative parameters `t, t' ≥ 0` on the weighted Banach spaces
`WeightedC1ZeroSpace N p →L[ℝ] WeightedC0Space N p` and their zero-spherical-mean closed subspaces
`zeroMeanC1Subspace N p →L[ℝ] zeroMeanC0Subspace N p`. It establishes explicit `|t' - t|` operator
norm bounds, preservation of vanishing spherical means via radial differentiation of the constant
spherical mode, cocycle identities across parameters, and weak PDE shift equivalences between
`solvesLt N p t' κ` and `solvesLt N p t κ`.

## Main declarations

- `Papers.arxiv_2503_09818.ltDriftDiffFun`,
  `Papers.arxiv_2503_09818.continuousOn_ltDriftDiffFun`,
  `Papers.arxiv_2503_09818.weighted_abs_ltDriftDiffFun_le`: pointwise radial-drift difference
  `(L_t^κ - L_{t'}^κ) φ`, continuity on `puncturedBall N 1`, and weighted `C⁰` bound.
- `Papers.arxiv_2503_09818.ltDriftDiffC0`,
  `Papers.arxiv_2503_09818.norm_ltDriftDiffC0_apply_le`,
  `Papers.arxiv_2503_09818.norm_ltDriftDiffC0_le`: bundled continuous linear drift-difference
  operator `WeightedC1ZeroSpace N p →L[ℝ] WeightedC0Space N p` and its norm estimates.
- `Papers.arxiv_2503_09818.ltDriftDiffC0_mem_zeroMeanC0Subspace`,
  `Papers.arxiv_2503_09818.ltDriftDiffZeroMean`,
  `Papers.arxiv_2503_09818.norm_ltDriftDiffZeroMean_apply_le`,
  `Papers.arxiv_2503_09818.norm_ltDriftDiffZeroMean_le`: zero-spherical-mean preservation and
  restricted continuous linear operator `zeroMeanC1Subspace N p →L[ℝ] zeroMeanC0Subspace N p`.
- `Papers.arxiv_2503_09818.solvesLt_iff_solvesLt_add_ltDriftDiffC0`,
  `Papers.arxiv_2503_09818.solvesLt_iff_solvesLt_sub_ltDriftDiffC0`,
  `Papers.arxiv_2503_09818.solvesLt_iff_solvesLt_add_ltDriftDiffZeroMean`: equivalence between
  weak solutions of `L_{t'}^κ φ = f` and drift-shifted weak solutions of `L_t^κ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2503.09818`):
- `\label{psi equation}`, `\label{hat_psi equation}`:
  `Papers.arxiv_2503_09818.ltDriftDiffFun`,
  `Papers.arxiv_2503_09818.solvesLt_iff_solvesLt_add_ltDriftDiffC0`,
  `Papers.arxiv_2503_09818.solvesLt_iff_solvesLt_add_ltDriftDiffZeroMean`.
- `\label{K open estimate}`, `\label{main_result}`:
  `Papers.arxiv_2503_09818.weighted_abs_ltDriftDiffFun_le`,
  `Papers.arxiv_2503_09818.ltDriftDiffC0`,
  `Papers.arxiv_2503_09818.norm_ltDriftDiffC0_le`,
  `Papers.arxiv_2503_09818.ltDriftDiffC0_mem_zeroMeanC0Subspace`,
  `Papers.arxiv_2503_09818.ltDriftDiffZeroMean`,
  `Papers.arxiv_2503_09818.norm_ltDriftDiffZeroMean_le`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-! ### 1. Pointwise Drift-Difference Function and Weighted Bounds -/

/-- Pointwise radial-drift difference `(L_t^κ - L_{t'}^κ) φ (x)` between parameters `t` and `t'`
on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def ltDriftDiffFun (N : ℕ) (p t t' κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) -
    (κ / (t' * ‖x‖ ^ (xiParam N p - 1) + betaParam N p))) *
    (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2)

/-- Definitional expansion of `ltDriftDiffFun`. -/
theorem ltDriftDiffFun_def (N : ℕ) (p t t' κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftDiffFun N p t t' κ φ x =
      ((κ / (t * ‖x‖ ^ (xiParam N p - 1) + betaParam N p)) -
        (κ / (t' * ‖x‖ ^ (xiParam N p - 1) + betaParam N p))) *
        (⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2) := by rfl

@[simp, grind =]
theorem ltDriftDiffFun_self (N : ℕ) (p t κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftDiffFun N p t t κ φ x = 0 := by simp [ltDriftDiffFun]

/-- Antisymmetry of `ltDriftDiffFun` under swapping `t` and `t'`. -/
theorem ltDriftDiffFun_swap (N : ℕ) (p t t' κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftDiffFun N p t' t κ φ x = -ltDriftDiffFun N p t t' κ φ x := by
  rw [ltDriftDiffFun_def, ltDriftDiffFun_def]; ring

/-- Additive cocycle identity for `ltDriftDiffFun` across parameters `t₁, t₂, t₃`. -/
theorem ltDriftDiffFun_trans (N : ℕ) (p t₁ t₂ t₃ κ : ℝ)
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    ltDriftDiffFun N p t₁ t₂ κ φ x + ltDriftDiffFun N p t₂ t₃ κ φ x =
      ltDriftDiffFun N p t₁ t₃ κ φ x := by
  rw [ltDriftDiffFun_def, ltDriftDiffFun_def, ltDriftDiffFun_def]; ring

private lemma driftDenom_ge_betaParam {N : ℕ} {p t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    betaParam N p ≤ t * r ^ (xiParam N p - 1) + betaParam N p :=
  le_add_of_nonneg_left (mul_nonneg ht (Real.rpow_nonneg hr _))

private lemma driftDenom_pos {N : ℕ} {p t r : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    0 < t * r ^ (xiParam N p - 1) + betaParam N p :=
  (betaParam_pos hN hp_lo).trans_le (driftDenom_ge_betaParam ht hr)

private lemma abs_driftCoeff_sub_le {N : ℕ} {p t t' κ r : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |(κ / (t * r ^ (xiParam N p - 1) + betaParam N p)) -
        (κ / (t' * r ^ (xiParam N p - 1) + betaParam N p))| ≤
      (|κ| / betaParam N p ^ 2) * |t' - t| := by
  have hβ : 0 < betaParam N p := betaParam_pos hN hp_lo
  have hxi1 : 0 < xiParam N p - 1 := xiParam_sub_one_pos hN hp_lo
  set d₁ : ℝ := t * r ^ (xiParam N p - 1) + betaParam N p
  set d₂ : ℝ := t' * r ^ (xiParam N p - 1) + betaParam N p
  have hd₁_ge : betaParam N p ≤ d₁ := driftDenom_ge_betaParam ht hr0
  have hd₂_ge : betaParam N p ≤ d₂ := driftDenom_ge_betaParam ht' hr0
  have hd₁_pos : 0 < d₁ := hβ.trans_le hd₁_ge
  have hd₂_pos : 0 < d₂ := hβ.trans_le hd₂_ge
  have hrpow_nonneg : 0 ≤ r ^ (xiParam N p - 1) := Real.rpow_nonneg hr0 _
  have hrpow_le_one : r ^ (xiParam N p - 1) ≤ 1 := Real.rpow_le_one hr0 hr1 hxi1.le
  have hdiff : κ / d₁ - κ / d₂ = (κ * (t' - t) * r ^ (xiParam N p - 1)) / (d₁ * d₂) := by
    rw [div_sub_div _ _ hd₁_pos.ne' hd₂_pos.ne']; congr 1; dsimp only [d₁, d₂]; ring
  have hden_ge : betaParam N p ^ 2 ≤ d₁ * d₂ := by
    rw [sq]; exact mul_le_mul hd₁_ge hd₂_ge hβ.le hd₁_pos.le
  rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_nonneg hrpow_nonneg,
    abs_of_pos (mul_pos hd₁_pos hd₂_pos)]
  calc (|κ| * |t' - t| * r ^ (xiParam N p - 1)) / (d₁ * d₂)
      ≤ (|κ| * |t' - t| * 1) / (d₁ * d₂) := by gcongr
    _ ≤ (|κ| * |t' - t|) / betaParam N p ^ 2 := by
        rw [mul_one]
        exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg κ) (abs_nonneg (t' - t)))
          (sq_pos_of_pos hβ) hden_ge
    _ = (|κ| / betaParam N p ^ 2) * |t' - t| := by ring

/-- For `3 ≤ N`, `N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`, `ltDriftDiffFun N p t t' κ φ` is
continuous on `puncturedBall N 1` whenever `φ` is of class `C¹` on `puncturedBall N 1`. -/
theorem continuousOn_ltDriftDiffFun {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiffOn ℝ 1 φ (puncturedBall N 1)) :
    ContinuousOn (ltDriftDiffFun N p t t' κ φ) (puncturedBall N 1) := by
  have hrpow : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ‖x‖ ^ (xiParam N p - 1))
      (puncturedBall N 1) :=
    continuous_norm.continuousOn.rpow_const fun x hx ↦
      Or.inl (norm_ne_zero_iff.mpr (mem_puncturedBall_iff.mp hx).2)
  have hcoeff (s : ℝ) (hs : 0 ≤ s) : ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin N) ↦ κ / (s * ‖x‖ ^ (xiParam N p - 1) + betaParam N p))
      (puncturedBall N 1) :=
    continuousOn_const.div ((continuousOn_const.mul hrpow).add continuousOn_const) fun x _ ↦
      (driftDenom_pos hN hp_lo hs (norm_nonneg x)).ne'
  have hgrad : ContinuousOn (∇ φ) (puncturedBall N 1) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen (isOpen_puncturedBall N 1) le_rfl)
  have hrad : ContinuousOn (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x, ∇ φ x⟫_ℝ / ‖x‖ ^ 2)
      (puncturedBall N 1) :=
    (continuousOn_id.inner hgrad).div (continuous_norm.pow 2).continuousOn fun x hx ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_puncturedBall_iff.mp hx).2)
  exact ((hcoeff t ht).sub (hcoeff t' ht')).mul hrad

/-- Pointwise weighted `C⁰` bound for `ltDriftDiffFun N p t t' κ φ` on `puncturedBall N 1`
in terms of `|t' - t|` and `‖φ‖` for `φ : WeightedC1ZeroSpace N p`. -/
theorem weighted_abs_ltDriftDiffFun_le {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    ‖x‖ ^ (sigmaParam p + 2) * |ltDriftDiffFun N p t t' κ φ x| ≤
      (|κ| / betaParam N p ^ 2) * |t' - t| * ‖φ‖ := by
  obtain ⟨hx1, hx0⟩ := mem_puncturedBall_iff.mp hx
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hcoeff := abs_driftCoeff_sub_le (κ := κ) hN hp_lo ht ht' hr0.le hx1.le
  have hcs : |⟪x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ / ‖x‖ ^ 2| ≤
      ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ / ‖x‖ := by
    rw [abs_div, abs_of_pos (sq_pos_of_pos hr0)]
    exact (div_le_div_of_nonneg_right (abs_real_inner_le_norm x _) (sq_nonneg ‖x‖)).trans_eq
      (by rw [sq, mul_div_mul_left _ _ hr0.ne'])
  have hexp : ‖x‖ ^ (sigmaParam p + 2) = ‖x‖ ^ (sigmaParam p + 1) * ‖x‖ := by
    rw [show sigmaParam p + 2 = (sigmaParam p + 1) + 1 by ring,
      Real.rpow_add_one hr0.ne' (sigmaParam p + 1)]
  have hw_rad : ‖x‖ ^ (sigmaParam p + 2) *
      |⟪x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ / ‖x‖ ^ 2| ≤ ‖φ‖ :=
    calc ‖x‖ ^ (sigmaParam p + 2) *
          |⟪x, ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x⟫_ℝ / ‖x‖ ^ 2|
        ≤ ‖x‖ ^ (sigmaParam p + 2) * (‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ / ‖x‖) :=
          mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hr0.le _)
      _ = ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ := by
          rw [hexp, mul_assoc, mul_div_cancel₀ _ hr0.ne']
      _ ≤ ‖φ‖ := φ.weighted_grad_le_norm hx
  rw [ltDriftDiffFun_def, abs_mul, mul_left_comm]
  exact mul_le_mul hcoeff hw_rad
    (mul_nonneg (Real.rpow_nonneg hr0.le _) (abs_nonneg _)) (by positivity)

/-! ### 2. Bundled Continuous Linear Operator `ltDriftDiffC0` on Weighted Spaces -/

private noncomputable def ltDriftDiffC0Aux (N : ℕ) (p t t' κ : ℝ)
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    WeightedC1ZeroSpace N p →L[ℝ] WeightedC0Space N p :=
  let K : ℝ := (|κ| / betaParam N p ^ 2) * |t' - t|
  have hK : 0 ≤ K := by positivity
  LinearMap.mkContinuous
    { toFun := fun φ ↦
        WeightedC0Space.ofContinuousOn (ltDriftDiffFun N p t t' κ φ)
          (continuousOn_ltDriftDiffFun hN hp_lo ht ht' φ.contDiffOn_puncturedBall)
          (mul_nonneg hK (WeightedC1ZeroSpace.norm_nonneg φ))
          (fun _ hx ↦ weighted_abs_ltDriftDiffFun_le hN hp_lo ht ht' φ hx)
      map_add' := fun φ ψ ↦ WeightedC0Space.ext_puncturedBall fun x hx ↦ by
        simp only [WeightedC0Space.add_apply,
          WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx, ltDriftDiffFun_def,
          WeightedC1ZeroSpace.gradient_add_of_mem_puncturedBall φ ψ hx, inner_add_right]
        ring
      map_smul' := fun c φ ↦ WeightedC0Space.ext_puncturedBall fun x hx ↦ by
        simp only [RingHom.id_apply, WeightedC0Space.smul_apply,
          WeightedC0Space.ofContinuousOn_apply_of_mem _ _ _ _ hx, ltDriftDiffFun_def,
          WeightedC1ZeroSpace.gradient_smul_of_mem_puncturedBall c φ hx, inner_smul_right]
        ring }
    K fun _ ↦ WeightedC0Space.norm_ofContinuousOn_le _ _ _ _

/-- Bounded linear radial-drift difference operator `L_t^κ - L_{t'}^κ` from
`WeightedC1ZeroSpace N p` to `WeightedC0Space N p`, extended by `0` outside the admissible
parameter regime `3 ≤ N`, `N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`. -/
noncomputable def ltDriftDiffC0 (N : ℕ) (p t t' κ : ℝ) :
    WeightedC1ZeroSpace N p →L[ℝ] WeightedC0Space N p := by
  classical
  exact if h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ 0 ≤ t ∧ 0 ≤ t' then
    ltDriftDiffC0Aux N p t t' κ h.1 h.2.1 h.2.2.1 h.2.2.2
  else 0

private lemma ltDriftDiffC0_eq_aux {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    ltDriftDiffC0 N p t t' κ = ltDriftDiffC0Aux N p t t' κ hN hp_lo ht ht' := by
  unfold ltDriftDiffC0
  split_ifs with h
  · rfl
  · exact absurd ⟨hN, hp_lo, ht, ht'⟩ h

/-- Definitional indicator expansion of `ltDriftDiffC0 N p t t' κ φ` in the admissible parameter
regime `3 ≤ N`, `N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`. -/
theorem ltDriftDiffC0_def {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : WeightedC1ZeroSpace N p) :
    ((ltDriftDiffC0 N p t t' κ φ : WeightedC0Space N p) : EuclideanSpace ℝ (Fin N) → ℝ) =
      (puncturedBall N 1).indicator (ltDriftDiffFun N p t t' κ φ) := by
  rw [ltDriftDiffC0_eq_aux hN hp_lo ht ht']
  exact WeightedC0Space.ofContinuousOn_def _ _ _ _

/-- Outside the admissible parameter regime, `ltDriftDiffC0 N p t t' κ` is `0`. -/
theorem ltDriftDiffC0_eq_zero_of_not {N : ℕ} {p t t' κ : ℝ}
    (h : ¬ (3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ 0 ≤ t ∧ 0 ≤ t')) :
    ltDriftDiffC0 N p t t' κ = 0 := by
  unfold ltDriftDiffC0
  split_ifs
  rfl

@[simp, grind =]
theorem ltDriftDiffC0_apply_of_mem_puncturedBall {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : WeightedC1ZeroSpace N p) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ puncturedBall N 1) :
    ltDriftDiffC0 N p t t' κ φ x = ltDriftDiffFun N p t t' κ φ x := by
  rw [congr_fun (ltDriftDiffC0_def hN hp_lo ht ht' φ) x, Set.indicator_of_mem hx]

@[simp, grind =]
theorem ltDriftDiffC0_self (N : ℕ) (p t κ : ℝ) :
    ltDriftDiffC0 N p t t κ = 0 := by
  by_cases h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ 0 ≤ t ∧ 0 ≤ t
  · ext φ : 1
    exact WeightedC0Space.ext_puncturedBall fun x hx ↦ by
      simp [ltDriftDiffC0_apply_of_mem_puncturedBall h.1 h.2.1 h.2.2.1 h.2.2.2 φ hx]
  · exact ltDriftDiffC0_eq_zero_of_not h

/-- Antisymmetry of `ltDriftDiffC0` under swapping `t` and `t'`. -/
theorem ltDriftDiffC0_swap (N : ℕ) (p t t' κ : ℝ) :
    ltDriftDiffC0 N p t' t κ = -ltDriftDiffC0 N p t t' κ := by
  by_cases h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ 0 ≤ t ∧ 0 ≤ t'
  · ext φ : 1
    refine WeightedC0Space.ext_puncturedBall fun x hx ↦ ?_
    rw [neg_apply, WeightedC0Space.neg_apply,
      ltDriftDiffC0_apply_of_mem_puncturedBall h.1 h.2.1 h.2.2.2 h.2.2.1 φ hx,
      ltDriftDiffC0_apply_of_mem_puncturedBall h.1 h.2.1 h.2.2.1 h.2.2.2 φ hx,
      ltDriftDiffFun_swap]
  · have h' : ¬ (3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ 0 ≤ t' ∧ 0 ≤ t) := fun hs ↦
      h ⟨hs.1, hs.2.1, hs.2.2.2, hs.2.2.1⟩
    rw [ltDriftDiffC0_eq_zero_of_not h', ltDriftDiffC0_eq_zero_of_not h, neg_zero]

/-- Additive cocycle identity for `ltDriftDiffC0` across nonnegative parameters `t₁, t₂, t₃`. -/
theorem ltDriftDiffC0_trans {N : ℕ} {p t₁ t₂ t₃ κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) :
    ltDriftDiffC0 N p t₁ t₂ κ + ltDriftDiffC0 N p t₂ t₃ κ = ltDriftDiffC0 N p t₁ t₃ κ := by
  ext φ : 1
  refine WeightedC0Space.ext_puncturedBall fun x hx ↦ ?_
  rw [add_apply, WeightedC0Space.add_apply,
    ltDriftDiffC0_apply_of_mem_puncturedBall hN hp_lo ht₁ ht₂ φ hx,
    ltDriftDiffC0_apply_of_mem_puncturedBall hN hp_lo ht₂ ht₃ φ hx,
    ltDriftDiffC0_apply_of_mem_puncturedBall hN hp_lo ht₁ ht₃ φ hx,
    ltDriftDiffFun_trans]

/-- Weighted `C⁰` value norm bound for `ltDriftDiffC0 N p t t' κ φ` when `3 ≤ N`,
`N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`. -/
theorem norm_ltDriftDiffC0_apply_le {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : WeightedC1ZeroSpace N p) :
    ‖ltDriftDiffC0 N p t t' κ φ‖ ≤ (|κ| / betaParam N p ^ 2) * |t' - t| * ‖φ‖ := by
  rw [ltDriftDiffC0_eq_aux hN hp_lo ht ht']
  exact WeightedC0Space.norm_ofContinuousOn_le _ _ _ _

/-- Operator norm bound `‖ltDriftDiffC0 N p t t' κ‖ ≤ (|κ| / betaParam N p ^ 2) * |t' - t|`
when `3 ≤ N`, `N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`. -/
theorem norm_ltDriftDiffC0_le {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    ‖ltDriftDiffC0 N p t t' κ‖ ≤ (|κ| / betaParam N p ^ 2) * |t' - t| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦
    norm_ltDriftDiffC0_apply_le hN hp_lo ht ht' φ

/-! ### 3. Zero-Spherical-Mean Preservation and Restricted Operator `ltDriftDiffZeroMean` -/

/-- **Zero-spherical-mean preservation under `ltDriftDiffC0`.** For `3 ≤ N`, `N / (N - 1) < p`,
`0 ≤ t`, and `0 ≤ t'`, `ltDriftDiffC0 N p t t' κ` maps `zeroMeanC1Subspace N p` into
`zeroMeanC0Subspace N p`. -/
theorem ltDriftDiffC0_mem_zeroMeanC0Subspace {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    {φ : WeightedC1ZeroSpace N p} (hφ : φ ∈ zeroMeanC1Subspace N p) :
    ltDriftDiffC0 N p t t' κ φ ∈ zeroMeanC0Subspace N p := by
  rw [mem_zeroMeanC0Subspace_iff, hasZeroSphericalMeanOn_def]
  intro r hr0 hr1
  have hr_lt : r < 1 :=
    (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa [ENNReal.ofReal_one] using hr1)
  let Y₁ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, ℝ) := ContinuousMap.const _ 1
  have hφ_cd : ContDiffOn ℝ 1 (φ : EuclideanSpace ℝ (Fin N) → ℝ) (puncturedDomain N 1) :=
    ((isWeightedC1ZeroOn_def N p 1 φ).mp (isWeightedC1ZeroOn_one_of_mem φ)).1
  have hder₁ := hasDerivAt_sphericalMode hφ_cd Y₁ hr0 hr1
  have hmode_ev : sphericalMode φ Y₁ =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hr0, hr_lt⟩] with s hs
    simp only [sphericalMode_def, Y₁, ContinuousMap.const_apply, mul_one]
    exact mem_zeroMeanC1Subspace_iff.mp hφ s ⟨hs.1, hs.2.le⟩
  have hint_grad : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1,
      ⟪(θ : EuclideanSpace ℝ (Fin N)),
        ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin N)))⟫_ℝ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin N))).toSphere = 0 := by
    simpa [Y₁] using hder₁.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hmode_ev)
  set c : ℝ := ((κ / (t * r ^ (xiParam N p - 1) + betaParam N p)) -
    (κ / (t' * r ^ (xiParam N p - 1) + betaParam N p))) / r
  have heval (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
      ltDriftDiffC0 N p t t' κ φ (r • (θ : EuclideanSpace ℝ (Fin N))) =
        c * ⟪(θ : EuclideanSpace ℝ (Fin N)),
          ∇ (φ : EuclideanSpace ℝ (Fin N) → ℝ) (r • (θ : EuclideanSpace ℝ (Fin N)))⟫_ℝ := by
    have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin N))‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
    have hmem : r • (θ : EuclideanSpace ℝ (Fin N)) ∈ puncturedBall N 1 :=
      mem_puncturedBall_iff.mpr ⟨hnorm.trans_lt hr_lt, norm_ne_zero_iff.mp (by linarith)⟩
    rw [ltDriftDiffC0_apply_of_mem_puncturedBall hN hp_lo ht ht' φ hmem,
      ltDriftDiffFun_def, hnorm, inner_smul_left, RCLike.conj_to_real]
    dsimp only [c]; field_simp [hr0.ne']
  simp_rw [heval, integral_const_mul, hint_grad, mul_zero]

private lemma ltDriftDiffC0_mem_zeroMeanC0Subspace_all {N : ℕ} {p t t' κ : ℝ}
    {φ : WeightedC1ZeroSpace N p} (hφ : φ ∈ zeroMeanC1Subspace N p) :
    ltDriftDiffC0 N p t t' κ φ ∈ zeroMeanC0Subspace N p := by
  by_cases h : 3 ≤ N ∧ (N : ℝ) / ((N : ℝ) - 1) < p ∧ 0 ≤ t ∧ 0 ≤ t'
  · exact ltDriftDiffC0_mem_zeroMeanC0Subspace h.1 h.2.1 h.2.2.1 h.2.2.2 hφ
  · rw [ltDriftDiffC0_eq_zero_of_not h, zero_apply]; exact Submodule.zero_mem _

/-- Bounded linear radial-drift difference operator `L_t^κ - L_{t'}^κ` restricted to the
zero-spherical-mean closed subspaces `zeroMeanC1Subspace N p →L[ℝ] zeroMeanC0Subspace N p`. -/
noncomputable def ltDriftDiffZeroMean (N : ℕ) (p t t' κ : ℝ) :
    zeroMeanC1Subspace N p →L[ℝ] zeroMeanC0Subspace N p :=
  (ltDriftDiffC0 N p t t' κ).restrict fun _ hφ ↦
    ltDriftDiffC0_mem_zeroMeanC0Subspace_all hφ

/-- Subspace-restriction characterization of `ltDriftDiffZeroMean` in the admissible parameter
regime `3 ≤ N`, `N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`. -/
theorem ltDriftDiffZeroMean_def {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    ltDriftDiffZeroMean N p t t' κ =
      (ltDriftDiffC0 N p t t' κ).restrict
        (fun _ hφ ↦ ltDriftDiffC0_mem_zeroMeanC0Subspace hN hp_lo ht ht' hφ) := by rfl

@[simp, grind =]
theorem coe_ltDriftDiffZeroMean {N : ℕ} {p : ℝ} (t t' κ : ℝ) (φ : zeroMeanC1Subspace N p) :
    (ltDriftDiffZeroMean N p t t' κ φ : WeightedC0Space N p) =
      ltDriftDiffC0 N p t t' κ φ := by rfl

@[simp, grind =]
theorem ltDriftDiffZeroMean_self (N : ℕ) (p t κ : ℝ) :
    ltDriftDiffZeroMean N p t t κ = 0 := by
  ext φ : 1; apply Subtype.ext; simp

/-- Antisymmetry of `ltDriftDiffZeroMean` under swapping `t` and `t'`. -/
theorem ltDriftDiffZeroMean_swap (N : ℕ) (p t t' κ : ℝ) :
    ltDriftDiffZeroMean N p t' t κ = -ltDriftDiffZeroMean N p t t' κ := by
  ext φ : 1; apply Subtype.ext
  rw [neg_apply, Submodule.coe_neg, coe_ltDriftDiffZeroMean, coe_ltDriftDiffZeroMean,
    ltDriftDiffC0_swap, neg_apply]

/-- Additive cocycle identity for `ltDriftDiffZeroMean` across nonnegative parameters
`t₁, t₂, t₃`. -/
theorem ltDriftDiffZeroMean_trans {N : ℕ} {p t₁ t₂ t₃ κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht₃ : 0 ≤ t₃) :
    ltDriftDiffZeroMean N p t₁ t₂ κ + ltDriftDiffZeroMean N p t₂ t₃ κ =
      ltDriftDiffZeroMean N p t₁ t₃ κ := by
  ext φ : 1; apply Subtype.ext
  simpa using congr_arg (fun T ↦ T (φ : WeightedC1ZeroSpace N p))
    (ltDriftDiffC0_trans (κ := κ) hN hp_lo ht₁ ht₂ ht₃)

/-- Value norm bound for `ltDriftDiffZeroMean N p t t' κ φ` when `3 ≤ N`, `N / (N - 1) < p`,
`0 ≤ t`, and `0 ≤ t'`. -/
theorem norm_ltDriftDiffZeroMean_apply_le {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : zeroMeanC1Subspace N p) :
    ‖ltDriftDiffZeroMean N p t t' κ φ‖ ≤ (|κ| / betaParam N p ^ 2) * |t' - t| * ‖φ‖ := by
  change ‖(ltDriftDiffZeroMean N p t t' κ φ : WeightedC0Space N p)‖ ≤
    (|κ| / betaParam N p ^ 2) * |t' - t| * ‖(φ : WeightedC1ZeroSpace N p)‖
  rw [coe_ltDriftDiffZeroMean]
  exact norm_ltDriftDiffC0_apply_le hN hp_lo ht ht' (φ : WeightedC1ZeroSpace N p)

/-- Operator norm bound `‖ltDriftDiffZeroMean N p t t' κ‖ ≤ (|κ| / betaParam N p ^ 2) * |t' - t|`
when `3 ≤ N`, `N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`. -/
theorem norm_ltDriftDiffZeroMean_le {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    ‖ltDriftDiffZeroMean N p t t' κ‖ ≤ (|κ| / betaParam N p ^ 2) * |t' - t| :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ ↦
    norm_ltDriftDiffZeroMean_apply_le hN hp_lo ht ht' φ

/-! ### 4. Weak PDE Parameter-Shift Equivalences -/

/-- **PDE parameter-shift equivalence on `WeightedC1ZeroSpace` / `WeightedC0Space`.** For
`3 ≤ N`, `N / (N - 1) < p`, `0 ≤ t`, and `0 ≤ t'`, `φ` solves `L_{t'}^κ φ = f` weakly on
`puncturedBallOpens N 1` if and only if `φ` solves `L_t^κ φ = f + ltDriftDiffC0 N p t t' κ φ`
weakly on `puncturedBallOpens N 1`. -/
theorem solvesLt_iff_solvesLt_add_ltDriftDiffC0 {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) :
    solvesLt N p t' κ φ f ↔
      solvesLt N p t κ φ (f + ltDriftDiffC0 N p t t' κ φ : WeightedC0Space N p) := by
  rw [solvesLt_def, solvesLt_def]
  refine solvesNegLaplacianOn_congr (Set.eqOn_refl _ _) fun x hx ↦ ?_
  have hx_mem : x ∈ puncturedBall N 1 :=
    mem_puncturedBall_iff.mpr (mem_puncturedBallOpens_iff.mp hx)
  rw [WeightedC0Space.add_apply,
    ltDriftDiffC0_apply_of_mem_puncturedBall hN hp_lo ht ht' φ hx_mem, ltDriftDiffFun_def]
  ring

/-- Subtraction form of the PDE parameter-shift equivalence: `φ` solves
`L_{t'}^κ φ = f - ltDriftDiffC0 N p t t' κ φ` if and only if `φ` solves `L_t^κ φ = f`. -/
theorem solvesLt_iff_solvesLt_sub_ltDriftDiffC0 {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) :
    solvesLt N p t' κ φ (f - ltDriftDiffC0 N p t t' κ φ : WeightedC0Space N p) ↔
      solvesLt N p t κ φ f := by
  rw [solvesLt_iff_solvesLt_add_ltDriftDiffC0 hN hp_lo ht ht' φ
    (f - ltDriftDiffC0 N p t t' κ φ), sub_add_cancel]

/-- Zero-mean subspace form of the PDE parameter-shift equivalence for
`φ : zeroMeanC1Subspace N p` and `f : zeroMeanC0Subspace N p`. -/
theorem solvesLt_iff_solvesLt_add_ltDriftDiffZeroMean {N : ℕ} {p t t' κ : ℝ}
    (hN : 3 ≤ N) (hp_lo : (N : ℝ) / ((N : ℝ) - 1) < p) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (φ : zeroMeanC1Subspace N p) (f : zeroMeanC0Subspace N p) :
    solvesLt N p t' κ (φ : WeightedC1ZeroSpace N p) (f : WeightedC0Space N p) ↔
      solvesLt N p t κ (φ : WeightedC1ZeroSpace N p)
        ((f + ltDriftDiffZeroMean N p t t' κ φ : zeroMeanC0Subspace N p) :
          WeightedC0Space N p) := by
  rw [Submodule.coe_add, coe_ltDriftDiffZeroMean]
  exact solvesLt_iff_solvesLt_add_ltDriftDiffC0 hN hp_lo ht ht' (φ : WeightedC1ZeroSpace N p)
    (f : WeightedC0Space N p)

end Papers.arxiv_2503_09818
