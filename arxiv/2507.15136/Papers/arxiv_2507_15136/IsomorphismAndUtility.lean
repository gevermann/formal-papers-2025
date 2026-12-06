module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles D. Coleman, "Total Loss Functions
   for Measuring the Accuracy of Nonnegative Cross-Sectional Predictions", arXiv:2507.15136
   (v1), https://arxiv.org/abs/2507.15136v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.GameTheory.Bargaining
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field
public import Papers.arxiv_2507_15136.Defs

/-!
# Utility Interpretations, Fundamental Isomorphism, and GMAPE Degeneracy

This module formalizes Sections 4 and 5 of Charles D. Coleman, *Total Loss Functions for
Measuring the Accuracy of Nonnegative Cross-Sectional Predictions* (`arXiv:2507.15136v1`).

## Main declarations

* `additiveUtility`, `affineUtility`, `vnmExpectedUtility`: additive and affine individual
  utility representations of $\mathcal{L}_A$, von Neumann–Morgenstern expected utility linearity
  and monotonicity, and ranking equivalence.
* `multiplicativeUtility`: multiplicative individual utility $U_i = L_i^{-1}$, reciprocal
  relation to `GameTheory.nashProduct 0`, equivalence of minimizing $\mathcal{L}_M$ over positive
  loss vectors with `GameTheory.IsNashBargainingSol` at status quo utility `0`, permutation
  invariance, status-quo limit $L_i^{-1} \to 0$ as $L_i \to \infty$, and invariance of
  $\mathcal{L}_M$ (versus ranking reversal for $\mathcal{L}_A$) under positive coordinatewise
  rescaling.
* `fundamentalOrderIso`, `logb_multiplicativeTotalLoss`, `rpow_arithmeticTotalLoss`,
  `multiplicativeTotalLoss_lt_iff_arithmeticTotalLoss_logb`: the fundamental order isomorphism
  between $\mathcal{L}_A$ and $\mathcal{L}_M$ for any base $b > 1$, together with the shift-versus-
  scaling equivalence.
* `ape`, `gmape`, `logb_gmape`, `gmape_eq_zero_of_eq`, `exists_gmape_eq_zero_with_large_ape`:
  the geometric mean absolute percentage error (GMAPE), its logarithmic isomorphism with
  $\mathcal{L}_A$, and its degeneracy whenever any unit satisfies $P_i = A_i$.

## Source correspondence

* Section 4, additive utility (`additiveUtility`, `affineUtility`,
  `arithmeticTotalLoss_eq_neg_sum_additiveUtility`,
  `arithmeticTotalLoss_lt_iff_sum_affineUtility`), von Neumann–Morgenstern expected utility
  (`vnmExpectedUtility`, `vnmExpectedUtility_neg_arithmeticTotalLoss`,
  `vnmExpectedUtility_lt_iff_left`, `vnmExpectedUtility_neg_arithmeticTotalLoss_between`),
  multiplicative utility and Nash bargaining (`multiplicativeUtility`,
  `multiplicativeTotalLoss_eq_inv_nashProduct`, `nashProduct_zero_multiplicativeUtility`,
  `multiplicativeTotalLoss_lt_iff_nashProduct`,
  `isMin_multiplicativeTotalLoss_iff_isNashBargainingSol`,
  `nashProduct_zero_multiplicativeUtility_comp_perm`), Footnote 6
  (`tendsto_multiplicativeUtility_atTop`), and Footnote 7
  (`multiplicativeTotalLoss_mul_scale_lt_iff`,
  `isNashBargainingSol_multiplicativeUtility_mul_scale_iff`,
  `exists_arithmeticTotalLoss_ranking_reversal_of_pos_scale`) in
  `Total_Loss_Functions.tex`.
* Section 5, the fundamental order isomorphism between $\mathcal{L}_A$ and
  $\mathcal{L}_M$ (labeled "Theorem 4" in the introductory sentence on line 156 and "Theorem 2"
  in the theorem heading on line 157: `fundamentalOrderIso`, `logb_multiplicativeTotalLoss`,
  `rpow_arithmeticTotalLoss`, `multiplicativeTotalLoss_lt_iff_arithmeticTotalLoss_logb`),
  constant shift versus positive scaling (`logb_add_pos_iff_one_lt_rpow_mul`,
  `logb_multiplicativeTotalLoss_rpow_mul`, `multiplicativeTotalLoss_rpow_mul_lt_iff`), and
  GMAPE (`ape`, `gmape`, `logb_gmape`, `gmape_lt_iff_arithmeticTotalLoss_lt`,
  `tendsto_logb_ape_nhdsNE`, `gmape_eq_zero_of_eq`, `exists_gmape_eq_zero_with_large_ape`) in
  `Total_Loss_Functions.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15136

/-! ### Section 4: Additive Utility and von Neumann–Morgenstern Expected Utility -/

/-- Individual utility associated with the additive total loss function: `Uᵢ = -ℓᵢ`. -/
@[nolint defsWithUnderscore]
def additiveUtility {n : ℕ} (ℓ : Fin n → ℝ) (i : Fin n) : ℝ :=
  -(ℓ i)

theorem additiveUtility_def {n : ℕ} (ℓ : Fin n → ℝ) :
    additiveUtility ℓ = fun i ↦ -(ℓ i) := by
  rfl

@[simp]
theorem additiveUtility_apply {n : ℕ} (ℓ : Fin n → ℝ) (i : Fin n) :
    additiveUtility ℓ i = -(ℓ i) := by
  rfl

/-- General positive affine individual utility `Uᵢ = a - b * ℓᵢ` (`b > 0`). -/
@[nolint defsWithUnderscore]
def affineUtility {n : ℕ} (a b : ℝ) (ℓ : Fin n → ℝ) (i : Fin n) : ℝ :=
  a - b * ℓ i

theorem affineUtility_def {n : ℕ} (a b : ℝ) (ℓ : Fin n → ℝ) :
    affineUtility a b ℓ = fun i ↦ a - b * ℓ i := by
  rfl

@[simp]
theorem affineUtility_apply {n : ℕ} (a b : ℝ) (ℓ : Fin n → ℝ) (i : Fin n) :
    affineUtility a b ℓ i = a - b * ℓ i := by
  rfl

@[simp]
theorem affineUtility_zero_one {n : ℕ} (ℓ : Fin n → ℝ) :
    affineUtility 0 1 ℓ = additiveUtility ℓ := by
  ext i
  simp [affineUtility_apply, additiveUtility_apply]

/-- `ℒ_A(ℓ) = -∑ i, additiveUtility ℓ i`. -/
theorem arithmeticTotalLoss_eq_neg_sum_additiveUtility {n : ℕ} (ℓ : Fin n → ℝ) :
    arithmeticTotalLoss ℓ = -∑ i : Fin n, additiveUtility ℓ i := by
  simp [arithmeticTotalLoss_apply, additiveUtility_apply, Finset.sum_neg_distrib]

/-- `∑ i, additiveUtility ℓ i = -ℒ_A(ℓ)`. -/
theorem sum_additiveUtility_eq_neg_arithmeticTotalLoss {n : ℕ} (ℓ : Fin n → ℝ) :
    ∑ i : Fin n, additiveUtility ℓ i = -arithmeticTotalLoss ℓ := by
  simp [arithmeticTotalLoss_apply, additiveUtility_apply, Finset.sum_neg_distrib]

/-- For general affine utilities `Uᵢ = a - b * ℓᵢ`, `∑ i, Uᵢ = n * a - b * ℒ_A(ℓ)`. -/
theorem sum_affineUtility_eq {n : ℕ} (a b : ℝ) (ℓ : Fin n → ℝ) :
    ∑ i : Fin n, affineUtility a b ℓ i = (n : ℝ) * a - b * arithmeticTotalLoss ℓ := by
  simp only [affineUtility_apply, arithmeticTotalLoss_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- Ranking equivalence: for `b > 0`, lower arithmetic total loss corresponds strictly to higher
total affine utility. -/
theorem arithmeticTotalLoss_lt_iff_sum_affineUtility {n : ℕ} {a b : ℝ} (hb : 0 < b)
    (ℓ₁ ℓ₂ : Fin n → ℝ) :
    arithmeticTotalLoss ℓ₁ < arithmeticTotalLoss ℓ₂ ↔
      ∑ i : Fin n, affineUtility a b ℓ₂ i < ∑ i : Fin n, affineUtility a b ℓ₁ i := by
  rw [sum_affineUtility_eq, sum_affineUtility_eq]
  constructor
  · intro h
    have hmul : b * arithmeticTotalLoss ℓ₁ < b * arithmeticTotalLoss ℓ₂ :=
      mul_lt_mul_of_pos_left h hb
    linarith
  · intro h
    have hmul : b * arithmeticTotalLoss ℓ₁ < b * arithmeticTotalLoss ℓ₂ := by linarith
    exact (mul_lt_mul_iff_right₀ hb).mp hmul

/-- Weak ranking equivalence for general positive affine utilities (`b > 0`). -/
theorem arithmeticTotalLoss_le_iff_sum_affineUtility {n : ℕ} {a b : ℝ} (hb : 0 < b)
    (ℓ₁ ℓ₂ : Fin n → ℝ) :
    arithmeticTotalLoss ℓ₁ ≤ arithmeticTotalLoss ℓ₂ ↔
      ∑ i : Fin n, affineUtility a b ℓ₂ i ≤ ∑ i : Fin n, affineUtility a b ℓ₁ i := by
  rw [sum_affineUtility_eq, sum_affineUtility_eq]
  constructor
  · intro h
    have hmul : b * arithmeticTotalLoss ℓ₁ ≤ b * arithmeticTotalLoss ℓ₂ :=
      mul_le_mul_of_nonneg_left h hb.le
    linarith
  · intro h
    have hmul : b * arithmeticTotalLoss ℓ₁ ≤ b * arithmeticTotalLoss ℓ₂ := by linarith
    exact (mul_le_mul_iff_right₀ hb).mp hmul

/-- Special case `a = 0, b = 1`: `ℒ_A(ℓ₁) < ℒ_A(ℓ₂) ↔ ∑ i, (-ℓ₂ i) < ∑ i, (-ℓ₁ i)`. -/
theorem arithmeticTotalLoss_lt_iff_sum_additiveUtility {n : ℕ} (ℓ₁ ℓ₂ : Fin n → ℝ) :
    arithmeticTotalLoss ℓ₁ < arithmeticTotalLoss ℓ₂ ↔
      ∑ i : Fin n, additiveUtility ℓ₂ i < ∑ i : Fin n, additiveUtility ℓ₁ i := by
  simpa only [affineUtility_zero_one] using
    arithmeticTotalLoss_lt_iff_sum_affineUtility (a := 0) zero_lt_one ℓ₁ ℓ₂

/-- von Neumann–Morgenstern expected utility `p * u₁ + (1 - p) * u₂` of a two-outcome gamble
yielding utility `u₁` with probability `p` and `u₂` with probability `1 - p`. -/
@[nolint defsWithUnderscore]
def vnmExpectedUtility (p u₁ u₂ : ℝ) : ℝ :=
  p * u₁ + (1 - p) * u₂

theorem vnmExpectedUtility_def (p u₁ u₂ : ℝ) :
    vnmExpectedUtility p u₁ u₂ = p * u₁ + (1 - p) * u₂ := by
  rfl

@[simp]
theorem vnmExpectedUtility_apply (p u₁ u₂ : ℝ) :
    vnmExpectedUtility p u₁ u₂ = p * u₁ + (1 - p) * u₂ := by
  rfl

/-- Expected utility of additive utilities equals minus the expected arithmetic total loss. -/
theorem vnmExpectedUtility_neg_arithmeticTotalLoss {n : ℕ} (p : ℝ) (ℓ₁ ℓ₂ : Fin n → ℝ) :
    vnmExpectedUtility p (-arithmeticTotalLoss ℓ₁) (-arithmeticTotalLoss ℓ₂) =
      -(p * arithmeticTotalLoss ℓ₁ + (1 - p) * arithmeticTotalLoss ℓ₂) := by
  simp only [vnmExpectedUtility_apply]
  ring

/-- Expected utility of total affine utilities `∑ i, (a - b * ℓᵢ)` is affine in the expected
arithmetic total loss. -/
theorem vnmExpectedUtility_sum_affineUtility {n : ℕ} (p a b : ℝ) (ℓ₁ ℓ₂ : Fin n → ℝ) :
    vnmExpectedUtility p (∑ i : Fin n, affineUtility a b ℓ₁ i)
        (∑ i : Fin n, affineUtility a b ℓ₂ i) =
      (n : ℝ) * a - b * (p * arithmeticTotalLoss ℓ₁ + (1 - p) * arithmeticTotalLoss ℓ₂) := by
  simp only [vnmExpectedUtility_apply, sum_affineUtility_eq]
  ring

/-- von Neumann–Morgenstern independence / strict monotonicity in the first outcome for `p > 0`. -/
theorem vnmExpectedUtility_lt_iff_left {p : ℝ} (hp : 0 < p) (u₁ u₂ v : ℝ) :
    vnmExpectedUtility p u₁ v < vnmExpectedUtility p u₂ v ↔ u₁ < u₂ := by
  simp only [vnmExpectedUtility_apply, add_lt_add_iff_right]
  exact mul_lt_mul_iff_right₀ hp

/-- Monotonicity bounds for a gamble between two loss profiles `ℓ₁, ℓ₂` with
`ℒ_A(ℓ₁) ≤ ℒ_A(ℓ₂)` and probability `0 ≤ p ≤ 1`. -/
theorem vnmExpectedUtility_neg_arithmeticTotalLoss_between {n : ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {ℓ₁ ℓ₂ : Fin n → ℝ}
    (hle : arithmeticTotalLoss ℓ₁ ≤ arithmeticTotalLoss ℓ₂) :
    -arithmeticTotalLoss ℓ₂ ≤
        vnmExpectedUtility p (-arithmeticTotalLoss ℓ₁) (-arithmeticTotalLoss ℓ₂) ∧
      vnmExpectedUtility p (-arithmeticTotalLoss ℓ₁) (-arithmeticTotalLoss ℓ₂) ≤
        -arithmeticTotalLoss ℓ₁ := by
  simp only [vnmExpectedUtility_apply]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  constructor
  · nlinarith
  · nlinarith

/-- General affine monotonicity bounds for a gamble between two loss profiles `ℓ₁, ℓ₂` with
`ℒ_A(ℓ₁) ≤ ℒ_A(ℓ₂)` when `b > 0` and `0 ≤ p ≤ 1`. -/
theorem vnmExpectedUtility_sum_affineUtility_between {n : ℕ} {p a b : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hb : 0 < b) {ℓ₁ ℓ₂ : Fin n → ℝ}
    (hle : arithmeticTotalLoss ℓ₁ ≤ arithmeticTotalLoss ℓ₂) :
    ∑ i : Fin n, affineUtility a b ℓ₂ i ≤
        vnmExpectedUtility p (∑ i : Fin n, affineUtility a b ℓ₁ i)
          (∑ i : Fin n, affineUtility a b ℓ₂ i) ∧
      vnmExpectedUtility p (∑ i : Fin n, affineUtility a b ℓ₁ i)
          (∑ i : Fin n, affineUtility a b ℓ₂ i) ≤
        ∑ i : Fin n, affineUtility a b ℓ₁ i := by
  have hu : ∑ i : Fin n, affineUtility a b ℓ₂ i ≤ ∑ i : Fin n, affineUtility a b ℓ₁ i :=
    (arithmeticTotalLoss_le_iff_sum_affineUtility hb ℓ₁ ℓ₂).mp hle
  simp only [vnmExpectedUtility_apply]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  constructor
  · nlinarith
  · nlinarith

/-! ### Section 4: Multiplicative Utility and the Nash Bargaining Solution -/

/-- Individual utility associated with the multiplicative total loss function: `Uᵢ = ℓᵢ⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def multiplicativeUtility {n : ℕ} (ℓ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (ℓ i)⁻¹

theorem multiplicativeUtility_def {n : ℕ} (ℓ : Fin n → ℝ) :
    multiplicativeUtility ℓ = fun i ↦ (ℓ i)⁻¹ := by
  rfl

@[simp]
theorem multiplicativeUtility_apply {n : ℕ} (ℓ : Fin n → ℝ) (i : Fin n) :
    multiplicativeUtility ℓ i = (ℓ i)⁻¹ := by
  rfl

@[simp]
theorem multiplicativeUtility_involutive {n : ℕ} (ℓ : Fin n → ℝ) :
    multiplicativeUtility (multiplicativeUtility ℓ) = ℓ := by
  ext i
  simp [multiplicativeUtility_apply]

theorem multiplicativeUtility_injective {n : ℕ} :
    Function.Injective (multiplicativeUtility (n := n)) := by
  intro ℓ₁ ℓ₂ h
  have h' := congrArg multiplicativeUtility h
  simpa only [multiplicativeUtility_involutive] using h'

theorem multiplicativeUtility_pos {n : ℕ} {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (i : Fin n) :
    0 < multiplicativeUtility ℓ i := by
  exact inv_pos.mpr (hℓ i)

/-- Footnote 6: as an individual's loss `L` diverges to `+∞`, the multiplicative utility `L⁻¹`
decays to the status quo utility `0`. -/
theorem tendsto_multiplicativeUtility_atTop :
    Filter.Tendsto (fun L : ℝ ↦ L⁻¹) Filter.atTop (nhds 0) :=
  tendsto_inv_atTop_zero

/-- The Nash product at status quo utility `0` of `multiplicativeUtility ℓ` equals the reciprocal
of `multiplicativeTotalLoss ℓ`. -/
theorem nashProduct_zero_multiplicativeUtility {n : ℕ} (ℓ : Fin n → ℝ) :
    GameTheory.nashProduct 0 (multiplicativeUtility ℓ) = (multiplicativeTotalLoss ℓ)⁻¹ := by
  rw [GameTheory.nashProduct_def, multiplicativeTotalLoss_def]
  simp only [Pi.zero_apply, sub_zero, multiplicativeUtility_apply, Finset.prod_inv_distrib]

/-- `ℒ_M(ℓ) = (GameTheory.nashProduct 0 (multiplicativeUtility ℓ))⁻¹`. -/
theorem multiplicativeTotalLoss_eq_inv_nashProduct {n : ℕ} (ℓ : Fin n → ℝ) :
    multiplicativeTotalLoss ℓ = (GameTheory.nashProduct 0 (multiplicativeUtility ℓ))⁻¹ := by
  rw [nashProduct_zero_multiplicativeUtility, inv_inv]

/-- Strict positivity of the Nash product at status quo `0` for positive individual losses. -/
theorem nashProduct_zero_multiplicativeUtility_pos {n : ℕ} {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    0 < GameTheory.nashProduct 0 (multiplicativeUtility ℓ) := by
  rw [nashProduct_zero_multiplicativeUtility]
  exact inv_pos.mpr (multiplicativeTotalLoss_pos hℓ)

/-- Ranking reversal: for positive loss vectors `ℓ₁, ℓ₂`, lower multiplicative total loss is
equivalent to a strictly larger Nash bargaining product at status quo `0`. -/
theorem multiplicativeTotalLoss_lt_iff_nashProduct {n : ℕ} {ℓ₁ ℓ₂ : Fin n → ℝ}
    (h₁ : ∀ i, 0 < ℓ₁ i) (h₂ : ∀ i, 0 < ℓ₂ i) :
    multiplicativeTotalLoss ℓ₁ < multiplicativeTotalLoss ℓ₂ ↔
      GameTheory.nashProduct 0 (multiplicativeUtility ℓ₂) <
        GameTheory.nashProduct 0 (multiplicativeUtility ℓ₁) := by
  rw [nashProduct_zero_multiplicativeUtility, nashProduct_zero_multiplicativeUtility]
  exact (inv_lt_inv₀ (multiplicativeTotalLoss_pos h₂) (multiplicativeTotalLoss_pos h₁)).symm

/-- Weak ranking reversal between `multiplicativeTotalLoss` and `GameTheory.nashProduct 0`. -/
theorem multiplicativeTotalLoss_le_iff_nashProduct {n : ℕ} {ℓ₁ ℓ₂ : Fin n → ℝ}
    (h₁ : ∀ i, 0 < ℓ₁ i) (h₂ : ∀ i, 0 < ℓ₂ i) :
    multiplicativeTotalLoss ℓ₁ ≤ multiplicativeTotalLoss ℓ₂ ↔
      GameTheory.nashProduct 0 (multiplicativeUtility ℓ₂) ≤
        GameTheory.nashProduct 0 (multiplicativeUtility ℓ₁) := by
  rw [nashProduct_zero_multiplicativeUtility, nashProduct_zero_multiplicativeUtility]
  exact (inv_le_inv₀ (multiplicativeTotalLoss_pos h₂) (multiplicativeTotalLoss_pos h₁)).symm

/-- Minimizing `multiplicativeTotalLoss` over a feasible set `F` of positive individual loss
vectors is equivalent to `multiplicativeUtility ℓ` being a Nash bargaining solution of
`(multiplicativeUtility '' F, 0)`. -/
theorem isMin_multiplicativeTotalLoss_iff_isNashBargainingSol {n : ℕ} {F : Set (Fin n → ℝ)}
    (hF : ∀ ℓ' ∈ F, ∀ i, 0 < ℓ' i) {ℓ : Fin n → ℝ} (hℓ : ℓ ∈ F) :
    (∀ ℓ' ∈ F, multiplicativeTotalLoss ℓ ≤ multiplicativeTotalLoss ℓ') ↔
      GameTheory.IsNashBargainingSol (multiplicativeUtility '' F) 0 (multiplicativeUtility ℓ) := by
  rw [GameTheory.isNashBargainingSol_iff]
  constructor
  · intro hmin
    refine ⟨⟨⟨ℓ, hℓ, rfl⟩, fun i ↦ (multiplicativeUtility_pos (hF ℓ hℓ) i).le⟩, ?_⟩
    rintro _ ⟨⟨ℓ', hℓ', rfl⟩, _⟩
    exact (multiplicativeTotalLoss_le_iff_nashProduct (hF ℓ hℓ) (hF ℓ' hℓ')).mp (hmin ℓ' hℓ')
  · intro hNBS ℓ' hℓ'
    have hmem : multiplicativeUtility ℓ' ∈
        GameTheory.individuallyRationalSet (multiplicativeUtility '' F) 0 :=
      ⟨⟨ℓ', hℓ', rfl⟩, fun i ↦ (multiplicativeUtility_pos (hF ℓ' hℓ') i).le⟩
    exact (multiplicativeTotalLoss_le_iff_nashProduct (hF ℓ hℓ) (hF ℓ' hℓ')).mpr (hNBS.2 _ hmem)

/-- Permutation invariance of the multiplicative-utility Nash product via
`GameTheory.nashProduct_comp_perm`. -/
theorem nashProduct_zero_multiplicativeUtility_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ℓ : Fin n → ℝ) :
    GameTheory.nashProduct 0 (multiplicativeUtility (ℓ ∘ σ)) =
      GameTheory.nashProduct 0 (multiplicativeUtility ℓ) := by
  have hcomp : multiplicativeUtility (ℓ ∘ σ) = multiplicativeUtility ℓ ∘ σ := rfl
  have hzero : (0 : Fin n → ℝ) ∘ σ = 0 := rfl
  rw [hcomp, ← hzero]
  exact GameTheory.nashProduct_comp_perm σ 0 (multiplicativeUtility ℓ)

/-- Footnote 7 (positive coordinatewise rescaling invariance of `ℒ_M`): multiplying each unit's
loss by a positive constant `scale i > 0` scales `ℒ_M` by `∏ i, scale i > 0` and leaves all
rankings generated by `ℒ_M` unchanged. -/
theorem multiplicativeTotalLoss_mul_scale_eq {n : ℕ} (scale ℓ : Fin n → ℝ) :
    multiplicativeTotalLoss (fun i ↦ scale i * ℓ i) =
      (∏ i : Fin n, scale i) * multiplicativeTotalLoss ℓ := by
  simp only [multiplicativeTotalLoss_apply, Finset.prod_mul_distrib]

/-- Footnote 7 (strict ranking invariance of `ℒ_M` under positive coordinatewise rescaling). -/
theorem multiplicativeTotalLoss_mul_scale_lt_iff {n : ℕ} {scale : Fin n → ℝ}
    (hscale : ∀ i, 0 < scale i) (ℓ₁ ℓ₂ : Fin n → ℝ) :
    multiplicativeTotalLoss (fun i ↦ scale i * ℓ₁ i) <
        multiplicativeTotalLoss (fun i ↦ scale i * ℓ₂ i) ↔
      multiplicativeTotalLoss ℓ₁ < multiplicativeTotalLoss ℓ₂ := by
  rw [multiplicativeTotalLoss_mul_scale_eq, multiplicativeTotalLoss_mul_scale_eq]
  exact mul_lt_mul_iff_right₀ (Finset.prod_pos fun i _ ↦ hscale i)

/-- Footnote 7 (Nash bargaining scale invariance under positive coordinatewise rescaling of
losses): rescaling `ℓ i ↦ scale i * ℓ i` corresponds to
`GameTheory.posAffine (fun i ↦ (scale i)⁻¹) 0` on multiplicative utilities and preserves Nash
bargaining solutions. -/
theorem isNashBargainingSol_multiplicativeUtility_mul_scale_iff {n : ℕ} {F : Set (Fin n → ℝ)}
    {scale : Fin n → ℝ} (hscale : ∀ i, 0 < scale i) (ℓ : Fin n → ℝ) :
    GameTheory.IsNashBargainingSol
        (multiplicativeUtility '' ((fun ℓ' i ↦ scale i * ℓ' i) '' F)) 0
        (multiplicativeUtility (fun i ↦ scale i * ℓ i)) ↔
      GameTheory.IsNashBargainingSol (multiplicativeUtility '' F) 0 (multiplicativeUtility ℓ) := by
  let α : Fin n → ℝ := fun i ↦ (scale i)⁻¹
  have hα : ∀ i, 0 < α i := fun i ↦ inv_pos.mpr (hscale i)
  have hpt : ∀ ℓ' : Fin n → ℝ,
      multiplicativeUtility (fun i ↦ scale i * ℓ' i) =
        GameTheory.posAffine α 0 (multiplicativeUtility ℓ') := by
    intro ℓ'
    ext i
    simp only [multiplicativeUtility_apply, GameTheory.posAffine_apply, α, Pi.zero_apply, add_zero]
    rw [mul_inv, mul_comm]
  have himg : multiplicativeUtility '' ((fun ℓ' i ↦ scale i * ℓ' i) '' F) =
      GameTheory.posAffine α 0 '' (multiplicativeUtility '' F) := by
    ext u
    constructor
    · rintro ⟨_, ⟨ℓ', hℓ', rfl⟩, rfl⟩
      exact ⟨multiplicativeUtility ℓ', ⟨ℓ', hℓ', rfl⟩, (hpt ℓ').symm⟩
    · rintro ⟨_, ⟨ℓ', hℓ', rfl⟩, rfl⟩
      exact ⟨fun i ↦ scale i * ℓ' i, ⟨ℓ', hℓ', rfl⟩, hpt ℓ'⟩
  have hzero : GameTheory.posAffine α 0 (0 : Fin n → ℝ) = 0 := by
    ext i
    simp [GameTheory.posAffine_apply]
  have hiff := GameTheory.isNashBargainingSol_posAffine_iff
    (S := multiplicativeUtility '' F) (d := 0) (x := multiplicativeUtility ℓ) (β := 0) hα
  simpa only [himg, hpt ℓ, hzero] using hiff

/-- Footnote 7 (counterexample for `ℒ_A`): when `2 ≤ n`, positive coordinatewise rescaling of
individual losses can reverse the strict ranking of `arithmeticTotalLoss`. -/
theorem exists_arithmeticTotalLoss_ranking_reversal_of_pos_scale {n : ℕ} (hn : 2 ≤ n) :
    ∃ (scale ℓ₁ ℓ₂ : Fin n → ℝ),
      (∀ i, 0 < scale i) ∧
      (∀ i, 0 < ℓ₁ i) ∧
      (∀ i, 0 < ℓ₂ i) ∧
      arithmeticTotalLoss ℓ₁ < arithmeticTotalLoss ℓ₂ ∧
      arithmeticTotalLoss (fun i ↦ scale i * ℓ₂ i) <
        arithmeticTotalLoss (fun i ↦ scale i * ℓ₁ i) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let scale : Fin n → ℝ := fun i ↦ if i = i₀ then 10 else 1
  let ℓ₁ : Fin n → ℝ := fun i ↦ if i = i₀ then 2 else 1
  let ℓ₂ : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else if i = i₁ then 3 else 1
  refine ⟨scale, ℓ₁, ℓ₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [scale]
    split_ifs <;> norm_num
  · intro i
    dsimp [ℓ₁]
    split_ifs <;> norm_num
  · intro i
    dsimp [ℓ₂]
    split_ifs <;> norm_num
  · have hdiff : arithmeticTotalLoss ℓ₂ - arithmeticTotalLoss ℓ₁ = 1 := by
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
      rw [arithmeticTotalLoss_apply, arithmeticTotalLoss_apply, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem,
        Finset.sum_eq_zero]
      · simp [ℓ₁, ℓ₂, hne.symm]
        norm_num
      · intro j hj
        obtain ⟨hj1, hj0_mem⟩ := Finset.mem_erase.mp hj
        have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj0_mem).1
        simp [ℓ₁, ℓ₂, hj0, hj1]
    linarith
  · have hdiff :
        arithmeticTotalLoss (fun i ↦ scale i * ℓ₁ i) -
          arithmeticTotalLoss (fun i ↦ scale i * ℓ₂ i) = 8 := by
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
      rw [arithmeticTotalLoss_apply, arithmeticTotalLoss_apply, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hi₁_mem,
        Finset.sum_eq_zero]
      · simp [scale, ℓ₁, ℓ₂, hne.symm]
        norm_num
      · intro j hj
        obtain ⟨hj1, hj0_mem⟩ := Finset.mem_erase.mp hj
        have hj0 : j ≠ i₀ := (Finset.mem_erase.mp hj0_mem).1
        simp [scale, ℓ₁, ℓ₂, hj0, hj1]
    linarith

/-! ### Section 5: The Fundamental Order Isomorphism -/

/-- **Fundamental Order Isomorphism (base `b > 1`)**: the order isomorphism
`ℝ ≃o Set.Ioi (0 : ℝ)` given forward by `x ↦ b ^ x` and inverse by `y ↦ Real.logb b y.1`,
intertwining `(ℝ, +)` and `(Set.Ioi 0, *)` as ordered abelian groups. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalOrderIso (b : ℝ) (hb : 1 < b) : ℝ ≃o Set.Ioi (0 : ℝ) where
  toFun x := ⟨b ^ x, Real.rpow_pos_of_pos (zero_lt_one.trans hb) x⟩
  invFun y := Real.logb b y.1
  left_inv x := Real.logb_rpow (zero_lt_one.trans hb) hb.ne'
  right_inv y := Subtype.ext (Real.rpow_logb (zero_lt_one.trans hb) hb.ne' y.2)
  map_rel_iff' {x y} := by
    change b ^ x ≤ b ^ y ↔ x ≤ y
    exact Real.rpow_le_rpow_left_iff hb

theorem fundamentalOrderIso_def (b : ℝ) (hb : 1 < b) :
    fundamentalOrderIso b hb =
      { toFun := fun x ↦ ⟨b ^ x, Real.rpow_pos_of_pos (zero_lt_one.trans hb) x⟩
        invFun := fun y ↦ Real.logb b y.1
        left_inv := fun _ ↦ Real.logb_rpow (zero_lt_one.trans hb) hb.ne'
        right_inv := fun y ↦ Subtype.ext (Real.rpow_logb (zero_lt_one.trans hb) hb.ne' y.2)
        map_rel_iff' := Real.rpow_le_rpow_left_iff hb } := by
  rfl

@[simp]
theorem fundamentalOrderIso_apply (b : ℝ) (hb : 1 < b) (x : ℝ) :
    (fundamentalOrderIso b hb x : ℝ) = b ^ x := by
  rfl

@[simp]
theorem fundamentalOrderIso_symm_apply (b : ℝ) (hb : 1 < b) (y : Set.Ioi (0 : ℝ)) :
    (fundamentalOrderIso b hb).symm y = Real.logb b y.1 := by
  rfl

/-- Group-homomorphism property of `fundamentalOrderIso`: addition maps to multiplication. -/
theorem fundamentalOrderIso_add (b : ℝ) (hb : 1 < b) (x y : ℝ) :
    (fundamentalOrderIso b hb (x + y) : ℝ) =
      (fundamentalOrderIso b hb x : ℝ) * (fundamentalOrderIso b hb y : ℝ) := by
  simp only [fundamentalOrderIso_apply]
  exact Real.rpow_add (zero_lt_one.trans hb) x y

/-- Inverse group-homomorphism property: `Real.logb b` maps positive multiplication to addition. -/
theorem fundamentalOrderIso_symm_mul (b : ℝ) (hb : 1 < b) (x y : Set.Ioi (0 : ℝ)) :
    (fundamentalOrderIso b hb).symm ⟨x.1 * y.1, mul_pos x.2 y.2⟩ =
      (fundamentalOrderIso b hb).symm x + (fundamentalOrderIso b hb).symm y := by
  simp only [fundamentalOrderIso_symm_apply]
  exact Real.logb_mul x.2.ne' y.2.ne'

/-- **Section 5, Theorem 2 (Fundamental Isomorphism, logarithmic direction)**: for positive
individual losses `ℓ i > 0`, `log_b (ℒ_M(ℓ)) = ℒ_A(log_b ∘ ℓ)`. -/
theorem logb_multiplicativeTotalLoss {n : ℕ} (b : ℝ) {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) :
    Real.logb b (multiplicativeTotalLoss ℓ) =
      arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ i)) := by
  rw [multiplicativeTotalLoss_apply, arithmeticTotalLoss_apply]
  exact Real.logb_prod Finset.univ ℓ fun i _ ↦ (hℓ i).ne'

/-- **Section 5, Theorem 2 (Fundamental Isomorphism, exponential direction)**: for `b > 0`,
`b ^ (ℒ_A(u)) = ℒ_M(fun i ↦ b ^ (u i))`. -/
theorem rpow_arithmeticTotalLoss {n : ℕ} {b : ℝ} (hb : 0 < b) (u : Fin n → ℝ) :
    b ^ (arithmeticTotalLoss u) = multiplicativeTotalLoss (fun i ↦ b ^ (u i)) := by
  rw [arithmeticTotalLoss_apply, multiplicativeTotalLoss_apply]
  exact Real.rpow_sum_of_pos hb u Finset.univ

/-- **Section 5, Theorem 2 (Order Isomorphism between `ℒ_M` and `ℒ_A`)**: for any base `b > 1`
and positive loss vectors `ℓ₁, ℓ₂`, `ℒ_M(ℓ₁) < ℒ_M(ℓ₂) ↔ ℒ_A(log_b ∘ ℓ₁) < ℒ_A(log_b ∘ ℓ₂)`. -/
theorem multiplicativeTotalLoss_lt_iff_arithmeticTotalLoss_logb {n : ℕ} {b : ℝ} (hb : 1 < b)
    {ℓ₁ ℓ₂ : Fin n → ℝ} (h₁ : ∀ i, 0 < ℓ₁ i) (h₂ : ∀ i, 0 < ℓ₂ i) :
    multiplicativeTotalLoss ℓ₁ < multiplicativeTotalLoss ℓ₂ ↔
      arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ₁ i)) <
        arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ₂ i)) := by
  rw [← logb_multiplicativeTotalLoss b h₁, ← logb_multiplicativeTotalLoss b h₂,
    Real.logb_lt_logb_iff hb (multiplicativeTotalLoss_pos h₁) (multiplicativeTotalLoss_pos h₂)]

/-- Weak order isomorphism between `ℒ_M` and `ℒ_A` for any base `b > 1`. -/
theorem multiplicativeTotalLoss_le_iff_arithmeticTotalLoss_logb {n : ℕ} {b : ℝ} (hb : 1 < b)
    {ℓ₁ ℓ₂ : Fin n → ℝ} (h₁ : ∀ i, 0 < ℓ₁ i) (h₂ : ∀ i, 0 < ℓ₂ i) :
    multiplicativeTotalLoss ℓ₁ ≤ multiplicativeTotalLoss ℓ₂ ↔
      arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ₁ i)) ≤
        arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ₂ i)) := by
  rw [← logb_multiplicativeTotalLoss b h₁, ← logb_multiplicativeTotalLoss b h₂,
    Real.logb_le_logb hb (multiplicativeTotalLoss_pos h₁) (multiplicativeTotalLoss_pos h₂)]

/-- Section 5 (line 159): shifting `log_b (ℓ i)` by `k` makes it strictly positive if and only if
multiplying `ℓ i` by `b ^ k` makes it strictly greater than `1`. -/
theorem logb_add_pos_iff_one_lt_rpow_mul {b x : ℝ} (hb : 1 < b) (hx : 0 < x) (k : ℝ) :
    0 < Real.logb b x + k ↔ 1 < b ^ k * x := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hlog : Real.logb b (b ^ k * x) = Real.logb b x + k := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos hb0 k).ne' hx.ne',
      Real.logb_rpow hb0 hb.ne', add_comm]
  rw [← hlog, Real.logb_pos_iff hb (mul_pos (Real.rpow_pos_of_pos hb0 k) hx)]

/-- Section 5 (line 159): taking `log_b` of `ℒ_M` after multiplying each `ℓ i` by `b ^ k`
equals `ℒ_A` after adding `k` to each `log_b (ℓ i)`. -/
theorem logb_multiplicativeTotalLoss_rpow_mul {n : ℕ} {b : ℝ} (hb : 1 < b)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 < ℓ i) (k : ℝ) :
    Real.logb b (multiplicativeTotalLoss (fun i ↦ b ^ k * ℓ i)) =
      arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ i) + k) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [logb_multiplicativeTotalLoss b fun i ↦ mul_pos (Real.rpow_pos_of_pos hb0 k) (hℓ i),
    arithmeticTotalLoss_apply, arithmeticTotalLoss_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb_mul (Real.rpow_pos_of_pos hb0 k).ne' (hℓ i).ne',
    Real.logb_rpow hb0 hb.ne', add_comm]

/-- Section 5 (line 159): multiplying `ℓ i` by `b ^ k` in `ℒ_M` preserves the strict order of
multiplicative total losses. -/
theorem multiplicativeTotalLoss_rpow_mul_lt_iff {n : ℕ} {b : ℝ} (hb : 1 < b)
    (ℓ₁ ℓ₂ : Fin n → ℝ) (k : ℝ) :
    multiplicativeTotalLoss (fun i ↦ b ^ k * ℓ₁ i) <
        multiplicativeTotalLoss (fun i ↦ b ^ k * ℓ₂ i) ↔
      multiplicativeTotalLoss ℓ₁ < multiplicativeTotalLoss ℓ₂ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  exact multiplicativeTotalLoss_mul_scale_lt_iff
    (fun _ : Fin n ↦ Real.rpow_pos_of_pos hb0 k) ℓ₁ ℓ₂

/-- Section 5 (line 159): shifting `log_b (ℓ i)` by `k` in `ℒ_A` preserves the strict order of
total losses and agrees with scaling `ℓ i` by `b ^ k` in `ℒ_M`. -/
theorem arithmeticTotalLoss_logb_add_lt_iff {n : ℕ} {b : ℝ} (hb : 1 < b)
    {ℓ₁ ℓ₂ : Fin n → ℝ} (h₁ : ∀ i, 0 < ℓ₁ i) (h₂ : ∀ i, 0 < ℓ₂ i) (k : ℝ) :
    arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ₁ i) + k) <
        arithmeticTotalLoss (fun i ↦ Real.logb b (ℓ₂ i) + k) ↔
      multiplicativeTotalLoss ℓ₁ < multiplicativeTotalLoss ℓ₂ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  rw [← logb_multiplicativeTotalLoss_rpow_mul hb h₁ k,
    ← logb_multiplicativeTotalLoss_rpow_mul hb h₂ k,
    Real.logb_lt_logb_iff hb
      (multiplicativeTotalLoss_pos fun i ↦ mul_pos (Real.rpow_pos_of_pos hb0 k) (h₁ i))
      (multiplicativeTotalLoss_pos fun i ↦ mul_pos (Real.rpow_pos_of_pos hb0 k) (h₂ i)),
    multiplicativeTotalLoss_rpow_mul_lt_iff hb ℓ₁ ℓ₂ k]

/-! ### Section 5: GMAPE and Its Degeneracy -/

/-- Absolute percentage error (APE) for a single unit: `APE(P, A) = 100 * |P - A| / A`. -/
@[nolint defsWithUnderscore]
noncomputable def ape (P A : ℝ) : ℝ :=
  100 * |P - A| / A

theorem ape_def (P A : ℝ) :
    ape P A = 100 * |P - A| / A := by
  rfl

@[simp]
theorem ape_apply (P A : ℝ) :
    ape P A = 100 * |P - A| / A := by
  rfl

theorem ape_nonneg {P A : ℝ} (hA : 0 ≤ A) :
    0 ≤ ape P A := by
  rw [ape_apply]
  positivity

theorem ape_pos {P A : ℝ} (hA : 0 < A) (hPA : P ≠ A) :
    0 < ape P A := by
  rw [ape_apply]
  have habs : 0 < |P - A| := abs_pos.mpr (sub_ne_zero.mpr hPA)
  positivity

theorem ape_self (A : ℝ) :
    ape A A = 0 := by
  simp [ape_apply]

/-- When an actual value `A₀ ∈ D` is present, `ape` vanishes at `P = A₀` and therefore violates
Assumption 2 (`IsBoundedLossOn D (fun _ ↦ ape)`). -/
theorem not_isBoundedLossOn_ape {n : ℕ} (hn : 0 < n) {D : Set ℝ} {A₀ : ℝ} (hA₀ : A₀ ∈ D) :
    ¬ IsBoundedLossOn D (fun _ : Fin n ↦ ape) := by
  rw [isBoundedLossOn_def]
  intro hb
  have hpos := hb ⟨0, hn⟩ A₀ A₀ hA₀
  simp at hpos

/-- As `P → A` with `P ≠ A` (for `0 < A`) and base `b > 1`, `Real.logb b (ape P A)` diverges to
`Filter.atBot` (`-∞`). -/
theorem tendsto_logb_ape_nhdsNE {b A : ℝ} (hb : 1 < b) (hA : 0 < A) :
    Filter.Tendsto (fun P : ℝ ↦ Real.logb b (ape P A)) (nhdsWithin A {A}ᶜ) Filter.atBot := by
  have hcont : Filter.Tendsto (fun P : ℝ ↦ ape P A) (nhdsWithin A {A}ᶜ) (nhds 0) := by
    have h0 : ape A A = 0 := ape_self A
    rw [← h0]
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have hc : Continuous (fun P : ℝ ↦ 100 * |P - A| / A) := by fun_prop
    simpa only [ape_def] using hc.continuousAt.tendsto
  have hgt : Filter.Tendsto (fun P : ℝ ↦ ape P A) (nhdsWithin A {A}ᶜ) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (eventually_nhdsWithin_of_forall fun P hP ↦ ape_pos hA hP)
  exact (Real.tendsto_logb_nhdsGT_zero hb).comp hgt

/-- Geometric mean absolute percentage error (GMAPE) for `n > 0` units (Swanson, Tayman and
Barr, 2000): `GMAPE(P, A) = (∏ i, ape (P i) (A i)) ^ (1 / n)`. -/
@[nolint defsWithUnderscore]
noncomputable def gmape {n : ℕ} (_hn : 0 < n) (P A : Fin n → ℝ) : ℝ :=
  (∏ i : Fin n, ape (P i) (A i)) ^ ((n : ℝ)⁻¹)

theorem gmape_def {n : ℕ} (hn : 0 < n) (P A : Fin n → ℝ) :
    gmape hn P A = (∏ i : Fin n, ape (P i) (A i)) ^ ((n : ℝ)⁻¹) := by
  rfl

@[simp]
theorem gmape_apply {n : ℕ} (hn : 0 < n) (P A : Fin n → ℝ) :
    gmape hn P A = (∏ i : Fin n, ape (P i) (A i)) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- `GMAPE(P, A) = (ℒ_M(fun i ↦ ape (P i) (A i))) ^ (1 / n)`. -/
theorem gmape_eq_rpow_multiplicativeTotalLoss {n : ℕ} (hn : 0 < n) (P A : Fin n → ℝ) :
    gmape hn P A =
      (multiplicativeTotalLoss (fun i ↦ ape (P i) (A i))) ^ ((n : ℝ)⁻¹) := by
  rw [gmape_apply, multiplicativeTotalLoss_apply]

/-- Factored form `GMAPE(P, A) = 100 * (∏ i, |P i - A i| / A i) ^ (1 / n)` for `0 < n` and
nonnegative `|P i - A i| / A i`. -/
theorem gmape_eq_hundred_mul {n : ℕ} (hn : 0 < n) {P A : Fin n → ℝ} (hA : ∀ i, 0 ≤ A i) :
    gmape hn P A = 100 * (∏ i : Fin n, |P i - A i| / A i) ^ ((n : ℝ)⁻¹) := by
  rw [gmape_apply]
  have hprod : ∏ i : Fin n, ape (P i) (A i) =
      (100 : ℝ) ^ n * ∏ i : Fin n, |P i - A i| / A i := by
    simp only [ape_apply, mul_div_assoc, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hnonneg : 0 ≤ ∏ i : Fin n, |P i - A i| / A i :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (hA i)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [hprod, Real.mul_rpow (by positivity) hnonneg, ← Real.rpow_natCast (100 : ℝ) n,
    ← Real.rpow_mul (by norm_num), mul_inv_cancel₀ hn0, Real.rpow_one]

/-- Strict positivity of `gmape` when every unit has `0 < A i` and an imperfect prediction
`P i ≠ A i`. -/
theorem gmape_pos {n : ℕ} (hn : 0 < n) {P A : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hPA : ∀ i, P i ≠ A i) :
    0 < gmape hn P A := by
  rw [gmape_apply]
  exact Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ ape_pos (hA i) (hPA i)) _

/-- Logarithmic isomorphism for GMAPE: when `0 < A i` and `P i ≠ A i` for all `i`,
`log_b (GMAPE(P, A)) = ℒ_A(fun i ↦ log_b (ape (P i) (A i))) / n`. -/
theorem logb_gmape {n : ℕ} (hn : 0 < n) (b : ℝ) {P A : Fin n → ℝ}
    (hA : ∀ i, 0 < A i) (hPA : ∀ i, P i ≠ A i) :
    Real.logb b (gmape hn P A) =
      arithmeticTotalLoss (fun i ↦ Real.logb b (ape (P i) (A i))) / n := by
  rw [gmape_eq_rpow_multiplicativeTotalLoss,
    Real.logb_rpow_eq_mul_logb_of_pos
      (multiplicativeTotalLoss_pos fun i ↦ ape_pos (hA i) (hPA i)),
    logb_multiplicativeTotalLoss b fun i ↦ ape_pos (hA i) (hPA i),
    inv_mul_eq_div]

/-- Order isomorphism between `gmape` and `ℒ_A(log_b ∘ ape)` for `b > 1` on positive-error
predictions. -/
theorem gmape_lt_iff_arithmeticTotalLoss_lt {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 1 < b)
    {P₁ A₁ P₂ A₂ : Fin n → ℝ}
    (hA₁ : ∀ i, 0 < A₁ i) (hPA₁ : ∀ i, P₁ i ≠ A₁ i)
    (hA₂ : ∀ i, 0 < A₂ i) (hPA₂ : ∀ i, P₂ i ≠ A₂ i) :
    gmape hn P₁ A₁ < gmape hn P₂ A₂ ↔
      arithmeticTotalLoss (fun i ↦ Real.logb b (ape (P₁ i) (A₁ i))) <
        arithmeticTotalLoss (fun i ↦ Real.logb b (ape (P₂ i) (A₂ i))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← Real.logb_lt_logb_iff hb (gmape_pos hn hA₁ hPA₁) (gmape_pos hn hA₂ hPA₂),
    logb_gmape hn b hA₁ hPA₁, logb_gmape hn b hA₂ hPA₂,
    div_lt_div_iff_of_pos_right hn_pos]

/-- **GMAPE Degeneracy**: if even a single unit `i₀` has a perfect prediction `P i₀ = A i₀`,
then `gmape hn P A = 0` regardless of the errors on all other units. -/
theorem gmape_eq_zero_of_eq {n : ℕ} (hn : 0 < n) {P A : Fin n → ℝ}
    {i₀ : Fin n} (h0 : P i₀ = A i₀) :
    gmape hn P A = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [gmape_apply,
    Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [h0, ape_self]),
    Real.zero_rpow (inv_ne_zero hn0)]

/-- **GMAPE Degeneracy Witness**: for `2 ≤ n` and any error threshold `M : ℝ`, there exist
positive actual values `A` and predictions `P` with one exact match `P i₀ = A i₀` and another
unit having `ape (P j₀) (A j₀) ≥ M`, yet `gmape hn P A = 0`. -/
theorem exists_gmape_eq_zero_with_large_ape {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    ∃ (P A : Fin n → ℝ) (i₀ j₀ : Fin n),
      (∀ i, 0 < A i) ∧
      i₀ ≠ j₀ ∧
      P i₀ = A i₀ ∧
      M ≤ ape (P j₀) (A j₀) ∧
      gmape (Nat.zero_lt_of_lt hn) P A = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ j₀ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let A : Fin n → ℝ := fun _ ↦ 1
  let P : Fin n → ℝ := fun i ↦ if i = i₀ then 1 else max 1 (1 + M)
  have hPi₀ : P i₀ = A i₀ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  refine ⟨P, A, i₀, j₀, fun _ ↦ zero_lt_one, hne, hPi₀, ?_, ?_⟩
  · have hP : P j₀ = max 1 (1 + M) := ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
    have hge : 1 ≤ max 1 (1 + M) := le_max_left 1 (1 + M)
    have hM : 1 + M ≤ max 1 (1 + M) := le_max_right 1 (1 + M)
    rw [ape_apply, hP]
    simp only [A, div_one]
    rw [abs_of_nonneg (by linarith)]
    linarith
  · exact gmape_eq_zero_of_eq (Nat.zero_lt_of_lt hn) hPi₀

end Papers.arxiv_2507_15136
