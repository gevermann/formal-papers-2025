module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.Convex.HalfLineConjugate
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Convex.Conjugate

import PaperLib.Analysis.Convex.ConjugateSmoothness
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Jump Cost Conjugate `H`, Coupling Functional `F`, and Dual Optimizer `v[λ]`

Formalization of the convex-analytic conjugate infrastructure for the mean-field PDMP control
problem in `main.tex`:

1. **Jump cost `L`, Hamiltonian `H = L⋆`, and optimal jump rate `H'`** under repaired
   assumption `(A4)` (`\eqref{e:Hconj}`, lines 233–248).
2. **Aggregate coupling functional `F`, conjugate `F⋆`, and dual optimal consumption `v[λ]`**
   under repaired assumption `(A2)` (lines 229, 258, and `\eqref{e:vmin}` at lines 288–291).

## Main declarations

- **Jump cost and Hamiltonian**: `MeanFieldPDMP.IsJumpCost`, `MeanFieldPDMP.jumpCostExt`,
  `MeanFieldPDMP.jumpHamiltonian`, `MeanFieldPDMP.jumpOptRate`,
  `MeanFieldPDMP.isHalfLineCoerciveLatency_deriv_of_isJumpCost`,
  `MeanFieldPDMP.jumpCostExt_eq_halfLineAntiderivExt`,
  `MeanFieldPDMP.jumpHamiltonian_eq_halfLineAntiderivConj`,
  `MeanFieldPDMP.jumpHamiltonian_nonneg`, `MeanFieldPDMP.jumpHamiltonian_of_le`,
  `MeanFieldPDMP.monotone_jumpHamiltonian`, `MeanFieldPDMP.convexOn_jumpHamiltonian`,
  `MeanFieldPDMP.hasDerivAt_jumpHamiltonian`, `MeanFieldPDMP.jumpOptRate_nonneg`,
  `MeanFieldPDMP.jumpOptRate_of_le`, `MeanFieldPDMP.monotone_jumpOptRate`,
  `MeanFieldPDMP.lipschitz_jumpOptRate`, `MeanFieldPDMP.jumpHamiltonian_eq_mul_sub`,
  `MeanFieldPDMP.jumpCost_sub_mul_add_jumpHamiltonian_ge`,
  `MeanFieldPDMP.jumpCost_sub_mul_eq_neg_jumpHamiltonian_iff`,
  `MeanFieldPDMP.jumpOptRate_le_of_le`, `MeanFieldPDMP.isJumpCost_half_sq`.
- **Coupling cost and dual optimizer**: `MeanFieldPDMP.IsCouplingCost`, `MeanFieldPDMP.aggCost`,
  `MeanFieldPDMP.aggGrad`, `MeanFieldPDMP.integrable_aggCost`, `MeanFieldPDMP.aggGrad_ae_eq`,
  `MeanFieldPDMP.strongConvexOn_aggCost`, `MeanFieldPDMP.hasLipschitzGrad_aggCost`,
  `MeanFieldPDMP.aggCostConj`, `MeanFieldPDMP.dualOptConsumption`,
  `MeanFieldPDMP.dualOptConsumption_ae_deriv_eq`, `MeanFieldPDMP.aggGrad_dualOptConsumption`,
  `MeanFieldPDMP.isMinOn_aggCost_sub_inner_dualOptConsumption`,
  `MeanFieldPDMP.eq_dualOptConsumption_of_isMinOn`,
  `MeanFieldPDMP.fenchelConjugate_aggCost_ne_top`, `MeanFieldPDMP.aggCostConj_eq`,
  `MeanFieldPDMP.strongConvexOn_aggCostConj`, `MeanFieldPDMP.strongConcaveOn_neg_aggCostConj`,
  `MeanFieldPDMP.lipschitz_dualOptConsumption`, `MeanFieldPDMP.hasFDerivAt_aggCostConj`,
  `MeanFieldPDMP.hasLipschitzGrad_aggCostConj`, `MeanFieldPDMP.isCouplingCost_quad_tracking`.

## Source correspondence

- `main.tex`:
  - `(A4)` and `\eqref{e:Hconj}` (lines 233–248): `IsJumpCost`, `jumpCostExt`,
    `jumpHamiltonian`, `jumpOptRate`, and conjugate/Lipschitz/attainment theorems.
  - `(A2)`, `F`, and `\eqref{e:vmin}` (lines 229, 258, 288–291): `IsCouplingCost`, `aggCost`,
    `aggGrad`, `aggCostConj`, `dualOptConsumption`, and conjugate strong-convexity / smoothness
    theorems.
  - Use-case witnesses (Section 5, lines 348–354): `isJumpCost_half_sq` (`l y = y ^ 2 / 2`) and
    `isCouplingCost_quad_tracking` (`f t e = κ * (e - r t) ^ 2`).

## Formalization Notes

- Assumption `(A4)` (line 242) defines `L 0 = 0` separately from `L x = l x` (`x > 0`) while
  requiring `l ∈ C¹(ℝ₊, ℝ₊)` without explicitly stating `l 0 = 0`; `IsJumpCost` enforces
  `l 0 = 0` so that `L` agrees with the indicator extension of `∫ z in 0..y, deriv l z` and
  `H' = max 0 ((deriv l)⁻¹)` holds globally.
- Assumption `(A2)` (line 229) states that `f` is strictly convex and twice differentiable with
  uniformly Lipschitz gradient, which leaves open degenerate zero-curvature examples (like
  `e ↦ √(1 + e²)`) where `F` fails coercivity and `v[λ]` need not exist in `L²(0, T)`.
  `IsCouplingCost` repairs `(A2)` by requiring uniform `μ_f`-strong convexity (`0 < μ_f`) and
  `IntegrableOn (fun t ↦ f t 0) (Set.Icc 0 T) volume` together with
  `MemLp (fun t ↦ deriv (f t) 0) 2 (volume.restrict (Set.Icc 0 T))`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### Repaired Assumption (A4), Jump Cost `L`, Hamiltonian `H`, and Optimal Jump Rate `H'` -/

section JumpCost

/-- Repaired Assumption `(A4)` for a jump cost generator `l : ℝ → ℝ` with strong convexity
parameter `μ_l > 0` and quadratic growth constant `C_l ≥ 0`. -/
def IsJumpCost (μ_l C_l : ℝ) (l : ℝ → ℝ) : Prop :=
  0 < μ_l ∧ 0 ≤ C_l ∧ l 0 = 0 ∧ ContinuousOn (deriv l) (Ici 0) ∧
    (∀ y ≥ 0, HasDerivWithinAt l (deriv l y) (Ici 0) y) ∧ 0 ≤ deriv l 0 ∧
    StrictMonoOn l (Ici 0) ∧ StrongConvexOn (Ici 0) μ_l l ∧
    ∀ y ≥ 0, l y ≤ C_l * (1 + y ^ 2)

/-- Defining formula for `IsJumpCost`. -/
theorem isJumpCost_def (μ_l C_l : ℝ) (l : ℝ → ℝ) :
    IsJumpCost μ_l C_l l ↔
      0 < μ_l ∧ 0 ≤ C_l ∧ l 0 = 0 ∧ ContinuousOn (deriv l) (Ici 0) ∧
        (∀ y ≥ 0, HasDerivWithinAt l (deriv l y) (Ici 0) y) ∧ 0 ≤ deriv l 0 ∧
        StrictMonoOn l (Ici 0) ∧ StrongConvexOn (Ici 0) μ_l l ∧
        ∀ y ≥ 0, l y ≤ C_l * (1 + y ^ 2) := Iff.rfl

@[simp, grind =]
theorem isJumpCost_iff {μ_l C_l : ℝ} {l : ℝ → ℝ} :
    IsJumpCost μ_l C_l l ↔
      0 < μ_l ∧ 0 ≤ C_l ∧ l 0 = 0 ∧ ContinuousOn (deriv l) (Ici 0) ∧
        (∀ y ≥ 0, HasDerivWithinAt l (deriv l y) (Ici 0) y) ∧ 0 ≤ deriv l 0 ∧
        StrictMonoOn l (Ici 0) ∧ StrongConvexOn (Ici 0) μ_l l ∧
        ∀ y ≥ 0, l y ≤ C_l * (1 + y ^ 2) := Iff.rfl

namespace IsJumpCost

variable {μ_l C_l : ℝ} {l : ℝ → ℝ}

/-- Strict positivity of the strong-convexity constant `μ_l`. -/
theorem pos_mu (hl : IsJumpCost μ_l C_l l) : 0 < μ_l := hl.1

/-- Nonnegativity of the quadratic growth constant `C_l`. -/
theorem nonneg_C (hl : IsJumpCost μ_l C_l l) : 0 ≤ C_l := hl.2.1

/-- Normalization `l 0 = 0`. -/
theorem apply_zero (hl : IsJumpCost μ_l C_l l) : l 0 = 0 := hl.2.2.1

/-- Continuity of `deriv l` on `[0, ∞)`. -/
theorem continuousOn_deriv (hl : IsJumpCost μ_l C_l l) : ContinuousOn (deriv l) (Ici 0) :=
  hl.2.2.2.1

/-- Right/half-line differentiability of `l` with derivative `deriv l` on `[0, ∞)`. -/
theorem hasDerivWithinAt (hl : IsJumpCost μ_l C_l l) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt l (deriv l y) (Ici 0) y := hl.2.2.2.2.1 y hy

/-- Nonnegativity of `deriv l 0`. -/
theorem deriv_zero_nonneg (hl : IsJumpCost μ_l C_l l) : 0 ≤ deriv l 0 := hl.2.2.2.2.2.1

/-- Strict monotonicity of `l` on `[0, ∞)`. -/
theorem strictMonoOn (hl : IsJumpCost μ_l C_l l) : StrictMonoOn l (Ici 0) := hl.2.2.2.2.2.2.1

/-- `μ_l`-strong convexity of `l` on `[0, ∞)`. -/
theorem strongConvexOn (hl : IsJumpCost μ_l C_l l) : StrongConvexOn (Ici 0) μ_l l :=
  hl.2.2.2.2.2.2.2.1

/-- Quadratic upper growth bound for `l` on `[0, ∞)`. -/
theorem apply_le (hl : IsJumpCost μ_l C_l l) {y : ℝ} (hy : 0 ≤ y) :
    l y ≤ C_l * (1 + y ^ 2) := hl.2.2.2.2.2.2.2.2 y hy

end IsJumpCost

/-- Extended-real jump cost `L : ℝ → EReal` equal to `l y` for `y > 0`, `0` at `y = 0`, and `⊤`
for `y < 0`. -/
def jumpCostExt (l : ℝ → ℝ) (y : ℝ) : EReal :=
  if 0 < y then (l y : EReal) else if y = 0 then 0 else ⊤

/-- Defining formula for `jumpCostExt`. -/
theorem jumpCostExt_def (l : ℝ → ℝ) (y : ℝ) :
    jumpCostExt l y = if 0 < y then (l y : EReal) else if y = 0 then 0 else ⊤ := rfl

@[simp, grind =]
theorem jumpCostExt_of_pos (l : ℝ → ℝ) {y : ℝ} (hy : 0 < y) :
    jumpCostExt l y = (l y : EReal) := by
  simp [jumpCostExt, hy]

@[simp, grind =]
theorem jumpCostExt_zero (l : ℝ → ℝ) : jumpCostExt l 0 = 0 := by
  simp [jumpCostExt]

@[simp, grind =]
theorem jumpCostExt_of_neg (l : ℝ → ℝ) {y : ℝ} (hy : y < 0) : jumpCostExt l y = ⊤ := by
  simp [jumpCostExt, not_lt.mpr hy.le, hy.ne]

/-- Jump Hamiltonian `H(x) = L⋆(x) = sup_y (x y - L(y))` in real coordinates. -/
noncomputable def jumpHamiltonian (l : ℝ → ℝ) (x : ℝ) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x).toReal

/-- Defining formula for `jumpHamiltonian`. -/
theorem jumpHamiltonian_def (l : ℝ → ℝ) (x : ℝ) :
    jumpHamiltonian l x =
      (TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x).toReal := rfl

/-- Optimal jump rate `H'(x) = (deriv l)⁻¹(max x (deriv l 0))` clamped to `[0, ∞)`. -/
noncomputable def jumpOptRate (l : ℝ → ℝ) (x : ℝ) : ℝ :=
  TauCeti.halfLineLatencyInv (deriv l) x

/-- Defining formula for `jumpOptRate`. -/
theorem jumpOptRate_def (l : ℝ → ℝ) (x : ℝ) :
    jumpOptRate l x = TauCeti.halfLineLatencyInv (deriv l) x := rfl

private lemma continuousOn_of_isJumpCost {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l) :
    ContinuousOn l (Ici 0) :=
  fun _ hy ↦ (hl.hasDerivWithinAt hy).continuousWithinAt

private lemma strong_mono_deriv_of_isJumpCost {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) (hle : y₁ ≤ y₂) :
    μ_l * (y₂ - y₁) ≤ deriv l y₂ - deriv l y₁ := by
  have h₁ := hl.strongConvexOn.add_add_le_of_hasFDerivWithinAt (mem_Ici.mpr hy₁)
    (mem_Ici.mpr hy₂) ((hl.hasDerivWithinAt hy₁).hasFDerivWithinAt)
  have h₂ := hl.strongConvexOn.add_add_le_of_hasFDerivWithinAt (mem_Ici.mpr hy₂)
    (mem_Ici.mpr hy₁) ((hl.hasDerivWithinAt hy₂).hasFDerivWithinAt)
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    at h₁ h₂
  have hadd : μ_l * (y₂ - y₁) ^ 2 ≤ (deriv l y₂ - deriv l y₁) * (y₂ - y₁) := by
    nlinarith
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hadd) (sub_pos.mpr hlt)

/-- Under `IsJumpCost`, `deriv l` is a coercive half-line latency. -/
theorem isHalfLineCoerciveLatency_deriv_of_isJumpCost {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) : TauCeti.IsHalfLineCoerciveLatency (deriv l) := by
  refine ⟨hl.continuousOn_deriv, fun y₁ hy₁ y₂ hy₂ hlt ↦ ?_, ?_⟩
  · have hsm := strong_mono_deriv_of_isJumpCost hl hy₁ hy₂ hlt.le
    have hpos : 0 < μ_l * (y₂ - y₁) := mul_pos hl.pos_mu (sub_pos.mpr hlt)
    linarith
  · rw [tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 ((b - deriv l 0) / μ_l), fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hy
    have hsm := strong_mono_deriv_of_isJumpCost hl le_rfl hy0 hy0
    have hy1 : (b - deriv l 0) / μ_l ≤ y := le_trans (le_max_right _ _) hy
    have hmul : b - deriv l 0 ≤ μ_l * y := by
      simpa [mul_comm] using (div_le_iff₀ hl.pos_mu).mp hy1
    linarith

/-- Under `IsJumpCost`, `l y` agrees with the half-line antiderivative of `deriv l` on `[0, ∞)`.
-/
theorem apply_eq_halfLineAntideriv_of_isJumpCost {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) {y : ℝ} (hy : 0 ≤ y) :
    l y = TauCeti.halfLineAntideriv (deriv l) y := by
  rw [TauCeti.halfLineAntideriv_def]
  have hcont : ContinuousOn l (Icc 0 y) :=
    (continuousOn_of_isJumpCost hl).mono Icc_subset_Ici_self
  have hderiv : ∀ x ∈ Ioo 0 y, HasDerivAt l (deriv l x) x := fun x hx ↦ by
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨Ioi 0, Ioi_subset_Ici_self, isOpen_Ioi, hx.1⟩
    exact (hl.hasDerivWithinAt hx.1.le).hasDerivAt hnhds
  have hint : IntervalIntegrable (deriv l) volume 0 y :=
    ((hl.continuousOn_deriv).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hy
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy hcont hderiv hint
  rw [hl.apply_zero, sub_zero] at hftc
  exact hftc.symm

/-- Exact agreement `jumpCostExt l = TauCeti.halfLineAntiderivExt (deriv l)` under `IsJumpCost`.
-/
theorem jumpCostExt_eq_halfLineAntiderivExt {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) :
    jumpCostExt l = TauCeti.halfLineAntiderivExt (deriv l) := by
  ext y
  rcases lt_trichotomy y 0 with hneg | rfl | hpos
  · rw [jumpCostExt_of_neg l hneg, TauCeti.halfLineAntiderivExt_of_neg _ hneg]
  · rw [jumpCostExt_zero, TauCeti.halfLineAntiderivExt_zero]
  · rw [jumpCostExt_of_pos l hpos, TauCeti.halfLineAntiderivExt_of_nonneg _ hpos.le,
      apply_eq_halfLineAntideriv_of_isJumpCost hl hpos.le]

/-- `fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x` never equals `⊤` under `IsJumpCost`. -/
theorem fenchelConjugate_jumpCostExt_ne_top {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) (x : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x ≠ ⊤ := by
  rw [jumpCostExt_eq_halfLineAntiderivExt hl,
    TauCeti.fenchelConjugate_halfLineAntiderivExt_ne_top_iff,
    TauCeti.halfLineAntiderivConjDom_eq_univ (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl)]
  exact mem_univ x

/-- `fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x` never equals `⊥` under `IsJumpCost`. -/
theorem fenchelConjugate_jumpCostExt_ne_bot {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) (x : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x ≠ ⊥ := by
  rw [jumpCostExt_eq_halfLineAntiderivExt hl]
  exact TauCeti.fenchelConjugate_halfLineAntiderivExt_ne_bot _ x

/-- Bridge `jumpHamiltonian l x = TauCeti.halfLineAntiderivConj (deriv l) x` under `IsJumpCost`.
-/
theorem jumpHamiltonian_eq_halfLineAntiderivConj {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) (x : ℝ) :
    jumpHamiltonian l x = TauCeti.halfLineAntiderivConj (deriv l) x := by
  have hcoe : (TauCeti.halfLineAntiderivConj (deriv l) x : EReal) =
      TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x := by
    rw [jumpCostExt_eq_halfLineAntiderivExt hl]
    refine TauCeti.coe_halfLineAntiderivConj_eq_fenchelConjugate ?_
    rw [TauCeti.halfLineAntiderivConjDom_eq_univ (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl)]
    exact mem_univ x
  rw [jumpHamiltonian_def, ← hcoe, EReal.toReal_coe]

/-- The jump Hamiltonian `H x` is always nonnegative under `IsJumpCost`. -/
theorem jumpHamiltonian_nonneg {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l)
    (x : ℝ) : 0 ≤ jumpHamiltonian l x := by
  rw [jumpHamiltonian_eq_halfLineAntiderivConj hl]
  refine TauCeti.halfLineAntiderivConj_nonneg ?_
  rw [TauCeti.halfLineAntiderivConjDom_eq_univ (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl)]
  exact mem_univ x

/-- For `x ≤ deriv l 0`, the jump Hamiltonian vanishes: `jumpHamiltonian l x = 0`. -/
theorem jumpHamiltonian_of_le {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l)
    {x : ℝ} (hx : x ≤ deriv l 0) : jumpHamiltonian l x = 0 := by
  rw [jumpHamiltonian_eq_halfLineAntiderivConj hl]
  have hcoerc := isHalfLineCoerciveLatency_deriv_of_isJumpCost hl
  exact TauCeti.halfLineAntiderivConj_of_le_zero_val hcoerc.continuousOn hcoerc.monotoneOn hx

/-- The jump Hamiltonian `H` is monotone on `ℝ` under `IsJumpCost`. -/
theorem monotone_jumpHamiltonian {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l) :
    Monotone (jumpHamiltonian l) := by
  intro x₁ x₂ hle
  rw [jumpHamiltonian_eq_halfLineAntiderivConj hl, jumpHamiltonian_eq_halfLineAntiderivConj hl]
  have hdom := TauCeti.halfLineAntiderivConjDom_eq_univ
    (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl)
  exact TauCeti.monotoneOn_halfLineAntiderivConj (deriv l) (hdom ▸ mem_univ x₁)
    (hdom ▸ mem_univ x₂) hle

/-- The jump Hamiltonian `H` is convex on `ℝ` under `IsJumpCost`. -/
theorem convexOn_jumpHamiltonian {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l) :
    ConvexOn ℝ univ (jumpHamiltonian l) := by
  have heq : jumpHamiltonian l = TauCeti.halfLineAntiderivConj (deriv l) :=
    funext (jumpHamiltonian_eq_halfLineAntiderivConj hl)
  rw [heq]
  exact TauCeti.convexOn_univ_halfLineAntiderivConj
    (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl)

/-- Differentiability of the jump Hamiltonian: `H` has derivative `jumpOptRate l x` at every `x`.
-/
theorem hasDerivAt_jumpHamiltonian {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l)
    (x : ℝ) : HasDerivAt (jumpHamiltonian l) (jumpOptRate l x) x := by
  have heq : jumpHamiltonian l = TauCeti.halfLineAntiderivConj (deriv l) :=
    funext (jumpHamiltonian_eq_halfLineAntiderivConj hl)
  rw [heq, jumpOptRate_def]
  exact TauCeti.hasDerivAt_halfLineAntiderivConj
    (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl) x

/-- The optimal jump rate `jumpOptRate l x` is always nonnegative. -/
theorem jumpOptRate_nonneg {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l) (x : ℝ) :
    0 ≤ jumpOptRate l x := by
  rw [jumpOptRate_def]
  exact TauCeti.halfLineLatencyInv_nonneg (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl) x

/-- Below `deriv l 0`, the optimal jump rate vanishes: `jumpOptRate l x = 0`. -/
theorem jumpOptRate_of_le (l : ℝ → ℝ) {x : ℝ} (hx : x ≤ deriv l 0) :
    jumpOptRate l x = 0 := by
  rw [jumpOptRate_def]
  exact TauCeti.halfLineLatencyInv_of_le_zero (deriv l) hx

/-- The optimal jump rate `jumpOptRate l` is monotone on `ℝ`. -/
theorem monotone_jumpOptRate {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l) :
    Monotone (jumpOptRate l) := by
  intro x₁ x₂ hle
  rw [jumpOptRate_def, jumpOptRate_def]
  exact TauCeti.monotone_halfLineLatencyInv (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl) hle

/-- Global `(1 / μ_l)`-Lipschitz continuity of the optimal jump rate `jumpOptRate l`. -/
theorem lipschitz_jumpOptRate {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l)
    (x y : ℝ) : |jumpOptRate l x - jumpOptRate l y| ≤ (1 / μ_l) * |x - y| := by
  have hcoerc := isHalfLineCoerciveLatency_deriv_of_isJumpCost hl
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm (jumpOptRate l x) (jumpOptRate l y), abs_sub_comm x y]
    exact this y x (le_of_not_ge hle)
  have hmono : jumpOptRate l x ≤ jumpOptRate l y := monotone_jumpOptRate hl hle
  rw [abs_sub_comm (jumpOptRate l x) (jumpOptRate l y),
    abs_of_nonneg (sub_nonneg.mpr hmono),
    abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hle)]
  by_cases hy : y ≤ deriv l 0
  · have hx : x ≤ deriv l 0 := hle.trans hy
    rw [jumpOptRate_of_le l hx, jumpOptRate_of_le l hy, sub_self]
    exact mul_nonneg (one_div_nonneg.mpr hl.pos_mu.le) (sub_nonneg.mpr hle)
  · have hy_gt : deriv l 0 < y := not_le.mp hy
    have hsm := strong_mono_deriv_of_isJumpCost hl (jumpOptRate_nonneg hl x)
      (jumpOptRate_nonneg hl y) hmono
    have hdy : deriv l (jumpOptRate l y) = y := by
      rw [jumpOptRate_def]
      exact TauCeti.apply_halfLineLatencyInv_eq hcoerc hy_gt.le
    have hdx : x ≤ deriv l (jumpOptRate l x) := by
      rw [jumpOptRate_def]
      exact TauCeti.le_apply_halfLineLatencyInv hcoerc x
    have hmul : μ_l * (jumpOptRate l y - jumpOptRate l x) ≤ y - x := by linarith
    rw [one_div_mul_eq_div, le_div_iff₀ hl.pos_mu]
    linarith

/-- Explicit linear upper bound `jumpOptRate l x ≤ max (x - deriv l 0) 0 / μ_l`. -/
theorem jumpOptRate_le_of_le {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l) (x : ℝ) :
    jumpOptRate l x ≤ max (x - deriv l 0) 0 / μ_l := by
  have hlip := lipschitz_jumpOptRate hl x (deriv l 0)
  rw [jumpOptRate_of_le l le_rfl, sub_zero, abs_of_nonneg (jumpOptRate_nonneg hl x)] at hlip
  by_cases hx : x ≤ deriv l 0
  · rw [jumpOptRate_of_le l hx, max_eq_right (sub_nonpos.mpr hx), zero_div]
  · have hgt : deriv l 0 < x := not_le.mp hx
    rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at hlip
    linarith [show (1 / μ_l) * (x - deriv l 0) = (x - deriv l 0) / μ_l by ring]

/-- Exact attainment formula `H(x) = H'(x) * x - l (H'(x))`. -/
theorem jumpHamiltonian_eq_mul_sub {μ_l C_l : ℝ} {l : ℝ → ℝ} (hl : IsJumpCost μ_l C_l l)
    (x : ℝ) : jumpHamiltonian l x = jumpOptRate l x * x - l (jumpOptRate l x) := by
  rw [jumpHamiltonian_eq_halfLineAntiderivConj hl, jumpOptRate_def,
    TauCeti.halfLineAntiderivConj_eq_mul_sub (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl),
    apply_eq_halfLineAntideriv_of_isJumpCost hl
      (TauCeti.halfLineLatencyInv_nonneg (isHalfLineCoerciveLatency_deriv_of_isJumpCost hl) x)]

/-- Strong Fenchel–Young quadratic lower bound on `[0, ∞)`:
`μ_l / 2 * (y - H'(x)) ^ 2 ≤ (l y - x * y) + H(x)`. -/
theorem jumpCost_sub_mul_add_jumpHamiltonian_ge {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) {x y : ℝ} (hy : 0 ≤ y) :
    μ_l / 2 * (y - jumpOptRate l x) ^ 2 ≤ (l y - x * y) + jumpHamiltonian l x := by
  have hcoerc := isHalfLineCoerciveLatency_deriv_of_isJumpCost hl
  set u := jumpOptRate l x
  have hu : 0 ≤ u := jumpOptRate_nonneg hl x
  have htan := hl.strongConvexOn.add_add_le_of_hasFDerivWithinAt (mem_Ici.mpr hu)
    (mem_Ici.mpr hy) (hl.hasDerivWithinAt hu).hasFDerivWithinAt
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    at htan
  have hH : jumpHamiltonian l x = u * x - l u := jumpHamiltonian_eq_mul_sub hl x
  have hdx : x ≤ deriv l u := TauCeti.le_apply_halfLineLatencyInv hcoerc x
  have hcomp : (deriv l u - x) * (y - u) ≥ 0 := by
    by_cases hx : x ≤ deriv l 0
    · have hu0 : u = 0 := jumpOptRate_of_le l hx
      rw [hu0, sub_zero]
      exact mul_nonneg (by linarith) hy
    · have hgt : deriv l 0 < x := not_le.mp hx
      have hdu : deriv l u = x := TauCeti.apply_halfLineLatencyInv_eq hcoerc hgt.le
      rw [hdu, sub_self, zero_mul]
  linarith

/-- Unique attainment characterization of `jumpOptRate l x` on `[0, ∞)`:
`l y - x * y = -jumpHamiltonian l x ↔ y = jumpOptRate l x`. -/
theorem jumpCost_sub_mul_eq_neg_jumpHamiltonian_iff {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) {x y : ℝ} (hy : 0 ≤ y) :
    l y - x * y = -jumpHamiltonian l x ↔ y = jumpOptRate l x := by
  constructor
  · intro heq
    have hq := jumpCost_sub_mul_add_jumpHamiltonian_ge hl hy (x := x)
    rw [heq, neg_add_cancel] at hq
    have hsq : (y - jumpOptRate l x) ^ 2 ≤ 0 := by nlinarith [hl.pos_mu]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · rintro rfl
    linarith [jumpHamiltonian_eq_mul_sub hl x]

/-- Section 5 quadratic jump-cost witness `l y = y ^ 2 / 2` satisfies `IsJumpCost 1 (1 / 2)`, with
`jumpHamiltonian (fun y ↦ y ^ 2 / 2) x = (max x 0) ^ 2 / 2` and
`jumpOptRate (fun y ↦ y ^ 2 / 2) x = max x 0`. -/
theorem isJumpCost_half_sq :
    IsJumpCost 1 (1 / 2) (fun y : ℝ ↦ y ^ 2 / 2) ∧
      (∀ x : ℝ, jumpHamiltonian (fun y : ℝ ↦ y ^ 2 / 2) x = (max x 0) ^ 2 / 2) ∧
      (∀ x : ℝ, jumpOptRate (fun y : ℝ ↦ y ^ 2 / 2) x = max x 0) := by
  have hderiv_fn : deriv (fun y : ℝ ↦ y ^ 2 / 2) = id := by
    ext y
    have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
      convert ((hasDerivAt_pow 2 y).div_const 2) using 1
      ring
    exact hd.deriv
  have hl : IsJumpCost 1 (1 / 2) (fun y : ℝ ↦ y ^ 2 / 2) := by
    refine ⟨zero_lt_one, by norm_num, by norm_num, ?_, fun y _ ↦ ?_, ?_, ?_, ?_, fun y _ ↦ ?_⟩
    · rw [hderiv_fn]
      exact continuous_id.continuousOn
    · have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2) y y := by
        convert ((hasDerivAt_pow 2 y).div_const 2) using 1
        ring
      rw [hderiv_fn, id_eq]
      exact hd.hasDerivWithinAt
    · rw [hderiv_fn, id_eq]
    · intro y₁ hy₁ y₂ hy₂ hlt
      dsimp only
      nlinarith [mem_Ici.mp hy₁, mem_Ici.mp hy₂]
    · rw [strongConvexOn_iff_convex]
      refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
      have hzero : ∀ z : ℝ, z ^ 2 / 2 - 1 / 2 * z ^ 2 = 0 := fun z ↦ by ring
      rw [hzero, hzero, hzero]
      linarith
    · dsimp only
      nlinarith
  refine ⟨hl, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hrate : jumpOptRate (fun y : ℝ ↦ y ^ 2 / 2) x = max x 0 := by
      rw [jumpOptRate_def, hderiv_fn,
        TauCeti.halfLineLatencyInv_eq_iff
          ⟨continuous_id.continuousOn, fun _ _ _ _ h ↦ h, tendsto_id⟩]
      by_cases hx : x ≤ 0
      · exact Or.inl ⟨max_eq_right hx, by simpa using hx⟩
      · exact Or.inr ⟨le_max_right x 0, by simp [max_eq_left (not_le.mp hx).le]⟩
    rw [jumpHamiltonian_eq_mul_sub hl x, hrate]
    by_cases hx : x ≤ 0
    · rw [max_eq_right hx]
      ring
    · rw [max_eq_left (not_le.mp hx).le]
      ring
  · rw [jumpOptRate_def, hderiv_fn,
      TauCeti.halfLineLatencyInv_eq_iff
        ⟨continuous_id.continuousOn, fun _ _ _ _ h ↦ h, tendsto_id⟩]
    by_cases hx : x ≤ 0
    · exact Or.inl ⟨max_eq_right hx, by simpa using hx⟩
    · exact Or.inr ⟨le_max_right x 0, by simp [max_eq_left (not_le.mp hx).le]⟩

end JumpCost

/-! ### Repaired Assumption (A2), Aggregate Functional `F`, `F⋆`, and Dual Optimizer `v[λ]` -/

section AggregateCoupling

/-- Repaired Assumption `(A2)` on `[0, T]` for an aggregate coupling integrand `f : ℝ → ℝ → ℝ`
with uniform strong convexity modulus `μ_f > 0`, uniform gradient Lipschitz constant `L_f ≥ μ_f`,
and square-integrability of `t ↦ ∂_e f(t, 0)` (plus integrability of `t ↦ f(t, 0)`). -/
def IsCouplingCost (T μ_f L_f : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  0 < T ∧ 0 < μ_f ∧ μ_f ≤ L_f ∧
    LowerSemicontinuous (Function.uncurry fun (t : Icc (0 : ℝ) T) (e : ℝ) ↦ f t e) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (f t)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, StrongConvexOn univ μ_f (f t)) ∧
    (∀ t ∈ Icc (0 : ℝ) T, ∀ e₁ e₂ : ℝ, |deriv (f t) e₁ - deriv (f t) e₂| ≤ L_f * |e₁ - e₂|) ∧
    IntegrableOn (fun t ↦ f t 0) (Icc (0 : ℝ) T) volume ∧
    MemLp (fun t ↦ deriv (f t) 0) 2 (volume.restrict (Icc (0 : ℝ) T))

/-- Defining formula for `IsCouplingCost`. -/
theorem isCouplingCost_def (T μ_f L_f : ℝ) (f : ℝ → ℝ → ℝ) :
    IsCouplingCost T μ_f L_f f ↔
      0 < T ∧ 0 < μ_f ∧ μ_f ≤ L_f ∧
        LowerSemicontinuous (Function.uncurry fun (t : Icc (0 : ℝ) T) (e : ℝ) ↦ f t e) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (f t)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, StrongConvexOn univ μ_f (f t)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ e₁ e₂ : ℝ,
          |deriv (f t) e₁ - deriv (f t) e₂| ≤ L_f * |e₁ - e₂|) ∧
        IntegrableOn (fun t ↦ f t 0) (Icc (0 : ℝ) T) volume ∧
        MemLp (fun t ↦ deriv (f t) 0) 2 (volume.restrict (Icc (0 : ℝ) T)) := Iff.rfl

@[simp, grind =]
theorem isCouplingCost_iff {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ} :
    IsCouplingCost T μ_f L_f f ↔
      0 < T ∧ 0 < μ_f ∧ μ_f ≤ L_f ∧
        LowerSemicontinuous (Function.uncurry fun (t : Icc (0 : ℝ) T) (e : ℝ) ↦ f t e) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ContDiff ℝ 2 (f t)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, StrongConvexOn univ μ_f (f t)) ∧
        (∀ t ∈ Icc (0 : ℝ) T, ∀ e₁ e₂ : ℝ,
          |deriv (f t) e₁ - deriv (f t) e₂| ≤ L_f * |e₁ - e₂|) ∧
        IntegrableOn (fun t ↦ f t 0) (Icc (0 : ℝ) T) volume ∧
        MemLp (fun t ↦ deriv (f t) 0) 2 (volume.restrict (Icc (0 : ℝ) T)) := Iff.rfl

namespace IsCouplingCost

variable {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}

/-- Positivity of the time horizon `T`. -/
theorem pos_T (hf : IsCouplingCost T μ_f L_f f) : 0 < T := hf.1

/-- Positivity of the strong-convexity modulus `μ_f`. -/
theorem pos_mu (hf : IsCouplingCost T μ_f L_f f) : 0 < μ_f := hf.2.1

/-- Ordering `μ_f ≤ L_f`. -/
theorem mu_le_L (hf : IsCouplingCost T μ_f L_f f) : μ_f ≤ L_f := hf.2.2.1

/-- Positivity of the gradient Lipschitz constant `L_f`. -/
theorem pos_L (hf : IsCouplingCost T μ_f L_f f) : 0 < L_f := lt_of_lt_of_le hf.pos_mu hf.mu_le_L

/-- Joint lower semicontinuity on `[0, T] × ℝ`. -/
theorem lowerSemicontinuous (hf : IsCouplingCost T μ_f L_f f) :
    LowerSemicontinuous (Function.uncurry fun (t : Icc (0 : ℝ) T) (e : ℝ) ↦ f t e) := hf.2.2.2.1

/-- Spatial `C²` smoothness on `[0, T]`. -/
theorem contDiff (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ContDiff ℝ 2 (f t) := hf.2.2.2.2.1 t ht

/-- Uniform `μ_f`-strong convexity in the second argument on `[0, T]`. -/
theorem strongConvexOn (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    StrongConvexOn univ μ_f (f t) := hf.2.2.2.2.2.1 t ht

/-- Uniform `L_f`-Lipschitz continuity of `deriv (f t)` on `[0, T]`. -/
theorem deriv_lipschitz (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (e₁ e₂ : ℝ) : |deriv (f t) e₁ - deriv (f t) e₂| ≤ L_f * |e₁ - e₂| :=
  hf.2.2.2.2.2.2.1 t ht e₁ e₂

/-- Integrability of `t ↦ f t 0` on `[0, T]`. -/
theorem integrableOn_zero (hf : IsCouplingCost T μ_f L_f f) :
    IntegrableOn (fun t ↦ f t 0) (Icc (0 : ℝ) T) volume := hf.2.2.2.2.2.2.2.1

/-- Square-integrability of `t ↦ deriv (f t) 0` on `[0, T]`. -/
theorem memLp_deriv_zero (hf : IsCouplingCost T μ_f L_f f) :
    MemLp (fun t ↦ deriv (f t) 0) 2 (volume.restrict (Icc (0 : ℝ) T)) :=
  hf.2.2.2.2.2.2.2.2

end IsCouplingCost

private lemma measurableSet_Icc_real (T : ℝ) : MeasurableSet (Icc (0 : ℝ) T) :=
  measurableSet_Icc

private lemma ae_mem_Icc_restrict (T : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)), t ∈ Icc (0 : ℝ) T :=
  ae_restrict_mem (measurableSet_Icc_real T)

private lemma measurable_uncurry_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) :
    Measurable (Function.uncurry fun (t : Icc (0 : ℝ) T) (e : ℝ) ↦ f t e) :=
  hf.lowerSemicontinuous.measurable

private lemma measurable_eval_comp_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {v : ℝ → ℝ} (hv : AEStronglyMeasurable v
      (volume.restrict (Icc (0 : ℝ) T))) :
    AEStronglyMeasurable (fun t ↦ f t (v t)) (volume.restrict (Icc (0 : ℝ) T)) := by
  classical
  let g : Icc (0 : ℝ) T × ℝ → ℝ :=
    Function.uncurry fun (t : Icc (0 : ℝ) T) (e : ℝ) ↦ f t e
  have hg_meas : Measurable g := measurable_uncurry_of_isCouplingCost hf
  let v₀ : ℝ → ℝ := hv.mk v
  have hv₀_meas : Measurable v₀ := hv.stronglyMeasurable_mk.measurable
  let tClamp : ℝ → Icc (0 : ℝ) T := fun t ↦
    if ht : t ∈ Icc (0 : ℝ) T then ⟨t, ht⟩ else ⟨0, left_mem_Icc.mpr hf.pos_T.le⟩
  have htClamp_meas : Measurable tClamp :=
    Measurable.dite (f := fun t : Icc (0 : ℝ) T ↦ t) measurable_id
      measurable_const (measurableSet_Icc_real T)
  let h : ℝ → ℝ := fun t ↦ g (tClamp t, v₀ t)
  have hh_meas : Measurable h := hg_meas.comp (htClamp_meas.prodMk hv₀_meas)
  refine ⟨h, hh_meas.stronglyMeasurable, ?_⟩
  filter_upwards [ae_mem_Icc_restrict T, hv.ae_eq_mk] with t ht hvt
  have hcl : (tClamp t : ℝ) = t := by dsimp only [tClamp]; rw [dite_eq_left ht]
  simp only [h, g, Function.uncurry, hcl, hvt, v₀]

private lemma integrable_zero_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) :
    Integrable (fun t ↦ f t 0) (volume.restrict (Icc (0 : ℝ) T)) :=
  hf.integrableOn_zero

private lemma aestronglyMeasurable_deriv_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {v : ℝ → ℝ}
    (hv : AEStronglyMeasurable v (volume.restrict (Icc (0 : ℝ) T))) :
    AEStronglyMeasurable (fun t ↦ deriv (f t) (v t)) (volume.restrict (Icc (0 : ℝ) T)) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  let slopeSeq : ℕ → ℝ → ℝ := fun n t ↦ ((n : ℝ) + 1) * (f t (v t + 1 / ((n : ℝ) + 1)) - f t (v t))
  have hmeas_seq : ∀ n : ℕ, AEStronglyMeasurable (slopeSeq n) μ := fun n ↦ by
    have hv1 : AEStronglyMeasurable (fun t ↦ v t + 1 / ((n : ℝ) + 1)) μ :=
      hv.add aestronglyMeasurable_const
    exact aestronglyMeasurable_const.mul
      ((measurable_eval_comp_of_isCouplingCost hf hv1).sub
        (measurable_eval_comp_of_isCouplingCost hf hv))
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_seq ?_
  filter_upwards [ae_mem_Icc_restrict T] with t ht
  have hd : HasDerivAt (f t) (deriv (f t) (v t)) (v t) :=
    ((hf.contDiff ht).differentiable (by norm_num) (v t)).hasDerivAt
  have hslope : Tendsto (slope (f t) (v t)) (𝓝[≠] (v t)) (𝓝 (deriv (f t) (v t))) :=
    hasDerivAt_iff_tendsto_slope.mp hd
  have harg : Tendsto (fun n : ℕ ↦ v t + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (v t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ ne_of_gt (lt_add_of_pos_right _ (by positivity))⟩
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add hinv
  have hlim := hslope.comp harg
  refine hlim.congr fun n ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, slopeSeq]
  field_simp

private lemma norm_deriv_le_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (e : ℝ) :
    ‖deriv (f t) e‖ ≤ ‖deriv (f t) 0‖ + L_f * ‖e‖ := by
  have hlip := hf.deriv_lipschitz ht e 0
  rw [sub_zero] at hlip
  have h1 : |deriv (f t) e| - |deriv (f t) 0| ≤ |deriv (f t) e - deriv (f t) 0| :=
    abs_sub_abs_le_abs_sub _ _
  simp only [Real.norm_eq_abs]
  linarith

/-- Square-integrability of `t ↦ ∂_e f(t, v(t))` on `[0, T]` for `v ∈ L²([0, T])`. -/
theorem memLp_deriv_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f)
    (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    MemLp (fun t ↦ deriv (f t) (v t)) 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have hmeas : AEStronglyMeasurable (fun t ↦ deriv (f t) (v t)) μ :=
    aestronglyMeasurable_deriv_of_isCouplingCost hf (Lp.aestronglyMeasurable v)
  have hdom : MemLp (fun t ↦ ‖deriv (f t) 0‖ + L_f * ‖v t‖) 2 μ :=
    (hf.memLp_deriv_zero.norm).add ((Lp.memLp v).norm.const_mul L_f)
  refine hdom.of_le hmeas ?_
  filter_upwards [ae_mem_Icc_restrict T] with t ht
  simpa only [Real.norm_of_nonneg (add_nonneg (norm_nonneg _)
    (mul_nonneg hf.pos_L.le (norm_nonneg _)))] using norm_deriv_le_of_isCouplingCost hf ht (v t)

private lemma abs_sub_zero_le_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (e : ℝ) :
    |f t e - f t 0| ≤ |deriv (f t) 0| * |e| + (L_f / 2) * e ^ 2 := by
  have hs : TauCeti.HasLipschitzGrad L_f (f t) (deriv (f t)) :=
    ⟨hf.pos_L.le, fun z ↦ ((hf.contDiff ht).differentiable (by norm_num) z).hasDerivAt,
      fun z₁ z₂ ↦ by simpa [Real.norm_eq_abs] using hf.deriv_lipschitz ht z₁ z₂⟩
  have hbound := hs.abs_sub_sub_inner_le 0 e
  simp only [sub_zero, Real.inner_apply, Real.norm_eq_abs, sq_abs] at hbound
  have htri := abs_sub_abs_le_abs_sub (f t e - f t 0) (deriv (f t) 0 * e)
  rw [abs_mul] at htri
  linarith

/-- Aggregate coupling functional `F(v) = ∫ t in [0, T], f(t, v(t)) dt` on `L²([0, T])`. -/
noncomputable def aggCost (T : ℝ) (f : ℝ → ℝ → ℝ)
    (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) : ℝ :=
  ∫ t in Icc (0 : ℝ) T, f t (v t)

/-- Defining formula for `aggCost`. -/
theorem aggCost_def (T : ℝ) (f : ℝ → ℝ → ℝ)
    (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    aggCost T f v = ∫ t in Icc (0 : ℝ) T, f t (v t) := rfl

/-- Aggregate gradient `∇F(v)(t) = ∂_e f(t, v(t))` in `L²([0, T])`, guarded by `IsCouplingCost`
existence via `dite`. -/
noncomputable def aggGrad (T : ℝ) (f : ℝ → ℝ → ℝ)
    (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  classical
  exact dite (∃ μ L, IsCouplingCost T μ L f)
    (fun h ↦ (memLp_deriv_of_isCouplingCost h.choose_spec.choose_spec v).toLp
      (fun t ↦ deriv (f t) (v t)))
    (fun _ ↦ 0)

/-- Defining formula for `aggGrad`. -/
theorem aggGrad_def (T : ℝ) (f : ℝ → ℝ → ℝ)
    (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    aggGrad T f v = by
      classical
      exact dite (∃ μ L, IsCouplingCost T μ L f)
        (fun h ↦ (memLp_deriv_of_isCouplingCost h.choose_spec.choose_spec v).toLp
          (fun t ↦ deriv (f t) (v t)))
        (fun _ ↦ 0) := rfl

section CouplingTheorems

variable {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
include hf

/-- For every `v ∈ L²([0, T])`, `t ↦ f t (v t)` is integrable on `[0, T]`. -/
theorem integrable_aggCost (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Integrable (fun t ↦ f t (v t)) (volume.restrict (Icc (0 : ℝ) T)) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have hmeas : AEStronglyMeasurable (fun t ↦ f t (v t)) μ :=
    measurable_eval_comp_of_isCouplingCost hf (Lp.aestronglyMeasurable v)
  have hint_prod : Integrable (fun t ↦ |deriv (f t) 0| * |v t|) μ := by
    have hmul := (hf.memLp_deriv_zero.norm).integrable_mul (Lp.memLp v).norm
    convert hmul using 1
  have hint_sq : Integrable (fun t ↦ (L_f / 2) * (v t) ^ 2) μ :=
    ((Lp.memLp v).integrable_sq).const_mul (L_f / 2)
  have hint_dom : Integrable (fun t ↦ |f t 0| + (|deriv (f t) 0| * |v t| +
      (L_f / 2) * (v t) ^ 2)) μ :=
    (integrable_zero_of_isCouplingCost hf).norm.add (hint_prod.add hint_sq)
  refine hint_dom.mono hmeas ?_
  filter_upwards [ae_mem_Icc_restrict T] with t ht
  have hsub := abs_sub_zero_le_of_isCouplingCost hf ht (v t)
  have hnn : 0 ≤ |f t 0| + (|deriv (f t) 0| * |v t| + (L_f / 2) * (v t) ^ 2) := by
    have hL := hf.pos_L.le
    positivity
  simp only [Real.norm_eq_abs, abs_of_nonneg hnn]
  linarith [abs_sub_abs_le_abs_sub (f t (v t)) (f t 0)]

/-- Almost-everywhere pointwise characterization of the `L²` gradient `aggGrad T f v`. -/
theorem aggGrad_ae_eq (v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    (fun t ↦ aggGrad T f v t) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] fun t ↦ deriv (f t) (v t) := by
  classical
  have hex : ∃ μ L, IsCouplingCost T μ L f := ⟨μ_f, L_f, hf⟩
  rw [aggGrad_def, dite_eq_left hex]
  exact MemLp.coeFn_toLp (memLp_deriv_of_isCouplingCost hex.choose_spec.choose_spec v)

/-- Uniform `μ_f`-strong convexity of `aggCost T f` on `L²([0, T])`. -/
theorem strongConvexOn_aggCost : StrongConvexOn univ μ_f (aggCost T f) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, aggCost_def]
  have hpt : ∀ᵐ t ∂μ, f t ((a • u + b • v) t) ≤
      a * f t (u t) + b * f t (v t) - a * b * (μ_f / 2 * (u t - v t) ^ 2) := by
    have hcombo : (⇑(a • u + b • v) : ℝ → ℝ) =ᵐ[μ] fun t ↦ a * u t + b * v t :=
      (Lp.coeFn_add (a • u) (b • v)).trans
        ((Lp.coeFn_smul a u).add (Lp.coeFn_smul b v))
    filter_upwards [ae_mem_Icc_restrict T, hcombo] with t ht hcomb
    rw [hcomb]
    have hsc := (hf.strongConvexOn ht).2 (mem_univ (u t)) (mem_univ (v t)) ha hb hab
    simpa only [smul_eq_mul, Real.norm_eq_abs, sq_abs] using hsc
  have hint_lhs : Integrable (fun t ↦ f t ((a • u + b • v) t)) μ :=
    integrable_aggCost hf (a • u + b • v)
  have hint_sq : Integrable (fun t ↦ a * b * (μ_f / 2 * (u t - v t) ^ 2)) μ := by
    have hsub : MemLp (fun t ↦ u t - v t) 2 μ := (Lp.memLp u).sub (Lp.memLp v)
    exact ((hsub.integrable_sq).const_mul (μ_f / 2)).const_mul (a * b)
  have hint_a : Integrable (fun t ↦ a * f t (u t)) μ := (integrable_aggCost hf u).const_mul a
  have hint_b : Integrable (fun t ↦ b * f t (v t)) μ := (integrable_aggCost hf v).const_mul b
  have hint_ab : Integrable (fun t ↦ a * f t (u t) + b * f t (v t)) μ := hint_a.add hint_b
  have hint_rhs : Integrable
      (fun t ↦ a * f t (u t) + b * f t (v t) - a * b * (μ_f / 2 * (u t - v t) ^ 2)) μ :=
    hint_ab.sub hint_sq
  have hint_mono := integral_mono_ae hint_lhs hint_rhs hpt
  have hnorm_sq : ‖u - v‖ ^ 2 = ∫ t, (u t - v t) ^ 2 ∂μ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ) (u - v), RCLike.re_to_real, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u v] with t ht
    rw [ht, Pi.sub_apply, Real.inner_apply, sq]
  rw [integral_sub hint_ab hint_sq, integral_add hint_a hint_b,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    ← hnorm_sq] at hint_mono
  exact hint_mono

/-- Global `L_f`-smoothness of `aggCost T f` with gradient `aggGrad T f` on `L²([0, T])`. -/
theorem hasLipschitzGrad_aggCost : TauCeti.HasLipschitzGrad L_f (aggCost T f) (aggGrad T f) := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have hlip : ∀ u v : Lp ℝ 2 μ, ‖aggGrad T f u - aggGrad T f v‖ ≤ L_f * ‖u - v‖ := by
    intro u v
    have hae : (⇑(aggGrad T f u - aggGrad T f v) : ℝ → ℝ) =ᵐ[μ]
        fun t ↦ deriv (f t) (u t) - deriv (f t) (v t) :=
      (Lp.coeFn_sub _ _).trans ((aggGrad_ae_eq hf u).sub (aggGrad_ae_eq hf v))
    have hae_uv : (⇑(u - v) : ℝ → ℝ) =ᵐ[μ] fun t ↦ u t - v t := Lp.coeFn_sub u v
    have hnorm_lhs : ‖aggGrad T f u - aggGrad T f v‖ ^ 2 =
        ∫ t, (deriv (f t) (u t) - deriv (f t) (v t)) ^ 2 ∂μ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ) _, RCLike.re_to_real, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae] with t ht
      rw [ht, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hnorm_rhs : ‖u - v‖ ^ 2 = ∫ t, (u t - v t) ^ 2 ∂μ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ) _, RCLike.re_to_real, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hae_uv] with t ht
      rw [ht, Real.inner_apply, sq]
    have hpt : (fun t ↦ (deriv (f t) (u t) - deriv (f t) (v t)) ^ 2) ≤ᵐ[μ]
        fun t ↦ L_f ^ 2 * (u t - v t) ^ 2 := by
      filter_upwards [ae_mem_Icc_restrict T] with t ht
      have hl := hf.deriv_lipschitz ht (u t) (v t)
      have hsq : (deriv (f t) (u t) - deriv (f t) (v t)) ^ 2 ≤ (L_f * |u t - v t|) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (abs_le.mp hl).1 (abs_le.mp hl).2
      simpa [mul_pow, sq_abs] using hsq
    have hint1 : Integrable (fun t ↦ (deriv (f t) (u t) - deriv (f t) (v t)) ^ 2) μ :=
      ((memLp_deriv_of_isCouplingCost hf u).sub
        (memLp_deriv_of_isCouplingCost hf v)).integrable_sq
    have hint2 : Integrable (fun t ↦ L_f ^ 2 * (u t - v t) ^ 2) μ :=
      (((Lp.memLp u).sub (Lp.memLp v)).integrable_sq).const_mul (L_f ^ 2)
    have hsq_le : ‖aggGrad T f u - aggGrad T f v‖ ^ 2 ≤ (L_f * ‖u - v‖) ^ 2 := by
      rw [hnorm_lhs, mul_pow, hnorm_rhs, ← integral_const_mul]
      exact integral_mono_ae hint1 hint2 hpt
    exact nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hf.pos_L.le (norm_nonneg _))
      (by simpa [sq] using hsq_le)
  refine ⟨hf.pos_L.le, fun v ↦ ?_, hlip⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : Lp ℝ 2 μ,
      ‖aggCost T f (v + h) - aggCost T f v - innerSL ℝ (aggGrad T f v) h‖ ≤
        (L_f / 2) * ‖h‖ ^ 2 := by
    intro h
    have hpt : (fun t ↦ |f t ((v + h) t) - f t (v t) - deriv (f t) (v t) * h t|) ≤ᵐ[μ]
        fun t ↦ (L_f / 2) * (h t) ^ 2 := by
      filter_upwards [ae_mem_Icc_restrict T, Lp.coeFn_add v h] with t ht hvh
      rw [hvh, Pi.add_apply]
      have hcd := hf.contDiff ht
      have hder : ∀ z : ℝ, HasDerivAt (f t) (deriv (f t) z) z := fun z ↦
        (hcd.differentiable (by norm_num) z).hasDerivAt
      have hlip_t : ∀ z₁ z₂ : ℝ, ‖deriv (f t) z₁ - deriv (f t) z₂‖ ≤ L_f * ‖z₁ - z₂‖ :=
        fun z₁ z₂ ↦ by simpa [Real.norm_eq_abs] using hf.deriv_lipschitz ht z₁ z₂
      have hs : TauCeti.HasLipschitzGrad L_f (f t) (deriv (f t)) :=
        ⟨hf.pos_L.le, hder, hlip_t⟩
      simpa [Real.inner_apply, mul_comm, add_sub_cancel_left] using
        hs.abs_sub_sub_inner_le (v t) (v t + h t)
    have hint_vh : Integrable (fun t ↦ f t ((v + h) t)) μ := integrable_aggCost hf (v + h)
    have hint_v : Integrable (fun t ↦ f t (v t)) μ := integrable_aggCost hf v
    have hint_vh_sub : Integrable (fun t ↦ f t ((v + h) t) - f t (v t)) μ := hint_vh.sub hint_v
    have hint_mul : Integrable (fun t ↦ deriv (f t) (v t) * h t) μ :=
      (memLp_deriv_of_isCouplingCost hf v).integrable_mul (Lp.memLp h)
    have hint_diff : Integrable (fun t ↦ f t ((v + h) t) - f t (v t) - deriv (f t) (v t) * h t) μ :=
      hint_vh_sub.sub hint_mul
    have hinner : innerSL ℝ (aggGrad T f v) h = ∫ t, deriv (f t) (v t) * h t ∂μ := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [aggGrad_ae_eq hf v] with t ht
      rw [ht, Real.inner_apply, mul_comm]
    have hsub_eq : aggCost T f (v + h) - aggCost T f v - innerSL ℝ (aggGrad T f v) h =
        ∫ t, (f t ((v + h) t) - f t (v t) - deriv (f t) (v t) * h t) ∂μ := by
      rw [aggCost_def, aggCost_def, hinner, ← integral_sub hint_vh hint_v,
        ← integral_sub hint_vh_sub hint_mul]
    have hnorm_h : ‖h‖ ^ 2 = ∫ t, (h t) ^ 2 ∂μ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ) h, RCLike.re_to_real, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards with t
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [hsub_eq, Real.norm_eq_abs, hnorm_h, ← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans
      (integral_mono_ae hint_diff.abs (((Lp.memLp h).integrable_sq).const_mul (L_f / 2)) hpt)
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hLpos := hf.pos_L
  refine Metric.eventually_nhds_iff.mpr ⟨(2 * c) / L_f, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hb := hbound h
  have h1 : (L_f / 2) * ‖h‖ ≤ c := by
    have hmul : L_f * ‖h‖ ≤ 2 * c := by
      have := (lt_div_iff₀ hf.pos_L).mp hh
      linarith
    linarith
  calc ‖aggCost T f (v + h) - aggCost T f v - innerSL ℝ (aggGrad T f v) h‖
      ≤ (L_f / 2) * ‖h‖ ^ 2 := hb
    _ = ((L_f / 2) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

end CouplingTheorems

/-- Real-valued Fenchel conjugate `F⋆(λ) = (fenchelConjugate (innerₗ H) F λ).toReal` on
`L²([0, T])`. -/
noncomputable def aggCostConj (T : ℝ) (f : ℝ → ℝ → ℝ)
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))))
    (fun v ↦ (aggCost T f v : EReal)) lam).toReal

/-- Defining formula for `aggCostConj`. -/
theorem aggCostConj_def (T : ℝ) (f : ℝ → ℝ → ℝ)
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    aggCostConj T f lam =
      (TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))))
        (fun v ↦ (aggCost T f v : EReal)) lam).toReal := rfl

private lemma exists_deriv_eq_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (y : ℝ) :
    ∃ e : ℝ, deriv (f t) e = y := by
  have hcd := hf.contDiff ht
  have hcont : Continuous (deriv (f t)) := hcd.continuous_deriv (by norm_num)
  have hdiff : ∀ z : ℝ, HasDerivAt (f t) (deriv (f t) z) z := fun z ↦
    (hcd.differentiable (by norm_num) z).hasDerivAt
  have hsc := hf.strongConvexOn ht
  have hmono : ∀ e₁ e₂ : ℝ, e₁ ≤ e₂ → μ_f * (e₂ - e₁) ≤ deriv (f t) e₂ - deriv (f t) e₁ := by
    intro e₁ e₂ hle
    have h₁ := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ e₁) (mem_univ e₂)
      (hdiff e₁).hasFDerivAt.hasFDerivWithinAt
    have h₂ := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ e₂) (mem_univ e₁)
      (hdiff e₂).hasFDerivAt.hasFDerivWithinAt
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      at h₁ h₂
    have hadd : μ_f * (e₂ - e₁) ^ 2 ≤ (deriv (f t) e₂ - deriv (f t) e₁) * (e₂ - e₁) := by
      nlinarith
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hadd) (sub_pos.mpr hlt)
  have hlo : deriv (f t) (min 0 ((y - deriv (f t) 0) / μ_f)) ≤ y := by
    have hle0 : min 0 ((y - deriv (f t) 0) / μ_f) ≤ 0 := min_le_left _ _
    have hm := hmono _ _ hle0
    have hle1 : min 0 ((y - deriv (f t) 0) / μ_f) ≤ (y - deriv (f t) 0) / μ_f := min_le_right _ _
    have hmul : μ_f * min 0 ((y - deriv (f t) 0) / μ_f) ≤ y - deriv (f t) 0 := by
      simpa [mul_comm] using (le_div_iff₀ hf.pos_mu).mp hle1
    linarith
  have hhi : y ≤ deriv (f t) (max 0 ((y - deriv (f t) 0) / μ_f)) := by
    have hge0 : 0 ≤ max 0 ((y - deriv (f t) 0) / μ_f) := le_max_left _ _
    have hm := hmono _ _ hge0
    have hge1 : (y - deriv (f t) 0) / μ_f ≤ max 0 ((y - deriv (f t) 0) / μ_f) := le_max_right _ _
    have hmul : y - deriv (f t) 0 ≤ μ_f * max 0 ((y - deriv (f t) 0) / μ_f) := by
      simpa [mul_comm] using (div_le_iff₀ hf.pos_mu).mp hge1
    linarith
  have hmem := intermediate_value_Icc (le_trans (min_le_left _ _) (le_max_left _ _))
    hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨hmem.choose, hmem.choose_spec.2⟩

private lemma deriv_strictMono_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    StrictMono (deriv (f t)) :=
  strictMonoOn_univ.mp (((hf.strongConvexOn ht).strictConvexOn hf.pos_mu).strictMonoOn_deriv
    fun z _ ↦ (hf.contDiff ht).differentiable (by norm_num) z)

private lemma sSup_sublevel_eq_of_isCouplingCost {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (y : ℝ) :
    deriv (f t) (sSup {e : ℝ | deriv (f t) e ≤ y}) = y ∧
      |sSup {e : ℝ | deriv (f t) e ≤ y}| ≤ (1 / μ_f) * |y - deriv (f t) 0| := by
  obtain ⟨e₀, he₀⟩ := exists_deriv_eq_of_isCouplingCost hf ht y
  have hsm := deriv_strictMono_of_isCouplingCost hf ht
  have hset : {e : ℝ | deriv (f t) e ≤ y} = Iic e₀ := by
    ext e
    simp only [mem_ofPred_eq, mem_Iic, ← he₀]
    exact hsm.le_iff_le
  rw [hset, csSup_Iic]
  refine ⟨he₀, ?_⟩
  have hcd := hf.contDiff ht
  have hsc := hf.strongConvexOn ht
  have hdiff : ∀ z : ℝ, HasDerivAt (f t) (deriv (f t) z) z := fun z ↦
    (hcd.differentiable (by norm_num) z).hasDerivAt
  have h₁ := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ e₀) (mem_univ 0)
    (hdiff e₀).hasFDerivAt.hasFDerivWithinAt
  have h₂ := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ 0) (mem_univ e₀)
    (hdiff 0).hasFDerivAt.hasFDerivWithinAt
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
    zero_sub, sub_zero, he₀] at h₁ h₂
  have hsq : μ_f * e₀ ^ 2 ≤ (y - deriv (f t) 0) * e₀ := by nlinarith
  have habs_le : μ_f * |e₀| ^ 2 ≤ |y - deriv (f t) 0| * |e₀| := by
    rw [sq_abs]
    exact hsq.trans (by simpa [← abs_mul] using le_abs_self ((y - deriv (f t) 0) * e₀))
  have hlin : |e₀| ≤ (1 / μ_f) * |y - deriv (f t) 0| := by
    by_cases h0 : e₀ = 0
    · rw [h0, abs_zero]
      exact mul_nonneg (one_div_nonneg.mpr hf.pos_mu.le) (abs_nonneg _)
    · have hpos : 0 < |e₀| := abs_pos.mpr h0
      have hmul : μ_f * |e₀| ≤ |y - deriv (f t) 0| :=
        le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using habs_le) hpos
      rw [one_div_mul_eq_div, le_div_iff₀ hf.pos_mu, mul_comm]
      exact hmul
  exact hlin

/-- Square-integrability of the pointwise dual minimizer `t ↦ sSup {e | ∂_e f(t, e) ≤ λ(t)}`. -/
theorem memLp_dualOpt_raw {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsCouplingCost T μ_f L_f f)
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    MemLp (fun t ↦ sSup {e : ℝ | deriv (f t) e ≤ lam t}) 2
      (volume.restrict (Icc (0 : ℝ) T)) := by
  classical
  let μ := volume.restrict (Icc (0 : ℝ) T)
  let lam₀ : ℝ → ℝ := (Lp.aestronglyMeasurable lam).mk lam
  have hlam₀ : Measurable lam₀ := (Lp.aestronglyMeasurable lam).stronglyMeasurable_mk.measurable
  let g : ℝ → ℝ := fun t ↦
    if _ht : t ∈ Icc (0 : ℝ) T then sSup {e : ℝ | deriv (f t) e ≤ lam₀ t} else 0
  have hmeas_deriv : ∀ c : ℝ, Measurable (fun t : Icc (0 : ℝ) T ↦ deriv (f t) c) := fun c ↦ by
    let slopeSeq : ℕ → Icc (0 : ℝ) T → ℝ := fun n t ↦
      ((n : ℝ) + 1) * (f t (c + 1 / ((n : ℝ) + 1)) - f t c)
    have hseq : ∀ n : ℕ, Measurable (slopeSeq n) := fun n ↦ by
      have h1 : Measurable (fun t : Icc (0 : ℝ) T ↦ f t (c + 1 / ((n : ℝ) + 1))) :=
        (measurable_uncurry_of_isCouplingCost hf).comp (measurable_id.prodMk measurable_const)
      have h2 : Measurable (fun t : Icc (0 : ℝ) T ↦ f t c) :=
        (measurable_uncurry_of_isCouplingCost hf).comp (measurable_id.prodMk measurable_const)
      exact measurable_const.mul (h1.sub h2)
    refine measurable_of_tendsto_metrizable hseq (tendsto_pi_nhds.mpr fun t ↦ ?_)
    have hd : HasDerivAt (f t) (deriv (f t) c) c :=
      ((hf.contDiff t.2).differentiable (by norm_num) c).hasDerivAt
    have hslope : Tendsto (slope (f t) c) (𝓝[≠] c) (𝓝 (deriv (f t) c)) :=
      hasDerivAt_iff_tendsto_slope.mp hd
    have harg : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] c) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ne_of_gt (lt_add_of_pos_right _ (by positivity))⟩
      have hlim : Tendsto (fun n : ℕ ↦ c + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (c + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [add_zero] using hlim
    refine (hslope.comp harg).congr fun n ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left, slopeSeq]
    field_simp
  have hg_meas : Measurable g := by
    refine measurable_of_Ioi fun c ↦ ?_
    let S : Set (Icc (0 : ℝ) T) := {t : Icc (0 : ℝ) T | deriv (f t) c < lam₀ t}
    have hS : MeasurableSet S :=
      measurableSet_lt (hmeas_deriv c) (hlam₀.comp measurable_subtype_coe)
    have hS_img : MeasurableSet (Subtype.val '' S) :=
      (MeasurableEmbedding.subtype_coe (measurableSet_Icc_real T)).measurableSet_image.mpr hS
    have hpre : g ⁻¹' Ioi c =
        (Subtype.val '' S) ∪ if c < 0 then (Icc (0 : ℝ) T)ᶜ else ∅ := by
      ext t
      simp only [mem_preimage, mem_Ioi, mem_union, mem_image, Subtype.exists, S, g]
      by_cases ht : t ∈ Icc (0 : ℝ) T
      · simp only [ht, ↓reduceDIte]
        obtain ⟨e₀, he₀⟩ := exists_deriv_eq_of_isCouplingCost hf ht (lam₀ t)
        have hsm := deriv_strictMono_of_isCouplingCost hf ht
        have hset : {e : ℝ | deriv (f t) e ≤ lam₀ t} = Iic e₀ := by
          ext e; simp only [mem_ofPred_eq, mem_Iic, ← he₀]; exact hsm.le_iff_le
        rw [hset, csSup_Iic]
        have hlt_iff : c < e₀ ↔ deriv (f t) c < lam₀ t := by
          rw [← he₀]
          exact hsm.lt_iff_lt.symm
        rw [hlt_iff]
        constructor
        · intro hlt
          exact Or.inl ⟨t, ht, hlt, rfl⟩
        · rintro (⟨s, hs, hlt, rfl⟩ | hcomp)
          · exact hlt
          · split_ifs at hcomp with hc
            · exact absurd ht hcomp
            · exact False.elim hcomp
      · simp only [ht, ↓reduceDIte]
        constructor
        · intro hc0
          exact Or.inr (by simp only [hc0, ↓reduceIte]; exact ht)
        · rintro (⟨s, hs, _, rfl⟩ | hcomp)
          · exact absurd hs ht
          · split_ifs at hcomp with hc
            · exact hc
            · exact False.elim hcomp
    rw [hpre]
    refine hS_img.union ?_
    split_ifs
    · exact (measurableSet_Icc_real T).compl
    · exact MeasurableSet.empty
  have hae : (fun t ↦ sSup {e : ℝ | deriv (f t) e ≤ lam t}) =ᵐ[μ] g := by
    filter_upwards [ae_mem_Icc_restrict T, (Lp.aestronglyMeasurable lam).ae_eq_mk] with t ht hlt
    simp only [g, dite_eq_left ht, lam₀, ← hlt]
  have hmeas_raw : AEStronglyMeasurable (fun t ↦ sSup {e : ℝ | deriv (f t) e ≤ lam t}) μ :=
    ⟨g, hg_meas.stronglyMeasurable, hae⟩
  have hdom : MemLp (fun t ↦ (1 / μ_f) * (‖lam t‖ + ‖deriv (f t) 0‖)) 2 μ :=
    ((Lp.memLp lam).norm.add hf.memLp_deriv_zero.norm).const_mul (1 / μ_f)
  refine hdom.of_le hmeas_raw ?_
  filter_upwards [ae_mem_Icc_restrict T] with t ht
  have hbd := (sSup_sublevel_eq_of_isCouplingCost hf ht (lam t)).2
  have htri : |lam t - deriv (f t) 0| ≤ |lam t| + |deriv (f t) 0| := abs_sub _ _
  have hmul := mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hf.pos_mu.le)
  have hnn : 0 ≤ (1 / μ_f) * (‖lam t‖ + ‖deriv (f t) 0‖) :=
    mul_nonneg (one_div_nonneg.mpr hf.pos_mu.le) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hnn]
  exact hbd.trans hmul

/-- Dual optimal consumption `v[λ] ∈ L²([0, T])` defined pointwise by
`v[λ](t) = sSup {e : ℝ | ∂_e f(t, e) ≤ λ(t)}`, guarded via `dite` on `IsCouplingCost`. -/
noncomputable def dualOptConsumption (T : ℝ) (f : ℝ → ℝ → ℝ)
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)) := by
  classical
  exact dite (∃ μ L, IsCouplingCost T μ L f)
    (fun h ↦ (memLp_dualOpt_raw h.choose_spec.choose_spec lam).toLp
      (fun t ↦ sSup {e : ℝ | deriv (f t) e ≤ lam t}))
    (fun _ ↦ 0)

/-- Defining formula for `dualOptConsumption`. -/
theorem dualOptConsumption_def (T : ℝ) (f : ℝ → ℝ → ℝ)
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    dualOptConsumption T f lam = by
      classical
      exact dite (∃ μ L, IsCouplingCost T μ L f)
        (fun h ↦ (memLp_dualOpt_raw h.choose_spec.choose_spec lam).toLp
          (fun t ↦ sSup {e : ℝ | deriv (f t) e ≤ lam t}))
        (fun _ ↦ 0) := rfl

section DualOptTheorems

variable {T μ_f L_f : ℝ} {f : ℝ → ℝ → ℝ} (hf : IsCouplingCost T μ_f L_f f)
include hf

/-- Almost everywhere on `[0, T]`, `∂_e f(t, v[λ](t)) = λ(t)`. -/
theorem dualOptConsumption_ae_deriv_eq
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) T)),
      deriv (f t) (dualOptConsumption T f lam t) = lam t := by
  classical
  have hex : ∃ μ L, IsCouplingCost T μ L f := ⟨μ_f, L_f, hf⟩
  have hcoe : (⇑(dualOptConsumption T f lam) : ℝ → ℝ) =ᵐ[volume.restrict (Icc (0 : ℝ) T)]
      fun t ↦ sSup {e : ℝ | deriv (f t) e ≤ lam t} := by
    rw [dualOptConsumption_def, dite_eq_left hex]
    exact MemLp.coeFn_toLp (memLp_dualOpt_raw hex.choose_spec.choose_spec lam)
  filter_upwards [ae_mem_Icc_restrict T, hcoe] with t ht htv
  rw [htv]
  exact (sSup_sublevel_eq_of_isCouplingCost hf ht (lam t)).1

/-- `aggGrad T f (dualOptConsumption T f lam) = lam` in `L²([0, T])`. -/
theorem aggGrad_dualOptConsumption
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    aggGrad T f (dualOptConsumption T f lam) = lam := by
  ext1
  filter_upwards [aggGrad_ae_eq hf (dualOptConsumption T f lam),
    dualOptConsumption_ae_deriv_eq hf lam] with t ht1 ht2
  exact ht1.trans ht2

/-- `v[λ]` is a global minimizer of `v ↦ aggCost T f v - ⟪v, lam⟫` on `L²([0, T])`. -/
theorem isMinOn_aggCost_sub_inner_dualOptConsumption
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    IsMinOn (fun v ↦ aggCost T f v - ⟪v, lam⟫) univ (dualOptConsumption T f lam) := by
  intro v _
  have hsc := strongConvexOn_aggCost hf
  have hd := (hasLipschitzGrad_aggCost hf).hasFDerivAt (dualOptConsumption T f lam)
  have htan := hsc.add_inner_add_half_le_of_hasFDerivAt hd v
  rw [aggGrad_dualOptConsumption hf lam] at htan
  have hnn : 0 ≤ μ_f / 2 * ‖v - dualOptConsumption T f lam‖ ^ 2 := by
    have := hf.pos_mu
    positivity
  have hcomm : ⟪lam, v - dualOptConsumption T f lam⟫ =
      ⟪v, lam⟫ - ⟪dualOptConsumption T f lam, lam⟫ := by
    rw [inner_sub_right, real_inner_comm lam v, real_inner_comm lam _]
  rw [hcomm] at htan
  change aggCost T f (dualOptConsumption T f lam) - ⟪dualOptConsumption T f lam, lam⟫ ≤
    aggCost T f v - ⟪v, lam⟫
  have h1 : aggCost T f (dualOptConsumption T f lam) +
      (⟪v, lam⟫ - ⟪dualOptConsumption T f lam, lam⟫) ≤ aggCost T f v := by
    linarith [htan, hnn]
  linarith [h1]

/-- Uniqueness of the global minimizer `v[λ]` of `v ↦ aggCost T f v - ⟪v, lam⟫`. -/
theorem eq_dualOptConsumption_of_isMinOn
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)))
    {v : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))}
    (hv : IsMinOn (fun w ↦ aggCost T f w - ⟪w, lam⟫) univ v) :
    v = dualOptConsumption T f lam := by
  have hsc : StrongConvexOn univ μ_f (fun w ↦ aggCost T f w - ⟪w, lam⟫) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := (strongConvexOn_aggCost hf).2 hx hy ha hb hab
    have h2 : a * ⟪x, lam⟫ + b * ⟪y, lam⟫ = ⟪a • x + b • y, lam⟫ := by
      simp only [inner_add_left, real_inner_smul_left]
    simp only [smul_eq_mul] at h1 ⊢
    linarith
  exact (hsc.strictConvexOn hf.pos_mu).eq_of_isMinOn hv
    (isMinOn_aggCost_sub_inner_dualOptConsumption hf lam) (mem_univ v) (mem_univ _)

/-- `fenchelConjugate (innerₗ H) (fun v ↦ (aggCost T f v : EReal)) lam ≠ ⊤` for every `λ`. -/
theorem fenchelConjugate_aggCost_ne_top
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))))
      (fun v ↦ (aggCost T f v : EReal)) lam ≠ ⊤ := by
  rw [← aggGrad_dualOptConsumption hf lam]
  exact TauCeti.fenchelConjugate_coe_grad_ne_top
    ((strongConvexOn_aggCost hf).convexOn fun r ↦
      mul_nonneg (div_nonneg hf.pos_mu.le zero_le_two) (sq_nonneg r))
    ((hasLipschitzGrad_aggCost hf).hasFDerivAt (dualOptConsumption T f lam))

/-- Exact conjugate value `F⋆(λ) = ⟪v[λ], λ⟫ - F(v[λ])`. -/
theorem aggCostConj_eq
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    aggCostConj T f lam =
      ⟪dualOptConsumption T f lam, lam⟫ - aggCost T f (dualOptConsumption T f lam) := by
  rw [aggCostConj_def]
  conv_lhs => rw [← aggGrad_dualOptConsumption hf lam]
  rw [TauCeti.toReal_fenchelConjugate_coe_grad
      ((strongConvexOn_aggCost hf).convexOn fun r ↦
        mul_nonneg (div_nonneg hf.pos_mu.le zero_le_two) (sq_nonneg r))
      ((hasLipschitzGrad_aggCost hf).hasFDerivAt (dualOptConsumption T f lam)),
    aggGrad_dualOptConsumption hf lam]

/-- `aggCostConj T f` is `(1 / L_f)`-strongly convex on `L²([0, T])`. -/
theorem strongConvexOn_aggCostConj : StrongConvexOn univ (1 / L_f) (aggCostConj T f) := by
  have hsc := TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad hf.pos_L
    ((strongConvexOn_aggCost hf).convexOn fun r ↦
      mul_nonneg (div_nonneg hf.pos_mu.le zero_le_two) (sq_nonneg r))
    (hasLipschitzGrad_aggCost hf)
  have hdom :
      {lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)) |
        TauCeti.fenchelConjugate (innerₗ (Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))))
          (fun v ↦ (aggCost T f v : EReal)) lam ≠ ⊤} = univ :=
    eq_univ_iff_forall.mpr (fenchelConjugate_aggCost_ne_top hf)
  rwa [hdom] at hsc

/-- `-aggCostConj T f` is `(1 / L_f)`-strongly concave on `L²([0, T])`. -/
theorem strongConcaveOn_neg_aggCostConj :
    StrongConcaveOn univ (1 / L_f) (fun lam ↦ -aggCostConj T f lam) :=
  (strongConvexOn_aggCostConj hf).neg

/-- Global `(1 / μ_f)`-Lipschitz continuity of `dualOptConsumption T f` on `L²([0, T])`. -/
theorem lipschitz_dualOptConsumption
    (lam₁ lam₂ : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ‖dualOptConsumption T f lam₁ - dualOptConsumption T f lam₂‖ ≤
      (1 / μ_f) * ‖lam₁ - lam₂‖ := by
  set v₁ := dualOptConsumption T f lam₁
  set v₂ := dualOptConsumption T f lam₂
  have hsc := strongConvexOn_aggCost hf
  have hd₁ := (hasLipschitzGrad_aggCost hf).hasFDerivAt v₁
  have hd₂ := (hasLipschitzGrad_aggCost hf).hasFDerivAt v₂
  have h₁ := hsc.add_inner_add_half_le_of_hasFDerivAt hd₁ v₂
  have h₂ := hsc.add_inner_add_half_le_of_hasFDerivAt hd₂ v₁
  rw [aggGrad_dualOptConsumption hf lam₁] at h₁
  rw [aggGrad_dualOptConsumption hf lam₂] at h₂
  rw [norm_sub_rev v₂ v₁] at h₁
  have hin : ⟪lam₁, v₂ - v₁⟫ + ⟪lam₂, v₁ - v₂⟫ = -⟪lam₁ - lam₂, v₁ - v₂⟫ := by
    rw [show v₂ - v₁ = -(v₁ - v₂) by abel, inner_neg_right, inner_sub_left]
    ring
  have hcoerc : μ_f * ‖v₁ - v₂‖ ^ 2 ≤ ⟪lam₁ - lam₂, v₁ - v₂⟫ := by linarith
  have hcs : μ_f * ‖v₁ - v₂‖ ^ 2 ≤ ‖lam₁ - lam₂‖ * ‖v₁ - v₂‖ :=
    hcoerc.trans (real_inner_le_norm _ _)
  by_cases h0 : ‖v₁ - v₂‖ = 0
  · rw [h0]
    exact mul_nonneg (one_div_nonneg.mpr hf.pos_mu.le) (norm_nonneg _)
  · have hpos : 0 < ‖v₁ - v₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : μ_f * ‖v₁ - v₂‖ ≤ ‖lam₁ - lam₂‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs) hpos
    rw [one_div_mul_eq_div, le_div_iff₀ hf.pos_mu, mul_comm]
    exact hmul

/-- Fréchet differentiability of `aggCostConj T f` with gradient `dualOptConsumption T f lam`. -/
theorem hasFDerivAt_aggCostConj
    (lam : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T))) :
    HasFDerivAt (aggCostConj T f) (innerSL ℝ (dualOptConsumption T f lam)) lam := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbound : ∀ h : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) T)),
      ‖aggCostConj T f (lam + h) - aggCostConj T f lam -
          innerSL ℝ (dualOptConsumption T f lam) h‖ ≤ (1 / μ_f) * ‖h‖ ^ 2 := by
    intro h
    set v₀ := dualOptConsumption T f lam
    set v₁ := dualOptConsumption T f (lam + h)
    have hupper : aggCostConj T f (lam + h) - aggCostConj T f lam ≤ ⟪v₁, h⟫ := by
      have hmin : aggCost T f v₀ - ⟪v₀, lam⟫ ≤ aggCost T f v₁ - ⟪v₁, lam⟫ :=
        isMinOn_aggCost_sub_inner_dualOptConsumption hf lam (mem_univ v₁)
      rw [aggCostConj_eq hf (lam + h), aggCostConj_eq hf lam, inner_add_right]
      linarith
    have hlower : ⟪v₀, h⟫ ≤ aggCostConj T f (lam + h) - aggCostConj T f lam := by
      have hmin : aggCost T f v₁ - ⟪v₁, lam + h⟫ ≤ aggCost T f v₀ - ⟪v₀, lam + h⟫ :=
        isMinOn_aggCost_sub_inner_dualOptConsumption hf (lam + h) (mem_univ v₀)
      rw [aggCostConj_eq hf (lam + h), aggCostConj_eq hf lam]
      simp_rw [inner_add_right] at hmin ⊢
      linarith
    have habs : |aggCostConj T f (lam + h) - aggCostConj T f lam - innerSL ℝ v₀ h| ≤
        |⟪v₁ - v₀, h⟫| := by
      rw [innerSL_apply_apply, inner_sub_left, abs_of_nonneg (sub_nonneg.mpr hlower)]
      exact (sub_le_sub_right hupper _).trans (le_abs_self _)
    have hlip := lipschitz_dualOptConsumption hf (lam + h) lam
    rw [add_sub_cancel_left] at hlip
    calc ‖aggCostConj T f (lam + h) - aggCostConj T f lam - innerSL ℝ v₀ h‖
        = |aggCostConj T f (lam + h) - aggCostConj T f lam - innerSL ℝ v₀ h| := Real.norm_eq_abs _
      _ ≤ |⟪v₁ - v₀, h⟫| := habs
      _ ≤ ‖v₁ - v₀‖ * ‖h‖ := abs_real_inner_le_norm _ _
      _ ≤ ((1 / μ_f) * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg h)
      _ = (1 / μ_f) * ‖h‖ ^ 2 := by ring
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  refine Metric.eventually_nhds_iff.mpr ⟨c * μ_f, mul_pos hc hf.pos_mu, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have h1 : (1 / μ_f) * ‖h‖ ≤ c := by
    rw [one_div_mul_eq_div, div_le_iff₀ hf.pos_mu]
    exact hh.le
  calc ‖aggCostConj T f (lam + h) - aggCostConj T f lam -
          innerSL ℝ (dualOptConsumption T f lam) h‖
      ≤ (1 / μ_f) * ‖h‖ ^ 2 := hbound h
    _ = ((1 / μ_f) * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg h)

/-- Global `(1 / μ_f)`-smoothness of `aggCostConj T f` with gradient `dualOptConsumption T f`. -/
theorem hasLipschitzGrad_aggCostConj :
    TauCeti.HasLipschitzGrad (1 / μ_f) (aggCostConj T f) (dualOptConsumption T f) :=
  ⟨one_div_nonneg.mpr hf.pos_mu.le, hasFDerivAt_aggCostConj hf, lipschitz_dualOptConsumption hf⟩

end DualOptTheorems

/-- Section 5 quadratic signal-tracking witness `f t e = κ * (e - r t) ^ 2` (`κ > 0`, `r` continuous
on `[0, T]`, `T > 0`) satisfies `IsCouplingCost T (2 * κ) (2 * κ)`. -/
theorem isCouplingCost_quad_tracking {T κ : ℝ} {r : ℝ → ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (hr : ContinuousOn r (Icc (0 : ℝ) T)) :
    IsCouplingCost T (2 * κ) (2 * κ) (fun t e ↦ κ * (e - r t) ^ 2) := by
  have hderiv_fn : ∀ t e : ℝ, deriv (fun x : ℝ ↦ κ * (x - r t) ^ 2) e = 2 * κ * (e - r t) := by
    intro t e
    have hd : HasDerivAt (fun x : ℝ ↦ κ * (x - r t) ^ 2) (2 * κ * (e - r t)) e := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - r t) 1 e := (hasDerivAt_id e).sub_const (r t)
      convert ((h1.pow 2).const_mul κ) using 1
      ring
    exact hd.deriv
  refine ⟨hT, by linarith, le_rfl, ?_, fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ e₁ e₂ ↦ ?_, ?_, ?_⟩
  · have hcont : Continuous (Function.uncurry fun (t : Icc (0 : ℝ) T) (e : ℝ) ↦
        κ * (e - r t) ^ 2) := by
      have hr_sub : Continuous (fun p : Icc (0 : ℝ) T × ℝ ↦ r p.1) :=
        hr.comp_continuous continuous_subtype_val.fst' fun p ↦ p.1.2
      exact continuous_const.mul ((continuous_snd.sub hr_sub).pow 2)
    exact hcont.lowerSemicontinuous
  · exact contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  · rw [strongConvexOn_iff_convex]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul]
    have hexp : ∀ z : ℝ, κ * (z - r t) ^ 2 - (2 * κ) / 2 * z ^ 2 =
        -2 * κ * r t * z + κ * (r t) ^ 2 := fun z ↦ by ring
    rw [hexp, hexp, hexp]
    have hcoeff : a * (-2 * κ * r t * x + κ * r t ^ 2) + b * (-2 * κ * r t * y + κ * r t ^ 2) =
        -2 * κ * r t * (a * x + b * y) + (a + b) * (κ * r t ^ 2) := by ring
    rw [hcoeff, hab, one_mul]
  · rw [hderiv_fn, hderiv_fn]
    have hdiff : 2 * κ * (e₁ - r t) - 2 * κ * (e₂ - r t) = 2 * κ * (e₁ - e₂) := by ring
    rw [hdiff, abs_mul, abs_of_pos (by linarith : 0 < 2 * κ)]
  · have hcont : ContinuousOn (fun t : ℝ ↦ κ * (0 - r t) ^ 2) (Icc 0 T) :=
      continuousOn_const.mul ((continuousOn_const.sub hr).pow 2)
    exact hcont.integrableOn_Icc
  · have heq : (fun t ↦ deriv (fun x ↦ κ * (x - r t) ^ 2) 0) = fun t ↦ -2 * κ * r t := by
      ext t; rw [hderiv_fn]; ring
    rw [heq]
    have hcont : ContinuousOn (fun t ↦ -2 * κ * r t) (Icc 0 T) :=
      continuousOn_const.mul hr
    have hint2 : IntegrableOn (fun t ↦ ‖-2 * κ * r t‖ ^ 2) (Icc 0 T) volume :=
      (hcont.norm.pow 2).integrableOn_Icc
    exact (memLp_two_iff_integrable_sq_norm
      (hcont.aestronglyMeasurable measurableSet_Icc)).mpr hint2

end AggregateCoupling

end Papers.arxiv_2511_01500.MeanFieldPDMP

end
