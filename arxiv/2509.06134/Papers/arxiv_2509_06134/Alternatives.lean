module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Cabaña, E. M. Cabaña, "Brownian sheet
   and uniformity tests on the hypercube", arXiv:2509.06134, https://arxiv.org/abs/2509.06134v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Probability.Copula.Archimedean.Families
public import PaperLib.Probability.EmpiricalProcess.PinnedBridge
public import PaperLib.Probability.Cdf.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Copula, Beta, and Normal Copula Alternatives for Hypercube Uniformity Tests

This module formalizes the alternative distributions used in Section 4 of
A. Cabaña and E. M. Cabaña, *"Brownian sheet and uniformity tests on the hypercube"*
(`arXiv:2509.06134v1`):

1. **Ali–Mikhail–Haq (AMH) bivariate copula** (`\label{compar}`, item 1):
   `C_θ(u, v) = u v / (1 - θ (1 - u) (1 - v))` for `θ ∈ [-1, 1)`, proved to be a bivariate
   copula (`isCopula_amhFun`, `amhCopula`) reducing to `Copula.indep` at `θ = 0`.
2. **Farlie–Gumbel–Morgenstern (FGM) bivariate copula** (`\label{compar}`, item 2):
   `C_θ(u, v) = u v + θ u v (1 - u) (1 - v)` for `θ ∈ [-1, 1]` (`fgmCopula`), specializing
   `ProbabilityTheory.Copula.fgm` and reducing to `Copula.indep` at `θ = 0`.
3. **Full-range Clayton bivariate copula** (`\label{compar}`, item 3):
   `C_θ(u, v) = max(u^{-θ} + v^{-θ} - 1, 0)^{-1/θ}` for `θ ∈ [-1, ∞) \ {0}`, proved to be a
   bivariate copula (`isCopula_claytonFullFun`, `claytonCopula`) via `Copula.clayton` for `θ > 0`
   and via convexity of `t ↦ max(t, 0)^{-1/θ}` for `-1 ≤ θ < 0`, recovering `Copula.frechetLower`
   at `θ = -1`.
4. **Plackett bivariate copula and source erratum** (`\label{compar}`, item 4):
   formalization of the literal formula `literalPlackettFun` from `ARXIV.tex` together with an
   explicit counterexample at `θ = 5, (u, v) = (1, 1)` (`not_isCopula_literalPlackett`), and the
   repaired Plackett copula (`isCopula_plackettFun`, `plackettCopula`) for `θ > 0`, reducing to
   `Copula.indep` at `θ = 1`.
5. **I.i.d. `Beta(α, β)` hypercube alternatives**:
   the product probability measure `iidBetaCubeLaw p α β` on `Cube01 p` for `α, β > 0`,
   specializing to `volume` at `(α, β) = (1, 1)`.
6. **Equicorrelated `p`-dimensional Gaussian copula alternatives**:
   positive semidefiniteness of the equicorrelation matrix `equicorrMatrix p ρ` for
   `-1 / (p - 1) ≤ ρ ≤ 1` (`p ≥ 2`), the pushforward law `normalCopulaLaw p ρ` on `Cube01 p`
   under the componentwise standard normal CDF, specialization to `volume` at `ρ = 0`, and
   uniformity of every one-dimensional marginal.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal unitInterval

namespace Papers.arxiv_2509_06134

/-! ### 1. Ali–Mikhail–Haq (AMH) Bivariate Copula -/

/-- The **Ali–Mikhail–Haq (AMH) bivariate copula function**
`C_θ(u, v) = u v / (1 - θ (1 - u) (1 - v))` for `θ ∈ [-1, 1)`. -/
def amhFun (θ : ℝ) (u v : unitInterval) : ℝ :=
  (u : ℝ) * (v : ℝ) / (1 - θ * (1 - (u : ℝ)) * (1 - (v : ℝ)))

/-- Definitional unfolding of `amhFun`. -/
theorem amhFun_def (θ : ℝ) (u v : unitInterval) :
    amhFun θ u v = (u : ℝ) * (v : ℝ) / (1 - θ * (1 - (u : ℝ)) * (1 - (v : ℝ))) := (rfl)

/-- Pointwise evaluation of `amhFun`. -/
@[simp] theorem amhFun_apply (θ : ℝ) (u v : unitInterval) :
    amhFun θ u v = (u : ℝ) * (v : ℝ) / (1 - θ * (1 - (u : ℝ)) * (1 - (v : ℝ))) := (rfl)

private lemma amh_denom_pos {θ : ℝ} (hθ : θ < 1) (u v : unitInterval) :
    0 < 1 - θ * (1 - (u : ℝ)) * (1 - (v : ℝ)) := by
  have ha : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr (unitInterval.le_one u)
  have hb : 0 ≤ 1 - (v : ℝ) := sub_nonneg.mpr (unitInterval.le_one v)
  have hab_le : (1 - (u : ℝ)) * (1 - (v : ℝ)) ≤ 1 := by
    nlinarith [unitInterval.nonneg u, unitInterval.nonneg v]
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · nlinarith [mul_nonneg ha hb]
  · nlinarith [mul_nonneg ha hb]

private lemma amh_rect_numerator_nonneg {θ : ℝ} (hθ : θ ∈ Set.Ico (-1 : ℝ) 1)
    {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0 : ℝ) 1)
    (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0 : ℝ) 1)
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ u₂ * v₂ * (1 - θ * (1 - u₂) * (1 - v₁)) * (1 - θ * (1 - u₁) * (1 - v₂)) *
          (1 - θ * (1 - u₁) * (1 - v₁)) -
        u₂ * v₁ * (1 - θ * (1 - u₂) * (1 - v₂)) * (1 - θ * (1 - u₁) * (1 - v₂)) *
          (1 - θ * (1 - u₁) * (1 - v₁)) -
        u₁ * v₂ * (1 - θ * (1 - u₂) * (1 - v₂)) * (1 - θ * (1 - u₂) * (1 - v₁)) *
          (1 - θ * (1 - u₁) * (1 - v₁)) +
        u₁ * v₁ * (1 - θ * (1 - u₂) * (1 - v₂)) * (1 - θ * (1 - u₂) * (1 - v₁)) *
          (1 - θ * (1 - u₁) * (1 - v₂)) := by
  set a₁ := 1 - u₁; set a₂ := 1 - u₂; set b₁ := 1 - v₁; set b₂ := 1 - v₂
  have ha₁ : 0 ≤ a₁ := sub_nonneg.mpr hu₁.2
  have ha₂ : 0 ≤ a₂ := sub_nonneg.mpr hu₂.2
  have hb₁ : 0 ≤ b₁ := sub_nonneg.mpr hv₁.2
  have hb₂ : 0 ≤ b₂ := sub_nonneg.mpr hv₂.2
  set c₁ := 1 - a₁ - a₂ - b₁ - b₂
  set c₂ := a₁ * a₂ * b₁ * b₂ + a₁ * a₂ * (1 - v₁ * v₂) + b₁ * b₂ * (1 - u₁ * u₂)
  set c₃ := -(a₁ * a₂ * b₁ * b₂)
  set q₁ := u₁ * v₁ * v₂ * a₂ + u₂ * v₁ * v₂ + u₁ * u₂ * v₁ * b₂ + u₁ * u₂ * v₂
  have hnum_eq :
      u₂ * v₂ * (1 - θ * a₂ * b₁) * (1 - θ * a₁ * b₂) * (1 - θ * a₁ * b₁) -
      u₂ * v₁ * (1 - θ * a₂ * b₂) * (1 - θ * a₁ * b₂) * (1 - θ * a₁ * b₁) -
      u₁ * v₂ * (1 - θ * a₂ * b₂) * (1 - θ * a₂ * b₁) * (1 - θ * a₁ * b₁) +
      u₁ * v₁ * (1 - θ * a₂ * b₂) * (1 - θ * a₂ * b₁) * (1 - θ * a₁ * b₂) =
      (u₂ - u₁) * (v₂ - v₁) * (1 + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3) := by
    dsimp [c₁, c₂, c₃, a₁, a₂, b₁, b₂]; ring
  rw [hnum_eq]
  refine mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)) ?_
  have hc₂ : 0 ≤ c₂ := by
    have hvv : 0 ≤ 1 - v₁ * v₂ := by nlinarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2]
    have huu : 0 ≤ 1 - u₁ * u₂ := by nlinarith [hu₁.1, hu₁.2, hu₂.1, hu₂.2]
    exact add_nonneg
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha₁ ha₂) hb₁) hb₂)
        (mul_nonneg (mul_nonneg ha₁ ha₂) hvv))
      (mul_nonneg (mul_nonneg hb₁ hb₂) huu)
  have hnc₃ : 0 ≤ -c₃ := by dsimp [c₃]; rw [neg_neg]; positivity
  rcases le_or_gt θ 0 with hθ0 | hθ0
  · set s := -θ
    have hs0 : 0 ≤ s := neg_nonneg.mpr hθ0
    have hs1 : 0 ≤ 1 - s := by dsimp [s]; linarith [hθ.1]
    have hpoly : 1 + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 =
        (1 - s) + (a₁ + a₂ + b₁ + b₂) * s + c₂ * s ^ 2 + (-c₃) * s ^ 3 := by
      dsimp [s, c₁]; ring
    rw [hpoly]; positivity
  · have hq₁ : 0 ≤ q₁ := by
      dsimp [q₁]; have := hu₁.1; have := hu₂.1; have := hv₁.1; have := hv₂.1; positivity
    have hcorner : 0 ≤ u₁ + u₂ + v₁ + v₂ - 1 + (-c₃) := by
      dsimp [c₃]; rw [neg_neg]
      have hab_nonneg : 0 ≤ a₁ * a₂ * b₁ * b₂ :=
        mul_nonneg (mul_nonneg (mul_nonneg ha₁ ha₂) hb₁) hb₂
      have ha12 : 1 - u₁ - u₂ ≤ a₁ * a₂ := by dsimp [a₁, a₂]; nlinarith [hu₁.1, hu₂.1]
      have hb12 : 1 - v₁ - v₂ ≤ b₁ * b₂ := by dsimp [b₁, b₂]; nlinarith [hv₁.1, hv₂.1]
      rcases le_or_gt 0 (1 - u₁ - u₂) with hsu | hsu
      · rcases le_or_gt 0 (1 - v₁ - v₂) with hsv | hsv
        · have hprod := mul_le_mul ha12 hb12 hsv (mul_nonneg ha₁ ha₂)
          have hu_sum : 0 ≤ u₁ + u₂ := add_nonneg hu₁.1 hu₂.1
          have hv_sum : 0 ≤ v₁ + v₂ := add_nonneg hv₁.1 hv₂.1
          nlinarith [mul_nonneg hu_sum hv_sum]
        · linarith [hu₁.1, hu₂.1]
      · linarith [hv₁.1, hv₂.1]
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
    have hpoly : 1 + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 =
        (1 - θ) * ((1 - θ) ^ 2 + θ * (1 - θ) * (u₁ + u₂ + v₁ + v₂) +
          θ ^ 2 * (q₁ + (u₁ + u₂ + v₁ + v₂ - 1 + (-c₃)))) + θ ^ 3 * q₁ := by
      dsimp [q₁, c₁, c₂, c₃, a₁, a₂, b₁, b₂]; ring
    rw [hpoly]; have := hu₁.1; have := hu₂.1; have := hv₁.1; have := hv₂.1; positivity

/-- For every `θ ∈ [-1, 1)`, `amhFun θ` satisfies `ProbabilityTheory.IsCopula`. -/
theorem isCopula_amhFun {θ : ℝ} (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) : IsCopula (amhFun θ) := by
  rw [isCopula_iff]
  refine ⟨fun u ↦ by simp, fun v ↦ by simp, fun u ↦ ?_, fun v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · simp [amhFun]
  · simp [amhFun]
  · simp only [amhFun_apply]
    set d₂₂ := 1 - θ * (1 - (u₂ : ℝ)) * (1 - (v₂ : ℝ))
    set d₂₁ := 1 - θ * (1 - (u₂ : ℝ)) * (1 - (v₁ : ℝ))
    set d₁₂ := 1 - θ * (1 - (u₁ : ℝ)) * (1 - (v₂ : ℝ))
    set d₁₁ := 1 - θ * (1 - (u₁ : ℝ)) * (1 - (v₁ : ℝ))
    have hd₂₂ : 0 < d₂₂ := amh_denom_pos hθ.2 u₂ v₂
    have hd₂₁ : 0 < d₂₁ := amh_denom_pos hθ.2 u₂ v₁
    have hd₁₂ : 0 < d₁₂ := amh_denom_pos hθ.2 u₁ v₂
    have hd₁₁ : 0 < d₁₁ := amh_denom_pos hθ.2 u₁ v₁
    have hrew :
        (u₂ : ℝ) * v₂ / d₂₂ - (u₂ : ℝ) * v₁ / d₂₁ -
          (u₁ : ℝ) * v₂ / d₁₂ + (u₁ : ℝ) * v₁ / d₁₁ =
        ((u₂ : ℝ) * v₂ * d₂₁ * d₁₂ * d₁₁ - (u₂ : ℝ) * v₁ * d₂₂ * d₁₂ * d₁₁ -
          (u₁ : ℝ) * v₂ * d₂₂ * d₂₁ * d₁₁ + (u₁ : ℝ) * v₁ * d₂₂ * d₂₁ * d₁₂) /
          (d₂₂ * d₂₁ * d₁₂ * d₁₁) := by
      field_simp [hd₂₂.ne', hd₂₁.ne', hd₁₂.ne', hd₁₁.ne']
    rw [hrew]
    exact div_nonneg
      (amh_rect_numerator_nonneg hθ u₁.2 u₂.2 v₁.2 v₂.2 hu hv) (by positivity)

/-- The **Ali–Mikhail–Haq (AMH) bivariate copula** for `θ ∈ [-1, 1)`. -/
def amhCopula (θ : ℝ) (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) : Copula :=
  Copula.ofIsCopula (amhFun θ) (isCopula_amhFun hθ)

/-- Definitional unfolding of `amhCopula`. -/
theorem amhCopula_def (θ : ℝ) (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) :
    amhCopula θ hθ = Copula.ofIsCopula (amhFun θ) (isCopula_amhFun hθ) := (rfl)

/-- Pointwise evaluation of `amhCopula`. -/
@[simp] theorem amhCopula_apply (θ : ℝ) (hθ : θ ∈ Set.Ico (-1 : ℝ) 1) (u v : unitInterval) :
    amhCopula θ hθ u v = (u : ℝ) * (v : ℝ) / (1 - θ * (1 - (u : ℝ)) * (1 - (v : ℝ))) := by
  rw [amhCopula_def, Copula.ofIsCopula_apply, amhFun_apply]

/-- At `θ = 0`, the AMH copula reduces to the independence copula `Copula.indep`. -/
@[simp] theorem amhCopula_zero (h0 : (0 : ℝ) ∈ Set.Ico (-1 : ℝ) 1) :
    amhCopula 0 h0 = Copula.indep := by
  ext u v; simp [amhCopula_apply, Copula.indep_apply]

/-! ### 2. Farlie–Gumbel–Morgenstern (FGM) Bivariate Copula -/

/-- The **Farlie–Gumbel–Morgenstern (FGM) bivariate copula**
`C_θ(u, v) = u v + θ u v (1 - u)(1 - v)` for `θ ∈ [-1, 1]`. -/
def fgmCopula (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : Copula :=
  Copula.fgm θ hθ

/-- Definitional unfolding of `fgmCopula`. -/
theorem fgmCopula_def (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    fgmCopula θ hθ = Copula.fgm θ hθ := (rfl)

/-- Pointwise evaluation of `fgmCopula`. -/
@[simp] theorem fgmCopula_apply (θ : ℝ) (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (u v : unitInterval) :
    fgmCopula θ hθ u v = (u : ℝ) * v + θ * u * v * (1 - u) * (1 - v) :=
  Copula.fgm_apply θ hθ u v

/-- At `θ = 0`, the FGM copula reduces to the independence copula `Copula.indep`. -/
@[simp] theorem fgmCopula_zero (h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1) :
    fgmCopula 0 h0 = Copula.indep := by
  ext u v; simp [fgmCopula_apply, Copula.indep_apply]

/-! ### 3. Full-Range Clayton Bivariate Copula -/

/-- The **full-range Clayton bivariate copula function**
`C_θ(u, v) = max(u^{-θ} + v^{-θ} - 1, 0)^{-1/θ}` for `θ ∈ [-1, ∞) \ {0}` (with boundary
guard `0` when `u = 0` or `v = 0` to match the continuous limit for `θ > 0`). -/
def claytonFullFun (θ : ℝ) (u v : unitInterval) : ℝ :=
  if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0
  else (max ((u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1) 0) ^ (-1 / θ)

/-- Definitional unfolding of `claytonFullFun`. -/
theorem claytonFullFun_def (θ : ℝ) (u v : unitInterval) :
    claytonFullFun θ u v =
      if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0
      else (max ((u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1) 0) ^ (-1 / θ) := (rfl)

/-- Pointwise evaluation of `claytonFullFun`. -/
@[simp] theorem claytonFullFun_apply (θ : ℝ) (u v : unitInterval) :
    claytonFullFun θ u v =
      if (u : ℝ) = 0 ∨ (v : ℝ) = 0 then 0
      else (max ((u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1) 0) ^ (-1 / θ) := (rfl)

/-- For `-1 ≤ θ < 0`, the raw expression `(max (u^{-θ} + v^{-θ} - 1) 0)^{-1/θ}` already
vanishes on `{u = 0} ∪ {v = 0}`, so `claytonFullFun θ` agrees with it everywhere. -/
theorem claytonFullFun_of_neg {θ : ℝ} (hθ : θ < 0) (u v : unitInterval) :
    claytonFullFun θ u v = (max ((u : ℝ) ^ (-θ) + (v : ℝ) ^ (-θ) - 1) 0) ^ (-1 / θ) := by
  have hp : 0 < -θ := neg_pos.mpr hθ
  have hq : 0 < -1 / θ := div_pos_of_neg_of_neg (by norm_num) hθ
  rw [claytonFullFun_apply]
  split_ifs with h0
  · rcases h0 with hu | hv
    · have hv_le : (v : ℝ) ^ (-θ) ≤ 1 :=
        Real.rpow_le_one (unitInterval.nonneg v) (unitInterval.le_one v) hp.le
      rw [hu, Real.zero_rpow hp.ne', zero_add, max_eq_right (by linarith), Real.zero_rpow hq.ne']
    · have hu_le : (u : ℝ) ^ (-θ) ≤ 1 :=
        Real.rpow_le_one (unitInterval.nonneg u) (unitInterval.le_one u) hp.le
      rw [hv, Real.zero_rpow hp.ne', add_zero, max_eq_right (by linarith), Real.zero_rpow hq.ne']
  · rfl

private lemma convexOn_max_zero_rpow {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (max t 0) ^ q) := by
  have hmax : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max t 0) :=
    (convexOn_id convex_univ).sup (convexOn_const 0 convex_univ)
  have himg : ((fun t : ℝ ↦ max t 0) '' Set.univ) = Set.Ici (0 : ℝ) := by
    ext x
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ici]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ le_max_right t 0, fun hx ↦ ⟨x, max_eq_left hx⟩⟩
  have hrpow : ConvexOn ℝ ((fun t : ℝ ↦ max t 0) '' Set.univ) (fun x : ℝ ↦ x ^ q) := by
    rw [himg]; exact convexOn_rpow hq
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ q) ((fun t : ℝ ↦ max t 0) '' Set.univ) :=
    fun x ⟨t, _, ht⟩ y _ hxy ↦
      Real.rpow_le_rpow (ht ▸ le_max_right t 0) hxy (zero_le_one.trans hq)
  simpa [Function.comp_def] using hrpow.comp hmax hmono

private lemma convexOn_diff_square_nonneg {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) :
    0 ≤ φ (b + h) - φ b - φ (a + h) + φ a := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · simp
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  set d := b + h - a
  have hd : 0 < d := by dsimp [d]; linarith
  have hcoef1 : (b - a) / d + h / d = 1 := by
    rw [← add_div, show b - a + h = d by dsimp [d]; ring, div_self hd.ne']
  have hcoef2 : h / d + (b - a) / d = 1 := by rw [add_comm]; exact hcoef1
  have h1 := hφ.2 (mem_univ a) (mem_univ (b + h))
    (div_nonneg (sub_nonneg.mpr hab) hd.le) (div_nonneg hh hd.le) hcoef1
  have h2 := hφ.2 (mem_univ a) (mem_univ (b + h))
    (div_nonneg hh hd.le) (div_nonneg (sub_nonneg.mpr hab) hd.le) hcoef2
  have hpt1 : ((b - a) / d) • a + (h / d) • (b + h) = a + h := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      show (b - a) * a + h * (b + h) = (a + h) * d by dsimp [d]; ring,
      mul_div_cancel_right₀ _ hd.ne']
  have hpt2 : (h / d) • a + ((b - a) / d) • (b + h) = b := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      show h * a + (b - a) * (b + h) = b * d by dsimp [d]; ring,
      mul_div_cancel_right₀ _ hd.ne']
  rw [hpt1] at h1
  rw [hpt2] at h2
  simp only [smul_eq_mul] at h1 h2
  have hsum : φ (a + h) + φ b ≤ ((b - a) / d + h / d) * (φ a + φ (b + h)) := by linarith
  rw [hcoef1, one_mul] at hsum
  linarith

/-- For every `θ ∈ [-1, ∞) \ {0}`, `claytonFullFun θ` satisfies `ProbabilityTheory.IsCopula`. -/
theorem isCopula_claytonFullFun {θ : ℝ} (hθ1 : -1 ≤ θ) (hθ0 : θ ≠ 0) :
    IsCopula (claytonFullFun θ) := by
  rw [isCopula_iff]
  rcases lt_or_gt_of_ne hθ0 with hθ_neg | hθ_pos
  · have hp : 0 < -θ := neg_pos.mpr hθ_neg
    have hq : 1 ≤ -1 / θ := by
      rw [le_div_iff_of_neg hθ_neg]; linarith
    refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
    · simp
    · simp
    · simp only [claytonFullFun_of_neg hθ_neg, Icc.coe_one, Real.one_rpow, add_sub_cancel_right]
      rw [max_eq_left (Real.rpow_nonneg (unitInterval.nonneg u) _),
        ← Real.rpow_mul (unitInterval.nonneg u),
        show -θ * (-1 / θ) = 1 by field_simp [hθ0], Real.rpow_one]
    · simp only [claytonFullFun_of_neg hθ_neg, Icc.coe_one, Real.one_rpow, add_sub_cancel_left]
      rw [max_eq_left (Real.rpow_nonneg (unitInterval.nonneg v) _),
        ← Real.rpow_mul (unitInterval.nonneg v),
        show -θ * (-1 / θ) = 1 by field_simp [hθ0], Real.rpow_one]
    · simp only [claytonFullFun_of_neg hθ_neg]
      have hu_rpow : (u₁ : ℝ) ^ (-θ) ≤ (u₂ : ℝ) ^ (-θ) :=
        Real.rpow_le_rpow (unitInterval.nonneg u₁) hu hp.le
      have hv_rpow : (v₁ : ℝ) ^ (-θ) ≤ (v₂ : ℝ) ^ (-θ) :=
        Real.rpow_le_rpow (unitInterval.nonneg v₁) hv hp.le
      have hconv := convexOn_diff_square_nonneg (convexOn_max_zero_rpow hq)
        (a := (u₁ : ℝ) ^ (-θ) + (v₁ : ℝ) ^ (-θ) - 1)
        (b := (u₂ : ℝ) ^ (-θ) + (v₁ : ℝ) ^ (-θ) - 1)
        (h := (v₂ : ℝ) ^ (-θ) - (v₁ : ℝ) ^ (-θ))
        (by linarith) (sub_nonneg.mpr hv_rpow)
      have hb_eq : (u₂ : ℝ) ^ (-θ) + (v₁ : ℝ) ^ (-θ) - 1 +
          ((v₂ : ℝ) ^ (-θ) - (v₁ : ℝ) ^ (-θ)) =
          (u₂ : ℝ) ^ (-θ) + (v₂ : ℝ) ^ (-θ) - 1 := by ring
      have ha_eq : (u₁ : ℝ) ^ (-θ) + (v₁ : ℝ) ^ (-θ) - 1 +
          ((v₂ : ℝ) ^ (-θ) - (v₁ : ℝ) ^ (-θ)) =
          (u₁ : ℝ) ^ (-θ) + (v₂ : ℝ) ^ (-θ) - 1 := by ring
      rw [hb_eq, ha_eq] at hconv
      linarith
  · have heq : claytonFullFun θ = Copula.clayton θ hθ_pos := by
      ext u v
      rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
      · have hu' : u = 0 := Subtype.ext hu0.symm
        simp [hu', claytonFullFun_apply]
      rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
      · have hv' : v = 0 := Subtype.ext hv0.symm
        simp [hv', claytonFullFun_apply]
      simp only [claytonFullFun_apply, hu.ne', hv.ne', or_self, ↓reduceIte,
        Copula.clayton_apply_of_pos hθ_pos hu hv]
      have hu_ge : 1 ≤ (u : ℝ) ^ (-θ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu (unitInterval.le_one u) (by linarith)
      have hv_ge : 1 ≤ (v : ℝ) ^ (-θ) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv (unitInterval.le_one v) (by linarith)
      rw [max_eq_left (by linarith)]
    rw [heq]; exact isCopula_iff.mp (Copula.clayton θ hθ_pos).isCopula

/-- The **full-range Clayton bivariate copula** for `θ ∈ [-1, ∞) \ {0}`. -/
def claytonCopula (θ : ℝ) (hθ1 : -1 ≤ θ) (hθ0 : θ ≠ 0) : Copula :=
  Copula.ofIsCopula (claytonFullFun θ) (isCopula_claytonFullFun hθ1 hθ0)

/-- Definitional unfolding of `claytonCopula`. -/
theorem claytonCopula_def (θ : ℝ) (hθ1 : -1 ≤ θ) (hθ0 : θ ≠ 0) :
    claytonCopula θ hθ1 hθ0 =
      Copula.ofIsCopula (claytonFullFun θ) (isCopula_claytonFullFun hθ1 hθ0) := (rfl)

/-- Pointwise evaluation of `claytonCopula`. -/
@[simp] theorem claytonCopula_apply (θ : ℝ) (hθ1 : -1 ≤ θ) (hθ0 : θ ≠ 0) (u v : unitInterval) :
    claytonCopula θ hθ1 hθ0 u v = claytonFullFun θ u v :=
  Copula.ofIsCopula_apply _ _ u v

/-- For `θ > 0`, `claytonCopula` agrees with `ProbabilityTheory.Copula.clayton`. -/
theorem claytonCopula_of_pos {θ : ℝ} (hθ : 0 < θ) :
    claytonCopula θ (by linarith) hθ.ne' = Copula.clayton θ hθ := by
  ext u v
  rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu
  · have hu' : u = 0 := Subtype.ext hu0.symm; simp [hu']
  rcases eq_or_lt_of_le (unitInterval.nonneg v) with hv0 | hv
  · have hv' : v = 0 := Subtype.ext hv0.symm; simp [hv']
  simp only [claytonCopula_apply, claytonFullFun_apply, hu.ne', hv.ne', or_self, ↓reduceIte,
    Copula.clayton_apply_of_pos hθ hu hv]
  have hu_ge : 1 ≤ (u : ℝ) ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu (unitInterval.le_one u) (by linarith)
  have hv_ge : 1 ≤ (v : ℝ) ^ (-θ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hv (unitInterval.le_one v) (by linarith)
  rw [max_eq_left (by linarith)]

/-- At `θ = -1`, `claytonCopula` specializes to the Fréchet–Hoeffding lower bound
`Copula.frechetLower`. -/
theorem claytonCopula_neg_one :
    claytonCopula (-1) le_rfl (by norm_num) = Copula.frechetLower := by
  ext u v
  simp only [claytonCopula_apply, claytonFullFun_of_neg (by norm_num : (-1 : ℝ) < 0),
    neg_neg, Real.rpow_one, show (-1 : ℝ) / (-1 : ℝ) = 1 by norm_num,
    Copula.frechetLower_apply]

/-! ### 4. Plackett Bivariate Copula and Source Erratum -/

/-- Literal Plackett formula printed in Section 4 of `arXiv:2509.06134v1`:
`C_θ(u, v) = u v` if `θ = 0`, and `(1/2)(θ - 1) A - √(A² - 4 u v (θ - 1))` with
`A = 1 + (u + v)(θ - 1)` otherwise. -/
def literalPlackettFun (θ : ℝ) (u v : unitInterval) : ℝ :=
  if θ = 0 then (u : ℝ) * (v : ℝ)
  else
    let A := 1 + ((u : ℝ) + (v : ℝ)) * (θ - 1)
    (1 / 2) * (θ - 1) * A - Real.sqrt (A ^ 2 - 4 * (u : ℝ) * (v : ℝ) * (θ - 1))

/-- Definitional unfolding of `literalPlackettFun`. -/
theorem literalPlackettFun_def (θ : ℝ) (u v : unitInterval) :
    literalPlackettFun θ u v =
      if θ = 0 then (u : ℝ) * (v : ℝ)
      else
        let A := 1 + ((u : ℝ) + (v : ℝ)) * (θ - 1)
        (1 / 2) * (θ - 1) * A - Real.sqrt (A ^ 2 - 4 * (u : ℝ) * (v : ℝ) * (θ - 1)) := (rfl)

/-- Pointwise evaluation of `literalPlackettFun`. -/
@[simp] theorem literalPlackettFun_apply (θ : ℝ) (u v : unitInterval) :
    literalPlackettFun θ u v =
      if θ = 0 then (u : ℝ) * (v : ℝ)
      else
        let A := 1 + ((u : ℝ) + (v : ℝ)) * (θ - 1)
        (1 / 2) * (θ - 1) * A - Real.sqrt (A ^ 2 - 4 * (u : ℝ) * (v : ℝ) * (θ - 1)) := (rfl)

/-- Explicit value `18 - √65` of `literalPlackettFun 5 1 1` (at the Table 1 parameter `θ = 5`). -/
theorem literalPlackettFun_five_one_one :
    literalPlackettFun 5 1 1 = 18 - Real.sqrt 65 := by
  simp only [literalPlackettFun_apply, show (5 : ℝ) ≠ 0 by norm_num, ↓reduceIte, Icc.coe_one]
  norm_num

/-- **Source erratum witness**: the literal Plackett formula printed in `arXiv:2509.06134v1` is
not a bivariate copula (`literalPlackettFun 5 1 1 = 18 - √65 ≠ 1`). -/
theorem not_isCopula_literalPlackett : ¬ IsCopula (literalPlackettFun 5) := by
  intro h
  have h11 : literalPlackettFun 5 1 1 = 1 := by simpa using (isCopula_iff.mp h).2.2.1 1
  rw [literalPlackettFun_five_one_one] at h11
  have hsq : Real.sqrt 65 = 17 := by linarith
  have h65 : (65 : ℝ) = 289 := by
    calc (65 : ℝ) = Real.sqrt 65 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = 17 ^ 2 := by rw [hsq]
      _ = 289 := by norm_num
  norm_num at h65

/-- The true **Plackett bivariate copula function**
`C_θ(u, v) = (A - √(A² - 4 u v θ (θ - 1))) / (2 (θ - 1))` for `θ > 0`, `θ ≠ 1`, with
`A = 1 + (u + v)(θ - 1)` and `C_1(u, v) = u v`. -/
def plackettFun (θ : ℝ) (u v : unitInterval) : ℝ :=
  if θ = 1 then (u : ℝ) * (v : ℝ)
  else
    let A := 1 + ((u : ℝ) + (v : ℝ)) * (θ - 1)
    (A - Real.sqrt (A ^ 2 - 4 * (u : ℝ) * (v : ℝ) * θ * (θ - 1))) / (2 * (θ - 1))

/-- Definitional unfolding of `plackettFun`. -/
theorem plackettFun_def (θ : ℝ) (u v : unitInterval) :
    plackettFun θ u v =
      if θ = 1 then (u : ℝ) * (v : ℝ)
      else
        let A := 1 + ((u : ℝ) + (v : ℝ)) * (θ - 1)
        (A - Real.sqrt (A ^ 2 - 4 * (u : ℝ) * (v : ℝ) * θ * (θ - 1))) / (2 * (θ - 1)) := (rfl)

/-- Pointwise evaluation of `plackettFun`. -/
@[simp] theorem plackettFun_apply (θ : ℝ) (u v : unitInterval) :
    plackettFun θ u v =
      if θ = 1 then (u : ℝ) * (v : ℝ)
      else
        let A := 1 + ((u : ℝ) + (v : ℝ)) * (θ - 1)
        (A - Real.sqrt (A ^ 2 - 4 * (u : ℝ) * (v : ℝ) * θ * (θ - 1))) / (2 * (θ - 1)) := (rfl)

private def plackettDisc (θ u v : ℝ) : ℝ :=
  (1 + (u + v) * (θ - 1)) ^ 2 - 4 * u * v * θ * (θ - 1)

private lemma plackettDisc_eq (θ u v : ℝ) :
    plackettDisc θ u v =
      (1 - u - v) ^ 2 + 2 * (u * (1 - u) + v * (1 - v)) * θ + (u - v) ^ 2 * θ ^ 2 := by
  dsimp [plackettDisc]; ring

private lemma plackettDisc_pos {θ : ℝ} (hθ : 0 < θ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 < plackettDisc θ u v := by
  rw [plackettDisc_eq]
  have h1 : 0 ≤ (1 - u - v) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ 2 * (u * (1 - u) + v * (1 - v)) * θ := by
    have := hu.1; have := sub_nonneg.mpr hu.2; have := hv.1; have := sub_nonneg.mpr hv.2
    positivity
  have h3 : 0 ≤ (u - v) ^ 2 * θ ^ 2 := by positivity
  refine lt_of_le_of_ne (by linarith) ?_
  intro h0
  have heq1 : 1 - u - v = 0 := sq_eq_zero_iff.mp (by linarith)
  have heq3 : (u - v) * θ = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have huv : u = v := sub_eq_zero.mp ((mul_eq_zero.mp heq3).resolve_right hθ.ne')
  subst huv
  have hu_half : u = 1 / 2 := by linarith
  subst hu_half
  linarith

private lemma hasDerivAt_plackett_right {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≠ 1)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦
      let A := 1 + (u + t) * (θ - 1)
      (A - Real.sqrt (plackettDisc θ u t)) / (2 * (θ - 1)))
      ((1 - (1 + (u + v) * (θ - 1) - 2 * u * θ) / Real.sqrt (plackettDisc θ u v)) / 2) v := by
  have hDpos := plackettDisc_pos hθ hu hv
  have hden : 2 * (θ - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hθ1)
  have hA : HasDerivAt (fun t : ℝ ↦ 1 + (u + t) * (θ - 1)) (θ - 1) v := by
    simpa using (((hasDerivAt_id v).const_add u).mul_const (θ - 1)).const_add 1
  have hD : HasDerivAt (fun t : ℝ ↦ plackettDisc θ u t)
      (2 * (θ - 1) * (1 + (u + v) * (θ - 1) - 2 * u * θ)) v := by
    refine (((hA.pow 2).sub ((hasDerivAt_id v).const_mul (4 * u * θ * (θ - 1)))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by dsimp [plackettDisc]; ring)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (plackettDisc θ u t))
      ((2 * (θ - 1) * (1 + (u + v) * (θ - 1) - 2 * u * θ)) /
        (2 * Real.sqrt (plackettDisc θ u v))) v := by
    simpa [Function.comp_def, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sqrt hDpos.ne').comp v hD
  refine (((hA.sub hsqrt).div_const (2 * (θ - 1))).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  field_simp [hden]

private lemma hasDerivAt_plackett_ratio {θ : ℝ} (hθ : 0 < θ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ (1 + (s + v) * (θ - 1) - 2 * s * θ) / Real.sqrt (plackettDisc θ s v))
      ((-2 * θ * ((1 - u) * (1 - v) + u * v + (u * (1 - v) + v * (1 - u)) * θ)) /
        (plackettDisc θ u v * Real.sqrt (plackettDisc θ u v))) u := by
  have hDpos := plackettDisc_pos hθ hu hv
  have hsr_ne : Real.sqrt (plackettDisc θ u v) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  have hA : HasDerivAt (fun s : ℝ ↦ 1 + (s + v) * (θ - 1)) (θ - 1) u := by
    simpa using (((hasDerivAt_id u).add_const v).mul_const (θ - 1)).const_add 1
  have hnum : HasDerivAt (fun s : ℝ ↦ 1 + (s + v) * (θ - 1) - 2 * s * θ) (-(θ + 1)) u := by
    have hnum_fun : (fun s : ℝ ↦ 1 + (s + v) * (θ - 1) - 2 * s * θ) =
        fun s : ℝ ↦ (1 + (s + v) * (θ - 1)) - (2 * θ) * s := by
      ext s; ring
    rw [hnum_fun]
    exact (hA.sub ((hasDerivAt_id u).const_mul (2 * θ))).congr_deriv (by ring)
  have hD : HasDerivAt (fun s : ℝ ↦ plackettDisc θ s v)
      (2 * (θ - 1) * (1 + (u + v) * (θ - 1) - 2 * v * θ)) u := by
    refine (((hA.pow 2).sub ((hasDerivAt_id u).const_mul (4 * v * θ * (θ - 1)))).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp [plackettDisc]; ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (plackettDisc θ s v))
      ((2 * (θ - 1) * (1 + (u + v) * (θ - 1) - 2 * v * θ)) /
        (2 * Real.sqrt (plackettDisc θ u v))) u := by
    simpa [Function.comp_def, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sqrt hDpos.ne').comp u hD
  refine (hnum.div hsqrt hsr_ne).congr_deriv ?_
  have hsq : Real.sqrt (plackettDisc θ u v) ^ 2 = plackettDisc θ u v := Real.sq_sqrt hDpos.le
  field_simp [hsr_ne, hDpos.ne']
  rw [hsq]
  dsimp [plackettDisc]; ring

private lemma antitoneOn_plackett_ratio {θ : ℝ} (hθ : 0 < θ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    AntitoneOn (fun u : ℝ ↦ (1 + (u + v) * (θ - 1) - 2 * u * θ) / Real.sqrt (plackettDisc θ u v))
      (Set.Icc (0 : ℝ) 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ ?_
      (fun u hu ↦ (Real.sqrt_pos.mpr (plackettDisc_pos hθ hu hv)).ne')
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn <| Real.continuous_sqrt.comp <| by
        unfold plackettDisc; fun_prop
  · intro u hu
    rw [interior_Icc] at hu
    exact (hasDerivAt_plackett_ratio hθ ⟨hu.1.le, hu.2.le⟩
      hv).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    have hDpos := plackettDisc_pos hθ hu' hv
    rw [(hasDerivAt_plackett_ratio hθ hu' hv).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h1 : 0 ≤ (1 - u) * (1 - v) := mul_nonneg (sub_nonneg.mpr hu'.2) (sub_nonneg.mpr hv.2)
    have h2 : 0 ≤ u * v := mul_nonneg hu'.1 hv.1
    have h3 : 0 ≤ (u * (1 - v) + v * (1 - u)) * θ :=
      mul_nonneg (add_nonneg (mul_nonneg hu'.1 (sub_nonneg.mpr hv.2))
        (mul_nonneg hv.1 (sub_nonneg.mpr hu'.2))) hθ.le
    nlinarith

private lemma one_add_mul_sub_one_pos {θ : ℝ} (hθ : 0 < θ) (u : unitInterval) :
    0 < 1 + (u : ℝ) * (θ - 1) := by
  have hu0 := unitInterval.nonneg u
  have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr (unitInterval.le_one u)
  rcases eq_or_lt_of_le hu0 with h0 | h0
  · rw [← h0]; norm_num
  · have := mul_pos h0 hθ; linarith

private lemma sub_mul_sub_one_pos {θ : ℝ} (hθ : 0 < θ) (u : unitInterval) :
    0 < θ - (u : ℝ) * (θ - 1) := by
  have hu0 := unitInterval.nonneg u
  have hu1 : 0 ≤ 1 - (u : ℝ) := sub_nonneg.mpr (unitInterval.le_one u)
  rcases eq_or_lt_of_le hu1 with h1 | h1
  · have hu_eq : (u : ℝ) = 1 := by linarith
    rw [hu_eq]; linarith
  · have := mul_pos h1 hθ; linarith

/-- For every `θ > 0`, `plackettFun θ` satisfies `ProbabilityTheory.IsCopula`. -/
theorem isCopula_plackettFun {θ : ℝ} (hθ : 0 < θ) : IsCopula (plackettFun θ) := by
  by_cases hθ1 : θ = 1
  · subst hθ1
    rw [isCopula_iff]
    simpa [plackettFun] using isCopula_iff.mp Copula.indep.isCopula
  have hden : 2 * (θ - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hθ1)
  rw [isCopula_iff]
  refine ⟨fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · simp only [plackettFun_apply, hθ1, ↓reduceIte, Icc.coe_zero, add_zero, mul_zero, zero_mul,
      sub_zero]
    rw [Real.sqrt_sq (one_add_mul_sub_one_pos hθ u).le, sub_self, zero_div]
  · simp only [plackettFun_apply, hθ1, ↓reduceIte, Icc.coe_zero, zero_add, mul_zero, zero_mul,
      sub_zero]
    rw [Real.sqrt_sq (one_add_mul_sub_one_pos hθ v).le, sub_self, zero_div]
  · simp only [plackettFun_apply, hθ1, ↓reduceIte, Icc.coe_one, mul_one]
    have hsq_id : (1 + ((u : ℝ) + 1) * (θ - 1)) ^ 2 - 4 * (u : ℝ) * θ * (θ - 1) =
        (θ - (u : ℝ) * (θ - 1)) ^ 2 := by ring
    rw [hsq_id, Real.sqrt_sq (sub_mul_sub_one_pos hθ u).le]
    field_simp [hden]; ring
  · simp only [plackettFun_apply, hθ1, ↓reduceIte, Icc.coe_one, mul_one]
    have hsq_id : (1 + (1 + (v : ℝ)) * (θ - 1)) ^ 2 - 4 * (v : ℝ) * θ * (θ - 1) =
        (θ - (v : ℝ) * (θ - 1)) ^ 2 := by ring
    rw [hsq_id, Real.sqrt_sq (sub_mul_sub_one_pos hθ v).le]
    field_simp [hden]; ring
  · simp only [plackettFun_apply, hθ1, ↓reduceIte]
    let f : ℝ → ℝ → ℝ := fun s t ↦
      (1 + (s + t) * (θ - 1) - Real.sqrt (plackettDisc θ s t)) / (2 * (θ - 1))
    have hmono : MonotoneOn (fun t : ℝ ↦ f u₂ t - f u₁ t) (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ ?_ <;>
        · refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) _
          · exact Continuous.continuousOn (by fun_prop)
          · exact Continuous.continuousOn <| Real.continuous_sqrt.comp <| by
              unfold plackettDisc; fun_prop
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        dsimp [f]
        exact ((hasDerivAt_plackett_right hθ hθ1 u₂.2 ht').sub
          (hasDerivAt_plackett_right hθ hθ1 u₁.2 ht')).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hderiv :
            HasDerivAt (fun t : ℝ ↦ f u₂ t - f u₁ t)
              (((1 + ((u₁ : ℝ) + t) * (θ - 1) - 2 * (u₁ : ℝ) * θ) /
                  Real.sqrt (plackettDisc θ u₁ t) -
                (1 + ((u₂ : ℝ) + t) * (θ - 1) - 2 * (u₂ : ℝ) * θ) /
                  Real.sqrt (plackettDisc θ u₂ t)) / 2) t := by
          refine ((hasDerivAt_plackett_right hθ hθ1 u₂.2 ht').sub
            (hasDerivAt_plackett_right hθ hθ1 u₁.2 ht')).congr_deriv ?_
          ring
        rw [hderiv.deriv]
        have hanti := antitoneOn_plackett_ratio hθ ht' u₁.2 u₂.2 hu
        linarith
    have hstep := hmono v₁.2 v₂.2 hv
    dsimp [f, plackettDisc] at hstep
    linarith

/-- The **Plackett bivariate copula** for `θ > 0`. -/
def plackettCopula (θ : ℝ) (hθ : 0 < θ) : Copula :=
  Copula.ofIsCopula (plackettFun θ) (isCopula_plackettFun hθ)

/-- Definitional unfolding of `plackettCopula`. -/
theorem plackettCopula_def (θ : ℝ) (hθ : 0 < θ) :
    plackettCopula θ hθ = Copula.ofIsCopula (plackettFun θ) (isCopula_plackettFun hθ) := (rfl)

/-- Pointwise evaluation of `plackettCopula`. -/
@[simp] theorem plackettCopula_apply (θ : ℝ) (hθ : 0 < θ) (u v : unitInterval) :
    plackettCopula θ hθ u v = plackettFun θ u v :=
  Copula.ofIsCopula_apply _ _ u v

/-- At `θ = 1`, the Plackett copula reduces to the independence copula `Copula.indep`. -/
@[simp] theorem plackettCopula_one :
    plackettCopula 1 zero_lt_one = Copula.indep := by
  ext u v; simp

/-! ### 5. I.i.d. `Beta(α, β)` Hypercube Alternatives -/

/-- The `Beta(α, β)` distribution pushed forward onto `unitInterval` via clamping
`Set.projIcc 0 1 zero_le_one`. -/
def unitBetaMeasure (α β : ℝ) : Measure unitInterval :=
  Measure.map (Set.projIcc (0 : ℝ) 1 zero_le_one) (ProbabilityTheory.betaMeasure α β)

/-- Definitional unfolding of `unitBetaMeasure`. -/
theorem unitBetaMeasure_def (α β : ℝ) :
    unitBetaMeasure α β =
      Measure.map (Set.projIcc (0 : ℝ) 1 zero_le_one) (ProbabilityTheory.betaMeasure α β) := (rfl)

/-- For `α, β > 0`, `unitBetaMeasure α β` is a probability measure on `unitInterval`. -/
theorem isProbabilityMeasure_unitBetaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (unitBetaMeasure α β) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  exact (Measure.isProbabilityMeasure_map_iff continuous_projIcc.measurable.aemeasurable).mpr hprob

/-- At `(α, β) = (1, 1)`, `unitBetaMeasure 1 1` is the uniform Lebesgue measure `volume` on
`unitInterval`. -/
@[simp] theorem unitBetaMeasure_one_one : unitBetaMeasure 1 1 = volume := by
  rw [unitBetaMeasure_def, TauCeti.Probability.betaMeasure_one_one,
    TauCeti.Probability.uniformMeasure_eq_smul]
  simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc, ← unitInterval.measurePreserving_coe.map_eq,
    Measure.map_map continuous_projIcc.measurable measurable_subtype_coe]
  have hcomp : Set.projIcc (0 : ℝ) 1 zero_le_one ∘ ((↑) : unitInterval → ℝ) = id := by
    ext x
    exact congrArg Subtype.val (Set.projIcc_val (a := (0 : ℝ)) (b := 1) zero_le_one x)
  rw [hcomp, Measure.map_id]

/-- The **i.i.d. `Beta(α, β)` hypercube alternative** on `Cube01 p`, defined as the `p`-fold
product measure of `unitBetaMeasure α β`. -/
def iidBetaCubeLaw (p : ℕ) (α β : ℝ) : Measure (Cube01 p) :=
  Measure.pi (fun _ : Fin p ↦ unitBetaMeasure α β)

/-- Definitional unfolding of `iidBetaCubeLaw`. -/
theorem iidBetaCubeLaw_def (p : ℕ) (α β : ℝ) :
    iidBetaCubeLaw p α β = Measure.pi (fun _ : Fin p ↦ unitBetaMeasure α β) := (rfl)

/-- For `α, β > 0`, `iidBetaCubeLaw p α β` is a probability measure on `Cube01 p`. -/
theorem isProbabilityMeasure_iidBetaCubeLaw (p : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (iidBetaCubeLaw p α β) := by
  have hprob : ∀ _ : Fin p, IsProbabilityMeasure (unitBetaMeasure α β) :=
    fun _ ↦ isProbabilityMeasure_unitBetaMeasure hα hβ
  rw [iidBetaCubeLaw_def]; infer_instance

/-- At `(α, β) = (1, 1)`, `iidBetaCubeLaw p 1 1` coincides with the uniform Lebesgue measure
`volume` on `Cube01 p`. -/
@[simp] theorem iidBetaCubeLaw_one_one (p : ℕ) : iidBetaCubeLaw p 1 1 = volume := by
  simp [iidBetaCubeLaw_def, MeasureTheory.volume_pi]

/-! ### 6. Equicorrelated `p`-Dimensional Gaussian Copula Alternatives -/

/-- The `p × p` **equicorrelation matrix** `R` with diagonal entries `1` and off-diagonal entries
`ρ` (`ARXIV.tex`, Section 4.2). -/
def equicorrMatrix (p : ℕ) (ρ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ if i = j then 1 else ρ

/-- Definitional unfolding of `equicorrMatrix`. -/
theorem equicorrMatrix_def (p : ℕ) (ρ : ℝ) :
    equicorrMatrix p ρ = fun i j ↦ if i = j then 1 else ρ := (rfl)

/-- Entrywise evaluation of `equicorrMatrix`. -/
@[simp] theorem equicorrMatrix_apply (p : ℕ) (ρ : ℝ) (i j : Fin p) :
    equicorrMatrix p ρ i j = if i = j then 1 else ρ := (rfl)

/-- At `ρ = 0`, `equicorrMatrix p 0` is the `p × p` identity matrix. -/
@[simp] theorem equicorrMatrix_zero (p : ℕ) : equicorrMatrix p 0 = 1 := by
  ext i j; simp [equicorrMatrix_apply, Matrix.one_apply]

private def allOnesMatrix (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := fun _ _ ↦ 1

@[simp] private lemma allOnesMatrix_apply (p : ℕ) (i j : Fin p) : allOnesMatrix p i j = 1 := (rfl)

private lemma posSemidef_allOnes (p : ℕ) : (allOnesMatrix p).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp
  · have hrew : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * allOnesMatrix p i j * xj) =
        (x.sum fun _ xi ↦ xi) ^ 2 := by
      simp only [allOnesMatrix_apply, star_trivial, mul_one, sq, Finsupp.sum_mul]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
    rw [hrew]; exact sq_nonneg _

private lemma posSemidef_card_smul_one_sub_allOnes (p : ℕ) :
    ((p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - allOnesMatrix p).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp [Matrix.one_apply, eq_comm]
  · have hrew :
        (x.sum fun i xi ↦ x.sum fun j xj ↦
          star xi * (((p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - allOnesMatrix p) i j) * xj) =
        (p : ℝ) * (∑ i : Fin p, x i ^ 2) - (∑ i : Fin p, x i) ^ 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      refine (Finset.sum_congr rfl fun i _ ↦
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)).trans ?_
      simp only [star_trivial, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        allOnesMatrix_apply, smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, sq,
        Finset.sum_mul, Finset.mul_sum]
      simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      simp_rw [mul_comm (x _) (x _), mul_comm _ (p : ℝ), mul_assoc]
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ x i)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    linarith

/-- For `0 ≤ ρ ≤ 1`, `equicorrMatrix p ρ` is positive semidefinite for every `p : ℕ`. -/
theorem posSemidef_equicorrMatrix_of_mem_Icc {p : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    (equicorrMatrix p ρ).PosSemidef := by
  have hdecomp : equicorrMatrix p ρ =
      (1 - ρ) • (1 : Matrix (Fin p) (Fin p) ℝ) + ρ • allOnesMatrix p := by
    ext i j; by_cases hij : i = j <;> simp [equicorrMatrix_apply, hij]
  rw [hdecomp]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hρ.2)).add ((posSemidef_allOnes p).smul hρ.1)

/-- For `p ≥ 2` and `-1 / (p - 1) ≤ ρ ≤ 1`, the equicorrelation matrix `equicorrMatrix p ρ` is
positive semidefinite. -/
theorem posSemidef_equicorrMatrix {p : ℕ} {ρ : ℝ} (hp : 2 ≤ p)
    (hρ1 : -(1 : ℝ) / ((p : ℝ) - 1) ≤ ρ) (hρ2 : ρ ≤ 1) :
    (equicorrMatrix p ρ).PosSemidef := by
  rcases le_or_gt 0 ρ with hρ0 | hρ0
  · exact posSemidef_equicorrMatrix_of_mem_Icc ⟨hρ0, hρ2⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp; linarith
    have h1 : 0 ≤ 1 + ((p : ℝ) - 1) * ρ := by
      have hmul := (div_le_iff₀ hp_pos).mp hρ1
      linarith
    have hdecomp : equicorrMatrix p ρ =
        (1 + ((p : ℝ) - 1) * ρ) • (1 : Matrix (Fin p) (Fin p) ℝ) +
          (-ρ) • ((p : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - allOnesMatrix p) := by
      ext i j
      by_cases hij : i = j
      · simp [equicorrMatrix_apply, hij]; ring
      · simp [equicorrMatrix_apply, hij]
    rw [hdecomp]
    exact (Matrix.PosSemidef.one.smul h1).add
      ((posSemidef_card_smul_one_sub_allOnes p).smul (neg_nonneg.mpr hρ0.le))

/-- Componentwise standard normal cumulative distribution map `ℝ^p → [0, 1]^p`, sending
`x ↦ (Φ(x_1), …, Φ(x_p))`. -/
def stdNormalCubeMap (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) : Cube01 p :=
  fun j ↦ ⟨cdf (gaussianReal 0 1) (x j), cdf_nonneg _ _, cdf_le_one _ _⟩

/-- Definitional unfolding of `stdNormalCubeMap`. -/
theorem stdNormalCubeMap_def (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    stdNormalCubeMap p x =
      fun j ↦ ⟨cdf (gaussianReal 0 1) (x j), cdf_nonneg _ _, cdf_le_one _ _⟩ := (rfl)

/-- Componentwise evaluation of `stdNormalCubeMap`. -/
@[simp] theorem stdNormalCubeMap_apply (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    stdNormalCubeMap p x j = ⟨cdf (gaussianReal 0 1) (x j), cdf_nonneg _ _, cdf_le_one _ _⟩ :=
  (rfl)

private lemma measurable_stdNormalCubeMap (p : ℕ) : Measurable (stdNormalCubeMap p) :=
  Measurable.of_eval fun j ↦ Measurable.subtype_mk <|
    (monotone_cdf (gaussianReal 0 1)).measurable.comp
      (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable

private def unitStdNormalCdf (t : ℝ) : unitInterval :=
  ⟨cdf (gaussianReal 0 1) t, cdf_nonneg _ _, cdf_le_one _ _⟩

private lemma measurable_unitStdNormalCdf : Measurable unitStdNormalCdf :=
  ((monotone_cdf (gaussianReal 0 1)).measurable).subtype_mk

private lemma map_unitStdNormalCdf_gaussianReal :
    (gaussianReal 0 1).map unitStdNormalCdf = volume := by
  have hnoatom : NullSingletonClass (gaussianReal 0 1) := by
    refine ⟨fun x ↦ ?_⟩
    rw [gaussianReal_apply 0 one_ne_zero {x}]
    simp
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hstrict : StrictMono (cdf (gaussianReal 0 1)) :=
    TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero
  have hreal : (gaussianReal 0 1).map (cdf (gaussianReal 0 1)) =
      (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
    refine Measure.ext_of_Iic _ _ fun u ↦ ?_
    rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
    rw [map_measureReal_apply hcont.measurable measurableSet_Iic,
      ← unitUniformMeasure_def, measureReal_Iic_unitUniformMeasure]
    rcases lt_or_ge u 0 with hu0 | hu0
    · rw [min_eq_left (hu0.le.trans zero_le_one), max_eq_left hu0.le]
      have hemp : (cdf (gaussianReal 0 1)) ⁻¹' Set.Iic u = ∅ :=
        Set.eq_empty_of_forall_notMem fun t ht ↦
          not_le.mpr hu0 ((cdf_nonneg _ t).trans ht)
      rw [hemp, measureReal_empty]
    · rcases le_or_gt u 1 with hu1 | hu1
      · rw [min_eq_left hu1, max_eq_right hu0]
        rcases eq_or_lt_of_le hu0 with rfl | hu0'
        · have hemp : (cdf (gaussianReal 0 1)) ⁻¹' Set.Iic 0 = ∅ :=
            Set.eq_empty_of_forall_notMem fun t ht ↦
              not_le.mpr (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero t) ht
          rw [hemp, measureReal_empty]
        · rcases eq_or_lt_of_le hu1 with rfl | hu1'
          · have huniv : (cdf (gaussianReal 0 1)) ⁻¹' Set.Iic 1 = Set.univ :=
              Set.eq_univ_of_forall fun t ↦ cdf_le_one _ t
            rw [huniv, probReal_univ]
          · obtain ⟨a, ha⟩ :=
              ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually (Iio_mem_nhds hu0')).exists
            obtain ⟨b, hb⟩ :=
              ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually (Ioi_mem_nhds hu1')).exists
            have hab : a ≤ b := hstrict.le_iff_le.mp (ha.le.trans hb.le)
            obtain ⟨x, _, hx⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨ha.le, hb.le⟩
            have hpre : (cdf (gaussianReal 0 1)) ⁻¹' Set.Iic u = Set.Iic x := by
              ext t
              simp only [mem_preimage, mem_Iic, ← hx, hstrict.le_iff_le]
            rw [hpre, ← cdf_eq_real, hx]
      · rw [min_eq_right hu1.le, max_eq_right zero_le_one]
        have huniv : (cdf (gaussianReal 0 1)) ⁻¹' Set.Iic u = Set.univ :=
          Set.eq_univ_of_forall fun t ↦ (cdf_le_one _ t).trans hu1.le
        rw [huniv, probReal_univ]
  ext s hs
  have hs_im : MeasurableSet (((↑) : unitInterval → ℝ) '' s) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
  have hpre : ((↑) : unitInterval → ℝ) ⁻¹' (((↑) : unitInterval → ℝ) '' s) = s :=
    Subtype.val_injective.preimage_image s
  have h1 : (gaussianReal 0 1).map unitStdNormalCdf s =
      (((gaussianReal 0 1).map unitStdNormalCdf).map ((↑) : unitInterval → ℝ))
        (((↑) : unitInterval → ℝ) '' s) := by
    rw [Measure.map_apply measurable_subtype_coe hs_im, hpre]
  have h2 : (volume : Measure unitInterval) s =
      ((volume : Measure unitInterval).map ((↑) : unitInterval → ℝ))
        (((↑) : unitInterval → ℝ) '' s) := by
    rw [Measure.map_apply measurable_subtype_coe hs_im, hpre]
  rw [h1, h2, Measure.map_map measurable_subtype_coe measurable_unitStdNormalCdf]
  have hcomp : ((↑) : unitInterval → ℝ) ∘ unitStdNormalCdf = cdf (gaussianReal 0 1) := rfl
  rw [hcomp, hreal, ← unitInterval.measurePreserving_coe.map_eq]

/-- The **equicorrelated `p`-dimensional Gaussian (normal) copula law** on `Cube01 p`, defined
as the pushforward of `multivariateGaussian 0 (equicorrMatrix p ρ)` under `stdNormalCubeMap p`. -/
def normalCopulaLaw (p : ℕ) (ρ : ℝ) : Measure (Cube01 p) :=
  (multivariateGaussian 0 (equicorrMatrix p ρ)).map (stdNormalCubeMap p)

/-- Definitional unfolding of `normalCopulaLaw`. -/
theorem normalCopulaLaw_def (p : ℕ) (ρ : ℝ) :
    normalCopulaLaw p ρ =
      (multivariateGaussian 0 (equicorrMatrix p ρ)).map (stdNormalCubeMap p) := (rfl)

/-- For every `p : ℕ` and `ρ : ℝ`, `normalCopulaLaw p ρ` is a probability measure on `Cube01 p`. -/
theorem isProbabilityMeasure_normalCopulaLaw (p : ℕ) (ρ : ℝ) :
    IsProbabilityMeasure (normalCopulaLaw p ρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_stdNormalCubeMap p).aemeasurable).mpr
    inferInstance

/-- Every one-dimensional marginal of `normalCopulaLaw p ρ` is `volume` on `unitInterval`
whenever `equicorrMatrix p ρ` is positive semidefinite. -/
theorem map_eval_normalCopulaLaw_of_posSemidef {p : ℕ} {ρ : ℝ}
    (hS : (equicorrMatrix p ρ).PosSemidef) (j : Fin p) :
    (normalCopulaLaw p ρ).map (fun u : Cube01 p ↦ u j) = volume := by
  rw [normalCopulaLaw_def, Measure.map_map (measurable_pi_apply j) (measurable_stdNormalCubeMap p)]
  have hcomp : ((fun u : Cube01 p ↦ u j) ∘ stdNormalCubeMap p) =
      unitStdNormalCdf ∘ (fun x : EuclideanSpace ℝ (Fin p) ↦ x j) := rfl
  rw [hcomp, ← Measure.map_map measurable_unitStdNormalCdf
    (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable,
    (measurePreserving_eval_multivariateGaussian hS).map_eq]
  simp [equicorrMatrix_apply, map_unitStdNormalCdf_gaussianReal]

/-- Every one-dimensional marginal of `normalCopulaLaw p ρ` is `volume` on `unitInterval` for
`p ≥ 2` and `-1 / (p - 1) ≤ ρ ≤ 1`. -/
theorem map_eval_normalCopulaLaw {p : ℕ} {ρ : ℝ} (hp : 2 ≤ p)
    (hρ1 : -(1 : ℝ) / ((p : ℝ) - 1) ≤ ρ) (hρ2 : ρ ≤ 1) (j : Fin p) :
    (normalCopulaLaw p ρ).map (fun u : Cube01 p ↦ u j) = volume :=
  map_eval_normalCopulaLaw_of_posSemidef (posSemidef_equicorrMatrix hp hρ1 hρ2) j

/-- At `ρ = 0`, `normalCopulaLaw p 0` coincides with the uniform Lebesgue measure `volume` on
`Cube01 p`. -/
@[simp] theorem normalCopulaLaw_zero (p : ℕ) : normalCopulaLaw p 0 = volume := by
  rw [normalCopulaLaw_def, equicorrMatrix_zero, multivariateGaussian_zero_one,
    stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin p) ℝ),
    Measure.map_map (measurable_stdNormalCubeMap p) (by fun_prop)]
  have hcomp :
      stdNormalCubeMap p ∘
        (fun x : Fin p → ℝ ↦ ∑ i : Fin p, x i • EuclideanSpace.basisFun (Fin p) ℝ i) =
      fun x : Fin p → ℝ ↦ fun j : Fin p ↦ unitStdNormalCdf (x j) := by
    ext x j
    simp [stdNormalCubeMap_apply, unitStdNormalCdf, Pi.single_apply]
  rw [hcomp, Measure.pi_map_pi (fun _ ↦ measurable_unitStdNormalCdf.aemeasurable),
    MeasureTheory.volume_pi]
  simp [map_unitStdNormalCdf_gaussianReal]

end Papers.arxiv_2509_06134
