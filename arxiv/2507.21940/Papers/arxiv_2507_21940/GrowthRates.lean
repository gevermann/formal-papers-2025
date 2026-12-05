module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Néstor Jara, Claudio A. Gallegos, "The
   interplay of $μ$-dichotomy, bounded growth, and spectral properties via growth rate
   comparisons", arXiv:2507.21940, https://arxiv.org/abs/2507.21940. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.DiscreteSpectrum
public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import PaperLib.Dynamics.NonautonomousDichotomy.TwoSidedDiscrete
public import PaperLib.Dynamics.NonautonomousDichotomy.TwoSidedNonuniform
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.Gronwall


/-!
# Growth Rates, Dichotomies, and Extended Spectra (Discrete & Continuous)

Foundational definitions, canonical growth rate constructions (exponential, polynomial
$|n|^{\sgn n}$ and $(1 + |t|)^{\sgn t}$, quadratic exponential, cubic exponential), discrete and
continuous $\mu$-dichotomies, $(\mu, \gamma)$-weighted/shifted systems, $\mu$-bounded growth,
extended spectra $\Sigma_{\mu\mathrm{D}} \subseteq [-\infty, +\infty]$, and the discrete and
continuous Section 1/2/3 motivating examples of `arXiv:2507.21940`.

## Main declarations

- Discrete and continuous canonical growth rates (`discretePolyZRate`, `discreteQuadExpZRate`,
  `discreteCubeExpZRate`, `contPolyRate`, `contQuadExpRate`, `contCubeExpRate`), with
  proofs of `Dynamics.IsTwoSidedDiscreteGrowthRate`, `IsContGrowthRate`, and
  `Dynamics.IsTwoSidedGrowthRate`.
- Continuous-time non-decreasing growth rates (`IsContGrowthRate`), uniform $\mu$-dichotomy,
  $\mu$-bounded growth, $(\mu, \gamma)$-shifted evolution families, and extended dichotomy
  spectrum `contExtendedSpectrum` / `contExtendedResolvent` on `EReal` (`[-∞, +∞]`).
- Discrete and continuous motivating ODE / difference equation examples from Sections 1 and 3:
  $\dot{x} = \frac{1}{1+|t|} x$, $\dot{x} = 2|t| x$, $\dot{x} = 3t^2 x$, and the discrete quadratic
  and cubic systems.

## Source correspondence

Corresponds to Sections 1 and 2 (`manuscript.tex`, lines 163–417) and the continuous-time
ODE examples in Section 3 (`manuscript.tex`, lines 748–790) of `arXiv:2507.21940`
(`manuscript.tex`):

- `eq:1`, Section 1 continuous and discrete quadratic systems (`manuscript.tex:166-196`):
  `contQuadODE_isLinearODEEvol`, `contQuadODE_spectrum_quad`,
  `discreteScalarRateStep`, `discreteZEvol_scalarRateStep`,
  `discreteZSpectrum_scalarRateStep`, `discreteZHasGrowth_scalarRateStep`.
- Section 2.1 Def. `\ref{growthrate}` (`manuscript.tex:275-315`):
  `Dynamics.IsTwoSidedDiscreteGrowthRate`, `IsContGrowthRate`, `Dynamics.IsTwoSidedGrowthRate`,
  `isTwoSidedDiscreteGrowthRate_discretePolyZRate`,
  `isTwoSidedDiscreteGrowthRate_discreteQuadExpZRate`,
  `isTwoSidedDiscreteGrowthRate_discreteCubeExpZRate`, `isTwoSidedGrowthRate_contPolyRate`,
  `isTwoSidedGrowthRate_contQuadExpRate`, `isTwoSidedGrowthRate_contCubeExpRate`,
  `isDiffTwoSidedGrowthRate_contCubeExpRate`, `isContGrowthRate_symmWholeLineGrowthRate`,
  `isContGrowthRate_contPolyRate`, `isContGrowthRate_contQuadExpRate`,
  `isContGrowthRate_contCubeExpRate`.
- Section 2.1 Def. `\ref{DefNmuD}` (`manuscript.tex:320-327`):
  `Dynamics.HasDiscreteZMuDichotomy`, `HasContUniformZMuDichotomyWith`,
  `HasContUniformZMuDichotomy`.
- Section 2.2 Def. `\ref{dichspectrum}`, Rem. `\ref{910}`, Def. `\ref{NmuGrowth}`,
  Spectral Theorem (`manuscript.tex:345-417`): `Dynamics.discreteZWeightedEvol`,
  `Dynamics.discreteZResolvent`, `Dynamics.discreteZSpectrum`, `Dynamics.HasDiscreteZMuGrowth`,
  `Dynamics.exists_discreteZSpectrum_decomposition`, `contExtendedSpectrum`,
  `contExtendedResolvent`, `HasContUniformMuGrowth`.

## Formalization Notes

Note: the manuscript formula $p(n) = n^{\sgn(n)}$ (`manuscript.tex:285`) takes negative values at
odd negative integers (e.g. $p(-3) = -1/3$); the positive growth rate formalized here is
`discretePolyZRate n = |(n : ℝ)| ^ Real.sign (n : ℝ)` for $n \ne 0$, $p(0) = 1$. See `Errata.lean`
and `README.md#formalization-notes`.
-/

@[expose] public section

open Dynamics Filter Function Set
open scoped Topology

namespace Papers.arxiv_2507_21940

/-! ### 1. Canonical discrete and continuous growth rates -/

section CanonicalGrowthRates

/-- Positive polynomial discrete growth rate on `ℤ`: `p(n) = |n|^(sgn n)` for `n ≠ 0` and
`p(0) = 1`. -/
noncomputable def discretePolyZRate (n : ℤ) : ℝ :=
  if n = 0 then 1 else |(n : ℝ)| ^ Real.sign (n : ℝ)

lemma discretePolyZRate_def (n : ℤ) :
    discretePolyZRate n = if n = 0 then 1 else |(n : ℝ)| ^ Real.sign (n : ℝ) := rfl

@[simp, grind =]
lemma discretePolyZRate_zero : discretePolyZRate 0 = 1 := by simp [discretePolyZRate_def]

@[simp, grind =]
lemma discretePolyZRate_of_pos {n : ℤ} (hn : 0 < n) : discretePolyZRate n = (n : ℝ) := by
  have hnr : (0 : ℝ) < (n : ℝ) := Int.cast_pos.mpr hn
  simp [discretePolyZRate_def, hn.ne', Real.sign_of_pos hnr, abs_of_pos hnr]

@[simp, grind =]
lemma discretePolyZRate_of_neg {n : ℤ} (hn : n < 0) :
    discretePolyZRate n = (-(n : ℝ))⁻¹ := by
  have hnr : (n : ℝ) < 0 := Int.cast_lt_zero.mpr hn
  simp only [discretePolyZRate_def, hn.ne, ↓reduceIte, Real.sign_of_neg hnr, abs_of_neg hnr,
    Real.rpow_neg_one]

/-- `discretePolyZRate` is a two-sided discrete growth rate on `ℤ`. -/
theorem isTwoSidedDiscreteGrowthRate_discretePolyZRate :
    IsTwoSidedDiscreteGrowthRate discretePolyZRate := by
  have heq : discretePolyZRate = symmDiscreteGrowthRate (fun n : ℕ ↦ if n = 0 then 1 else n) := by
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hne : (-k).toNat ≠ 0 := by omega
      have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [discretePolyZRate_of_neg hk, symmDiscreteGrowthRate_of_neg _ hk, hcast]
      simp [hne]
    · simp
    · have hne : k.toNat ≠ 0 := by omega
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk.le
      rw [discretePolyZRate_of_pos hk, symmDiscreteGrowthRate_of_nonneg _ hk.le, hcast]
      simp [hne]
  rw [heq]
  refine isTwoSidedDiscreteGrowthRate_symmDiscreteGrowthRate (by simp) (fun m n hmn ↦ ?_) ?_
  · rcases eq_or_ne m 0 with rfl | hm
    · by_cases hn : n = 0
      · simp [hn]
      · simp only [↓reduceIte, hn]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    · have hn : n ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hn]; exact_mod_cast hmn
  · refine tendsto_natCast_atTop_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [show n ≠ 0 by omega]

/-- Quadratic exponential discrete growth rate `q(n) = exp (sgn(n) * n^2)` on `ℤ`. -/
noncomputable def discreteQuadExpZRate (n : ℤ) : ℝ :=
  Real.exp (Real.sign (n : ℝ) * (n : ℝ) ^ 2)

lemma discreteQuadExpZRate_def (n : ℤ) :
    discreteQuadExpZRate n = Real.exp (Real.sign (n : ℝ) * (n : ℝ) ^ 2) := rfl

lemma discreteQuadExpZRate_zero : discreteQuadExpZRate 0 = 1 := by
  simp [discreteQuadExpZRate_def]

@[simp, grind =]
lemma discreteQuadExpZRate_of_nonneg {n : ℤ} (hn : 0 ≤ n) :
    discreteQuadExpZRate n = Real.exp ((n : ℝ) ^ 2) := by
  rcases hn.eq_or_lt with rfl | hpos
  · simp [discreteQuadExpZRate_zero]
  · simp [discreteQuadExpZRate_def, Real.sign_of_pos (Int.cast_pos.mpr hpos)]

@[simp, grind =]
lemma discreteQuadExpZRate_of_neg {n : ℤ} (hn : n < 0) :
    discreteQuadExpZRate n = Real.exp (-((n : ℝ) ^ 2)) := by
  simp [discreteQuadExpZRate_def, Real.sign_of_neg (Int.cast_lt_zero.mpr hn)]

/-- `discreteQuadExpZRate` is a two-sided discrete growth rate on `ℤ`. -/
theorem isTwoSidedDiscreteGrowthRate_discreteQuadExpZRate :
    IsTwoSidedDiscreteGrowthRate discreteQuadExpZRate := by
  have heq : discreteQuadExpZRate =
      symmDiscreteGrowthRate (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ 2)) := by
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [discreteQuadExpZRate_of_neg hk, symmDiscreteGrowthRate_of_neg _ hk, hcast, neg_sq,
        Real.exp_neg]
    · simp
    · have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk.le
      rw [discreteQuadExpZRate_of_nonneg hk.le, symmDiscreteGrowthRate_of_nonneg _ hk.le, hcast]
  rw [heq]
  refine isTwoSidedDiscreteGrowthRate_symmDiscreteGrowthRate (by simp) (fun m n hmn ↦ ?_) ?_
  · have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact Real.exp_le_exp.mpr (sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) n]) hcast)
  · refine Real.tendsto_exp_atTop.comp ?_
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop

/-- Cubic exponential discrete growth rate `c(n) = exp (n^3)` on `ℤ`. -/
noncomputable def discreteCubeExpZRate (n : ℤ) : ℝ :=
  Real.exp ((n : ℝ) ^ 3)

lemma discreteCubeExpZRate_def (n : ℤ) :
    discreteCubeExpZRate n = Real.exp ((n : ℝ) ^ 3) := rfl

@[simp, grind =]
lemma discreteCubeExpZRate_apply (n : ℤ) :
    discreteCubeExpZRate n = Real.exp ((n : ℝ) ^ 3) := rfl

/-- `discreteCubeExpZRate` is a two-sided discrete growth rate on `ℤ`. -/
theorem isTwoSidedDiscreteGrowthRate_discreteCubeExpZRate :
    IsTwoSidedDiscreteGrowthRate discreteCubeExpZRate := by
  have heq : discreteCubeExpZRate =
      symmDiscreteGrowthRate (fun n : ℕ ↦ Real.exp ((n : ℝ) ^ 3)) := by
    ext k
    rcases lt_trichotomy k 0 with hk | rfl | hk
    · have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [discreteCubeExpZRate_def, symmDiscreteGrowthRate_of_neg _ hk, hcast,
        show (-(k : ℝ)) ^ 3 = -((k : ℝ) ^ 3) by ring, Real.exp_neg, inv_inv]
    · simp
    · have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk.le
      rw [discreteCubeExpZRate_def, symmDiscreteGrowthRate_of_nonneg _ hk.le, hcast]
  rw [heq]
  refine isTwoSidedDiscreteGrowthRate_symmDiscreteGrowthRate (by simp) (fun m n hmn ↦ ?_) ?_
  · exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) 3)
  · refine Real.tendsto_exp_atTop.comp ?_
    exact (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop

/-- Continuous-time polynomial growth rate `p(t) = (1 + |t|)^(sgn t)` on `ℝ`. -/
noncomputable def contPolyRate (t : ℝ) : ℝ :=
  (1 + |t|) ^ Real.sign t

lemma contPolyRate_def (t : ℝ) : contPolyRate t = (1 + |t|) ^ Real.sign t := rfl

lemma contPolyRate_zero : contPolyRate 0 = 1 := by simp [contPolyRate_def]

@[simp, grind =]
lemma contPolyRate_of_nonneg {t : ℝ} (ht : 0 ≤ t) : contPolyRate t = 1 + t := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [contPolyRate_zero]
  · simp [contPolyRate_def, Real.sign_of_pos hpos, abs_of_pos hpos]

@[simp, grind =]
lemma contPolyRate_of_neg {t : ℝ} (ht : t < 0) : contPolyRate t = (1 - t)⁻¹ := by
  rw [contPolyRate_def, Real.sign_of_neg ht, abs_of_neg ht, Real.rpow_neg_one, sub_eq_add_neg]

private theorem hasDerivAt_contPolyRate (t : ℝ) :
    HasDerivAt contPolyRate ((1 + |t|)⁻¹ * contPolyRate t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : contPolyRate =ᶠ[𝓝 t] fun s ↦ (1 - s)⁻¹ :=
      (eventually_lt_nhds ht).mono fun s hs ↦ contPolyRate_of_neg hs
    have hpos : (1 : ℝ) - t ≠ 0 := by linarith
    have hd : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t :=
      ((hasDerivAt_id t).const_sub 1).inv hpos
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht, contPolyRate_of_neg ht, sub_eq_add_neg]
    field_simp [hpos]
  · refine hasDerivAt_iff_tendsto.mpr ?_
    have hbd : ∀ᶠ y in 𝓝 (0 : ℝ),
        ‖y - 0‖⁻¹ * ‖contPolyRate y - contPolyRate 0 -
          (y - 0) • ((1 + |(0 : ℝ)|)⁻¹ * contPolyRate 0)‖ ≤ 2 * |y| := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      have hy_lt : |y| < 1 / 2 := hy
      rcases lt_trichotomy y 0 with hneg | rfl | hpos
      · rw [contPolyRate_of_neg hneg, contPolyRate_zero]
        have h1y : (0 : ℝ) < 1 - y := by linarith
        have heq : (1 - y)⁻¹ - 1 - y * ((1 + |(0 : ℝ)|)⁻¹ * 1) = y ^ 2 / (1 - y) := by
          simp only [abs_zero, add_zero, inv_one, mul_one]
          field_simp [h1y.ne']
          ring
        simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs]
        rw [heq, abs_div, abs_sq, abs_of_pos h1y, abs_of_neg hneg]
        have hinv1 : (1 - y)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ h1y (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_lt.mp hy_lt]
        calc (-y)⁻¹ * (y ^ 2 / (1 - y))
            = (-y) * (1 - y)⁻¹ := by field_simp [hneg.ne, h1y.ne']
          _ ≤ (-y) * 2 := mul_le_mul_of_nonneg_left hinv1 (by linarith)
          _ = 2 * (-y) := by ring
      · simp
      · rw [contPolyRate_of_nonneg hpos.le, contPolyRate_zero]
        have hzero : ‖y - 0‖⁻¹ * ‖1 + y - 1 - (y - 0) • ((1 + |(0 : ℝ)|)⁻¹ * 1)‖ = 0 := by
          simp only [sub_zero, Real.norm_eq_abs, abs_zero, add_zero, inv_one, mul_one,
            smul_eq_mul, add_sub_cancel_left, sub_self, norm_zero, mul_zero]
        rw [hzero]
        positivity
    have htend0 : Tendsto (fun y : ℝ ↦ 2 * |y|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (continuous_abs.continuousAt (x := 0)).tendsto
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbd htend0
  · have hev : contPolyRate =ᶠ[𝓝 t] fun s ↦ 1 + s :=
      (eventually_gt_nhds ht).mono fun s hs ↦ contPolyRate_of_nonneg hs.le
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht, contPolyRate_of_nonneg ht.le]
    have hpos : (0 : ℝ) < 1 + t := by linarith
    field_simp [hpos.ne']

/-- `contPolyRate` is a continuous whole-line growth rate (`IsWholeLineGrowthRate`) and hence a
differentiable two-sided growth rate (`IsDiffTwoSidedGrowthRate`). -/
theorem isWholeLineGrowthRate_contPolyRate : IsWholeLineGrowthRate contPolyRate := by
  have heq : contPolyRate = symmWholeLineGrowthRate (fun t : ℝ ↦ 1 + t) := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [contPolyRate_of_neg ht, symmWholeLineGrowthRate_of_neg _ ht, sub_eq_add_neg]
    · simp
    · rw [contPolyRate_of_nonneg ht.le, symmWholeLineGrowthRate_of_nonneg _ ht.le]
  rw [heq]
  exact isWholeLineGrowthRate_symmWholeLineGrowthRate isHalfLineGrowthRate_one_add

theorem isTwoSidedGrowthRate_contPolyRate : IsTwoSidedGrowthRate contPolyRate :=
  isWholeLineGrowthRate_contPolyRate.isTwoSidedGrowthRate

theorem isDiffTwoSidedGrowthRate_contPolyRate : IsDiffTwoSidedGrowthRate contPolyRate :=
  ⟨isTwoSidedGrowthRate_contPolyRate, fun t ↦ (hasDerivAt_contPolyRate t).differentiableAt⟩

/-- Continuous-time quadratic exponential growth rate `q(t) = exp (sgn(t) * t^2)` on `ℝ`. -/
noncomputable def contQuadExpRate (t : ℝ) : ℝ :=
  Real.exp (Real.sign t * t ^ 2)

lemma contQuadExpRate_def (t : ℝ) : contQuadExpRate t = Real.exp (Real.sign t * t ^ 2) := rfl

@[simp, grind =]
lemma contQuadExpRate_of_nonneg {t : ℝ} (ht : 0 ≤ t) : contQuadExpRate t = Real.exp (t ^ 2) := by
  rcases ht.eq_or_lt with rfl | hpos
  · simp [contQuadExpRate_def]
  · simp [contQuadExpRate_def, Real.sign_of_pos hpos]

@[simp, grind =]
lemma contQuadExpRate_of_neg {t : ℝ} (ht : t < 0) : contQuadExpRate t = Real.exp (-(t ^ 2)) := by
  simp [contQuadExpRate_def, Real.sign_of_neg ht]

private theorem hasDerivAt_contQuadExpRate (t : ℝ) :
    HasDerivAt contQuadExpRate (2 * |t| * contQuadExpRate t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : contQuadExpRate =ᶠ[𝓝 t] fun s ↦ Real.exp (-(s ^ 2)) :=
      (eventually_lt_nhds ht).mono fun s hs ↦ contQuadExpRate_of_neg hs
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2)))
        (Real.exp (-(t ^ 2)) * (-((2 : ℕ) * t ^ (2 - 1)))) t :=
      ((hasDerivAt_pow 2 t).neg).exp
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg ht, contQuadExpRate_of_neg ht]
    norm_num; ring
  · refine hasDerivAt_iff_tendsto.mpr ?_
    have hnorm : ∀ y : ℝ,
        ‖y - 0‖⁻¹ * ‖contQuadExpRate y - contQuadExpRate 0 -
          (y - 0) • (2 * |0| * contQuadExpRate 0)‖ =
        |y|⁻¹ * |Real.exp (Real.sign y * y ^ 2) - 1| := fun y ↦ by
      simp [contQuadExpRate_def, Real.norm_eq_abs]
    have hbd : ∀ᶠ y in 𝓝 (0 : ℝ),
        ‖y - 0‖⁻¹ * ‖contQuadExpRate y - contQuadExpRate 0 -
          (y - 0) • (2 * |0| * contQuadExpRate 0)‖ ≤ 2 * |y| := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      rw [hnorm y]
      by_cases hy0 : y = 0
      · subst hy0; simp
      · have hypos : 0 < |y| := abs_pos.mpr hy0
        have h_sign : |Real.sign y| ≤ 1 := by
          rcases lt_trichotomy y 0 with h | rfl | h
          · simp [Real.sign_of_neg h]
          · simp
          · simp [Real.sign_of_pos h]
        have h_abs_ex : |Real.sign y * y ^ 2| ≤ |y| ^ 2 := by
          rw [abs_mul, abs_sq, ← sq_abs]
          exact mul_le_of_le_one_left (sq_nonneg |y|) h_sign
        have h_ex_lt : |Real.sign y * y ^ 2| ≤ 1 := by nlinarith [abs_nonneg y]
        have h_est := Real.abs_exp_sub_one_le h_ex_lt
        calc |y|⁻¹ * |Real.exp (Real.sign y * y ^ 2) - 1|
            ≤ |y|⁻¹ * (2 * |Real.sign y * y ^ 2|) :=
              mul_le_mul_of_nonneg_left h_est (inv_nonneg.mpr hypos.le)
          _ ≤ |y|⁻¹ * (2 * |y| ^ 2) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (inv_nonneg.mpr hypos.le)
          _ = 2 * |y| := by field_simp [hypos.ne']
    have htend0 : Tendsto (fun y : ℝ ↦ 2 * |y|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (continuous_abs.continuousAt (x := 0)).tendsto
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) hbd htend0
  · have hev : contQuadExpRate =ᶠ[𝓝 t] fun s ↦ Real.exp (s ^ 2) :=
      (eventually_gt_nhds ht).mono fun s hs ↦ contQuadExpRate_of_nonneg hs.le
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s ^ 2))
        (Real.exp (t ^ 2) * ((2 : ℕ) * t ^ (2 - 1))) t :=
      (hasDerivAt_pow 2 t).exp
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos ht, contQuadExpRate_of_nonneg ht.le]
    norm_num; ring

/-- `contQuadExpRate` is a differentiable whole-line growth rate (`IsWholeLineGrowthRate` and
`IsDiffTwoSidedGrowthRate`). -/
theorem isWholeLineGrowthRate_contQuadExpRate : IsWholeLineGrowthRate contQuadExpRate := by
  have heq : contQuadExpRate = symmWholeLineGrowthRate (fun t : ℝ ↦ Real.exp (t ^ 2)) := by
    ext t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [contQuadExpRate_of_neg ht, symmWholeLineGrowthRate_of_neg _ ht, neg_sq, Real.exp_neg]
    · simp
    · rw [contQuadExpRate_of_nonneg ht.le, symmWholeLineGrowthRate_of_nonneg _ ht.le]
  have hts : IsTwoSidedGrowthRate contQuadExpRate := by
    rw [heq]
    refine isTwoSidedGrowthRate_symmWholeLineGrowthRate (by simp)
      (fun a (ha : 0 ≤ a) b _ hab ↦ ?_) ?_
    · exact Real.exp_lt_exp.mpr (sq_lt_sq' (by linarith) hab)
    · exact Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hcont : Continuous contQuadExpRate := continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_contQuadExpRate t).continuousAt
  exact ⟨hts.apply_zero, hcont, hts.strictMono, hts.tendsto_atTop, hts.tendsto_atBot⟩

theorem isTwoSidedGrowthRate_contQuadExpRate : IsTwoSidedGrowthRate contQuadExpRate :=
  isWholeLineGrowthRate_contQuadExpRate.isTwoSidedGrowthRate

theorem isDiffTwoSidedGrowthRate_contQuadExpRate : IsDiffTwoSidedGrowthRate contQuadExpRate :=
  ⟨isTwoSidedGrowthRate_contQuadExpRate, fun t ↦ (hasDerivAt_contQuadExpRate t).differentiableAt⟩

/-- Continuous-time cubic exponential growth rate `c(t) = exp (t^3)` on `ℝ`. -/
noncomputable def contCubeExpRate (t : ℝ) : ℝ :=
  Real.exp (t ^ 3)

lemma contCubeExpRate_def (t : ℝ) : contCubeExpRate t = Real.exp (t ^ 3) := rfl

@[simp, grind =]
lemma contCubeExpRate_apply (t : ℝ) : contCubeExpRate t = Real.exp (t ^ 3) := rfl

/-- `contCubeExpRate` is a differentiable whole-line growth rate. -/
theorem isWholeLineGrowthRate_contCubeExpRate : IsWholeLineGrowthRate contCubeExpRate := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ 3) atBot atBot := by
    refine tendsto_atBot_atBot.mpr fun b ↦ ⟨min (-1) b, fun t ht ↦ ?_⟩
    have ht1 : t ≤ -1 := ht.trans (min_le_left _ _)
    have htb : t ≤ b := ht.trans (min_le_right _ _)
    have hcube : t ^ 3 ≤ t := by nlinarith [sq_nonneg t]
    exact hcube.trans htb
  refine ⟨by simp,
    Real.continuous_exp.comp (continuous_pow 3),
    fun a b hab ↦ Real.exp_lt_exp.mpr ?_,
    Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0)),
    Real.tendsto_exp_atBot.comp hpow⟩
  have h : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
  have hpos : 0 < b ^ 2 + b * a + a ^ 2 := by
    have hsq : b ^ 2 + b * a + a ^ 2 = (b + a / 2) ^ 2 + 3 / 4 * a ^ 2 := by ring
    by_cases ha0 : a = 0
    · subst ha0; nlinarith
    · have : 0 < 3 / 4 * a ^ 2 := by positivity
      linarith [sq_nonneg (b + a / 2)]
  linarith [mul_pos (sub_pos.mpr hab) hpos]

theorem isTwoSidedGrowthRate_contCubeExpRate : IsTwoSidedGrowthRate contCubeExpRate :=
  isWholeLineGrowthRate_contCubeExpRate.isTwoSidedGrowthRate

theorem isDiffTwoSidedGrowthRate_contCubeExpRate : IsDiffTwoSidedGrowthRate contCubeExpRate :=
  ⟨isTwoSidedGrowthRate_contCubeExpRate,
    fun t ↦ (((hasDerivAt_pow 3 t).exp).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).differentiableAt⟩

end CanonicalGrowthRates

/-! ### 1b. Non-decreasing continuous growth rates (`IsContGrowthRate`) -/

section ContinuousGrowthRate

/-- A continuous-time growth rate on `ℝ` (not necessarily strictly increasing or continuous):
everywhere positive, non-decreasing (`Monotone μ`), `μ 0 = 1`, `μ t → +∞` as `t → +∞`, and
`μ t → 0` as `t → -∞`. -/
def IsContGrowthRate (μ : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < μ t) ∧ μ 0 = 1 ∧ Monotone μ ∧
    Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)

lemma isContGrowthRate_def (μ : ℝ → ℝ) :
    IsContGrowthRate μ =
      ((∀ t : ℝ, 0 < μ t) ∧ μ 0 = 1 ∧ Monotone μ ∧
        Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)) := rfl

@[simp, grind =]
lemma isContGrowthRate_iff {μ : ℝ → ℝ} :
    IsContGrowthRate μ ↔
      (∀ t : ℝ, 0 < μ t) ∧ μ 0 = 1 ∧ Monotone μ ∧
        Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0) := Iff.rfl

namespace IsContGrowthRate

variable {μ : ℝ → ℝ}

lemma pos (hμ : IsContGrowthRate μ) (t : ℝ) : 0 < μ t := hμ.1 t

lemma ne_zero (hμ : IsContGrowthRate μ) (t : ℝ) : μ t ≠ 0 := (hμ.pos t).ne'

lemma apply_zero (hμ : IsContGrowthRate μ) : μ 0 = 1 := hμ.2.1

lemma monotone (hμ : IsContGrowthRate μ) : Monotone μ := hμ.2.2.1

lemma tendsto_atTop (hμ : IsContGrowthRate μ) : Tendsto μ atTop atTop := hμ.2.2.2.1

lemma tendsto_atBot (hμ : IsContGrowthRate μ) : Tendsto μ atBot (𝓝 0) := hμ.2.2.2.2

lemma le_of_le (hμ : IsContGrowthRate μ) {s t : ℝ} (h : s ≤ t) : μ s ≤ μ t :=
  hμ.monotone h

lemma one_le_of_nonneg (hμ : IsContGrowthRate μ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ μ t := by
  simpa only [hμ.apply_zero] using hμ.le_of_le ht

lemma le_one_of_nonpos (hμ : IsContGrowthRate μ) {t : ℝ} (ht : t ≤ 0) : μ t ≤ 1 := by
  simpa only [hμ.apply_zero] using hμ.le_of_le ht

lemma div_pos (hμ : IsContGrowthRate μ) (t s : ℝ) : 0 < μ t / μ s :=
  _root_.div_pos (hμ.pos t) (hμ.pos s)

lemma one_le_div (hμ : IsContGrowthRate μ) {t s : ℝ} (hst : s ≤ t) : 1 ≤ μ t / μ s :=
  (_root_.one_le_div (hμ.pos s)).mpr (hμ.le_of_le hst)

lemma div_le_one (hμ : IsContGrowthRate μ) {t s : ℝ} (hts : t ≤ s) : μ t / μ s ≤ 1 :=
  (_root_.div_le_one (hμ.pos s)).mpr (hμ.le_of_le hts)

end IsContGrowthRate

lemma isContGrowthRate_of_twoSided {μ : ℝ → ℝ} (hμ : IsTwoSidedGrowthRate μ) :
    IsContGrowthRate μ :=
  ⟨hμ.pos, hμ.apply_zero, hμ.strictMono.monotone, hμ.tendsto_atTop, hμ.tendsto_atBot⟩

lemma isContGrowthRate_of_wholeLine {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    IsContGrowthRate μ :=
  isContGrowthRate_of_twoSided hμ.isTwoSidedGrowthRate

lemma isContGrowthRate_of_diff {μ : ℝ → ℝ} (hμ : IsDiffTwoSidedGrowthRate μ) :
    IsContGrowthRate μ :=
  isContGrowthRate_of_twoSided hμ.isTwoSidedGrowthRate

/-- Symmetric extension of a non-decreasing half-line function `ν` (`ν 0 = 1`, `ν t → +∞`) is a
continuous-time growth rate (`IsContGrowthRate`). -/
theorem isContGrowthRate_symmWholeLineGrowthRate {ν : ℝ → ℝ} (h0 : ν 0 = 1)
    (hmono : MonotoneOn ν (Ici 0)) (htop : Tendsto ν atTop atTop) :
    IsContGrowthRate (symmWholeLineGrowthRate ν) := by
  have hge1 : ∀ {u : ℝ}, 0 ≤ u → 1 ≤ ν u := fun hu ↦ h0 ▸ hmono (le_rfl : (0 : ℝ) ≤ 0) hu hu
  have hpos : ∀ {u : ℝ}, 0 ≤ u → 0 < ν u := fun hu ↦ zero_lt_one.trans_le (hge1 hu)
  refine ⟨fun t ↦ ?_, by simp [h0], fun s t hst ↦ ?_, ?_, ?_⟩
  · by_cases ht : 0 ≤ t
    · rw [symmWholeLineGrowthRate_of_nonneg ν ht]; exact hpos ht
    · rw [symmWholeLineGrowthRate_of_neg ν (not_le.mp ht)]
      exact inv_pos.mpr (hpos (neg_nonneg.mpr (not_le.mp ht).le))
  · by_cases hs : 0 ≤ s
    · have ht : 0 ≤ t := hs.trans hst
      rw [symmWholeLineGrowthRate_of_nonneg ν hs, symmWholeLineGrowthRate_of_nonneg ν ht]
      exact hmono hs ht hst
    · rw [not_le] at hs; rw [symmWholeLineGrowthRate_of_neg ν hs]
      by_cases ht : 0 ≤ t
      · rw [symmWholeLineGrowthRate_of_nonneg ν ht]
        exact (inv_le_one_of_one_le₀ (hge1 (neg_pos.mpr hs).le)).trans (hge1 ht)
      · rw [not_le] at ht; rw [symmWholeLineGrowthRate_of_neg ν ht]
        have hnt : 0 ≤ -t := (neg_pos.mpr ht).le
        exact inv_anti₀ (hpos hnt) (hmono hnt (neg_pos.mpr hs).le (neg_le_neg hst))
  · exact htop.congr'
      ((eventually_ge_atTop 0).mono fun t ht ↦ (symmWholeLineGrowthRate_of_nonneg ν ht).symm)
  · exact (tendsto_inv_atTop_zero.comp (htop.comp tendsto_neg_atBot_atTop)).congr'
      ((eventually_lt_atBot 0).mono fun t ht ↦ (symmWholeLineGrowthRate_of_neg ν ht).symm)

theorem isContGrowthRate_exp : IsContGrowthRate Real.exp :=
  isContGrowthRate_of_twoSided isTwoSidedGrowthRate_exp

theorem isContGrowthRate_contPolyRate : IsContGrowthRate contPolyRate :=
  isContGrowthRate_of_wholeLine isWholeLineGrowthRate_contPolyRate

theorem isContGrowthRate_contQuadExpRate : IsContGrowthRate contQuadExpRate :=
  isContGrowthRate_of_wholeLine isWholeLineGrowthRate_contQuadExpRate

theorem isContGrowthRate_contCubeExpRate : IsContGrowthRate contCubeExpRate :=
  isContGrowthRate_of_wholeLine isWholeLineGrowthRate_contCubeExpRate

/-- Negative witness: constant `1` is not a continuous-time growth rate. -/
theorem not_isContGrowthRate_const_one : ¬ IsContGrowthRate (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨t, ht1, ht2⟩ := ((h.tendsto_atTop.eventually_gt_atTop (1 : ℝ)).and
    (Filter.Eventually.of_forall fun _ ↦ (rfl : (1 : ℝ) = 1))).exists
  linarith

end ContinuousGrowthRate

/-! ### 2. Continuous-time uniform `μ`-dichotomy, bounded growth, and extended spectra -/

section ContinuousExtendedSpectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform continuous-time `μ`-dichotomy on `ℝ` with invariant projections `P : ℝ → E →L[ℝ] E`,
constant `K ≥ 1`, and exponents `α < 0 < β`. Matches `HasTwoSidedMuDichotomyWith Φ P μ K α β 0 0`
in `TwoSidedNonuniform`. -/
def HasContUniformZMuDichotomyWith (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) (K α β : ℝ) : Prop :=
  1 ≤ K ∧ α < 0 ∧ 0 < β ∧
  (∀ t : ℝ, IsIdempotentElem (P t)) ∧
  (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
  (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α) ∧
  (∀ t s : ℝ, t ≤ s → ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β)

lemma hasContUniformZMuDichotomyWith_def (Φ : ℝ → ℝ → E →L[ℝ] E) (P : ℝ → E →L[ℝ] E)
    (μ : ℝ → ℝ) (K α β : ℝ) :
    HasContUniformZMuDichotomyWith Φ P μ K α β =
      (1 ≤ K ∧ α < 0 ∧ 0 < β ∧
      (∀ t : ℝ, IsIdempotentElem (P t)) ∧
      (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
      (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α) ∧
      (∀ t s : ℝ, t ≤ s →
        ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β)) := rfl

@[simp, grind =]
lemma hasContUniformZMuDichotomyWith_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {P : ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} {K α β : ℝ} :
    HasContUniformZMuDichotomyWith Φ P μ K α β ↔
      1 ≤ K ∧ α < 0 ∧ 0 < β ∧
      (∀ t : ℝ, IsIdempotentElem (P t)) ∧
      (∀ t s : ℝ, (P t).comp (Φ t s) = (Φ t s).comp (P s)) ∧
      (∀ t s : ℝ, s ≤ t → ‖(Φ t s).comp (P s)‖ ≤ K * (μ t / μ s) ^ α) ∧
      (∀ t s : ℝ, t ≤ s →
        ‖(Φ t s).comp (ContinuousLinearMap.id ℝ E - P s)‖ ≤ K * (μ t / μ s) ^ β) := Iff.rfl

theorem hasContUniformZMuDichotomyWith_iff_twoSided {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {K α β : ℝ} :
    HasContUniformZMuDichotomyWith Φ P μ K α β ↔
      HasTwoSidedMuDichotomyWith Φ P μ K α β 0 0 := by
  simp only [hasContUniformZMuDichotomyWith_iff, hasTwoSidedMuDichotomyWith_iff,
    growthWeight_zero_exp, mul_one]
  exact ⟨fun ⟨hK, hα, hβ, hid, hcomm, hfwd, hbwd⟩ ↦
    ⟨hK, hα, hβ, le_rfl, le_rfl, by linarith, by linarith, hid, hcomm, hfwd, hbwd⟩,
    fun ⟨hK, hα, hβ, _, _, _, _, hid, hcomm, hfwd, hbwd⟩ ↦
    ⟨hK, hα, hβ, hid, hcomm, hfwd, hbwd⟩⟩

/-- Existence of a continuous-time uniform `μ`-dichotomy on `ℝ`. -/
def HasContUniformZMuDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  ∃ (P : ℝ → E →L[ℝ] E) (K α β : ℝ), HasContUniformZMuDichotomyWith Φ P μ K α β

lemma hasContUniformZMuDichotomy_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    HasContUniformZMuDichotomy Φ μ =
      ∃ (P : ℝ → E →L[ℝ] E) (K α β : ℝ), HasContUniformZMuDichotomyWith Φ P μ K α β := rfl

@[simp, grind =]
lemma hasContUniformZMuDichotomy_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasContUniformZMuDichotomy Φ μ ↔
      ∃ (P : ℝ → E →L[ℝ] E) (K α β : ℝ), HasContUniformZMuDichotomyWith Φ P μ K α β := Iff.rfl

theorem hasContUniformZMuDichotomy_iff_twoSided {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasContUniformZMuDichotomy Φ μ ↔ HasUniformTwoSidedMuDichotomy Φ μ :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    hasContUniformZMuDichotomyWith_iff_twoSided

lemma hasContUniformZMuDichotomyWith_id {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {K α : ℝ} (hK : 1 ≤ K) (hα : α < 0)
    (hfwd : ∀ t s : ℝ, s ≤ t → ‖Φ t s‖ ≤ K * (μ t / μ s) ^ α) :
    HasContUniformZMuDichotomyWith Φ (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α 1 := by
  refine ⟨hK, hα, zero_lt_one, fun _ ↦ ContinuousLinearMap.id_comp _, fun _ _ ↦ by simp,
    fun t s hst ↦ by simpa using hfwd t s hst, fun t s _ ↦ ?_⟩
  simp only [sub_self, ContinuousLinearMap.comp_zero, norm_zero]
  exact mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos t s).le _)

lemma hasContUniformZMuDichotomyWith_zero {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {K β : ℝ} (hK : 1 ≤ K) (hβ : 0 < β)
    (hbwd : ∀ t s : ℝ, t ≤ s → ‖Φ t s‖ ≤ K * (μ t / μ s) ^ β) :
    HasContUniformZMuDichotomyWith Φ 0 μ K (-1) β := by
  refine ⟨hK, by norm_num, hβ, fun _ ↦ ContinuousLinearMap.zero_comp _, fun _ _ ↦ by simp,
    fun t s _ ↦ ?_, fun t s hts ↦ by simpa using hbwd t s hts⟩
  simp only [Pi.zero_apply, ContinuousLinearMap.comp_zero, norm_zero]
  exact mul_nonneg (by linarith) (Real.rpow_nonneg (hμ.div_pos t s).le _)

/-- Continuous-time uniform `μ`-bounded growth on `ℝ` with constants `(K, a)`. -/
def HasContUniformMuGrowthWith (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (K a : ℝ) : Prop :=
  1 ≤ K ∧ 0 ≤ a ∧ ∀ t s : ℝ, ‖Φ t s‖ ≤ K * growthRatioPower μ a t s

lemma hasContUniformMuGrowthWith_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (K a : ℝ) :
    HasContUniformMuGrowthWith Φ μ K a =
      (1 ≤ K ∧ 0 ≤ a ∧ ∀ t s : ℝ, ‖Φ t s‖ ≤ K * growthRatioPower μ a t s) := rfl

@[simp, grind =]
lemma hasContUniformMuGrowthWith_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {K a : ℝ} :
    HasContUniformMuGrowthWith Φ μ K a ↔
      1 ≤ K ∧ 0 ≤ a ∧ ∀ t s : ℝ, ‖Φ t s‖ ≤ K * growthRatioPower μ a t s := Iff.rfl

/-- Existence of continuous-time uniform `μ`-bounded growth on `ℝ`. -/
def HasContUniformMuGrowth (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Prop :=
  ∃ K a : ℝ, HasContUniformMuGrowthWith Φ μ K a

lemma hasContUniformMuGrowth_def (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    HasContUniformMuGrowth Φ μ = ∃ K a : ℝ, HasContUniformMuGrowthWith Φ μ K a := rfl

@[simp, grind =]
lemma hasContUniformMuGrowth_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasContUniformMuGrowth Φ μ ↔ ∃ K a : ℝ, HasContUniformMuGrowthWith Φ μ K a := Iff.rfl

theorem hasContUniformMuGrowth_iff_twoSided {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasContUniformMuGrowth Φ μ ↔ HasUniformMuGrowth Φ μ := by
  simp only [hasContUniformMuGrowth_iff, hasUniformMuGrowth_iff, hasContUniformMuGrowthWith_iff,
    hasNonuniformMuGrowthWith_iff, growthWeight_zero_exp, mul_one]
  exact exists_congr fun K ↦ exists_congr fun a ↦
    ⟨fun ⟨hK, ha, hb⟩ ↦ ⟨hK, ha, le_rfl, hb⟩, fun ⟨hK, ha, _, hb⟩ ↦ ⟨hK, ha, hb⟩⟩

lemma HasContUniformMuGrowthWith.mono {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {K K' a a' : ℝ} (hg : HasContUniformMuGrowthWith Φ μ K a)
    (hK : K ≤ K') (ha : a ≤ a') : HasContUniformMuGrowthWith Φ μ K' a' := by
  rcases hg with ⟨hK₀, ha₀, hb⟩
  refine ⟨hK₀.trans hK, ha₀.trans ha, fun t s ↦ (hb t s).trans ?_⟩
  have hdiv := hμ.div_pos t s
  refine mul_le_mul hK ?_ (Real.rpow_nonneg hdiv.le _) (by linarith)
  rw [growthRatioPower_def, growthRatioPower_def]
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [Real.sign_of_neg (sub_neg.mpr hts), neg_one_mul, neg_one_mul]
    exact Real.rpow_le_rpow_of_exponent_ge hdiv (hμ.div_le_one hts.le) (neg_le_neg ha)
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr hst), one_mul, one_mul]
    exact Real.rpow_le_rpow_of_exponent_le (hμ.one_le_div hst.le) ha

lemma HasContUniformMuGrowthWith.bound_of_le {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {K a : ℝ} (hg : HasContUniformMuGrowthWith Φ μ K a)
    {t s : ℝ} (hst : s ≤ t) : ‖Φ t s‖ ≤ K * (μ t / μ s) ^ a := by
  have hb := hg.2.2 t s
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simpa [growthRatioPower_self, hμ.ne_zero s] using hb
  · simpa [growthRatioPower_def, Real.sign_of_pos (sub_pos.mpr hlt)] using hb

lemma HasContUniformMuGrowthWith.bound_of_ge {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {K a : ℝ} (hg : HasContUniformMuGrowthWith Φ μ K a)
    {t s : ℝ} (hts : t ≤ s) : ‖Φ t s‖ ≤ K * (μ t / μ s) ^ (-a) := by
  have hb := hg.2.2 t s
  rcases eq_or_lt_of_le hts with rfl | hlt
  · simpa [growthRatioPower_self, hμ.ne_zero t] using hb
  · simpa [growthRatioPower_def, Real.sign_of_neg (sub_neg.mpr hlt)] using hb

lemma shiftedEvol_eq_smul_cont (Φ : ℝ → ℝ → E →L[ℝ] E) {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) (γ γ₀ t s : ℝ) :
    shiftedEvol Φ μ γ t s = (μ t / μ s) ^ (γ₀ - γ) • shiftedEvol Φ μ γ₀ t s := by
  rw [shiftedEvol_def, shiftedEvol_def, smul_smul, ← Real.rpow_add (hμ.div_pos t s)]
  congr 2; ring

lemma shiftedEvol_diag_cont {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) (γ t : ℝ) :
    shiftedEvol Φ μ γ t t = ContinuousLinearMap.id ℝ E := by
  simp [shiftedEvol_def, div_self (hμ.ne_zero t), hΦ.diag t]

lemma shiftedEvol_comp_cont {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) (γ t s r : ℝ) :
    (shiftedEvol Φ μ γ t s).comp (shiftedEvol Φ μ γ s r) = shiftedEvol Φ μ γ t r := by
  ext v
  have hm : (μ t / μ s) * (μ s / μ r) = μ t / μ r := by
    field_simp [hμ.ne_zero s, hμ.ne_zero r]
  simp only [ContinuousLinearMap.comp_apply, shiftedEvol_apply, map_smul, smul_smul,
    hΦ.comp_apply t s r v]
  rw [mul_comm ((μ s / μ r) ^ (-γ)), ← Real.mul_rpow (hμ.div_pos t s).le (hμ.div_pos s r).le, hm]

lemma shiftedEvol_comp_symm_cont {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) (γ t s : ℝ) :
    (shiftedEvol Φ μ γ t s).comp (shiftedEvol Φ μ γ s t) = ContinuousLinearMap.id ℝ E :=
  (shiftedEvol_comp_cont hΦ hμ γ t s t).trans (shiftedEvol_diag_cont hΦ hμ γ t)

lemma shiftedEvol_comp_symm_apply_cont {Φ : ℝ → ℝ → E →L[ℝ] E} (hΦ : IsInvertibleWholeLineEvol Φ)
    {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) (γ t s : ℝ) (v : E) :
    shiftedEvol Φ μ γ t s (shiftedEvol Φ μ γ s t v) = v :=
  DFunLike.congr_fun (shiftedEvol_comp_symm_cont hΦ hμ γ t s) v

lemma norm_shiftedEvol_comp_le_cont {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ}
    (hμ : IsContGrowthRate μ) {γ₀ γ K p : ℝ} {t s : ℝ} {Q : E →L[ℝ] E}
    (hb : ‖(shiftedEvol Φ μ γ₀ t s).comp Q‖ ≤ K * (μ t / μ s) ^ p) :
    ‖(shiftedEvol Φ μ γ t s).comp Q‖ ≤ K * (μ t / μ s) ^ (p + γ₀ - γ) := by
  have hdiv := hμ.div_pos t s
  rw [shiftedEvol_eq_smul_cont Φ hμ γ γ₀ t s, ContinuousLinearMap.smul_comp, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hdiv.le _)).trans_eq ?_
  rw [show (μ t / μ s) ^ (γ₀ - γ) * (K * (μ t / μ s) ^ p) =
    K * ((μ t / μ s) ^ p * (μ t / μ s) ^ (γ₀ - γ)) by ring,
    ← Real.rpow_add hdiv, add_sub_assoc]

lemma HasContUniformZMuDichotomyWith.shifted_of_abs_sub_lt {Φ : ℝ → ℝ → E →L[ℝ] E}
    {P : ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ₀ γ K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ₀) P μ K α β)
    (hμ : IsContGrowthRate μ) (hdist : |γ - γ₀| < min (-α) β) :
    HasContUniformZMuDichotomyWith (shiftedEvol Φ μ γ) P μ K (α + γ₀ - γ) (β + γ₀ - γ) := by
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, -, -, hidem, hcomm, hfwd, hbwd⟩
  have hd₁ := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1
  have hd₂ := (abs_lt.mp (hdist.trans_le (min_le_right _ _))).2
  exact hasContUniformZMuDichotomyWith_iff.mpr ⟨hK, by linarith, by linarith, hidem,
    fun t s ↦ by rw [shiftedEvol_eq_smul_cont Φ hμ γ γ₀ t s,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hcomm t s],
    fun t s hst ↦ norm_shiftedEvol_comp_le_cont hμ (hfwd t s hst),
    fun t s hts ↦ norm_shiftedEvol_comp_le_cont hμ (hbwd t s hts)⟩

/-- Extended dichotomy predicate for continuous-time families at `γ ∈ [-∞, +∞]` (`EReal`). -/
def HasContExtendedDichotomy (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) (γ : EReal) : Prop :=
  match γ with
  | ⊥ => ∃ r : ℝ, ∃ K α β : ℝ, HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r) 0 μ K α β
  | ⊤ => ∃ r : ℝ, ∃ K α β : ℝ,
      HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β
  | (r : ℝ) => HasContUniformZMuDichotomy (shiftedEvol Φ μ r) μ

@[simp, grind =]
lemma hasContExtendedDichotomy_top_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasContExtendedDichotomy Φ μ ⊤ ↔
      ∃ r : ℝ, ∃ K α β : ℝ, HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β := Iff.rfl

@[simp, grind =]
lemma hasContExtendedDichotomy_bot_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} :
    HasContExtendedDichotomy Φ μ ⊥ ↔
      ∃ r : ℝ, ∃ K α β : ℝ, HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
        0 μ K α β := Iff.rfl

lemma hasContExtendedDichotomy_coe_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {r : ℝ} :
    HasContExtendedDichotomy Φ μ (r : EReal) ↔
      HasContUniformZMuDichotomy (shiftedEvol Φ μ r) μ := Iff.rfl

/-- Extended continuous-time `μ`-resolvent set `ρ_{μD}(Φ) ⊆ [-∞, +∞]`. -/
def contExtendedResolvent (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set EReal :=
  {γ : EReal | HasContExtendedDichotomy Φ μ γ}

/-- Extended continuous-time `μ`-dichotomy spectrum `Σ_{μD}(Φ) = [-∞, +∞] \ ρ_{μD}(Φ)`. -/
def contExtendedSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set EReal :=
  (contExtendedResolvent Φ μ)ᶜ

@[simp, grind =]
lemma mem_contExtendedResolvent_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ : EReal} :
    γ ∈ contExtendedResolvent Φ μ ↔ HasContExtendedDichotomy Φ μ γ := Iff.rfl

@[simp, grind =]
lemma mem_contExtendedSpectrum_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {γ : EReal} :
    γ ∈ contExtendedSpectrum Φ μ ↔ ¬ HasContExtendedDichotomy Φ μ γ := Iff.rfl

/-- Finite part `ρ_{μD}(Φ) ∩ ℝ` of the continuous-time `μ`-resolvent set. -/
def contFiniteResolvent (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set ℝ :=
  {r : ℝ | (r : EReal) ∈ contExtendedResolvent Φ μ}

/-- Finite part `Σ_{μD}(Φ) ∩ ℝ` of the continuous-time dichotomy spectrum. -/
def contFiniteSpectrum (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) : Set ℝ :=
  {r : ℝ | (r : EReal) ∈ contExtendedSpectrum Φ μ}

@[simp, grind =]
lemma mem_contFiniteResolvent_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {r : ℝ} :
    r ∈ contFiniteResolvent Φ μ ↔ HasContUniformZMuDichotomy (shiftedEvol Φ μ r) μ := Iff.rfl

@[simp, grind =]
lemma mem_contFiniteSpectrum_iff {Φ : ℝ → ℝ → E →L[ℝ] E} {μ : ℝ → ℝ} {r : ℝ} :
    r ∈ contFiniteSpectrum Φ μ ↔ ¬ HasContUniformZMuDichotomy (shiftedEvol Φ μ r) μ := Iff.rfl

lemma contFiniteSpectrum_eq_compl (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    contFiniteSpectrum Φ μ = (contFiniteResolvent Φ μ)ᶜ := rfl

lemma shiftedEvol_zero (Φ : ℝ → ℝ → E →L[ℝ] E) (μ : ℝ → ℝ) :
    shiftedEvol Φ μ 0 = Φ := by
  ext t s v; simp [shiftedEvol_def]

lemma Ici_subset_contExtendedResolvent_of_id {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {Φ : ℝ → ℝ → E →L[ℝ] E} {r K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K α β) :
    Ici (r : EReal) ⊆ contExtendedResolvent Φ μ := by
  intro γ hγ
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, -, _, _, hfwd, _⟩
  induction γ with
  | bot => exact absurd hγ (not_le.mpr (EReal.bot_lt_coe r))
  | top => exact mem_contExtendedResolvent_iff.mpr ⟨r, K, α, β, hd⟩
  | coe x =>
    have hrx : r ≤ x := EReal.coe_le_coe_iff.mp hγ
    have hd' : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ x)
        (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K (α + r - x) 1 :=
      hasContUniformZMuDichotomyWith_id hμ hK (by linarith) fun t s hst ↦ by
        have h1 := norm_shiftedEvol_comp_le_cont hμ (γ := x) (Q := ContinuousLinearMap.id ℝ E)
          (hfwd t s hst)
        simpa using h1
    exact mem_contExtendedResolvent_iff.mpr ⟨_, _, _, _, hd'⟩

lemma Iic_subset_contExtendedResolvent_of_zero {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ)
    {Φ : ℝ → ℝ → E →L[ℝ] E} {r K α β : ℝ}
    (hd : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r) 0 μ K α β) :
    Iic (r : EReal) ⊆ contExtendedResolvent Φ μ := by
  intro γ hγ
  rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, -, hβ, _, _, _, hbwd⟩
  induction γ with
  | top => exact absurd hγ (not_le.mpr (EReal.coe_lt_top r))
  | bot => exact mem_contExtendedResolvent_iff.mpr ⟨r, K, α, β, hd⟩
  | coe x =>
    have hxr : x ≤ r := EReal.coe_le_coe_iff.mp hγ
    have hd' : HasContUniformZMuDichotomyWith (shiftedEvol Φ μ x) 0 μ K (-1) (β + r - x) :=
      hasContUniformZMuDichotomyWith_zero hμ hK (by linarith) fun t s hts ↦ by
        have h1 := norm_shiftedEvol_comp_le_cont hμ (γ := x) (Q := ContinuousLinearMap.id ℝ E)
          (by simpa using hbwd t s hts)
        simpa using h1
    exact mem_contExtendedResolvent_iff.mpr ⟨_, _, _, _, hd'⟩

lemma contExtendedSpectrum_subset_Icc_of_growth {Φ : ℝ → ℝ → E →L[ℝ] E}
    {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) {K a : ℝ}
    (hg : HasContUniformMuGrowthWith Φ μ K a) :
    contExtendedSpectrum Φ μ ⊆ Icc ((-a : ℝ) : EReal) ((a : ℝ) : EReal) := by
  have hK : 1 ≤ K := hg.1
  have hid : ∀ r : ℝ, a < r → HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
      (fun _ ↦ ContinuousLinearMap.id ℝ E) μ K (a - r) 1 := fun r hr ↦
    hasContUniformZMuDichotomyWith_id hμ hK (by linarith) fun t s hst ↦ by
      have hdiv := hμ.div_pos t s
      rw [shiftedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
      refine (mul_le_mul_of_nonneg_left (hg.bound_of_le hμ hst)
        (Real.rpow_nonneg hdiv.le _)).trans_eq ?_
      rw [show (μ t / μ s) ^ (-r) * (K * (μ t / μ s) ^ a) =
        K * ((μ t / μ s) ^ a * (μ t / μ s) ^ (-r)) by ring, ← Real.rpow_add hdiv, sub_eq_add_neg]
  have hzero : ∀ r : ℝ, r < -a → HasContUniformZMuDichotomyWith (shiftedEvol Φ μ r)
      0 μ K (-1) (-(a + r)) := fun r hr ↦
    hasContUniformZMuDichotomyWith_zero hμ hK (by linarith) fun t s hts ↦ by
      have hdiv := hμ.div_pos t s
      rw [shiftedEvol_def, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _)]
      refine (mul_le_mul_of_nonneg_left (hg.bound_of_ge hμ hts)
        (Real.rpow_nonneg hdiv.le _)).trans_eq ?_
      rw [show (μ t / μ s) ^ (-r) * (K * (μ t / μ s) ^ (-a)) =
        K * ((μ t / μ s) ^ (-a) * (μ t / μ s) ^ (-r)) by ring, ← Real.rpow_add hdiv,
        show -a + -r = -(a + r) by ring]
  intro γ hγ; by_contra hnot
  rw [mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt | hgt
  · cases γ with
    | bot => exact hγ ⟨-a - 1, K, -1, -(a + (-a - 1)), hzero (-a - 1) (by linarith)⟩
    | top => exact absurd hlt (not_lt.mpr le_top)
    | coe x => exact hγ ⟨0, K, -1, -(a + x), hzero x (EReal.coe_lt_coe_iff.mp hlt)⟩
  · cases γ with
    | bot => exact absurd hgt (not_lt.mpr bot_le)
    | top => exact hγ ⟨a + 1, K, a - (a + 1), 1, hid (a + 1) (by linarith)⟩
    | coe x => exact hγ ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, K, a - x, 1,
        hid x (EReal.coe_lt_coe_iff.mp hgt)⟩

end ContinuousExtendedSpectrum

/-! ### 3. Scalar ODE/difference examples from Sections 1 and 3 -/

section MotivatingExamples

private lemma scalar_proj_eq_zero_or_id {P : ℝ →L[ℝ] ℝ} (hP : IsIdempotentElem P) :
    P = 0 ∨ P = ContinuousLinearMap.id ℝ ℝ := by
  have hid : P (P 1) = P 1 := DFunLike.congr_fun hP.eq 1
  have hmul : P (P 1) = P 1 * P 1 := by
    conv_lhs => rw [← mul_one (P 1), ← smul_eq_mul, map_smul, smul_eq_mul]
  rw [hid] at hmul
  have hroot : P 1 = 0 ∨ P 1 = 1 := by
    have : P 1 * (P 1 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hroot with h0 | h1
  · exact Or.inl (ContinuousLinearMap.ext_ring h0)
  · exact Or.inr (ContinuousLinearMap.ext_ring h1)

/-- Scalar evolution operator `(μ t / μ s) • id` on `ℝ`, solving `x' = (μ'(t)/μ(t)) x` when `μ`
is differentiable. -/
noncomputable def scalarRateEvol (μ : ℝ → ℝ) (t s : ℝ) : ℝ →L[ℝ] ℝ :=
  (μ t / μ s) • ContinuousLinearMap.id ℝ ℝ

@[simp, grind =]
lemma scalarRateEvol_apply (μ : ℝ → ℝ) (t s x : ℝ) :
    scalarRateEvol μ t s x = (μ t / μ s) * x := rfl

lemma scalarRateEvol_isLinearODEEvol {μ : ℝ → ℝ} (hμ : IsDiffTwoSidedGrowthRate μ) :
    IsLinearODEEvol (fun t ↦ (deriv μ t / μ t) • ContinuousLinearMap.id ℝ ℝ)
      (scalarRateEvol μ) := by
  have hts := hμ.isTwoSidedGrowthRate
  refine ⟨fun t ↦ ContinuousLinearMap.ext_ring (by simp [(hts.pos t).ne']), fun t s ↦ ?_⟩
  have hd : HasDerivAt (fun τ ↦ μ τ / μ s) (deriv μ t / μ s) t :=
    (hμ.differentiable t).hasDerivAt.div_const (μ s)
  refine (hd.smul_const (ContinuousLinearMap.id ℝ ℝ)).congr_deriv ?_
  refine ContinuousLinearMap.ext_ring ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, scalarRateEvol_apply, smul_eq_mul]
  field_simp [(hts.pos s).ne', (hts.pos t).ne']

/-- Exact spectrum `{1}` for the scalar evolution family `(μ t / μ s) • id` with respect to its own
growth rate `μ`. -/
theorem scalarRateEvol_spectrum_self {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) :
    contExtendedSpectrum (scalarRateEvol μ) μ = {(1 : EReal)} := by
  have hw : ∀ (γ t s : ℝ), ‖shiftedEvol (scalarRateEvol μ) μ γ t s‖ = (μ t / μ s) ^ (1 - γ) :=
    fun γ t s ↦ by
      have hpos : 0 < μ t / μ s := hμ.div_pos t s
      have hnorm : shiftedEvol (scalarRateEvol μ) μ γ t s =
          (μ t / μ s) ^ (1 - γ) • ContinuousLinearMap.id ℝ ℝ := by
        refine ContinuousLinearMap.ext_ring ?_
        simp only [shiftedEvol_apply, scalarRateEvol_apply, smul_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
        calc (μ t / μ s) ^ (-γ) * (μ t / μ s)
            = (μ t / μ s) ^ (-γ) * (μ t / μ s) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (μ t / μ s) ^ (-γ + 1) := (Real.rpow_add hpos _ _).symm
          _ = (μ t / μ s) ^ (1 - γ) := by congr 1; ring
      rw [hnorm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
        ContinuousLinearMap.norm_id, mul_one]
  ext γ; constructor
  · intro hγ
    cases γ with
    | bot =>
      exfalso; apply hγ
      refine ⟨0, 1, -1, 1, hasContUniformZMuDichotomyWith_zero hμ le_rfl one_pos fun t s _ ↦ ?_⟩
      simpa [shiftedEvol_zero] using (hw 0 t s).le
    | top =>
      exfalso; apply hγ
      refine ⟨2, 1, -1, 1, hasContUniformZMuDichotomyWith_id hμ le_rfl (by norm_num) fun t s _ ↦ ?_⟩
      rw [hw 2 t s]; norm_num
    | coe r =>
      by_contra hne
      have hne' : r ≠ 1 := fun h ↦ hne (by simp [h])
      apply hγ
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · refine ⟨0, 1, -1, 1 - r,
          hasContUniformZMuDichotomyWith_zero hμ le_rfl (by linarith) fun t s _ ↦ ?_⟩
        rw [hw r t s, one_mul]
      · refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, 1, 1 - r, 1,
          hasContUniformZMuDichotomyWith_id hμ le_rfl (by linarith) fun t s _ ↦ ?_⟩
        rw [hw r t s, one_mul]
  · intro hγ hr
    rw [mem_singleton_iff] at hγ
    rw [hγ] at hr
    rcases hr with ⟨P, K, α, β, hd⟩
    rcases hasContUniformZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, _, hfwd, hbwd⟩
    rcases scalar_proj_eq_zero_or_id (hidem 0) with h0 | h1
    · have ht : Tendsto (fun t : ℝ ↦ K * (μ t / μ 0) ^ β) atBot (𝓝 0) := by
        have hlog : Tendsto (fun t : ℝ ↦ Real.log (μ t)) atBot atBot :=
          Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
            _ hμ.tendsto_atBot (Eventually.of_forall hμ.pos))
        have hpow : Tendsto (fun t : ℝ ↦ (μ t) ^ β) atBot (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hβ hlog)).congr
            fun t ↦ (Real.rpow_def_of_pos (hμ.pos t) β).symm
        simpa [hμ.apply_zero] using hpow.const_mul K
      have hge : ∀ t : ℝ, t ≤ 0 → (1 : ℝ) ≤ K * (μ t / μ 0) ^ β := fun t ht0 ↦ by
        have hb := hbwd t 0 ht0
        simp only [h0, sub_zero, ContinuousLinearMap.comp_id] at hb
        have h1' : ‖shiftedEvol (scalarRateEvol μ) μ 1 t 0‖ = 1 := by rw [hw 1 t 0]; simp
        linarith
      have hlim := ge_of_tendsto ht ((eventually_le_atBot 0).mono hge)
      linarith
    · have ht : Tendsto (fun t : ℝ ↦ K * (μ t / μ 0) ^ α) atTop (𝓝 0) := by
        have hlog : Tendsto (fun t : ℝ ↦ Real.log (μ t)) atTop atTop :=
          Real.tendsto_log_atTop.comp hμ.tendsto_atTop
        have hpow : Tendsto (fun t : ℝ ↦ (μ t) ^ α) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hα hlog)).congr
            fun t ↦ (Real.rpow_def_of_pos (hμ.pos t) α).symm
        simpa [hμ.apply_zero] using hpow.const_mul K
      have hge : ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ K * (μ t / μ 0) ^ α := fun t ht0 ↦ by
        have hf := hfwd t 0 ht0
        simp only [h1, ContinuousLinearMap.comp_id] at hf
        have h1' : ‖shiftedEvol (scalarRateEvol μ) μ 1 t 0‖ = 1 := by rw [hw 1 t 0]; simp
        linarith
      have hlim := ge_of_tendsto ht ((eventually_ge_atTop 0).mono hge)
      linarith

/-- Self-growth: `(μ t / μ s) • id` has `μ`-bounded growth with constants `(1, 1)`. -/
theorem scalarRateEvol_hasGrowth_self {μ : ℝ → ℝ} (hμ : IsContGrowthRate μ) :
    HasContUniformMuGrowthWith (scalarRateEvol μ) μ 1 1 := by
  refine ⟨le_rfl, zero_le_one, fun t s ↦ ?_⟩
  rw [scalarRateEvol, norm_smul, Real.norm_of_nonneg (hμ.div_pos t s).le,
    ContinuousLinearMap.norm_id, mul_one, one_mul, growthRatioPower_def, mul_one]
  rcases lt_trichotomy t s with hts | rfl | hst
  · rw [Real.sign_of_neg (sub_neg.mpr hts), Real.rpow_neg_one, inv_div]
    exact (hμ.div_le_one hts.le).trans (hμ.one_le_div hts.le)
  · simp [hμ.ne_zero t]
  · rw [Real.sign_of_pos (sub_pos.mpr hst), Real.rpow_one]

/-- Discrete scalar evolution `(μ k / μ n) • id` on `ℝ`, generated by `A(k) = μ(k+1)/μ(k)`. -/
noncomputable def discreteScalarRateStep (μ : ℤ → ℝ) (hμ : IsTwoSidedDiscreteGrowthRate μ) :
    ℤ → ℝ ≃L[ℝ] ℝ :=
  scalarDiscreteEquiv (fun k ↦ μ (k + 1) / μ k)
    fun k ↦ (_root_.div_pos (hμ.pos (k + 1)) (hμ.pos k)).ne'

theorem discreteZEvol_scalarRateStep {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ)
    (k n : ℤ) (x : ℝ) :
    discreteZEvol (discreteScalarRateStep μ hμ) k n x = (μ k / μ n) * x := by
  have hpow : ∀ m : ℤ, ∀ d : ℕ, ∀ y : ℝ,
      discreteZEvolAux (discreteScalarRateStep μ hμ) m d y = (μ (m + d) / μ m) * y := by
    intro m d y
    induction d with
    | zero => simp [discreteZEvolAux_zero, hμ.ne_zero m]
    | succ d ih =>
      rw [discreteZEvolAux_succ, ContinuousLinearEquiv.trans_apply, ih, discreteScalarRateStep,
        scalarDiscreteEquiv_apply, ← mul_assoc]
      congr 1
      have hidx : m + (d : ℤ) + 1 = m + ↑(d + 1) := by push_cast; ring
      rw [hidx]
      field_simp [hμ.ne_zero m, hμ.ne_zero (m + d)]
  by_cases hnk : n ≤ k
  · rw [discreteZEvol_def]; simp only [hnk, ↓reduceIte]
    rw [hpow n (k - n).toNat x]
    have hidx : n + ↑(k - n).toNat = k := by omega
    rw [hidx]
  · have hkn : k ≤ n := (not_le.mp hnk).le
    rw [discreteZEvol_def]; simp only [hnk, ↓reduceIte]
    set d := (n - k).toNat
    have hidx : k + (d : ℤ) = n := by omega
    have hinv : (discreteZEvolAux (discreteScalarRateStep μ hμ) k d).symm x =
        (μ k / μ n) * x := by
      apply (discreteZEvolAux (discreteScalarRateStep μ hμ) k d).injective
      rw [(discreteZEvolAux (discreteScalarRateStep μ hμ) k d).apply_symm_apply, hpow k d, hidx,
        ← mul_assoc]
      have h1 : (μ n / μ k) * (μ k / μ n) = 1 := by field_simp [hμ.ne_zero k, hμ.ne_zero n]
      rw [h1, one_mul]
    exact hinv

/-- Discrete scalar step `A(k) = μ(k+1)/μ(k)` has `discreteZSpectrum = {1}` with respect to `μ`. -/
theorem discreteZSpectrum_scalarRateStep {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) :
    discreteZSpectrum
      (fun k n ↦ (discreteZEvol (discreteScalarRateStep μ hμ) k n : ℝ →L[ℝ] ℝ)) μ =
        {(1 : EReal)} := by
  set Φ := fun k n ↦ (discreteZEvol (discreteScalarRateStep μ hμ) k n : ℝ →L[ℝ] ℝ)
  have hnorm_w : ∀ (γ : ℝ) (k n : ℤ), ‖discreteZWeightedEvol Φ μ γ k n‖ =
      (μ k / μ n) ^ (1 - γ) := fun γ k n ↦ by
    have hdiv := hμ.div_pos k n
    have hfx : discreteZWeightedEvol Φ μ γ k n =
        (μ k / μ n) ^ (1 - γ) • ContinuousLinearMap.id ℝ ℝ := by
      refine ContinuousLinearMap.ext_ring ?_
      simp only [discreteZWeightedEvol_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
      change (μ k / μ n) ^ (-γ) * discreteZEvol (discreteScalarRateStep μ hμ) k n 1 =
        (μ k / μ n) ^ (1 - γ)
      rw [discreteZEvol_scalarRateStep hμ k n 1, mul_one]
      nth_rw 2 [← Real.rpow_one (μ k / μ n)]
      rw [← Real.rpow_add hdiv]; congr 1; ring
    rw [hfx, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hdiv.le _),
      ContinuousLinearMap.norm_id, mul_one]
  ext γ; constructor
  · intro hγ
    cases γ with
    | bot =>
      exfalso; apply hγ
      refine ⟨0, 1, -1, 1, hasDiscreteZMuDichotomyWith_zero hμ le_rfl one_pos fun k n _ ↦ ?_⟩
      rw [hnorm_w 0 k n]; simp
    | top =>
      exfalso; apply hγ
      refine ⟨2, 1, -1, 1, hasDiscreteZMuDichotomyWith_id hμ le_rfl (by norm_num) fun k n _ ↦ ?_⟩
      rw [hnorm_w 2 k n]; norm_num
    | coe r =>
      by_contra hne
      have hne' : r ≠ 1 := fun h ↦ hne (by simp [h])
      apply hγ
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · refine ⟨0, 1, -1, 1 - r,
          hasDiscreteZMuDichotomyWith_zero hμ le_rfl (by linarith) fun k n _ ↦ ?_⟩
        rw [hnorm_w r k n, one_mul]
      · refine ⟨fun _ ↦ ContinuousLinearMap.id ℝ ℝ, 1, 1 - r, 1,
          hasDiscreteZMuDichotomyWith_id hμ le_rfl (by linarith) fun k n _ ↦ ?_⟩
        rw [hnorm_w r k n, one_mul]
  · intro hγ hr
    rw [mem_singleton_iff] at hγ
    rw [hγ] at hr
    rcases hr with ⟨P, K, α, β, hd⟩
    rcases hasDiscreteZMuDichotomyWith_iff.mp hd with ⟨hK, hα, hβ, hidem, _, hfwd, hbwd⟩
    rcases scalar_proj_eq_zero_or_id (hidem 0) with h0 | h1
    · have ht : Tendsto (fun k : ℤ ↦ K * (μ k / μ 0) ^ β) atBot (𝓝 0) := by
        have hlog : Tendsto (fun k : ℤ ↦ Real.log (μ k)) atBot atBot :=
          Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
            _ hμ.tendsto_atBot (Eventually.of_forall hμ.pos))
        have hpow : Tendsto (fun k : ℤ ↦ (μ k) ^ β) atBot (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (Tendsto.atBot_mul_const hβ hlog)).congr
            fun k ↦ (Real.rpow_def_of_pos (hμ.pos k) β).symm
        simpa [hμ.apply_zero] using hpow.const_mul K
      have hge : ∀ k : ℤ, k ≤ 0 → (1 : ℝ) ≤ K * (μ k / μ 0) ^ β := fun k hk ↦ by
        have hb := hbwd k 0 hk
        simp only [h0, sub_zero, ContinuousLinearMap.comp_id] at hb
        have h1' : ‖discreteZWeightedEvol Φ μ 1 k 0‖ = 1 := by rw [hnorm_w 1 k 0]; simp
        linarith
      have hlim := ge_of_tendsto ht ((eventually_le_atBot 0).mono hge)
      linarith
    · have ht : Tendsto (fun k : ℤ ↦ K * (μ k / μ 0) ^ α) atTop (𝓝 0) := by
        have hlog : Tendsto (fun k : ℤ ↦ Real.log (μ k)) atTop atTop :=
          Real.tendsto_log_atTop.comp hμ.tendsto_atTop
        have hpow : Tendsto (fun k : ℤ ↦ (μ k) ^ α) atTop (𝓝 0) :=
          (Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hα hlog)).congr
            fun k ↦ (Real.rpow_def_of_pos (hμ.pos k) α).symm
        simpa [hμ.apply_zero] using hpow.const_mul K
      have hge : ∀ k : ℤ, 0 ≤ k → (1 : ℝ) ≤ K * (μ k / μ 0) ^ α := fun k hk ↦ by
        have hf := hfwd k 0 hk
        simp only [h1, ContinuousLinearMap.comp_id] at hf
        have h1' : ‖discreteZWeightedEvol Φ μ 1 k 0‖ = 1 := by rw [hnorm_w 1 k 0]; simp
        linarith
      have hlim := ge_of_tendsto ht ((eventually_ge_atTop 0).mono hge)
      linarith

/-- Discrete scalar step `A(k) = μ(k+1)/μ(k)` has `μ`-bounded growth with constants `(1, 1)`. -/
theorem discreteZHasGrowth_scalarRateStep {μ : ℤ → ℝ} (hμ : IsTwoSidedDiscreteGrowthRate μ) :
    HasDiscreteZMuGrowthWith
      (fun k n ↦ (discreteZEvol (discreteScalarRateStep μ hμ) k n : ℝ →L[ℝ] ℝ)) μ 1 1 := by
  refine ⟨le_rfl, zero_le_one, fun k n ↦ ?_⟩
  have heq : (discreteZEvol (discreteScalarRateStep μ hμ) k n : ℝ →L[ℝ] ℝ) =
      (μ k / μ n) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext_ring ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    exact (discreteZEvol_scalarRateStep hμ k n 1).trans (mul_one _)
  dsimp only
  rw [heq, norm_smul, Real.norm_of_nonneg (hμ.div_pos k n).le,
    ContinuousLinearMap.norm_id, mul_one, one_mul, mul_one]
  rcases lt_trichotomy k n with hkn | rfl | hnk
  · rw [Real.sign_of_neg (sub_neg.mpr (Int.cast_lt.mpr hkn)), Real.rpow_neg_one, inv_div]
    exact (hμ.div_le_one hkn.le).trans (hμ.one_le_div hkn.le)
  · simp [hμ.ne_zero k]
  · rw [Real.sign_of_pos (sub_pos.mpr (Int.cast_lt.mpr hnk)), Real.rpow_one]

/-- Continuous system `\dot{x} = 2 |t| x` is solved by `scalarRateEvol contQuadExpRate`. -/
theorem contQuadODE_isLinearODEEvol :
    IsLinearODEEvol (fun t : ℝ ↦ (2 * |t|) • ContinuousLinearMap.id ℝ ℝ)
      (scalarRateEvol contQuadExpRate) := by
  have hdiff := isDiffTwoSidedGrowthRate_contQuadExpRate
  have h1 := scalarRateEvol_isLinearODEEvol hdiff
  have hgen : (fun t : ℝ ↦ (deriv contQuadExpRate t / contQuadExpRate t) •
      ContinuousLinearMap.id ℝ ℝ) = fun t ↦ (2 * |t|) • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    rw [(hasDerivAt_contQuadExpRate t).deriv]
    have hpos : contQuadExpRate t ≠ 0 := (hdiff.isTwoSidedGrowthRate.pos t).ne'
    field_simp [hpos]
  rwa [hgen] at h1

theorem contQuadODE_spectrum_quad :
    contExtendedSpectrum (scalarRateEvol contQuadExpRate) contQuadExpRate = {(1 : EReal)} :=
  scalarRateEvol_spectrum_self isContGrowthRate_contQuadExpRate

/-- Continuous system `\dot{x} = (1 / (1 + |t|)) x` is solved by `scalarRateEvol contPolyRate`. -/
theorem contPolyODE_isLinearODEEvol :
    IsLinearODEEvol (fun t : ℝ ↦ (1 + |t|)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (scalarRateEvol contPolyRate) := by
  have hdiff := isDiffTwoSidedGrowthRate_contPolyRate
  have h1 := scalarRateEvol_isLinearODEEvol hdiff
  have hgen : (fun t : ℝ ↦ (deriv contPolyRate t / contPolyRate t) •
      ContinuousLinearMap.id ℝ ℝ) = fun t ↦ (1 + |t|)⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    rw [(hasDerivAt_contPolyRate t).deriv]
    have hpos : contPolyRate t ≠ 0 := (hdiff.isTwoSidedGrowthRate.pos t).ne'
    field_simp [hpos]
  rwa [hgen] at h1

/-- Continuous system `\dot{x} = 3 t^2 x` is solved by `scalarRateEvol contCubeExpRate`. -/
theorem contCubeODE_isLinearODEEvol :
    IsLinearODEEvol (fun t : ℝ ↦ (3 * t ^ 2) • ContinuousLinearMap.id ℝ ℝ)
      (scalarRateEvol contCubeExpRate) := by
  have hdiff := isDiffTwoSidedGrowthRate_contCubeExpRate
  have h1 := scalarRateEvol_isLinearODEEvol hdiff
  have hgen : (fun t : ℝ ↦ (deriv contCubeExpRate t / contCubeExpRate t) •
      ContinuousLinearMap.id ℝ ℝ) = fun t ↦ (3 * t ^ 2) • ContinuousLinearMap.id ℝ ℝ := by
    funext t
    have hd : HasDerivAt contCubeExpRate (contCubeExpRate t * (3 * t ^ 2)) t := by
      have hd0 := (hasDerivAt_pow 3 t).exp
      refine hd0.congr_deriv ?_
      rw [contCubeExpRate_apply]; norm_num
    rw [hd.deriv]
    have hpos : contCubeExpRate t ≠ 0 := (hdiff.isTwoSidedGrowthRate.pos t).ne'
    field_simp [hpos]
  rwa [hgen] at h1

/-- Discrete quadratic step `q(k+1)/q(k)` matches `exp(2k+1)` for `k ≥ 0` and
`exp(-2k-1)` for `k < 0`. -/
lemma discreteQuadStep_eq (k : ℤ) :
    discreteQuadExpZRate (k + 1) / discreteQuadExpZRate k =
      if 0 ≤ k then Real.exp (2 * (k : ℝ) + 1) else Real.exp (-2 * (k : ℝ) - 1) := by
  by_cases hk : 0 ≤ k
  · have hk1 : 0 ≤ k + 1 := by omega
    rw [discreteQuadExpZRate_of_nonneg hk1, discreteQuadExpZRate_of_nonneg hk]
    simp only [hk, ↓reduceIte, ← Real.exp_sub]
    congr 1; push_cast; ring
  · have hlt : k < 0 := not_le.mp hk
    rw [discreteQuadExpZRate_of_neg hlt]
    simp only [hk, ↓reduceIte]
    have hle1 : k + 1 ≤ 0 := by omega
    rcases hle1.eq_or_lt with hk1_0 | hk1_neg
    · have hk_neg1 : k = -1 := by omega
      subst hk_neg1
      rw [show (-1 : ℤ) + 1 = 0 by rfl, discreteQuadExpZRate_zero]
      norm_num [Real.exp_neg]
    · rw [discreteQuadExpZRate_of_neg hk1_neg, ← Real.exp_sub]
      congr 1; push_cast; ring

/-- Discrete contracting cubic step `a(n) = exp(-3n^2 - 3n - 1)` generates
`(c(k) / c(n))⁻¹ • id`. -/
noncomputable def discreteCubicContractStep : ℤ → ℝ ≃L[ℝ] ℝ :=
  scalarDiscreteEquiv (fun n ↦ Real.exp (-3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1))
    fun _ ↦ Real.exp_ne_zero _

theorem discreteZEvol_discreteCubicContractStep (k n : ℤ) (x : ℝ) :
    discreteZEvol discreteCubicContractStep k n x =
      (discreteCubeExpZRate k / discreteCubeExpZRate n)⁻¹ * x := by
  have hstep : discreteCubicContractStep =
      scalarDiscreteEquiv (fun m ↦ (discreteCubeExpZRate (m + 1) / discreteCubeExpZRate m)⁻¹)
        (fun m ↦ inv_ne_zero ((isTwoSidedDiscreteGrowthRate_discreteCubeExpZRate.div_pos
          (m + 1) m).ne')) := by
    funext m; ext y
    simp only [discreteCubicContractStep, scalarDiscreteEquiv_apply, discreteCubeExpZRate_apply]
    congr 1
    rw [inv_div, ← Real.exp_sub]
    congr 1; push_cast; ring
  have hinv_mu : IsTwoSidedDiscreteGrowthRate (fun m ↦ discreteCubeExpZRate m) :=
    isTwoSidedDiscreteGrowthRate_discreteCubeExpZRate
  have hpow : ∀ m : ℤ, ∀ d : ℕ, ∀ y : ℝ,
      discreteZEvolAux discreteCubicContractStep m d y =
        (discreteCubeExpZRate (m + d) / discreteCubeExpZRate m)⁻¹ * y := by
    intro m d y
    induction d with
    | zero => simp [discreteZEvolAux_zero]
    | succ d ih =>
      rw [discreteZEvolAux_succ, ContinuousLinearEquiv.trans_apply, ih, hstep,
        scalarDiscreteEquiv_apply, ← mul_assoc]
      congr 1
      have hidx : m + (d : ℤ) + 1 = m + ↑(d + 1) := by push_cast; ring
      rw [hidx]
      field_simp [hinv_mu.ne_zero m, hinv_mu.ne_zero (m + d), hinv_mu.ne_zero (m + ↑(d + 1))]
  by_cases hnk : n ≤ k
  · rw [discreteZEvol_def]; simp only [hnk, ↓reduceIte]
    rw [hpow n (k - n).toNat x]
    have hidx : n + ↑(k - n).toNat = k := by omega
    rw [hidx]
  · rw [discreteZEvol_def]; simp only [hnk, ↓reduceIte]
    set d := (n - k).toNat
    have hidx : k + (d : ℤ) = n := by omega
    apply (discreteZEvolAux discreteCubicContractStep k d).injective
    rw [(discreteZEvolAux discreteCubicContractStep k d).apply_symm_apply, hpow k d, hidx,
      ← mul_assoc]
    have h1 : (discreteCubeExpZRate n / discreteCubeExpZRate k)⁻¹ *
        (discreteCubeExpZRate k / discreteCubeExpZRate n)⁻¹ = 1 := by
      field_simp [hinv_mu.ne_zero k, hinv_mu.ne_zero n]
    rw [h1, one_mul]

end MotivatingExamples

end Papers.arxiv_2507_21940
