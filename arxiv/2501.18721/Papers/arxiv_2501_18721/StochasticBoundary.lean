module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.Diffusion.BoundaryClassification
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Papers.arxiv_2501_18721.FellerReduction
public import TauCeti.Probability.Process.HittingTime

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Process.Patching
import TauCeti.Probability.Process.StochasticInterval

/-!
# Stochastic Boundary Classification, Itô Reduction, and Fichera Boundary Rules

Formalization of Section 4 (`\eqref{FP}`, `\eqref{CEVP}`) and the Fichera boundary condition
classification from Section 1 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`):

1. **Generator bridges and Feller SDE `\eqref{FP}` left-boundary classification at $y = 0$**:
   - `Papers.arxiv_2501_18721.itoGenerator_cev_eq_cevOp`,
     `Papers.arxiv_2501_18721.itoGenerator_cev_sub_rate_eq_cevTerminalOp`,
     `Papers.arxiv_2501_18721.itoGenerator_fellerFP_eq_diffusionGenerator`: exact
     identification of the CEV and Feller Itô generators with `cevOp`, `cevTerminalOp`, and
     `diffusionGenerator`.
   - `Papers.arxiv_2501_18721.fellerFP_exitLeft_of_nonpos`,
     `Papers.arxiv_2501_18721.fellerFP_regularLeft_of_pos_lt`,
     `Papers.arxiv_2501_18721.fellerFP_entranceLeft_of_le`,
     `Papers.arxiv_2501_18721.fellerFP_accessibleLeft_iff`,
     `Papers.arxiv_2501_18721.fellerFP_requiresBoundaryCondition_iff`: Feller's boundary
     classification at $y = 0$ for $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a Y_t}\,\mathrm{d}W_t$
     ($a > 0$), isolating $0 < c < a$ as the exact regime requiring a boundary condition at $y = 0$.
2. **Itô transformation of the CEV process `\eqref{CEVP}` to Feller's process `\eqref{FP}`**:
   - `Papers.arxiv_2501_18721.contDiffOn_fellerCoord`,
     `Papers.arxiv_2501_18721.deriv_fellerCoord`,
     `Papers.arxiv_2501_18721.deriv_deriv_fellerCoord`: $C^2$ regularity and first/second
     derivatives of $y = x^{2(1-\alpha)} / (\sigma^2 (1-\alpha)^2)$ on $(0, \infty)$.
   - `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_signed`,
     `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev`,
     `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_reflected`: application of the
     stopped open-set $C^2$ Itô formula
     (`ProbabilityTheory.IsItoProcess.stoppedProcess_comp_contDiffOn`) up to an `ℱ`-stopping time
     $\tau$ on which $F > 0$, transforming $\mathrm{d}F_t = \sigma F_t^\alpha\,\mathrm{d}W_t$
     ($\alpha \ne 1$) into the stopped Feller diffusion
     $\mathrm{d}Y_t^\tau = 1_{\{t \le \tau\}}\frac{1-2\alpha}{1-\alpha}\,\mathrm{d}t +
     1_{\{t \le \tau\}} 2\sqrt{Y_t}\,\mathrm{d}\widetilde{W}_t$ ($a = 2$, $b = 0$,
     $c = (1 - 2\alpha)/(1 - \alpha)$); stopping avoids vacuity when $\alpha < 1$, where $x = 0$
     is attainable in finite time.
   - `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_of_one_lt`: unstopped global
     corollary for $\alpha > 1$ (where $x = 0$ is unattainable), deduced via $\tau = \top$.
   - `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_gluedWiener`,
     `Papers.arxiv_2501_18721.exists_stopped_cev_fellerCoord_witness`: non-vacuity witness on
     Wiener space (`stdWienerInfinitePi`, `gluedWienerProcess`, $\alpha = 0$, $\sigma = 1$,
     $F_t = 1 + W_t$, $\tau = \inf\{t \ge 0 : F_t \le 1/2\}$) with strictly positive lifetime
     $0 < \tau$.
3. **CEV boundary classification at $x = 0$, Kelvin duality at $x = +\infty$, and Fichera rules**:
   - `Papers.arxiv_2501_18721.cevBoundary_regularLeft_of_lt_half`,
     `Papers.arxiv_2501_18721.cevBoundary_exitLeft_of_half_le_lt_one`,
     `Papers.arxiv_2501_18721.cevBoundary_entranceLeft_of_one_lt`,
     `Papers.arxiv_2501_18721.cevBoundary_accessibleLeft_iff`,
     `Papers.arxiv_2501_18721.cevBoundary_requiresZeroBC_iff`: Feller boundary classification of
     the CEV process at $x = 0$ across $\alpha < 1/2$, $1/2 \le \alpha < 1$, and $\alpha > 1$.
   - `Papers.arxiv_2501_18721.cevBoundary_atTop_via_kelvin`,
     `Papers.arxiv_2501_18721.ficheraDriftAtZero`,
     `Papers.arxiv_2501_18721.FicheraBoundaryRegime`,
     `Papers.arxiv_2501_18721.ficheraBoundaryRegime`,
     `Papers.arxiv_2501_18721.ficheraBoundaryRule`: Kelvin duality $2 - \alpha$ at $x = +\infty$
     and complete Fichera boundary condition rules across $\alpha < 1/2$,
     $1/2 \le \alpha \le 3/2$, and $\alpha > 3/2$.

## Source correspondence

- **Fichera boundary condition rules across $\alpha$** (Section 1,
  `main.tex` lines 133--138, 163; Section 4, line 322):
  `Papers.arxiv_2501_18721.cevBoundary_atTop_via_kelvin`,
  `Papers.arxiv_2501_18721.ficheraDriftAtZero`,
  `Papers.arxiv_2501_18721.FicheraBoundaryRegime`,
  `Papers.arxiv_2501_18721.ficheraBoundaryRegime`,
  `Papers.arxiv_2501_18721.ficheraBoundaryRule`.
- **Feller boundary classification of `\eqref{FP}` at $y = 0$** (Section 4,
  `main.tex` lines 301--308):
  `Papers.arxiv_2501_18721.itoGenerator_fellerFP_eq_diffusionGenerator`,
  `Papers.arxiv_2501_18721.fellerFP_exitLeft_of_nonpos`,
  `Papers.arxiv_2501_18721.fellerFP_regularLeft_of_pos_lt`,
  `Papers.arxiv_2501_18721.fellerFP_entranceLeft_of_le`,
  `Papers.arxiv_2501_18721.fellerFP_accessibleLeft_iff`,
  `Papers.arxiv_2501_18721.fellerFP_requiresBoundaryCondition_iff`.
- **Itô transformation of `\eqref{CEVP}` to `\eqref{FP}` and CEV boundary classification**
  (Section 4, `main.tex` lines 310--322):
  `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev`,
  `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_of_one_lt`,
  `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_signed`,
  `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_reflected`,
  `Papers.arxiv_2501_18721.isItoProcess_fellerCoord_cev_gluedWiener`,
  `Papers.arxiv_2501_18721.exists_stopped_cev_fellerCoord_witness`,
  `Papers.arxiv_2501_18721.cevBoundary_regularLeft_of_lt_half`,
  `Papers.arxiv_2501_18721.cevBoundary_exitLeft_of_half_le_lt_one`,
  `Papers.arxiv_2501_18721.cevBoundary_entranceLeft_of_one_lt`,
  `Papers.arxiv_2501_18721.cevBoundary_accessibleLeft_iff`,
  `Papers.arxiv_2501_18721.cevBoundary_requiresZeroBC_iff`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2501_18721

/-! ### 1. Generator Bridges and Feller SDE Boundary Classification at `y = 0` -/

/-- At $x \ge 0$, the Itô generator of the zero-rate CEV diffusion
$\mathrm{d}F_t = \sigma F_t^\alpha\,\mathrm{d}W_t$ coincides with `cevOp`. -/
theorem itoGenerator_cev_eq_cevOp {σ α x : ℝ} (hx : 0 ≤ x) (V : ℝ → ℝ) :
    ProbabilityTheory.itoGenerator 0 (fun z ↦ σ * z ^ α) V x = cevOp σ α V x := by
  rw [ProbabilityTheory.itoGenerator_apply, Pi.zero_apply, zero_mul, zero_add, cevOp_apply]
  have hsq : (σ * x ^ α) ^ 2 = σ ^ 2 * x ^ (2 * α) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm α 2]
  rw [hsq]; ring

/-- At $x \ge 0$, discounting the risk-neutral CEV Itô generator
$r x \partial_x + \frac{1}{2} \sigma^2 x^{2\alpha} \partial_x^2$ by $r$ yields `cevTerminalOp`. -/
theorem itoGenerator_cev_sub_rate_eq_cevTerminalOp {r σ α x : ℝ} (hx : 0 ≤ x) (V : ℝ → ℝ) :
    ProbabilityTheory.itoGenerator (fun z ↦ r * z) (fun z ↦ σ * z ^ α) V x - r * V x =
      cevTerminalOp r σ α V x := by
  rw [ProbabilityTheory.itoGenerator_apply, cevTerminalOp_apply]
  have hsq : (σ * x ^ α) ^ 2 = σ ^ 2 * x ^ (2 * α) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx, Nat.cast_ofNat, mul_comm α 2]
  rw [hsq]; ring

/-- For $a \ge 0$ and $y \ge 0$, the Itô generator of Feller's process
$\mathrm{d}Y_t = (b Y_t + c)\,\mathrm{d}t + \sqrt{2 a Y_t}\,\mathrm{d}W_t$ equals
`ProbabilityTheory.diffusionGenerator` with drift $b y + c$ and variance $2 a y$. -/
theorem itoGenerator_fellerFP_eq_diffusionGenerator {a b c y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y)
    (f : ℝ → ℝ) :
    ProbabilityTheory.itoGenerator (fun z ↦ b * z + c) (fun z ↦ Real.sqrt (2 * a * z)) f y =
      ProbabilityTheory.diffusionGenerator (fun z ↦ b * z + c) (fun z ↦ 2 * a * z) f y := by
  rw [ProbabilityTheory.itoGenerator_apply, ProbabilityTheory.diffusionGenerator_apply,
    Real.sq_sqrt (by positivity)]

/-- For Feller's process $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a Y_t}\,\mathrm{d}W_t$ with
$a > 0$ and $c \le 0$, the boundary $y = 0$ is a Feller **exit** boundary (attainable in finite
time and absorbing; no boundary condition is required). -/
theorem fellerFP_exitLeft_of_nonpos {a c : ℝ} (ha : 0 < a) (hc : c ≤ 0) :
    ProbabilityTheory.IsFellerExitLeft (fun _ ↦ c) (fun y ↦ 2 * a * y) 1 0 1 :=
  ProbabilityTheory.isFellerExitLeft_fellerCIR_of_nonpos hc ha

/-- For Feller's process $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a Y_t}\,\mathrm{d}W_t$ with
$0 < c < a$, the boundary $y = 0$ is a Feller **regular** boundary (attainable in finite time and
admitting reflecting or absorbing boundary conditions). -/
theorem fellerFP_regularLeft_of_pos_lt {c a : ℝ} (hc : 0 < c) (hca : c < a) :
    ProbabilityTheory.IsFellerRegularLeft (fun _ ↦ c) (fun y ↦ 2 * a * y) 1 0 1 :=
  ProbabilityTheory.isFellerRegularLeft_fellerCIR_of_pos_lt hc hca

/-- For Feller's process $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a Y_t}\,\mathrm{d}W_t$ with
$a > 0$ and $a \le c$, the boundary $y = 0$ is an **entrance** boundary and is unattainable from
the interior (no boundary condition is required). -/
theorem fellerFP_entranceLeft_of_le {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    ProbabilityTheory.IsFellerEntranceLeft (fun _ ↦ c) (fun y ↦ 2 * a * y) 1 0 1 ∧
      ¬ ProbabilityTheory.IsFellerAccessibleLeft (fun _ ↦ c) (fun y ↦ 2 * a * y) 1 0 1 := by
  have hent := ProbabilityTheory.isFellerEntranceLeft_fellerCIR_of_le ha hac
  refine ⟨hent, ?_⟩
  rw [ProbabilityTheory.isFellerAccessibleLeft_iff]
  exact ((ProbabilityTheory.isFellerEntranceLeft_iff _ _ _ _ _).mp hent).1

/-- Accessibility of $y = 0$ for $\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a Y_t}\,\mathrm{d}W_t$
($a > 0$): $y = 0$ is accessible if and only if $c < a$. -/
theorem fellerFP_accessibleLeft_iff {a c : ℝ} (ha : 0 < a) :
    ProbabilityTheory.IsFellerAccessibleLeft (fun _ ↦ c) (fun y ↦ 2 * a * y) 1 0 1 ↔
      c < a :=
  ProbabilityTheory.isFellerAccessibleLeft_fellerCIR_iff ha

/-- Boundary condition criterion at $y = 0$ for
$\mathrm{d}Y_t = c\,\mathrm{d}t + \sqrt{2 a Y_t}\,\mathrm{d}W_t$ ($a > 0$): $y = 0$ is a regular
boundary requiring a boundary condition if and only if $0 < c < a$. -/
theorem fellerFP_requiresBoundaryCondition_iff {a c : ℝ} (ha : 0 < a) :
    ProbabilityTheory.IsFellerRegularLeft (fun _ ↦ c) (fun y ↦ 2 * a * y) 1 0 1 ↔
      0 < c ∧ c < a := by
  refine ⟨fun hreg ↦ ⟨?_, ?_⟩, fun ⟨hc, hca⟩ ↦ fellerFP_regularLeft_of_pos_lt hc hca⟩
  · by_contra! hc
    exact (ProbabilityTheory.fellerBoundaryLeft_mutually_exclusive
      (b := fun _ ↦ c) (a_diff := fun y ↦ 2 * a * y) (x₀ := 1) (a := 0) (r := 1)).1
      ⟨hreg, fellerFP_exitLeft_of_nonpos ha hc⟩
  · by_contra! hac
    exact (ProbabilityTheory.fellerBoundaryLeft_mutually_exclusive
      (b := fun _ ↦ c) (a_diff := fun y ↦ 2 * a * y) (x₀ := 1) (a := 0) (r := 1)).2.1
      ⟨hreg, (fellerFP_entranceLeft_of_le ha hac).1⟩

/-! ### 2. Itô Transformation of the CEV Process to Feller's Process -/

/-- The Feller coordinate map $x \mapsto x^{2(1 - \alpha)} / (\sigma^2 (1 - \alpha)^2)$ is
Borel measurable on $\mathbb{R}$. -/
theorem measurable_fellerCoord (σ α : ℝ) : Measurable (fellerCoord σ α) := by
  rw [show fellerCoord σ α = fun x ↦ x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
    funext (fellerCoord_def σ α)]
  exact (measurable_id.pow_const _).div_const _

/-- Smoothness of `fellerCoord σ α` on the open positive half-line $(0, \infty)$ for any $n$. -/
theorem contDiffOn_fellerCoord (σ α : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fellerCoord σ α) (Set.Ioi 0) := by
  rw [show fellerCoord σ α = fun x ↦ x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
    funext (fellerCoord_def σ α)]
  exact fun _ hx ↦
    ((Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).div_const _).contDiffWithinAt

private lemma hasDerivAt_fellerCoord {σ α x : ℝ} (hα : α ≠ 1) (hx : 0 < x) :
    HasDerivAt (fellerCoord σ α) (2 * x ^ (1 - 2 * α) / (σ ^ 2 * (1 - α))) x := by
  rw [show fellerCoord σ α = fun z : ℝ ↦ z ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2) from
    funext (fellerCoord_def σ α)]
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2))
      (2 * (1 - α) * x ^ (2 * (1 - α) - 1) / (σ ^ 2 * (1 - α) ^ 2)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).div_const _
  refine hd.congr_deriv ?_
  have hexp : 2 * (1 - α) - 1 = 1 - 2 * α := by ring
  rw [hexp]
  by_cases hσ : σ = 0
  · subst hσ; simp
  · field_simp

/-- First derivative of `fellerCoord σ α` at $x > 0$ for $\alpha \ne 1$:
$y'(x) = 2 x^{1 - 2\alpha} / (\sigma^2 (1 - \alpha))$. -/
theorem deriv_fellerCoord {σ α x : ℝ} (hα : α ≠ 1) (hx : 0 < x) :
    deriv (fellerCoord σ α) x = 2 * x ^ (1 - 2 * α) / (σ ^ 2 * (1 - α)) :=
  (hasDerivAt_fellerCoord hα hx).deriv

/-- Second derivative of `fellerCoord σ α` at $x > 0$ for $\alpha \ne 1$:
$y''(x) = 2 (1 - 2\alpha) x^{-2\alpha} / (\sigma^2 (1 - \alpha))$. -/
theorem deriv_deriv_fellerCoord {σ α x : ℝ} (hα : α ≠ 1) (hx : 0 < x) :
    deriv (deriv (fellerCoord σ α)) x =
      2 * (1 - 2 * α) * x ^ (-2 * α) / (σ ^ 2 * (1 - α)) := by
  have hEq : deriv (fellerCoord σ α) =ᶠ[𝓝 x]
      fun z : ℝ ↦ 2 * z ^ (1 - 2 * α) / (σ ^ 2 * (1 - α)) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    exact deriv_fellerCoord hα hz
  have hd : HasDerivAt (fun z : ℝ ↦ 2 * z ^ (1 - 2 * α) / (σ ^ 2 * (1 - α)))
      (2 * ((1 - 2 * α) * x ^ (1 - 2 * α - 1)) / (σ ^ 2 * (1 - α))) x :=
    ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul 2).div_const _
  rw [hEq.deriv_eq, hd.deriv]
  have hexp : 1 - 2 * α - 1 = -2 * α := by ring
  rw [hexp]; ring

private lemma fellerCoord_ito_drift_id {σ α x : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hx : 0 < x) :
    deriv (fellerCoord σ α) x * 0 +
        (1 / 2) * deriv (deriv (fellerCoord σ α)) x * (σ * x ^ α) ^ 2 =
      fellerForwardC α := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [deriv_deriv_fellerCoord hα hx, fellerForwardC_def, mul_zero, zero_add]
  have hsq : (σ * x ^ α) ^ 2 = σ ^ 2 * x ^ (2 * α) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ α) 2, ← Real.rpow_mul hx.le, Nat.cast_ofNat, mul_comm α 2]
  have hpow : x ^ (-2 * α) * x ^ (2 * α) = 1 := by
    rw [← Real.rpow_add hx, show -2 * α + 2 * α = 0 by ring, Real.rpow_zero]
  rw [hsq]
  calc
    (1 / 2) * (2 * (1 - 2 * α) * x ^ (-2 * α) / (σ ^ 2 * (1 - α))) * (σ ^ 2 * x ^ (2 * α))
      = (1 - 2 * α) * (x ^ (-2 * α) * x ^ (2 * α)) * σ ^ 2 / (σ ^ 2 * (1 - α)) := by ring
    _ = (1 - 2 * α) / (1 - α) := by rw [hpow, mul_one]; field_simp [hσ.ne', h1]

private lemma fellerCoord_ito_diff_id {σ α x : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) (hx : 0 < x) :
    deriv (fellerCoord σ α) x * (σ * x ^ α) =
      (if α < 1 then 2 else -2) * Real.sqrt (fellerCoord σ α x) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [deriv_fellerCoord hα hx, fellerCoord_def]
  have hpow_l : x ^ (1 - 2 * α) * x ^ α = x ^ (1 - α) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hpow_r : x ^ (2 * (1 - α)) = (x ^ (1 - α)) ^ 2 := by
    rw [← Real.rpow_natCast (x ^ (1 - α)) 2, ← Real.rpow_mul hx.le, Nat.cast_ofNat]; ring_nf
  have hsqrt : Real.sqrt (x ^ (2 * (1 - α)) / (σ ^ 2 * (1 - α) ^ 2)) =
      |x ^ (1 - α) / (σ * (1 - α))| := by
    rw [hpow_r, ← mul_pow, ← div_pow, Real.sqrt_sq_eq_abs]
  have hquot : 2 * x ^ (1 - 2 * α) / (σ ^ 2 * (1 - α)) * (σ * x ^ α) =
      2 * (x ^ (1 - α) / (σ * (1 - α))) := by
    calc
      2 * x ^ (1 - 2 * α) / (σ ^ 2 * (1 - α)) * (σ * x ^ α)
        = 2 * (x ^ (1 - 2 * α) * x ^ α) * σ / (σ ^ 2 * (1 - α)) := by ring
      _ = 2 * x ^ (1 - α) * σ / (σ ^ 2 * (1 - α)) := by rw [hpow_l]
      _ = 2 * (x ^ (1 - α) / (σ * (1 - α))) := by field_simp [hσ.ne', h1]
  rw [hquot, hsqrt]
  by_cases hlt : α < 1
  · have hpos : 0 < x ^ (1 - α) / (σ * (1 - α)) :=
      div_pos (Real.rpow_pos_of_pos hx _) (mul_pos hσ (by linarith))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, abs_of_pos hpos]
  · have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hlt) hα.symm
    have hneg : x ^ (1 - α) / (σ * (1 - α)) < 0 :=
      div_neg_of_pos_of_neg (Real.rpow_pos_of_pos hx _) (mul_neg_of_pos_of_neg hσ (by linarith))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, abs_of_neg hneg]; ring

private lemma isFilteredPreBrownianReal_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal ℱ (-W) P := by
  refine MeasureTheory.Adapted.isFilteredPreBrownianReal
    (fun t ↦ (hW.adapted t).neg)
    (hW.eval_zero_ae_eq_zero.mono fun ω h0 ↦ by simp [h0]) ?_ ?_
  · intro s t hst
    have hsub : (-W) t - (-W) s = fun ω ↦ (-1 : ℝ) * (W t ω - W s ω) := by
      ext ω; simp only [Pi.sub_apply, Pi.neg_apply]; ring
    rw [hsub]
    have hmap : P.map (fun ω ↦ (-1 : ℝ) * (W t ω - W s ω)) =
        (P.map (W t - W s)).map ((-1 : ℝ) * ·) :=
      (Measure.map_map (measurable_const_mul (-1))
        (((hW.adapted t).mono (ℱ.le t) le_rfl).sub ((hW.adapted s).mono (ℱ.le s) le_rfl))).symm
    refine ⟨(measurable_const_mul (-1)).aemeasurable.comp_aemeasurable
      (hW.hasLaw_sub_of_le hst).aemeasurable, ?_⟩
    rw [hmap, (hW.hasLaw_sub_of_le hst).map_eq, ProbabilityTheory.gaussianReal_map_const_mul,
      mul_zero, show NNReal.mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * (t - s) = t - s by ext; simp]
  · intro s t hst
    have hsub : (-W) t - (-W) s = Neg.neg ∘ (W t - W s) := by
      ext ω; simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply]; ring
    have hcomap : MeasurableSpace.comap (Neg.neg ∘ (W t - W s)) inferInstance =
        MeasurableSpace.comap (W t - W s) inferInstance := by
      refine le_antisymm
        (Measurable.comap_le ((measurable_neg (G := ℝ)).comp (comap_measurable (W t - W s)))) ?_
      have hinv : Neg.neg ∘ (Neg.neg ∘ (W t - W s)) = W t - W s := by ext ω; simp
      conv_lhs => rw [← hinv]
      exact Measurable.comap_le
        ((measurable_neg (G := ℝ)).comp (comap_measurable (Neg.neg ∘ (W t - W s))))
    rw [hsub, hcomap]
    exact hW.indep_sub hst

private lemma isBrownianItoIntegral_neg_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H I : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hI : ProbabilityTheory.IsBrownianItoIntegral ℱ W P H I) :
    ProbabilityTheory.IsBrownianItoIntegral ℱ (-W) P (-H) I := by
  rw [ProbabilityTheory.isBrownianItoIntegral_iff] at hI ⊢
  refine ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1, fun t n τ a hτ ha ha₂ ht ↦ ?_⟩
  have hsg : ∀ m, simpleGains (τ m) (n m) (a m) (-W) t =
      simpleGains (τ m) (n m) (fun j ω ↦ -a m j ω) W t := by
    intro m; ext ω; simp only [simpleGains_def, Pi.neg_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  simp only [hsg]
  refine hI.2.2.2.2 t n τ (fun m j ω ↦ -a m j ω) hτ (fun m j hj ↦ (ha m j hj).neg)
    (fun m j hj ↦ (ha₂ m j hj).neg) ?_
  have hsh : ∀ m,
      (fun p : ℝ≥0 × Ω ↦ simpleHolding (τ m) (n m) (a m) p.1 p.2 - (-H) p.1 p.2) =
      fun p ↦ -(simpleHolding (τ m) (n m) (fun j ω ↦ -a m j ω) p.1 p.2 - H p.1 p.2) := by
    intro m; ext ⟨u, ω⟩
    simp only [simpleHolding_def, Pi.neg_apply]
    have hsum : (∑ j ∈ Finset.range (n m),
        (Set.Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ a m j ω) u) =
        -(∑ j ∈ Finset.range (n m),
          (Set.Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ -a m j ω) u) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_Ioc]; split_ifs <;> ring
    rw [hsum]; ring
  rw [show (fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦
        simpleHolding (τ m) (n m) (a m) p.1 p.2 - (-H) p.1 p.2) 2 ((timeMeasure t).prod P)) =
      fun m ↦ eLpNorm (fun p : ℝ≥0 × Ω ↦
        simpleHolding (τ m) (n m) (fun j ω ↦ -a m j ω) p.1 p.2 - H p.1 p.2) 2
          ((timeMeasure t).prod P) by
    ext m; rw [hsh m]; exact eLpNorm_neg _ _ _] at ht
  exact ht

private lemma localItoIntegral_neg_brownian_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) :
    (isFilteredPreBrownianReal_neg hW).localItoIntegral (-H) ≡ᵐ[P] hW.localItoIntegral H := by
  classical
  let hW_neg := isFilteredPreBrownianReal_neg hW
  have hc_neg : ∀ᵐ ω ∂P, Continuous (fun t ↦ (-W) t ω) := hc.mono fun _ h ↦ h.neg
  have hH_neg : LocallyBrownianIntegrable ℱ P (-H) := by
    rw [show (-H : ℝ≥0 → Ω → ℝ) = fun t ω ↦ (-1 : ℝ) * H t ω by
      ext t ω; simp only [Pi.neg_apply]; ring]
    exact hH.const_mul (-1)
  obtain ⟨_, _, _, _, τ, hτ_loc, hτ_bi, _⟩ := hW.exists_localItoIntegral hc hH
  refine TauCeti.indist_of_ae_eq_before_lifetimes hτ_loc.tendsto_top fun n ↦ ?_
  let Hn : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0
  have hHn_neg :
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then (-H) s ω else 0) = -Hn := by
    ext s ω; dsimp only [Hn]; simp only [Pi.neg_apply]; split_ifs <;> ring
  have hbi_neg : BrownianIntegrable ℱ P (-Hn) := by
    rw [show (-Hn : ℝ≥0 → Ω → ℝ) = fun s ω ↦ (-1 : ℝ) * Hn s ω by
      ext s ω; simp only [Pi.neg_apply]; ring]
    exact (hτ_bi n).const_mul (-1)
  have h1 := hW_neg.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc_neg hH_neg
    (hτ_loc.isStoppingTime n) (by rw [hHn_neg]; exact hbi_neg)
  have h2 := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
    (hτ_loc.isStoppingTime n) (hτ_bi n)
  have h3 : hW_neg.itoIntegral (-Hn) ≡ᵐ[P] hW.itoIntegral Hn :=
    IsBrownianItoIntegral.indist hW_neg hbi_neg
      (hW_neg.isBrownianItoIntegral_itoIntegral hc_neg hbi_neg)
      (isBrownianItoIntegral_neg_brownian (hW.isBrownianItoIntegral_itoIntegral hc (hτ_bi n)))
  rw [hHn_neg] at h1
  exact ((h1.trans h3).trans h2.symm).mono fun _ hω s hs ↦ by
    simpa only [stoppedProcess_eq_of_le hs] using hω s

private lemma isItoProcess_neg_brownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W X μ σ : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hX : ProbabilityTheory.IsItoProcess ℱ W P X μ σ) :
    ProbabilityTheory.IsItoProcess ℱ (-W) P X μ (-σ) := by
  let hW_neg := isFilteredPreBrownianReal_neg hX.isFilteredPreBrownian
  have hσ_neg : LocallyBrownianIntegrable ℱ P (-σ) := by
    rw [show (-σ : ℝ≥0 → Ω → ℝ) = fun t ω ↦ (-1 : ℝ) * σ t ω by
      ext t ω; simp only [Pi.neg_apply]; ring]
    exact hX.locallyBrownianIntegrable_diff.const_mul (-1)
  refine ⟨hW_neg, hX.ae_continuous_W.mono fun _ h ↦ h.neg, hX.isStronglyPredictable_X,
    hX.ae_continuous_X, hX.stronglyPredictable_drift, hX.ae_integrableOn_drift,
    hσ_neg, ?_⟩
  filter_upwards [hX.eq_indist,
    localItoIntegral_neg_brownian_indist hX.isFilteredPreBrownian hX.ae_continuous_W
      hX.locallyBrownianIntegrable_diff] with ω hω hito t
  rw [hω t, ← hito t]

/-- **Signed stopped Itô transformation of the CEV process `\eqref{CEVP}` to Feller's process
`\eqref{FP}`** for all $\alpha \ne 1$: if $\tau$ is an `ℱ`-stopping time such that $F > 0$ on
$\llbracket 0, \tau \rrbracket$ almost surely and
$\mathrm{d}F_t = \sigma F_t^\alpha\,\mathrm{d}W_t$, then the stopped process
$Y_t^\tau = \mathrm{fellerCoord}\;\sigma\;\alpha\;(F_{t \wedge \tau})$ satisfies
$\mathrm{d}Y_t^\tau = 1_{\{t \le \tau\}}\frac{1 - 2\alpha}{1 - \alpha}\,\mathrm{d}t \pm
1_{\{t \le \tau\}} 2\sqrt{Y_t}\,\mathrm{d}W_t$ (with sign $+2$ for $\alpha < 1$ and $-2$ for
$\alpha > 1$). -/
theorem isItoProcess_fellerCoord_cev_signed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) {F : ℝ≥0 → Ω → ℝ}
    (hF : ProbabilityTheory.IsItoProcess ℱ W P F 0 (fun t ω ↦ σ * (F t ω) ^ α))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hF_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → 0 < F t ω) :
    ProbabilityTheory.IsItoProcess ℱ W P
      (MeasureTheory.stoppedProcess (fun t ω ↦ fellerCoord σ α (F t ω)) τ)
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then fellerForwardC α else 0)
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if α < 1 then 2 else -2) * Real.sqrt (fellerCoord σ α (F t ω)) else 0) := by
  have hcomp := hF.stoppedProcess_comp_contDiffOn hτ isOpen_Ioi (contDiffOn_fellerCoord σ α 2)
    (measurable_fellerCoord σ α) (hF_pos.mono fun _ hω t ht ↦ hω t ht)
  have hdiff_ae :
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        deriv (fellerCoord σ α) (F t ω) * (σ * (F t ω) ^ α) else 0) ≡ᵐ[P]
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if α < 1 then 2 else -2) * Real.sqrt (fellerCoord σ α (F t ω)) else 0 :=
    hF_pos.mono fun ω hω t ↦ by
      by_cases ht : (t : WithTop ℝ≥0) ≤ τ ω
      · simp only [ht, ↓reduceIte, fellerCoord_ito_diff_id hσ hα (hω t ht)]
      · simp only [ht, ↓reduceIte]
  have hfeller_pred : IsStronglyPredictable ℱ (fun t ω ↦ fellerCoord σ α (F t ω)) :=
    ((measurable_fellerCoord σ α).comp hF.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hsqrt_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ (if α < 1 then 2 else -2) * Real.sqrt (fellerCoord σ α (F t ω))) :=
    stronglyMeasurable_const.mul (Real.continuous_sqrt.comp_stronglyMeasurable hfeller_pred)
  have hloc_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if α < 1 then 2 else -2) * Real.sqrt (fellerCoord σ α (F t ω)) else 0) :=
    hsqrt_pred.ite_le hτ
  have hloc_ae : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (Ioc 0 T)),
      (if (s : WithTop ℝ≥0) ≤ τ ω then
        deriv (fellerCoord σ α) (F s ω) * (σ * (F s ω) ^ α) else 0) =
      (if (s : WithTop ℝ≥0) ≤ τ ω then
        (if α < 1 then 2 else -2) * Real.sqrt (fellerCoord σ α (F s ω)) else 0) :=
    fun _ ↦ hdiff_ae.mono fun _ hω ↦ .of_forall fun t ↦ hω t
  have hloc : LocallyBrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if α < 1 then 2 else -2) * Real.sqrt (fellerCoord σ α (F t ω)) else 0) :=
    hcomp.locallyBrownianIntegrable_diff.congr hloc_pred
      (hdiff_ae.mono fun _ hω _ ↦ .of_forall fun t ↦ hω t)
  have hdrift_pred : IsStronglyPredictable ℱ
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then fellerForwardC α else 0) :=
    IsStronglyPredictable.ite_le
      (stronglyMeasurable_const : IsStronglyPredictable ℱ (fun _ _ ↦ fellerForwardC α)) hτ
  have hdrift_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntegrableOn (fun (s : ℝ≥0) ↦ if (s : WithTop ℝ≥0) ≤ τ ω then fellerForwardC α else 0)
        (Ioc 0 T) nnvolume := .of_forall fun ω T ↦ by
    cases hτw : τ ω with
    | top =>
      simpa only [le_top, ↓reduceIte] using
        (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
    | coe u =>
      rw [show (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0) then
          fellerForwardC α else 0) = (Iic u).indicator (fun _ ↦ fellerForwardC α) by
        ext s; simp only [WithTop.coe_le_coe, indicator_apply, mem_Iic]]
      exact (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)).indicator
        measurableSet_Iic
  refine ⟨hcomp.isFilteredPreBrownian, hcomp.ae_continuous_W, hcomp.isStronglyPredictable_X,
    hcomp.ae_continuous_X, hdrift_pred, hdrift_int, hloc, ?_⟩
  filter_upwards [hcomp.eq_indist, hF_pos,
    hcomp.isFilteredPreBrownian.localItoIntegral_congr_indist hcomp.ae_continuous_W
      hcomp.locallyBrownianIntegrable_diff hloc_pred hloc_ae] with ω hω hpos hito t
  have hdrift : (∫ s in Ioc 0 t,
      (if (s : WithTop ℝ≥0) ≤ τ ω then
        deriv (fellerCoord σ α) (F s ω) * (0 : ℝ≥0 → Ω → ℝ) s ω +
          (1 / 2) * deriv (deriv (fellerCoord σ α)) (F s ω) * (σ * (F s ω) ^ α) ^ 2
      else 0) ∂nnvolume) =
      ∫ s in Ioc 0 t,
        (if (s : WithTop ℝ≥0) ≤ τ ω then fellerForwardC α else 0) ∂nnvolume := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
    · simp only [hs, ↓reduceIte, Pi.zero_apply]
      exact fellerCoord_ito_drift_id hσ hα (hpos s hs)
    · simp only [hs, ↓reduceIte]
  rw [hω t, hdrift, hito t]

/-- **Stopped Itô transformation of the subcritical CEV process ($\alpha < 1$) to Feller's process
`\eqref{FP}`**: for $\sigma > 0$, $\alpha < 1$, and an `ℱ`-stopping time $\tau$ such that
$F > 0$ on $\llbracket 0, \tau \rrbracket$ almost surely, the stopped process
$Y_t^\tau = \mathrm{fellerCoord}\;\sigma\;\alpha\;(F_{t \wedge \tau})$ satisfies
$\mathrm{d}Y_t^\tau = 1_{\{t \le \tau\}}\frac{1 - 2\alpha}{1 - \alpha}\,\mathrm{d}t +
1_{\{t \le \tau\}} 2\sqrt{Y_t}\,\mathrm{d}W_t$ ($a = 2$, $b = 0$,
$c = (1 - 2\alpha)/(1 - \alpha)$) relative to the same Brownian motion $W$. -/
theorem isItoProcess_fellerCoord_cev {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {σ α : ℝ} (hσ : 0 < σ) (hα : α < 1) {F : ℝ≥0 → Ω → ℝ}
    (hF : ProbabilityTheory.IsItoProcess ℱ W P F 0 (fun t ω ↦ σ * (F t ω) ^ α))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hF_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → 0 < F t ω) :
    ProbabilityTheory.IsItoProcess ℱ W P
      (MeasureTheory.stoppedProcess (fun t ω ↦ fellerCoord σ α (F t ω)) τ)
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then fellerForwardC α else 0)
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        2 * Real.sqrt (fellerCoord σ α (F t ω)) else 0) := by
  have hs := isItoProcess_fellerCoord_cev_signed hσ (ne_of_lt hα) hF hτ hF_pos
  have hite : (if α < 1 then (2 : ℝ) else -2) = 2 := ite_eq_left_iff.mpr fun h ↦ absurd hα h
  simpa only [hite] using hs

/-- **Global Itô transformation of the supercritical CEV process ($\alpha > 1$) relative to $W$**:
for $\sigma > 0$ and $\alpha > 1$ (where $x = 0$ is unattainable),
$Y_t = \mathrm{fellerCoord}\;\sigma\;\alpha\;(F_t)$ satisfies
$\mathrm{d}Y_t = \frac{1 - 2\alpha}{1 - \alpha}\,\mathrm{d}t - 2\sqrt{Y_t}\,\mathrm{d}W_t$,
deduced from `isItoProcess_fellerCoord_cev_signed` at $\tau = \top$. -/
theorem isItoProcess_fellerCoord_cev_of_one_lt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {σ α : ℝ} (hσ : 0 < σ) (hα : 1 < α) {F : ℝ≥0 → Ω → ℝ}
    (hF : ProbabilityTheory.IsItoProcess ℱ W P F 0 (fun t ω ↦ σ * (F t ω) ^ α))
    (hF_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < F t ω) :
    ProbabilityTheory.IsItoProcess ℱ W P (fun t ω ↦ fellerCoord σ α (F t ω))
      (fun _ _ ↦ fellerForwardC α)
      (fun t ω ↦ -2 * Real.sqrt (fellerCoord σ α (F t ω))) := by
  have hs := isItoProcess_fellerCoord_cev_signed hσ (ne_of_gt hα) hF
    (fun _ ↦ by simp : IsStoppingTime ℱ (fun _ ↦ (⊤ : WithTop ℝ≥0)))
    (hF_pos.mono fun _ hω t _ ↦ hω t)
  have hite : (if α < 1 then (2 : ℝ) else -2) = -2 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hα.le)
  have hstop : MeasureTheory.stoppedProcess (fun t ω ↦ fellerCoord σ α (F t ω))
      (fun _ : Ω ↦ (⊤ : WithTop ℝ≥0)) = fun t ω ↦ fellerCoord σ α (F t ω) := by
    ext t ω; exact stoppedProcess_eq_of_le le_top
  simpa only [hite, hstop, le_top, ↓reduceIte] using hs

/-- **Stopped Itô transformation of the CEV process `\eqref{CEVP}` to Feller's process
`\eqref{FP}` for all $\alpha \ne 1$ via Brownian reflection**: setting
$\widetilde{W}_t = W_t$ for $\alpha < 1$ and $\widetilde{W}_t = -W_t$ for $\alpha > 1$,
$\widetilde{W}$ is a filtered Brownian motion and, for any `ℱ`-stopping time $\tau$ with $F > 0$
on $\llbracket 0, \tau \rrbracket$ almost surely, the stopped process
$Y_t^\tau = \mathrm{fellerCoord}\;\sigma\;\alpha\;(F_{t \wedge \tau})$ satisfies
$\mathrm{d}Y_t^\tau = 1_{\{t \le \tau\}}\frac{1 - 2\alpha}{1 - \alpha}\,\mathrm{d}t +
1_{\{t \le \tau\}} 2\sqrt{Y_t}\,\mathrm{d}\widetilde{W}_t$ ($a = 2$, $b = 0$,
$c = (1 - 2\alpha)/(1 - \alpha)$). -/
theorem isItoProcess_fellerCoord_cev_reflected {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {σ α : ℝ} (hσ : 0 < σ) (hα : α ≠ 1) {F : ℝ≥0 → Ω → ℝ}
    (hF : ProbabilityTheory.IsItoProcess ℱ W P F 0 (fun t ω ↦ σ * (F t ω) ^ α))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (hF_pos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → 0 < F t ω) :
    let W_refl : ℝ≥0 → Ω → ℝ := if α < 1 then W else -W
    IsFilteredPreBrownianReal ℱ W_refl P ∧
      ProbabilityTheory.IsItoProcess ℱ W_refl P
        (MeasureTheory.stoppedProcess (fun t ω ↦ fellerCoord σ α (F t ω)) τ)
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then fellerForwardC α else 0)
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          2 * Real.sqrt (fellerCoord σ α (F t ω)) else 0) := by
  intro W_refl
  by_cases hlt : α < 1
  · have hW_eq : W_refl = W := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    rw [hW_eq]
    exact ⟨hF.isFilteredPreBrownian, isItoProcess_fellerCoord_cev hσ hlt hF hτ hF_pos⟩
  · have hW_eq : W_refl = -W := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    rw [hW_eq]
    refine ⟨isFilteredPreBrownianReal_neg hF.isFilteredPreBrownian, ?_⟩
    have hs := isItoProcess_fellerCoord_cev_signed hσ hα hF hτ hF_pos
    have hite : (if α < 1 then (2 : ℝ) else -2) = -2 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    rw [hite] at hs
    have hneg := isItoProcess_neg_brownian hs
    have hdiff_eq :
        (-(fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          -2 * Real.sqrt (fellerCoord σ α (F t ω)) else 0)) =
        fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          2 * Real.sqrt (fellerCoord σ α (F t ω)) else 0 := by
      ext t ω; simp only [Pi.neg_apply]; split_ifs <;> ring
    rwa [hdiff_eq] at hneg

/-- Concrete Wiener-space non-vacuity witness for `isItoProcess_fellerCoord_cev` at $\alpha = 0$
and $\sigma = 1$: taking $F_t = 1 + W_t$ for `gluedWienerProcess` on `stdWienerInfinitePi` and the
first hitting time $\tau = \inf\{t \ge 0 : F_t \le 1/2\}$, $\tau$ is an `ℱ`-stopping time with
strictly positive lifetime $0 < \tau(\omega)$ for all $\omega$ (and $\tau(\omega_0) < \top$ for a
decreasing path), $F_t > 0$ on $\llbracket 0, \tau \rrbracket$, and `isItoProcess_fellerCoord_cev`
yields the stopped Feller process $\mathrm{d}Y_t^\tau = 1_{\{t \le \tau\}}\,\mathrm{d}t +
1_{\{t \le \tau\}} 2\sqrt{Y_t}\,\mathrm{d}W_t$. -/
theorem isItoProcess_fellerCoord_cev_gluedWiener :
    let hm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    let F : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ 1 + gluedWienerProcess t ω
    let τ : (ℕ → C(unitInterval, ℝ)) → WithTop ℝ≥0 :=
      MeasureTheory.hittingAfter F (Set.Iic (1 / 2 : ℝ)) 0
    IsStoppingTime ℱ τ ∧
      (∀ ω, 0 < τ ω) ∧
      (∃ ω, τ ω < ⊤) ∧
      (∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → 0 < F t ω) ∧
      ProbabilityTheory.IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi F 0
        (fun t ω ↦ 1 * (F t ω) ^ (0 : ℝ)) ∧
      ProbabilityTheory.IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi
        (MeasureTheory.stoppedProcess (fun t ω ↦ fellerCoord 1 0 (F t ω)) τ)
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then fellerForwardC 0 else 0)
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          2 * Real.sqrt (fellerCoord 1 0 (F t ω)) else 0) := by
  intro hm ℱ F τ
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hcW := continuous_gluedWienerProcess
  have hpredW : IsStronglyPredictable ℱ gluedWienerProcess :=
    (Filtration.stronglyAdapted_natural hm).isStronglyPredictable_of_continuous hcW
  have hW_ito := ProbabilityTheory.IsItoProcess.of_brownian hW (.of_forall hcW) hpredW
  have h1_ito := ProbabilityTheory.IsItoProcess.const hW (.of_forall hcW)
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] fun _ ↦ (1 : ℝ))
  have hF_ito : ProbabilityTheory.IsItoProcess ℱ gluedWienerProcess stdWienerInfinitePi F 0
      (fun t ω ↦ 1 * (F t ω) ^ (0 : ℝ)) := by
    have hsum := h1_ito.add hW_ito
    have hF_eq : (fun (_ : ℝ≥0) (_ : ℕ → C(unitInterval, ℝ)) ↦ (1 : ℝ)) + gluedWienerProcess =
        F := rfl
    have hμ_eq : (0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) + 0 = 0 := by ext t ω; simp
    have hσ_eq : (0 : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ) + 1 =
        fun t ω ↦ (1 : ℝ) * (F t ω) ^ (0 : ℝ) := by
      ext t ω; simp [Real.rpow_zero]
    rwa [hF_eq, hμ_eq, hσ_eq] at hsum
  have hF_adapt : Adapted ℱ F :=
    ((stronglyAdapted_const _ (1 : ℝ)).add (Filtration.stronglyAdapted_natural hm)).adapted
  have hF_cont : ∀ ω, Continuous (fun t ↦ F t ω) := fun ω ↦ continuous_const.add (hcW ω)
  have hτ : IsStoppingTime ℱ τ :=
    hF_adapt.isStoppingTime_hittingAfter_of_isClosed hF_cont isClosed_Iic 0
  have hτ_pos : ∀ ω, (0 : WithTop ℝ≥0) < τ ω := by
    intro ω
    have hF0 : (1 / 2 : ℝ) < F 0 ω := by simp [F]; norm_num
    have hnhds : ∀ᶠ t : ℝ≥0 in 𝓝 0, (1 / 2 : ℝ) < F t ω :=
      (hF_cont ω).continuousAt.eventually (Ioi_mem_nhds hF0)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    let δ : ℝ≥0 := ⟨ε, hε.le⟩
    have hδ_pos : (0 : ℝ≥0) < δ := hε
    have hle : (δ : WithTop ℝ≥0) ≤ τ ω := by
      by_contra! hlt
      obtain ⟨s, hs, hs_mem⟩ := MeasureTheory.hittingAfter_lt_iff.mp hlt
      have hs_ball : s ∈ Metric.ball (0 : ℝ≥0) ε := by
        rw [Metric.mem_ball, NNReal.dist_eq, NNReal.coe_zero, sub_zero,
          abs_of_nonneg s.coe_nonneg]
        exact NNReal.coe_lt_coe.mpr hs.2
      exact (not_le_of_gt (hball hs_ball)) hs_mem
    rw [← WithTop.coe_zero]
    exact (WithTop.coe_lt_coe.mpr hδ_pos).trans_le hle
  have hτ_lt_top : ∃ ω, τ ω < ⊤ := by
    let ω₀ : ℕ → C(unitInterval, ℝ) := fun _ ↦ ⟨fun u : unitInterval ↦ -(u : ℝ),
      continuous_subtype_val.neg⟩
    refine ⟨ω₀, ?_⟩
    have h1 : F 1 ω₀ = 0 := by
      have hg : gluedWienerProcess (1 : ℝ≥0) ω₀ = -1 := by
        simpa [ω₀] using gluedWienerProcess_natCast 1 ω₀
      simp [F, hg]
    have hle1 : τ ω₀ ≤ (1 : ℝ≥0) :=
      MeasureTheory.hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ 1)
        (by rw [h1]; norm_num : F 1 ω₀ ∈ Iic (1 / 2))
    exact lt_of_le_of_lt hle1 (WithTop.coe_lt_top (1 : ℝ≥0))
  have hF_pos_all : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → 0 < F t ω := by
    intro ω t ht
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht_pos
    · simp [F]
    · have hlt_for : ∀ s < t, (1 / 2 : ℝ) < F s ω := by
        intro s hst
        by_contra! hs_le
        have hlt_tau : τ ω < (t : WithTop ℝ≥0) :=
          MeasureTheory.hittingAfter_lt_iff.mpr ⟨s, ⟨zero_le, hst⟩, hs_le⟩
        exact not_lt_of_ge ht hlt_tau
      have ht_coe : (0 : ℝ) < (t : ℝ) := ht_pos
      have hge_half : (1 / 2 : ℝ) ≤ F t ω := by
        by_contra! hlt_half
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
          ((hF_cont ω).continuousAt.eventually (Iio_mem_nhds hlt_half))
        let s : ℝ≥0 := ⟨max ((t : ℝ) / 2) ((t : ℝ) - ε / 2),
          le_max_of_le_left (half_pos ht_coe).le⟩
        have hs_lt : s < t := by
          rw [← NNReal.coe_lt_coe]
          exact max_lt (half_lt_self ht_coe) (by linarith)
        have hs_ball : s ∈ Metric.ball t ε := by
          rw [Metric.mem_ball, NNReal.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hs_lt.le))]
          have hs_ge : (t : ℝ) - ε / 2 ≤ (s : ℝ) := le_max_right _ _
          linarith
        exact (not_lt_of_gt (hlt_for s hs_lt)) (hball hs_ball)
      linarith
  exact ⟨hτ, hτ_pos, hτ_lt_top, hF_pos_all, hF_ito,
    isItoProcess_fellerCoord_cev one_pos zero_lt_one hF_ito hτ (.of_forall hF_pos_all)⟩

/-- **Non-vacuity witness for the stopped subcritical ($\alpha < 1$) CEV Itô transformation**:
there exist a nontrivial probability space `(Ω, mΩ, P)` (witnessed by Wiener space
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)`), a filtration `ℱ`, a filtered Brownian motion
`W`, a CEV process `F` starting at `1` with $\mathrm{d}F_t = 1 \cdot F_t^0\,\mathrm{d}W_t$
($\sigma = 1$, $\alpha = 0$), and an `ℱ`-stopping time `τ` with strictly positive lifetime
`0 < τ ω` (and `τ ω < ⊤` for some `ω`) such that `0 < F t ω` for all `t ≤ τ ω`, realizing the
stopped Feller SDE from `isItoProcess_fellerCoord_cev`. -/
theorem exists_stopped_cev_fellerCoord_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (W F : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0),
      Nontrivial Ω ∧
      IsStoppingTime ℱ τ ∧
      (∀ ω, 0 < τ ω) ∧
      (∃ ω, τ ω < ⊤) ∧
      (∀ ω, F 0 ω = 1) ∧
      (∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → 0 < F t ω) ∧
      ProbabilityTheory.IsItoProcess ℱ W P F 0 (fun t ω ↦ 1 * (F t ω) ^ (0 : ℝ)) ∧
      ProbabilityTheory.IsItoProcess ℱ W P
        (MeasureTheory.stoppedProcess (fun t ω ↦ fellerCoord 1 0 (F t ω)) τ)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then fellerForwardC 0 else 0)
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
          2 * Real.sqrt (fellerCoord 1 0 (F t ω)) else 0) := by
  have hm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  obtain ⟨hτ, hτ_pos, hτ_lt_top, hF_pos_all, hF_ito, hY_ito⟩ :=
    isItoProcess_fellerCoord_cev_gluedWiener
  refine ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    Filtration.natural gluedWienerProcess hm, gluedWienerProcess,
    fun t ω ↦ 1 + gluedWienerProcess t ω,
    MeasureTheory.hittingAfter (fun t ω ↦ 1 + gluedWienerProcess t ω) (Set.Iic (1 / 2 : ℝ)) 0,
    ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    hτ, hτ_pos, hτ_lt_top, fun ω ↦ by simp, hF_pos_all, hF_ito, hY_ito⟩

/-! ### 3. CEV Boundary Classification at `x = 0`, Kelvin Duality, and Fichera Rules -/

/-- For $\alpha < 1/2$, the Feller transform of the CEV process ($a = 2$,
$c = (1 - 2\alpha)/(1 - \alpha) \in (0, 2)$) has a **regular** left boundary at $y = 0$
(corresponding to $x = 0$ being attainable and requiring a boundary condition at $x = 0$). -/
theorem cevBoundary_regularLeft_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ProbabilityTheory.IsFellerRegularLeft (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 := by
  obtain ⟨hc₀, hc₂⟩ := fellerForwardC_pos_lt_two hα
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using fellerFP_regularLeft_of_pos_lt hc₀ hc₂

/-- For $1/2 \le \alpha < 1$, the Feller transform of the CEV process ($a = 2$,
$c = (1 - 2\alpha)/(1 - \alpha) \le 0$) has an **exit** left boundary at $y = 0$ (corresponding to
$x = 0$ being attainable and absorbing, so no boundary condition is required at $x = 0$). -/
theorem cevBoundary_exitLeft_of_half_le_lt_one {α : ℝ} (hα₁ : 1 / 2 ≤ α) (hα₂ : α < 1) :
    ProbabilityTheory.IsFellerExitLeft (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 := by
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
    fellerFP_exitLeft_of_nonpos two_pos (fellerForwardC_nonpos hα₁ hα₂)

/-- For $\alpha > 1$, the Feller transform of the CEV process ($a = 2$,
$c = (1 - 2\alpha)/(1 - \alpha) > 2$) has an **entrance** (unattainable) left boundary at $y = 0$
(corresponding to $x = 0$ being unattainable, so no boundary condition is required at $x = 0$). -/
theorem cevBoundary_entranceLeft_of_one_lt {α : ℝ} (hα : 1 < α) :
    ProbabilityTheory.IsFellerEntranceLeft (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 ∧
      ¬ ProbabilityTheory.IsFellerAccessibleLeft
        (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 := by
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
    fellerFP_entranceLeft_of_le two_pos (two_lt_fellerForwardC hα).le

/-- For $\alpha \ne 1$, the origin $x = 0$ is accessible for the CEV process if and only if
$\alpha < 1$. -/
theorem cevBoundary_accessibleLeft_iff {α : ℝ} (hα : α ≠ 1) :
    ProbabilityTheory.IsFellerAccessibleLeft (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 ↔
      α < 1 := by
  refine ⟨fun hacc ↦ ?_, fun hlt ↦ ?_⟩
  · by_contra! hle
    exact (cevBoundary_entranceLeft_of_one_lt (lt_of_le_of_ne hle hα.symm)).2 hacc
  · rw [ProbabilityTheory.isFellerAccessibleLeft_iff]
    rcases lt_or_ge α (1 / 2) with hhalf | hhalf
    · exact ((ProbabilityTheory.isFellerRegularLeft_iff _ _ _ _ _).mp
        (cevBoundary_regularLeft_of_lt_half hhalf)).1
    · exact ((ProbabilityTheory.isFellerExitLeft_iff _ _ _ _ _).mp
        (cevBoundary_exitLeft_of_half_le_lt_one hhalf hlt)).1

/-- For $\alpha \ne 1$, the CEV process requires a boundary condition at $x = 0$ (Feller regular
boundary) if and only if $\alpha < 1/2$. -/
theorem cevBoundary_requiresZeroBC_iff {α : ℝ} (hα : α ≠ 1) :
    ProbabilityTheory.IsFellerRegularLeft (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 ↔
      α < 1 / 2 := by
  rw [show (fun y : ℝ ↦ 4 * y) = fun y : ℝ ↦ 2 * 2 * y by ext y; ring,
    fellerFP_requiresBoundaryCondition_iff two_pos]
  refine ⟨fun ⟨hc₀, hc₂⟩ ↦ ?_, fun hlt ↦ fellerForwardC_pos_lt_two hlt⟩
  by_contra! hge
  rcases lt_or_gt_of_ne hα with hlt1 | hgt1
  · linarith [fellerForwardC_nonpos hge hlt1]
  · linarith [two_lt_fellerForwardC hgt1]

/-- **Kelvin boundary duality at $x = +\infty$**: under projective inversion $x = 1/z$ sending
$x \to +\infty$ to $z \to 0^+$ with dual CEV exponent $2 - \alpha$:
1. For $\alpha > 3/2$, $2 - \alpha < 1/2$, so $z = 0$ is a regular boundary requiring a boundary
   condition at $x = +\infty$ (while $x = 0$ is unattainable).
2. For $1/2 \le \alpha \le 3/2$ with $\alpha \ne 1$, neither $x = 0$ nor $x = +\infty$ is regular
   (for $1/2 \le \alpha < 1$, $x = 0$ is exit and $z = 0$ is entrance; for $1 < \alpha \le 3/2$,
   $x = 0$ is entrance and $z = 0$ is exit).
3. Across all $\alpha \ne 1$, $x = +\infty$ (via $2 - \alpha$) is regular iff $\alpha > 3/2$. -/
theorem cevBoundary_atTop_via_kelvin :
    (∀ {α : ℝ}, 3 / 2 < α →
      ProbabilityTheory.IsFellerRegularLeft
        (fun _ ↦ fellerForwardC (2 - α)) (fun y ↦ 4 * y) 1 0 1 ∧
      ProbabilityTheory.IsFellerEntranceLeft
        (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1) ∧
    (∀ {α : ℝ}, 1 / 2 ≤ α → α ≤ 3 / 2 → α ≠ 1 →
      ¬ ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 ∧
      ¬ ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC (2 - α)) (fun y ↦ 4 * y) 1 0 1) ∧
    (∀ {α : ℝ}, α ≠ 1 →
      (ProbabilityTheory.IsFellerRegularLeft
        (fun _ ↦ fellerForwardC (2 - α)) (fun y ↦ 4 * y) 1 0 1 ↔ 3 / 2 < α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα
    exact ⟨cevBoundary_regularLeft_of_lt_half
        (three_div_two_lt_iff_two_sub_lt_one_div_two.mp hα),
      (cevBoundary_entranceLeft_of_one_lt (by linarith)).1⟩
  · intro α hα₁ hα₂ hαne
    have hdual_ne : 2 - α ≠ 1 := by intro h; apply hαne; linarith
    rw [cevBoundary_requiresZeroBC_iff hαne, cevBoundary_requiresZeroBC_iff hdual_ne]
    exact ⟨by linarith, by linarith⟩
  · intro α hαne
    have hdual_ne : 2 - α ≠ 1 := by intro h; apply hαne; linarith
    rw [cevBoundary_requiresZeroBC_iff hdual_ne, ← three_div_two_lt_iff_two_sub_lt_one_div_two]

/-- Fichera drift function $b_0(x) - a_0'(x) = -\alpha \sigma^2 x^{2\alpha - 1}$ for the CEV
diffusion operator $a_0(x)\partial_x^2 + b_0(x)\partial_x$ with $a_0(x) = \frac{1}{2}\sigma^2
x^{2\alpha}$ and $b_0(x) = 0$. -/
noncomputable def ficheraDriftAtZero (σ α x : ℝ) : ℝ := -α * σ ^ 2 * x ^ (2 * α - 1)

/-- Unfolding formula for `ficheraDriftAtZero`. -/
theorem ficheraDriftAtZero_def (σ α x : ℝ) :
    ficheraDriftAtZero σ α x = -α * σ ^ 2 * x ^ (2 * α - 1) := by rfl

@[simp, grind =]
theorem ficheraDriftAtZero_apply (σ α x : ℝ) :
    ficheraDriftAtZero σ α x = -α * σ ^ 2 * x ^ (2 * α - 1) := by rfl

/-- For $\alpha > 1/2$, $2\alpha - 1 > 0$ so the Fichera drift function at $x = 0$ vanishes as
$x \to 0^+$. -/
theorem ficheraDriftAtZero_tendsto_zero {σ α : ℝ} (hα : 1 / 2 < α) :
    Tendsto (ficheraDriftAtZero σ α) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < 2 * α - 1 := by linarith
  have hcont : Continuous fun x : ℝ ↦ x ^ (2 * α - 1) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp.le
  have hlim : Tendsto (fun x : ℝ ↦ -α * σ ^ 2 * x ^ (2 * α - 1)) (𝓝[>] 0)
      (𝓝 (-α * σ ^ 2 * (0 : ℝ) ^ (2 * α - 1))) :=
    tendsto_const_nhds.mul (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [Real.zero_rpow hp.ne', mul_zero] at hlim
  rwa [show ficheraDriftAtZero σ α = fun x ↦ -α * σ ^ 2 * x ^ (2 * α - 1) from
    funext (ficheraDriftAtZero_def σ α)]

/-- At the threshold exponent $\alpha = 1/2$, the Fichera drift function equals
$-\frac{1}{2}\sigma^2$ on $(0, \infty)$. -/
theorem ficheraDriftAtZero_eq_neg_half_sq {σ x : ℝ} (_hx : 0 < x) :
    ficheraDriftAtZero σ (1 / 2) x = -(1 / 2) * σ ^ 2 := by
  rw [ficheraDriftAtZero_def]
  have hexp : 2 * (1 / 2 : ℝ) - 1 = 0 := by norm_num
  rw [hexp, Real.rpow_zero]; ring

/-- Three-regime classification of boundary conditions in Fichera's theory for the CEV equation:
- `zeroOnly` ($\alpha < 1/2$): boundary condition required only at $x = 0$;
- `neither` ($1/2 \le \alpha \le 3/2$): no boundary conditions required (including Black--Scholes
  $\alpha = 1$);
- `infinityOnly` ($\alpha > 3/2$): boundary condition required only at $x = +\infty$. -/
inductive FicheraBoundaryRegime : Type
  | zeroOnly
  | neither
  | infinityOnly
  deriving DecidableEq, Repr

/-- Fichera boundary condition regime as a function of the CEV elasticity exponent $\alpha$. -/
noncomputable def ficheraBoundaryRegime (α : ℝ) : FicheraBoundaryRegime :=
  if α < 1 / 2 then .zeroOnly else if α ≤ 3 / 2 then .neither else .infinityOnly

/-- Unfolding formula for `ficheraBoundaryRegime`. -/
theorem ficheraBoundaryRegime_def (α : ℝ) :
    ficheraBoundaryRegime α =
      if α < 1 / 2 then .zeroOnly else if α ≤ 3 / 2 then .neither else .infinityOnly := by rfl

@[simp, grind =]
theorem ficheraBoundaryRegime_apply (α : ℝ) :
    ficheraBoundaryRegime α =
      if α < 1 / 2 then .zeroOnly else if α ≤ 3 / 2 then .neither else .infinityOnly := by rfl

/-- Characterization of `FicheraBoundaryRegime.zeroOnly`: $\alpha < 1/2$. -/
theorem ficheraBoundaryRegime_eq_zeroOnly_iff (α : ℝ) :
    ficheraBoundaryRegime α = .zeroOnly ↔ α < 1 / 2 := by
  rw [ficheraBoundaryRegime_def]; split_ifs <;> simp_all

/-- Characterization of `FicheraBoundaryRegime.neither`: $1/2 \le \alpha \le 3/2$. -/
theorem ficheraBoundaryRegime_eq_neither_iff (α : ℝ) :
    ficheraBoundaryRegime α = .neither ↔ 1 / 2 ≤ α ∧ α ≤ 3 / 2 := by
  rw [ficheraBoundaryRegime_def]; split_ifs <;> simp_all

/-- Characterization of `FicheraBoundaryRegime.infinityOnly`: $\alpha > 3/2$. -/
theorem ficheraBoundaryRegime_eq_infinityOnly_iff (α : ℝ) :
    ficheraBoundaryRegime α = .infinityOnly ↔ 3 / 2 < α := by
  rw [ficheraBoundaryRegime_def]; split_ifs <;> simp_all; linarith

/-- **Complete Fichera boundary rule synthesis across all $\alpha \ne 1$**:
1. `ficheraBoundaryRegime α = .zeroOnly` ($\alpha < 1/2$) iff $x = 0$ is Feller-regular and
   $x = +\infty$ (via Kelvin dual $2 - \alpha$) is not regular;
2. `ficheraBoundaryRegime α = .neither` ($1/2 \le \alpha \le 3/2$) iff neither $x = 0$ nor
   $x = +\infty$ is Feller-regular;
3. `ficheraBoundaryRegime α = .infinityOnly` ($\alpha > 3/2$) iff $x = 0$ is not Feller-regular and
   $x = +\infty$ (via Kelvin dual $2 - \alpha$) is Feller-regular. -/
theorem ficheraBoundaryRule {α : ℝ} (hα : α ≠ 1) :
    (ficheraBoundaryRegime α = .zeroOnly ↔
      ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 ∧
        ¬ ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC (2 - α)) (fun y ↦ 4 * y) 1 0 1) ∧
    (ficheraBoundaryRegime α = .neither ↔
      ¬ ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 ∧
        ¬ ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC (2 - α)) (fun y ↦ 4 * y) 1 0 1) ∧
    (ficheraBoundaryRegime α = .infinityOnly ↔
      ¬ ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC α) (fun y ↦ 4 * y) 1 0 1 ∧
        ProbabilityTheory.IsFellerRegularLeft
          (fun _ ↦ fellerForwardC (2 - α)) (fun y ↦ 4 * y) 1 0 1) := by
  have h0 := cevBoundary_requiresZeroBC_iff hα
  have hinf := cevBoundary_atTop_via_kelvin.2.2 hα
  rw [ficheraBoundaryRegime_eq_zeroOnly_iff, ficheraBoundaryRegime_eq_neither_iff,
    ficheraBoundaryRegime_eq_infinityOnly_iff, h0, hinf]
  refine ⟨⟨fun h ↦ ⟨h, by linarith⟩, fun h ↦ h.1⟩,
    ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩,
    ⟨fun h ↦ ⟨by linarith, h⟩, fun h ↦ h.2⟩⟩

end Papers.arxiv_2501_18721

end
