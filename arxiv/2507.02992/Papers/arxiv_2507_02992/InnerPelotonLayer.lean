module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Chico-Vázquez and I. M. Griffiths,
   "A mathematical model for optimal breakaways in cycling: balancing energy expenditure and crash
   risk", arXiv:2507.02992 (v1), https://arxiv.org/abs/2507.02992v1. Original paper copyright (c)
   2025 J. Chico-Vázquez, I. M. Griffiths, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section
   5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02992.GoverningEquations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inner Peloton-Transit Boundary Layer

This module formalizes under standard Lean axioms the inner peloton-transit boundary layer during
the initial stage of a breakaway attack in J. Chico-Vázquez and I. M. Griffiths, *A mathematical
model for optimal breakaways in cycling: balancing energy expenditure and crash risk*
(`arXiv:2507.02992v1`, `cycling_project.tex`, Appendix A, lines 693–704, eqs. (38)–(39)):

1. **Continuous peloton-relative aerodynamic drag**: dimensionless drag `innerPelotonDrag` for
   signed longitudinal offset `ζ ≤ 0` measured relative to the front of the peloton, consistency
   with `dimDragProfile` and `dimlessDrag`, strict monotonicity toward solo drag at `ζ = 0`, and
   comparison against `paperPrintedInnerDrag`.
2. **Inner peloton-transit differential equation and energy integral**: second-order
   peloton-transit system `IsInnerTransitSolution`, mechanical work integral `innerTransitWork`,
   exact kinetic-energy conservation `innerTransit_energy_integral`, strict positivity of transit
   work, and initial-value uniqueness `innerTransit_unique_on_Icc`.
3. **Unconditional finite-time peloton exit and exit speed**: Picard–Lindelöf existence, uniqueness,
   strict interior bounds, positive finite exit time `τ_d > 0`, and closed-form positive relative
   exit speed `w(τ_d)` at the front of the peloton (`existsUnique_innerTransit_exit` and
   `existsUnique_innerTransit_exit_of_neg`).
4. **Distinguished-limit inertial scaling**: exact `t = t_a + ε^{3/2} τ`, `δ = γ ε^2` rescaling
   identity (`innerTransit_distinguished_limit`) alongside general and concrete benchmark witnesses
   for the `O(ε^{-1})` inertial mismatch under the printed `t = t_a + ε^2 τ` scaling
   (`paperPrintedInnerTimescale_inertial_mismatch` and
   `paperPrintedInnerTimescale_benchmark_discrepancy`).

## Main declarations

* `Papers.arxiv_2507_02992.innerPelotonDrag`, `Papers.arxiv_2507_02992.paperPrintedInnerDrag`,
  `Papers.arxiv_2507_02992.innerPelotonDrag_lt_cMax_lt_paperPrintedInnerDrag` — continuous
  peloton-relative aerodynamic drag and sign-convention comparison.
* `Papers.arxiv_2507_02992.IsInnerTransitSolution`, `Papers.arxiv_2507_02992.innerTransitWork`,
  `Papers.arxiv_2507_02992.innerTransit_energy_integral`,
  `Papers.arxiv_2507_02992.innerTransit_exit_velocity_sq`,
  `Papers.arxiv_2507_02992.innerTransit_unique_on_Icc` — inner peloton-transit ODE, work first
  integral, exit speed squared, and initial-value uniqueness on `[0, T]`.
* `Papers.arxiv_2507_02992.existsUnique_innerTransit_exit_of_neg`,
  `Papers.arxiv_2507_02992.existsUnique_innerTransit_exit` — unconditional existence and
  uniqueness of the inner peloton-transit trajectory, finite peloton-exit time `τ_d > 0`, and
  positive relative exit speed `w(τ_d)`.
* `Papers.arxiv_2507_02992.innerTransit_distinguished_limit`,
  `Papers.arxiv_2507_02992.paperPrintedInnerTimescale_inertial_mismatch`,
  `Papers.arxiv_2507_02992.paperPrintedInnerTimescale_benchmark_discrepancy` — distinguished
  `ε^{3/2}` timescale balance and general plus benchmark `ε^2`-scaling mismatch witnesses.

## Source correspondence

* `cycling_project.tex`, Appendix A (lines 693–704, eqs. (38)–(39)): `IsInnerTransitSolution`
  (eq. (38)), `innerPelotonDrag` and `paperPrintedInnerDrag` (eq. (39)), `innerTransitWork`,
  `innerTransit_energy_integral`, `innerTransit_exit_velocity_sq`,
  `existsUnique_innerTransit_exit`, and `innerTransit_distinguished_limit` (lines 695–704).

## Formalization Notes

1. **Inner-layer drag exponent sign (`cycling_project.tex`, Appendix A, eq. (39), lines 700–703)**:
   for an attacking rider starting behind the peloton head at `ζ_i(0) = -(i - 1) < 0` and advancing
   to `ζ_i = 0` at the front, the printed exponent `-λ ζ_i` in eq. (39) (`paperPrintedInnerDrag`)
   is positive for `ζ_i < 0` and raises sheltered drag strictly above solo drag
   `Ĉ_d^{max} / ⟨Ĉ_d⟩` (`innerPelotonDrag_lt_cMax_lt_paperPrintedInnerDrag`). Using `+λ ζ_i`
   (`innerPelotonDrag`) matches `dimDragProfile` at trailing distance `-ζ_i d`
   (`innerPelotonDrag_eq_dimDragProfile`) and keeps sheltered drag strictly below solo drag.
2. **Inner-layer inertial timescale (`cycling_project.tex`, Appendix A, line 695 & eq. (38))**:
   with `δ = γ ε^2`, substituting `t = t_a + ε^2 τ` into `ε m_i d^2x_i/dt^2` produces
   `ε m_i d^2x_i/dt^2 = ε^{-1} (γ m_i d^2ζ_i/dτ^2)` rather than `γ m_i d^2ζ_i/dτ^2` whenever
   `ε ≠ 1` and `γ m_i d^2ζ_i/dτ^2 ≠ 0` (`paperPrintedInnerTimescale_inertial_mismatch` and
   `paperPrintedInnerTimescale_benchmark_discrepancy`), whereas `t = t_a + ε^{3/2} τ` balances
   `ε m_i d^2x_i/dt^2 = γ m_i d^2ζ_i/dτ^2` identically while preserving `dx_i/dt = 1 + O(ε^{1/2})`
   (`innerTransit_distinguished_limit`).
-/

public section

namespace Papers.arxiv_2507_02992

open scoped NNReal

/-! ### Continuous Peloton-Relative Aerodynamic Drag -/

/-- Continuous dimensionless aerodynamic drag `(cMin + (cMax - cMin) * exp(lam * ζ)) / cDragAvg`
inside the peloton as a function of the signed longitudinal offset `ζ ≤ 0` measured ahead of the
peloton front (`ζ = 0` at the front, `ζ = -(i - 1)` at rider `i`). -/
noncomputable def innerPelotonDrag (cMin cMax cDragAvg lam ζ : ℝ) : ℝ :=
  (cMin + (cMax - cMin) * Real.exp (lam * ζ)) / cDragAvg

/-- Definitional unfolding of `innerPelotonDrag`. -/
theorem innerPelotonDrag_def (cMin cMax cDragAvg lam ζ : ℝ) :
    innerPelotonDrag cMin cMax cDragAvg lam ζ =
      (cMin + (cMax - cMin) * Real.exp (lam * ζ)) / cDragAvg := by rfl

/-- At the front of the peloton (`ζ = 0`), `innerPelotonDrag` equals solo drag `cMax / cDragAvg`.
-/
@[simp]
theorem innerPelotonDrag_zero (cMin cMax cDragAvg lam : ℝ) :
    innerPelotonDrag cMin cMax cDragAvg lam 0 = cMax / cDragAvg := by
  simp [innerPelotonDrag]

/-- Consistency of `innerPelotonDrag` on `ζ ≤ 0` with `dimDragProfile` at trailing distance
`-ζ * d` behind the peloton head. -/
theorem innerPelotonDrag_eq_dimDragProfile (cMin cMax cDragAvg lam : ℝ) {d ζ : ℝ}
    (hd : 0 < d) (hζ : ζ ≤ 0) :
    innerPelotonDrag cMin cMax cDragAvg lam ζ =
      dimDragProfile cMin cMax lam d (-ζ * d) / cDragAvg := by
  rw [innerPelotonDrag, dimDragProfile_def]
  split_ifs with hpos
  · rw [mul_div_cancel_right₀ (-ζ) hd.ne']
    have hexp : -lam * -ζ = lam * ζ := by ring
    rw [hexp]
  · have hζ0 : ζ = 0 := by nlinarith
    subst hζ0; simp

/-- At `ζ = -(i - 1)` (`1 ≤ i`), `innerPelotonDrag` equals `dimlessDrag` when normalized by
`pelotonMeanDrag`. -/
theorem innerPelotonDrag_neg_sub_one_eq_dimlessDrag (cMin cMax lam : ℝ) (N : ℕ) {i : ℕ}
    (hi : 1 ≤ i) :
    innerPelotonDrag cMin cMax (pelotonMeanDrag cMin cMax lam N) lam (-((i : ℝ) - 1)) =
      dimlessDrag cMin cMax lam N i := by
  rw [innerPelotonDrag, dimlessDrag_def, riderDimDrag_eq_exp cMin cMax lam hi]
  have hexp : lam * -((i : ℝ) - 1) = -lam * ((i : ℝ) - 1) := by ring
  rw [hexp]

/-- Strict increase of `innerPelotonDrag` as `ζ` increases toward the front of the peloton. -/
theorem innerPelotonDrag_strictMono {cMin cMax cDragAvg lam : ℝ}
    (hc : cMin < cMax) (hcAvg : 0 < cDragAvg) (hlam : 0 < lam) :
    StrictMono (innerPelotonDrag cMin cMax cDragAvg lam) := by
  intro ζ₁ ζ₂ hlt
  rw [innerPelotonDrag, innerPelotonDrag]
  refine div_lt_div_of_pos_right ?_ hcAvg
  have hexp : Real.exp (lam * ζ₁) < Real.exp (lam * ζ₂) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hlam)
  linarith [mul_lt_mul_of_pos_left hexp (sub_pos.mpr hc)]

/-- Strictly inside the peloton (`ζ < 0`), `innerPelotonDrag` lies strictly between
`cMin / cDragAvg` and `cMax / cDragAvg`. -/
theorem innerPelotonDrag_bounds_of_neg {cMin cMax cDragAvg lam ζ : ℝ}
    (hc : cMin < cMax) (hcAvg : 0 < cDragAvg) (hlam : 0 < lam) (hζ : ζ < 0) :
    cMin / cDragAvg < innerPelotonDrag cMin cMax cDragAvg lam ζ ∧
      innerPelotonDrag cMin cMax cDragAvg lam ζ < cMax / cDragAvg := by
  refine ⟨?_, ?_⟩
  · rw [innerPelotonDrag]
    exact div_lt_div_of_pos_right
      (by linarith [mul_pos (sub_pos.mpr hc) (Real.exp_pos (lam * ζ))]) hcAvg
  · simpa only [innerPelotonDrag_zero] using innerPelotonDrag_strictMono hc hcAvg hlam hζ

/-- Inner-layer drag formula `(cMin + (cMax - cMin) * exp(-lam * ζ)) / cDragAvg` carrying the
opposite `-lam * ζ` exponent sign. -/
noncomputable def paperPrintedInnerDrag (cMin cMax cDragAvg lam ζ : ℝ) : ℝ :=
  (cMin + (cMax - cMin) * Real.exp (-lam * ζ)) / cDragAvg

/-- Definitional unfolding of `paperPrintedInnerDrag`. -/
theorem paperPrintedInnerDrag_def (cMin cMax cDragAvg lam ζ : ℝ) :
    paperPrintedInnerDrag cMin cMax cDragAvg lam ζ =
      (cMin + (cMax - cMin) * Real.exp (-lam * ζ)) / cDragAvg := by rfl

/-- For `ζ < 0`, `innerPelotonDrag` stays strictly below `cMax / cDragAvg`, whereas
`paperPrintedInnerDrag` strictly exceeds `cMax / cDragAvg`. -/
theorem innerPelotonDrag_lt_cMax_lt_paperPrintedInnerDrag {cMin cMax cDragAvg lam ζ : ℝ}
    (hc : cMin < cMax) (hcAvg : 0 < cDragAvg) (hlam : 0 < lam) (hζ : ζ < 0) :
    innerPelotonDrag cMin cMax cDragAvg lam ζ < cMax / cDragAvg ∧
      cMax / cDragAvg < paperPrintedInnerDrag cMin cMax cDragAvg lam ζ := by
  refine ⟨(innerPelotonDrag_bounds_of_neg hc hcAvg hlam hζ).2, ?_⟩
  rw [paperPrintedInnerDrag]
  refine div_lt_div_of_pos_right ?_ hcAvg
  have h1 : 1 < Real.exp (-lam * ζ) := Real.one_lt_exp_iff.mpr (by nlinarith)
  nlinarith [sub_pos.mpr hc]

/-! ### Inner Peloton-Transit Differential Equation and Work First Integral -/

/-- Inner peloton-transit differential equation predicate on `s`: `dζ/dτ = w` and
`γ * m * dw/dτ = pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ τ)`. -/
def IsInnerTransitSolution (γ m pAttack cMin cMax cDragAvg lam : ℝ)
    (ζ w : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ τ ∈ s, HasDerivAt ζ (w τ) τ ∧
    ∃ a, HasDerivAt w a τ ∧
      γ * m * a = pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ τ)

/-- Definitional unfolding of `IsInnerTransitSolution`. -/
theorem isInnerTransitSolution_def (γ m pAttack cMin cMax cDragAvg lam : ℝ)
    (ζ w : ℝ → ℝ) (s : Set ℝ) :
    IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w s =
      (∀ τ ∈ s, HasDerivAt ζ (w τ) τ ∧
        ∃ a, HasDerivAt w a τ ∧
          γ * m * a = pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ τ)) := by rfl

/-- Logical unfolding equivalence for `IsInnerTransitSolution`. -/
theorem isInnerTransitSolution_iff (γ m pAttack cMin cMax cDragAvg lam : ℝ)
    (ζ w : ℝ → ℝ) (s : Set ℝ) :
    IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w s ↔
      ∀ τ ∈ s, HasDerivAt ζ (w τ) τ ∧
        ∃ a, HasDerivAt w a τ ∧
          γ * m * a = pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ τ) := by rfl

/-- Net mechanical work integral `∫_{ζ₀}^{ζ} (pAttack - innerPelotonDrag(u)) du` performed on the
attacking rider while advancing from `ζ₀` to `ζ` inside the peloton. -/
noncomputable def innerTransitWork (pAttack cMin cMax cDragAvg lam ζ₀ ζ : ℝ) : ℝ :=
  (pAttack - cMin / cDragAvg) * (ζ - ζ₀) -
    ((cMax - cMin) / (cDragAvg * lam)) * (Real.exp (lam * ζ) - Real.exp (lam * ζ₀))

/-- Definitional unfolding of `innerTransitWork`. -/
theorem innerTransitWork_def (pAttack cMin cMax cDragAvg lam ζ₀ ζ : ℝ) :
    innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ ζ =
      (pAttack - cMin / cDragAvg) * (ζ - ζ₀) -
        ((cMax - cMin) / (cDragAvg * lam)) * (Real.exp (lam * ζ) - Real.exp (lam * ζ₀)) := by rfl

/-- At `ζ = ζ₀`, `innerTransitWork` vanishes. -/
@[simp]
theorem innerTransitWork_self (pAttack cMin cMax cDragAvg lam ζ₀ : ℝ) :
    innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ ζ₀ = 0 := by
  simp [innerTransitWork]

/-- Derivative of `innerTransitWork` with respect to `ζ` recovers
`pAttack - innerPelotonDrag`. -/
theorem hasDerivAt_innerTransitWork (pAttack cMin cMax : ℝ) {cDragAvg lam : ℝ}
    (hcAvg : cDragAvg ≠ 0) (hlam : lam ≠ 0) (ζ₀ ζ : ℝ) :
    HasDerivAt (innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀)
      (pAttack - innerPelotonDrag cMin cMax cDragAvg lam ζ) ζ := by
  have h1 : HasDerivAt (fun u ↦ (pAttack - cMin / cDragAvg) * (u - ζ₀))
      ((pAttack - cMin / cDragAvg) * 1) ζ :=
    ((hasDerivAt_id ζ).sub_const ζ₀).const_mul (pAttack - cMin / cDragAvg)
  have hexp : HasDerivAt (fun u ↦ Real.exp (lam * u) - Real.exp (lam * ζ₀))
      (Real.exp (lam * ζ) * (lam * 1)) ζ :=
    (((hasDerivAt_id ζ).const_mul lam).exp).sub_const (Real.exp (lam * ζ₀))
  refine (h1.sub (hexp.const_mul ((cMax - cMin) / (cDragAvg * lam)))).congr_deriv ?_
  rw [innerPelotonDrag]; field_simp [hcAvg, hlam]; ring

private lemma eq_of_hasDerivAt_zero_on_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · rfl
  · have hcont : ContinuousOn f (Set.Icc a t) := fun u hu ↦
      (hd u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hderiv : ∀ u ∈ Set.Ioo a t, HasDerivAt f 0 u := fun u hu ↦
      hd u ⟨hu.1.le, hu.2.le.trans ht.2⟩
    rcases exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt hcont hderiv with ⟨_, _, hslope⟩
    have hne : t - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hne] at hslope; linarith

/-- Exact kinetic-energy first integral of the inner peloton-transit equation on `[0, T]`: starting
from `ζ(0) = ζ₀` and `w(0) = 0`, `(1 / 2) * γ * m * w(τ)^2 = innerTransitWork ... ζ₀ (ζ τ)`. -/
theorem innerTransit_energy_integral {γ m pAttack cMin cMax cDragAvg lam ζ₀ T : ℝ}
    {ζ w : ℝ → ℝ}
    (hsol : IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w (Set.Icc 0 T))
    (hcAvg : cDragAvg ≠ 0) (hlam : 0 < lam) (hζ0 : ζ 0 = ζ₀) (hw0 : w 0 = 0) :
    ∀ τ ∈ Set.Icc 0 T,
      (1 / 2) * γ * m * (w τ) ^ 2 =
        innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ (ζ τ) := by
  intro τ hτ
  let E : ℝ → ℝ := fun u ↦
    (1 / 2) * γ * m * (w u) ^ 2 - innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ (ζ u)
  have hd0 : ∀ u ∈ Set.Icc 0 T, HasDerivAt E 0 u := by
    intro u hu
    rcases hsol u hu with ⟨hζu, a, hw_deriv, hode⟩
    have hkin : HasDerivAt (fun s ↦ (1 / 2) * γ * m * (w s) ^ 2)
        ((1 / 2) * γ * m * (2 * w u ^ (2 - 1) * a)) u :=
      (hw_deriv.pow 2).const_mul ((1 / 2) * γ * m)
    have hwork : HasDerivAt (fun s ↦ innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ (ζ s))
        ((pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ u)) * w u) u :=
      (hasDerivAt_innerTransitWork pAttack cMin cMax hcAvg hlam.ne' ζ₀ (ζ u)).comp u hζu
    refine (hkin.sub hwork).congr_deriv ?_
    calc
      (1 / 2) * γ * m * (2 * w u ^ (2 - 1) * a) -
          (pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ u)) * w u
        = (γ * m * a) * w u -
            (pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ u)) * w u := by ring
      _ = 0 := by rw [hode, sub_self]
  have hEeq := eq_of_hasDerivAt_zero_on_Icc hd0 τ hτ
  have hE0 : E 0 = 0 := by
    dsimp only [E]
    rw [hζ0, hw0, innerTransitWork_self]
    ring
  have hEtau : E τ = 0 := hEeq.trans hE0
  dsimp only [E] at hEtau
  exact sub_eq_zero.mp hEtau

/-- Strict positivity of `innerTransitWork` across `[ζ₀, ζ]` whenever `ζ₀ < ζ ≤ 0` and
`cMax / cDragAvg ≤ pAttack`. -/
theorem innerTransitWork_pos {pAttack cMin cMax cDragAvg lam ζ₀ ζ : ℝ}
    (hc : cMin < cMax) (hcAvg : 0 < cDragAvg) (hlam : 0 < lam)
    (hp : cMax / cDragAvg ≤ pAttack) (hlt : ζ₀ < ζ) (hζ : ζ ≤ 0) :
    0 < innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ ζ := by
  let W := innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀
  have hcont : ContinuousOn W (Set.Icc ζ₀ ζ) := fun u _ ↦
    (hasDerivAt_innerTransitWork pAttack cMin cMax hcAvg.ne' hlam.ne' ζ₀ u)
      |>.continuousAt.continuousWithinAt
  have hd : ∀ u ∈ Set.Ioo ζ₀ ζ,
      HasDerivAt W (pAttack - innerPelotonDrag cMin cMax cDragAvg lam u) u := fun u _ ↦
    hasDerivAt_innerTransitWork pAttack cMin cMax hcAvg.ne' hlam.ne' ζ₀ u
  rcases exists_hasDerivAt_eq_slope W
      (fun u ↦ pAttack - innerPelotonDrag cMin cMax cDragAvg lam u) hlt hcont hd with
    ⟨ξ, hξ, hslope⟩
  have hW0 : W ζ₀ = 0 := innerTransitWork_self pAttack cMin cMax cDragAvg lam ζ₀
  rw [hW0, sub_zero] at hslope
  have hdrag_lt : innerPelotonDrag cMin cMax cDragAvg lam ξ < cMax / cDragAvg :=
    (innerPelotonDrag_bounds_of_neg hc hcAvg hlam (hξ.2.trans_le hζ)).2
  have hforce_pos : 0 < pAttack - innerPelotonDrag cMin cMax cDragAvg lam ξ := by linarith
  have hspan_pos : 0 < ζ - ζ₀ := sub_pos.mpr hlt
  have hmul : (pAttack - innerPelotonDrag cMin cMax cDragAvg lam ξ) * (ζ - ζ₀) = W ζ := by
    rw [hslope, div_mul_cancel₀ _ hspan_pos.ne']
  nlinarith

/-- Exit-velocity formula at the front of the peloton (`ζ(τ_d) = 0`) starting from `i ≥ 2`: the
exit work is strictly positive and `(w τ_d)^2 = (2 / (γ * m)) * innerTransitWork ... (-(i - 1)) 0`.
-/
theorem innerTransit_exit_velocity_sq {γ m pAttack cMin cMax cDragAvg lam τ_d : ℝ}
    {i : ℕ} {ζ w : ℝ → ℝ}
    (hi : 2 ≤ i) (hγ : 0 < γ) (hm : 0 < m) (hc : cMin < cMax)
    (hcAvg : 0 < cDragAvg) (hlam : 0 < lam) (hp : cMax / cDragAvg < pAttack)
    (hτd : 0 ≤ τ_d)
    (hsol : IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w (Set.Icc 0 τ_d))
    (hζ0 : ζ 0 = -((i : ℝ) - 1)) (hw0 : w 0 = 0) (hζd : ζ τ_d = 0) :
    0 < innerTransitWork pAttack cMin cMax cDragAvg lam (-((i : ℝ) - 1)) 0 ∧
      (w τ_d) ^ 2 =
        2 / (γ * m) * innerTransitWork pAttack cMin cMax cDragAvg lam (-((i : ℝ) - 1)) 0 := by
  have hi_neg : -((i : ℝ) - 1) < 0 := by
    have hiR : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi; linarith
  have hWpos := innerTransitWork_pos hc hcAvg hlam hp.le hi_neg le_rfl
  have hE := innerTransit_energy_integral hsol hcAvg.ne' hlam hζ0 hw0 τ_d ⟨hτd, le_rfl⟩
  rw [hζd] at hE
  have hγm : γ * m ≠ 0 := (mul_pos hγ hm).ne'
  refine ⟨hWpos, ?_⟩
  field_simp [hγm] at hE ⊢; linarith

/-! ### Existence, Uniqueness, and Finite-Time Exit of the Inner Peloton-Transit ODE -/

private noncomputable def innerAccel (γ m pAttack cMin cMax cDragAvg lam u : ℝ) : ℝ :=
  (pAttack - innerPelotonDrag cMin cMax cDragAvg lam u) / (γ * m)

private lemma hasDerivAt_innerAccel (γ m pAttack cMin cMax cDragAvg lam u : ℝ) :
    HasDerivAt (innerAccel γ m pAttack cMin cMax cDragAvg lam)
      (-(((cMax - cMin) * (Real.exp (lam * u) * lam)) / cDragAvg) / (γ * m)) u := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (lam * x)) (Real.exp (lam * u) * lam) u := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul lam).exp
  have hdrag : HasDerivAt (innerPelotonDrag cMin cMax cDragAvg lam)
      (((cMax - cMin) * (Real.exp (lam * u) * lam)) / cDragAvg) u :=
    ((hexp.const_mul (cMax - cMin)).const_add cMin).div_const cDragAvg
  have hnum : HasDerivAt (fun x ↦ pAttack - innerPelotonDrag cMin cMax cDragAvg lam x)
      (-(((cMax - cMin) * (Real.exp (lam * u) * lam)) / cDragAvg)) u := by
    refine ((hasDerivAt_const u pAttack).sub hdrag).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (zero_sub _)
  exact hnum.div_const (γ * m)

private lemma lipschitzOnWith_innerAccel_Icc
    (γ m pAttack cMin cMax cDragAvg lam lo hi : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (innerAccel γ m pAttack cMin cMax cDragAvg lam) (Set.Icc lo hi) := by
  let B := max |lo| |hi|
  let M : ℝ := |(cMax - cMin) / cDragAvg / (γ * m)| * |lam| * Real.exp (|lam| * B)
  have hM_nonneg : 0 ≤ M := by positivity
  let M_nn : ℝ≥0 := ⟨M, hM_nonneg⟩
  refine ⟨M_nn, ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc lo hi)
    (fun u _ ↦ (hasDerivAt_innerAccel γ m pAttack cMin cMax cDragAvg lam u).hasDerivWithinAt)
    fun u hu ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  change |-(((cMax - cMin) * (Real.exp (lam * u) * lam)) / cDragAvg) / (γ * m)| ≤ M
  have hu_abs : |u| ≤ B := abs_le.mpr
    ⟨by linarith [neg_abs_le lo, le_max_left |lo| |hi|, hu.1],
     by linarith [le_abs_self hi, le_max_right |lo| |hi|, hu.2]⟩
  have hexp_le : Real.exp (lam * u) ≤ Real.exp (|lam| * B) := by
    refine Real.exp_le_exp.mpr ?_
    calc
      lam * u ≤ |lam * u| := le_abs_self _
      _ = |lam| * |u| := abs_mul lam u
      _ ≤ |lam| * B := mul_le_mul_of_nonneg_left hu_abs (abs_nonneg lam)
  have hrew :
      |-(((cMax - cMin) * (Real.exp (lam * u) * lam)) / cDragAvg) / (γ * m)| =
        |(cMax - cMin) / cDragAvg / (γ * m)| * |lam| * Real.exp (lam * u) := by
    have h1 :
        -(((cMax - cMin) * (Real.exp (lam * u) * lam)) / cDragAvg) / (γ * m) =
          -((cMax - cMin) / cDragAvg / (γ * m) * lam * Real.exp (lam * u)) := by ring
    rw [h1, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma hasDerivAt_prod_iff {f g : ℝ → ℝ} {df dg t : ℝ} :
    HasDerivAt (fun s ↦ (f s, g s)) (df, dg) t ↔ HasDerivAt f df t ∧ HasDerivAt g dg t := by
  constructor
  · intro h
    exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h),
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h)⟩
  · rintro ⟨hf, hg⟩
    exact hf.prodMk hg

/-- Uniqueness on `[0, T]` of solutions to `IsInnerTransitSolution` sharing the same initial
position `ζ₁ 0 = ζ₂ 0` and initial relative velocity `w₁ 0 = w₂ 0` when `γ * m ≠ 0`. -/
theorem innerTransit_unique_on_Icc {γ m pAttack cMin cMax cDragAvg lam T : ℝ}
    {ζ₁ w₁ ζ₂ w₂ : ℝ → ℝ}
    (hγm : γ * m ≠ 0)
    (h₁ : IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ₁ w₁ (Set.Icc 0 T))
    (h₂ : IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ₂ w₂ (Set.Icc 0 T))
    (hζ0 : ζ₁ 0 = ζ₂ 0) (hw0 : w₁ 0 = w₂ 0) :
    Set.EqOn ζ₁ ζ₂ (Set.Icc 0 T) ∧ Set.EqOn w₁ w₂ (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hT_neg | hT_nonneg
  · refine ⟨fun t ht ↦ False.elim (by linarith [ht.1, ht.2]),
      fun t ht ↦ False.elim (by linarith [ht.1, ht.2])⟩
  rcases eq_or_lt_of_le hT_nonneg with rfl | hT_pos
  · refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hζ0
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1; exact hw0
  let f₁ : ℝ → ℝ × ℝ := fun t ↦ (ζ₁ t, w₁ t)
  let f₂ : ℝ → ℝ × ℝ := fun t ↦ (ζ₂ t, w₂ t)
  let V : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (z.2, innerAccel γ m pAttack cMin cMax cDragAvg lam z.1)
  have hf₁_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt f₁ (V (f₁ t)) t := by
    intro t ht
    rcases h₁ t ht with ⟨hζ, a, hw, hode⟩
    have ha : a = innerAccel γ m pAttack cMin cMax cDragAvg lam (ζ₁ t) := by
      rw [innerAccel, ← hode, mul_div_cancel_left₀ _ hγm]
    rw [ha] at hw
    exact hasDerivAt_prod_iff.mpr ⟨hζ, hw⟩
  have hf₂_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt f₂ (V (f₂ t)) t := by
    intro t ht
    rcases h₂ t ht with ⟨hζ, a, hw, hode⟩
    have ha : a = innerAccel γ m pAttack cMin cMax cDragAvg lam (ζ₂ t) := by
      rw [innerAccel, ← hode, mul_div_cancel_left₀ _ hγm]
    rw [ha] at hw
    exact hasDerivAt_prod_iff.mpr ⟨hζ, hw⟩
  have hf₁_cont : ContinuousOn f₁ (Set.Icc 0 T) :=
    fun t ht ↦ (hf₁_deriv t ht).continuousAt.continuousWithinAt
  have hf₂_cont : ContinuousOn f₂ (Set.Icc 0 T) :=
    fun t ht ↦ (hf₂_deriv t ht).continuousAt.continuousWithinAt
  have hbdd : Bornology.IsBounded ((f₁ '' Set.Icc 0 T) ∪ (f₂ '' Set.Icc 0 T)) :=
    ((isCompact_Icc.image_of_continuousOn hf₁_cont).union
      (isCompact_Icc.image_of_continuousOn hf₂_cont)).isBounded
  rcases hbdd.subset_closedBall (0 : ℝ × ℝ) with ⟨R₀, hR₀⟩
  let R : ℝ≥0 := ⟨max R₀ 0, le_max_right _ _⟩
  have hmem_ball₁ : ∀ t ∈ Set.Icc 0 T, f₁ t ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro t ht
    have hsub := hR₀ (Or.inl ⟨t, ht, rfl⟩)
    exact Metric.closedBall_subset_closedBall (le_max_left R₀ 0) hsub
  have hmem_ball₂ : ∀ t ∈ Set.Icc 0 T, f₂ t ∈ Metric.closedBall (0 : ℝ × ℝ) R := by
    intro t ht
    have hsub := hR₀ (Or.inr ⟨t, ht, rfl⟩)
    exact Metric.closedBall_subset_closedBall (le_max_left R₀ 0) hsub
  rcases lipschitzOnWith_innerAccel_Icc γ m pAttack cMin cMax cDragAvg lam (-(R : ℝ)) (R : ℝ)
    with ⟨K_g, hKg⟩
  let K : ℝ≥0 := max 1 K_g
  have hV_lip : LipschitzOnWith K V (Metric.closedBall (0 : ℝ × ℝ) R) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    have hx1 : x.1 ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hx
      exact abs_le.mp ((le_max_left _ _).trans hx)
    have hy1 : y.1 ∈ Set.Icc (-(R : ℝ)) (R : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at hy
      exact abs_le.mp ((le_max_left _ _).trans hy)
    have hd1 : dist x.2 y.2 ≤ (K : ℝ) * dist x y := by
      calc
        dist x.2 y.2 ≤ dist x y := le_max_right (dist x.1 y.1) (dist x.2 y.2)
        _ = 1 * dist x y := (one_mul _).symm
        _ ≤ (K : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left 1 K_g) dist_nonneg
    have hd2 : dist (innerAccel γ m pAttack cMin cMax cDragAvg lam x.1)
        (innerAccel γ m pAttack cMin cMax cDragAvg lam y.1) ≤ (K : ℝ) * dist x y := by
      calc
        dist (innerAccel γ m pAttack cMin cMax cDragAvg lam x.1)
            (innerAccel γ m pAttack cMin cMax cDragAvg lam y.1)
          ≤ (K_g : ℝ) * dist x.1 y.1 := lipschitzOnWith_iff_dist_le_mul.mp hKg x.1 hx1 y.1 hy1
        _ ≤ (K_g : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_left (le_max_left (dist x.1 y.1) (dist x.2 y.2)) K_g.coe_nonneg
        _ ≤ (K : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 K_g) dist_nonneg
    exact max_le hd1 hd2
  have heq : Set.EqOn f₁ f₂ (Set.Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ V)
      (s := fun _ ↦ Metric.closedBall (0 : ℝ × ℝ) R)
      (fun _ _ ↦ hV_lip) hf₁_cont
      (fun t ht ↦ (hf₁_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun t ht ↦ hmem_ball₁ t ⟨ht.1, ht.2.le⟩)
      hf₂_cont
      (fun t ht ↦ (hf₂_deriv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
      (fun t ht ↦ hmem_ball₂ t ⟨ht.1, ht.2.le⟩)
      (Prod.ext hζ0 hw0)
  exact ⟨fun t ht ↦ congrArg Prod.fst (heq ht), fun t ht ↦ congrArg Prod.snd (heq ht)⟩

private def clampReal (lo hi x : ℝ) : ℝ :=
  max lo (min hi x)

private lemma clampReal_mem_Icc {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) :
    clampReal lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

private lemma clampReal_eq_of_mem_Icc {lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) :
    clampReal lo hi x = x := by
  dsimp only [clampReal]
  rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma lipschitzWith_clampReal (lo hi : ℝ) : LipschitzWith 1 (clampReal lo hi) :=
  (LipschitzWith.id.const_min hi).const_max lo

private lemma mul_le_of_hasDerivAt_ge {f f' : ℝ → ℝ} {T c : ℝ}
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (f' t) t) (hf0 : f 0 = 0)
    (hge : ∀ t ∈ Set.Icc 0 T, c ≤ f' t) :
    ∀ t ∈ Set.Icc 0 T, c * t ≤ f t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp [hf0]
  · have hcont : ContinuousOn f (Set.Icc 0 t) := fun u hu ↦
      (hd u ⟨hu.1, hu.2.trans ht.2⟩).continuousAt.continuousWithinAt
    have hdo : ∀ u ∈ Set.Ioo 0 t, HasDerivAt f (f' u) u := fun u hu ↦
      hd u ⟨hu.1.le, hu.2.le.trans ht.2⟩
    rcases exists_hasDerivAt_eq_slope f f' hlt hcont hdo with ⟨ξ, hξ, hslope⟩
    rw [hf0, sub_zero, sub_zero] at hslope
    have hmul : f' ξ * t = f t := by rw [hslope, div_mul_cancel₀ _ hlt.ne']
    have hcξ : c ≤ f' ξ := hge ξ ⟨hξ.1.le, hξ.2.le.trans ht.2⟩
    nlinarith

/-- Unconditional existence, uniqueness, and closed-form exit speed for the inner peloton-transit
differential equation starting from any initial offset `ζ₀ < 0` behind the peloton front with zero
initial relative velocity `w(0) = 0`. -/
theorem existsUnique_innerTransit_exit_of_neg {ζ₀ γ m pAttack cMin cMax cDragAvg lam : ℝ}
    (hζ₀ : ζ₀ < 0) (hγ : 0 < γ) (hm : 0 < m) (hc : cMin < cMax)
    (hcAvg : 0 < cDragAvg) (hlam : 0 < lam) (hp : cMax / cDragAvg < pAttack) :
    ∃ τ_d : ℝ, ∃ ζ w : ℝ → ℝ,
      0 < τ_d ∧
      IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w (Set.Icc 0 τ_d) ∧
      ζ 0 = ζ₀ ∧
      w 0 = 0 ∧
      ζ τ_d = 0 ∧
      (∀ τ ∈ Set.Ioo 0 τ_d, ζ₀ < ζ τ ∧ ζ τ < 0 ∧ 0 < w τ) ∧
      0 < w τ_d ∧
      w τ_d = Real.sqrt
        (2 / (γ * m) * innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ 0) ∧
      ∀ (τ_d' : ℝ) (ζ' w' : ℝ → ℝ),
        0 ≤ τ_d' →
        IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ' w' (Set.Icc 0 τ_d') →
        ζ' 0 = ζ₀ →
        w' 0 = 0 →
        ζ' τ_d' = 0 →
        (∀ τ ∈ Set.Icc 0 τ_d', ζ' τ ≤ 0) →
        τ_d' = τ_d ∧ Set.EqOn ζ' ζ (Set.Icc 0 τ_d) ∧ Set.EqOn w' w (Set.Icc 0 τ_d) := by
  have hγm_pos : 0 < γ * m := mul_pos hγ hm
  have hp_diff : 0 < pAttack * cDragAvg - cMax := by
    have hlt := (div_lt_iff₀ hcAvg).mp hp; linarith
  let R_target : ℝ := 1 + (pAttack * cDragAvg - cMax) / (2 * (cMax - cMin))
  have hR_gt_one : 1 < R_target := by
    dsimp only [R_target]
    have hpos : 0 < (pAttack * cDragAvg - cMax) / (2 * (cMax - cMin)) :=
      div_pos hp_diff (mul_pos (by norm_num) (sub_pos.mpr hc))
    linarith
  let δ₀ : ℝ := Real.log R_target / lam
  have hδ₀_pos : 0 < δ₀ := div_pos (Real.log_pos hR_gt_one) hlam
  have hdrag_δ₀ : innerPelotonDrag cMin cMax cDragAvg lam δ₀ = (cMax / cDragAvg + pAttack) / 2 := by
    rw [innerPelotonDrag]
    have hmul : lam * δ₀ = Real.log R_target := mul_div_cancel₀ _ hlam.ne'
    rw [hmul, Real.exp_log (by linarith)]
    dsimp only [R_target]
    have hc_ne : cMax - cMin ≠ 0 := (sub_pos.mpr hc).ne'
    field_simp [hc_ne, hcAvg.ne']
    ring
  have hlo_lt_hi : ζ₀ - 1 < δ₀ := by linarith
  let a_min : ℝ := (pAttack - (cMax / cDragAvg + pAttack) / 2) / (γ * m)
  have ha_min_pos : 0 < a_min := div_pos (by linarith) hγm_pos
  let a_max : ℝ := innerAccel γ m pAttack cMin cMax cDragAvg lam (ζ₀ - 1)
  let F : ℝ → ℝ := fun z₁ ↦
    innerAccel γ m pAttack cMin cMax cDragAvg lam (clampReal (ζ₀ - 1) δ₀ z₁)
  have hF_bounds : ∀ z₁ : ℝ, a_min ≤ F z₁ ∧ F z₁ ≤ a_max := by
    intro z₁
    rcases clampReal_mem_Icc hlo_lt_hi.le z₁ with ⟨hge, hle⟩
    have hmono := (innerPelotonDrag_strictMono hc hcAvg hlam).monotone
    have hd_lo := hmono hge
    have hd_hi := (hmono hle).trans_eq hdrag_δ₀
    dsimp only [F, a_max, a_min, innerAccel]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hγm_pos.le,
      div_le_div_of_nonneg_right (by linarith) hγm_pos.le⟩
  have ha_max_pos : 0 < a_max := (ha_min_pos.trans_le (hF_bounds 0).1).trans_le (hF_bounds 0).2
  let T : ℝ := max 1 (2 * (-ζ₀) / a_min + 1)
  have hT_ge_one : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hquad_gt : 0 < ζ₀ + (1 / 2) * a_min * T ^ 2 := by
    have hT_gt : 2 * (-ζ₀) / a_min < T := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hT_sq : T ≤ T ^ 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left (hT_gt.trans_le hT_sq) ha_min_pos
    field_simp [ha_min_pos.ne'] at hmul
    linarith
  let W_max : ℝ := a_max * T + 1
  have hW_ge_one : 1 ≤ W_max := by dsimp only [W_max]; nlinarith
  have hW_pos : 0 < W_max := by linarith
  have ha_max_le_W : a_max ≤ W_max := by dsimp only [W_max]; nlinarith
  let V_clamp : ℝ × ℝ → ℝ × ℝ := fun z ↦ (clampReal (-1) W_max z.2, F z.1)
  have hV_norm : ∀ z : ℝ × ℝ, ‖V_clamp z‖ ≤ W_max := by
    intro z
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · rcases clampReal_mem_Icc (by linarith : (-1 : ℝ) ≤ W_max) z.2 with ⟨h1, h2⟩
      exact abs_le.mpr ⟨by linarith, h2⟩
    · rcases hF_bounds z.1 with ⟨h1, h2⟩
      exact abs_le.mpr ⟨by linarith, h2.trans ha_max_le_W⟩
  rcases lipschitzOnWith_innerAccel_Icc γ m pAttack cMin cMax cDragAvg lam (ζ₀ - 1) δ₀
    with ⟨K_g, hKg⟩
  let K_lip : ℝ≥0 := max 1 K_g
  have hV_lip : LipschitzWith K_lip V_clamp := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun z₁ z₂ ↦ ?_
    have hd1 : dist (clampReal (-1) W_max z₁.2) (clampReal (-1) W_max z₂.2) ≤
        (K_lip : ℝ) * dist z₁ z₂ := by
      calc
        dist (clampReal (-1) W_max z₁.2) (clampReal (-1) W_max z₂.2)
          ≤ (1 : ℝ) * dist z₁.2 z₂.2 :=
            lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clampReal (-1) W_max) z₁.2 z₂.2
        _ ≤ 1 * dist z₁ z₂ := by
          rw [one_mul, one_mul]; exact le_max_right (dist z₁.1 z₂.1) (dist z₁.2 z₂.2)
        _ ≤ (K_lip : ℝ) * dist z₁ z₂ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left 1 K_g) dist_nonneg
    have hd2 : dist (F z₁.1) (F z₂.1) ≤ (K_lip : ℝ) * dist z₁ z₂ := by
      have hm1 := clampReal_mem_Icc hlo_lt_hi.le z₁.1
      have hm2 := clampReal_mem_Icc hlo_lt_hi.le z₂.1
      calc
        dist (F z₁.1) (F z₂.1)
          ≤ (K_g : ℝ) * dist (clampReal (ζ₀ - 1) δ₀ z₁.1) (clampReal (ζ₀ - 1) δ₀ z₂.1) :=
            lipschitzOnWith_iff_dist_le_mul.mp hKg _ hm1 _ hm2
        _ ≤ (K_g : ℝ) * ((1 : ℝ) * dist z₁.1 z₂.1) :=
          mul_le_mul_of_nonneg_left
            (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_clampReal (ζ₀ - 1) δ₀) z₁.1 z₂.1)
            K_g.coe_nonneg
        _ ≤ (K_g : ℝ) * dist z₁ z₂ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (le_max_left (dist z₁.1 z₂.1) (dist z₁.2 z₂.2))
            K_g.coe_nonneg
        _ ≤ (K_lip : ℝ) * dist z₁ z₂ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 K_g) dist_nonneg
    exact max_le hd1 hd2
  let L_nn : ℝ≥0 := ⟨W_max, hW_pos.le⟩
  let a_nn : ℝ≥0 := ⟨W_max * (T + 1), by positivity⟩
  let t₀_sub : Set.Icc (-(T + 1)) (T + 1) := ⟨0, by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun _ ↦ V_clamp) t₀_sub (ζ₀, (0 : ℝ)) a_nn 0 L_nn K_lip := by
    refine IsPicardLindelof.of_time_independent (fun z _ ↦ hV_norm z) hV_lip.lipschitzOnWith ?_
    change W_max * max (T + 1 - 0) (0 - -(T + 1)) ≤ W_max * (T + 1) - 0
    have hmax : max (T + 1 - 0) (0 - -(T + 1)) = T + 1 := by simp
    rw [hmax, sub_zero]
  rcases hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ with ⟨α, hα0, hα_within⟩
  let ζ : ℝ → ℝ := fun t ↦ (α t).1
  let w : ℝ → ℝ := fun t ↦ (α t).2
  have hζ0_eq : ζ 0 = ζ₀ := congrArg Prod.fst hα0
  have hw0_eq : w 0 = 0 := congrArg Prod.snd hα0
  have hα_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt ζ (clampReal (-1) W_max (w t)) t ∧ HasDerivAt w (F (ζ t)) t := by
    intro t ht
    have hmem : t ∈ Set.Icc (-(T + 1)) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnhds : Set.Icc (-(T + 1)) (T + 1) ∈ nhds t :=
      Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    exact hasDerivAt_prod_iff.mp ((hα_within t hmem).hasDerivAt hnhds)
  have hw_lower : ∀ t ∈ Set.Icc 0 T, a_min * t ≤ w t :=
    mul_le_of_hasDerivAt_ge (fun t ht ↦ (hα_deriv t ht).2) hw0_eq
      (fun t _ ↦ (hF_bounds (ζ t)).1)
  have hw_upper : ∀ t ∈ Set.Icc 0 T, w t ≤ a_max * t := by
    have hneg := mul_le_of_hasDerivAt_ge (f := fun t ↦ -w t) (f' := fun t ↦ -F (ζ t))
      (c := -a_max) (fun t ht ↦ (hα_deriv t ht).2.neg) (by simp [hw0_eq])
      (fun t _ ↦ neg_le_neg (hF_bounds (ζ t)).2)
    intro t ht; linarith [hneg t ht]
  have hζ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt ζ (w t) t := by
    intro t ht
    have hw_mem : w t ∈ Set.Icc (-1) W_max := by
      refine ⟨by nlinarith [hw_lower t ht, ht.1], ?_⟩
      have h1 := hw_upper t ht
      have h2 : a_max * t ≤ a_max * T := mul_le_mul_of_nonneg_left ht.2 ha_max_pos.le
      dsimp only [W_max]; linarith
    have hc := (hα_deriv t ht).1
    rwa [clampReal_eq_of_mem_Icc hw_mem] at hc
  have hζ_T_pos : 0 < ζ T := by
    let q : ℝ → ℝ := fun t ↦ ζ t - (ζ₀ + (1 / 2) * a_min * t ^ 2)
    have hq_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt q (w t - a_min * t) t := by
      intro t ht
      have hquad : HasDerivAt (fun s : ℝ ↦ ζ₀ + (1 / 2) * a_min * s ^ 2) (a_min * t) t := by
        have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ (2 - 1) * 1) t :=
          (hasDerivAt_id t).pow 2
        exact ((hp2.const_mul ((1 / 2) * a_min)).const_add ζ₀).congr_deriv (by ring)
      exact (hζ_deriv t ht).sub hquad
    have hq0 : q 0 = 0 := by dsimp only [q]; rw [hζ0_eq]; ring
    have hq_ge := mul_le_of_hasDerivAt_ge hq_deriv hq0
      (fun t ht ↦ sub_nonneg.mpr (hw_lower t ht)) T ⟨hT_pos.le, le_rfl⟩
    dsimp only [q] at hq_ge
    linarith
  have hζ_strictMono : StrictMonoOn ζ (Set.Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hcont : ContinuousOn ζ (Set.Icc t₁ t₂) := fun u hu ↦
      (hζ_deriv u ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩).continuousAt.continuousWithinAt
    have hdo : ∀ u ∈ Set.Ioo t₁ t₂, HasDerivAt ζ (w u) u := fun u hu ↦
      hζ_deriv u ⟨ht₁.1.trans hu.1.le, hu.2.le.trans ht₂.2⟩
    rcases exists_hasDerivAt_eq_slope ζ w hlt hcont hdo with ⟨ξ, hξ, hslope⟩
    have hξ_pos : 0 < ξ := lt_of_le_of_lt ht₁.1 hξ.1
    have hwξ_pos : 0 < w ξ := by
      have hl := hw_lower ξ ⟨hξ_pos.le, hξ.2.le.trans ht₂.2⟩
      nlinarith
    have hspan : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have hmul : w ξ * (t₂ - t₁) = ζ t₂ - ζ t₁ := by rw [hslope, div_mul_cancel₀ _ hspan.ne']
    nlinarith
  have hζ_cont : ContinuousOn ζ (Set.Icc 0 T) := fun u hu ↦
    (hζ_deriv u hu).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc hT_pos.le hζ_cont ⟨by linarith [hζ0_eq], hζ_T_pos.le⟩
    with ⟨τ_d, hτd_mem, hζ_τd⟩
  have hτd_pos : 0 < τ_d := lt_of_le_of_ne hτd_mem.1 fun heq ↦ by
    rw [← heq, hζ0_eq] at hζ_τd; linarith
  have hsol : IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w (Set.Icc 0 τ_d) := by
    intro τ hτ
    have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans hτd_mem.2⟩
    have hζ_ge : ζ₀ ≤ ζ τ := by
      rw [← hζ0_eq]
      exact hζ_strictMono.monotoneOn ⟨le_rfl, hT_pos.le⟩ hτT hτ.1
    have hζ_le : ζ τ ≤ 0 := by
      rw [← hζ_τd]
      exact hζ_strictMono.monotoneOn hτT hτd_mem hτ.2
    have hclamp_eq : clampReal (ζ₀ - 1) δ₀ (ζ τ) = ζ τ :=
      clampReal_eq_of_mem_Icc ⟨by linarith, by linarith⟩
    have hw_d := (hα_deriv τ hτT).2
    dsimp only [F] at hw_d
    rw [hclamp_eq] at hw_d
    refine ⟨hζ_deriv τ hτT, innerAccel γ m pAttack cMin cMax cDragAvg lam (ζ τ), hw_d, ?_⟩
    rw [innerAccel, mul_div_cancel₀ _ hγm_pos.ne']
  have hint_bounds : ∀ τ ∈ Set.Ioo 0 τ_d, ζ₀ < ζ τ ∧ ζ τ < 0 ∧ 0 < w τ := by
    intro τ hτ
    have hτT : τ ∈ Set.Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans hτd_mem.2⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← hζ0_eq]; exact hζ_strictMono ⟨le_rfl, hT_pos.le⟩ hτT hτ.1
    · rw [← hζ_τd]; exact hζ_strictMono hτT hτd_mem hτ.2
    · have hl := hw_lower τ hτT; nlinarith [hτ.1]
  have hw_τd_pos : 0 < w τ_d := by
    have hl := hw_lower τ_d hτd_mem; nlinarith
  have hw_τd_eq : w τ_d = Real.sqrt
      (2 / (γ * m) * innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ 0) := by
    have hE := innerTransit_energy_integral hsol hcAvg.ne' hlam hζ0_eq hw0_eq τ_d
      ⟨hτd_pos.le, le_rfl⟩
    rw [hζ_τd] at hE
    have hsq : (w τ_d) ^ 2 =
        2 / (γ * m) * innerTransitWork pAttack cMin cMax cDragAvg lam ζ₀ 0 := by
      field_simp [hγm_pos.ne'] at hE ⊢; linarith
    rw [← hsq, Real.sqrt_sq hw_τd_pos.le]
  refine ⟨τ_d, ζ, w, hτd_pos, hsol, hζ0_eq, hw0_eq, hζ_τd, hint_bounds, hw_τd_pos, hw_τd_eq, ?_⟩
  intro τ_d' ζ' w' hτd'_nonneg hsol' hζ'0 hw'0 hζ'd hζ'_nonpos
  have hτd'_pos : 0 < τ_d' := lt_of_le_of_ne hτd'_nonneg fun heq ↦ by
    rw [← heq, hζ'0] at hζ'd; linarith
  let T₀ := min τ_d τ_d'
  have hsol_sub : IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w
      (Set.Icc 0 T₀) := fun τ hτ ↦ hsol τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hsol'_sub : IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ' w'
      (Set.Icc 0 T₀) := fun τ hτ ↦ hsol' τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
  rcases innerTransit_unique_on_Icc hγm_pos.ne' hsol'_sub hsol_sub
    (hζ'0.trans hζ0_eq.symm) (hw'0.trans hw0_eq.symm) with ⟨heq_ζ, heq_w⟩
  have hτ_eq : τ_d' = τ_d := by
    rcases lt_trichotomy τ_d' τ_d with hlt | heq | hgt
    · exfalso
      have hmem : τ_d' ∈ Set.Icc 0 T₀ := ⟨hτd'_pos.le, le_min hlt.le le_rfl⟩
      have h0 : ζ τ_d' = 0 := (heq_ζ hmem).symm.trans hζ'd
      exact (hint_bounds τ_d' ⟨hτd'_pos, hlt⟩).2.1.ne h0
    · exact heq
    · exfalso
      have hmem : τ_d ∈ Set.Icc 0 T₀ := ⟨hτd_pos.le, le_min le_rfl hgt.le⟩
      have hζ'_at : ζ' τ_d = 0 := (heq_ζ hmem).trans hζ_τd
      have hw'_at : w' τ_d = w τ_d := heq_w hmem
      have hd' : HasDerivWithinAt ζ' (w τ_d) (Set.Ioi τ_d) τ_d := by
        rw [← hw'_at]
        exact (hsol' τ_d ⟨hτd_pos.le, hgt.le⟩).1.hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (by simp)] at hd'
      rcases ((hd'.eventually (lt_mem_nhds hw_τd_pos)).and
        (Ioo_mem_nhdsGT hgt)).exists with ⟨s, hslope, hs_mem⟩
      rw [slope_def_field, hζ'_at, sub_zero] at hslope
      have hs_pos : 0 < s - τ_d := sub_pos.mpr hs_mem.1
      have hζ's_pos : 0 < ζ' s := by
        have hmul := mul_pos hslope hs_pos
        rwa [div_mul_cancel₀ _ hs_pos.ne'] at hmul
      linarith [hζ'_nonpos s ⟨(hτd_pos.trans hs_mem.1).le, hs_mem.2.le⟩]
  subst hτ_eq
  have hmin_self : T₀ = τ_d' := min_self τ_d'
  rw [hmin_self] at heq_ζ heq_w
  exact ⟨rfl, heq_ζ, heq_w⟩

/-- Unconditional existence, uniqueness, and closed-form exit speed for the inner peloton-transit
differential equation of rider `i ≥ 2` starting at `ζ(0) = -(i - 1)` with `w(0) = 0` and reaching
the peloton front `ζ(τ_d) = 0` at finite exit time `τ_d > 0`. -/
theorem existsUnique_innerTransit_exit {i : ℕ} (hi : 2 ≤ i)
    {γ m pAttack cMin cMax cDragAvg lam : ℝ}
    (hγ : 0 < γ) (hm : 0 < m) (hc : cMin < cMax) (hcAvg : 0 < cDragAvg)
    (hlam : 0 < lam) (hp : cMax / cDragAvg < pAttack) :
    ∃ τ_d : ℝ, ∃ ζ w : ℝ → ℝ,
      0 < τ_d ∧
      IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w (Set.Icc 0 τ_d) ∧
      ζ 0 = -((i : ℝ) - 1) ∧
      w 0 = 0 ∧
      ζ τ_d = 0 ∧
      (∀ τ ∈ Set.Ioo 0 τ_d, -((i : ℝ) - 1) < ζ τ ∧ ζ τ < 0 ∧ 0 < w τ) ∧
      0 < w τ_d ∧
      w τ_d = Real.sqrt
        (2 / (γ * m) *
          innerTransitWork pAttack cMin cMax cDragAvg lam (-((i : ℝ) - 1)) 0) ∧
      ∀ (τ_d' : ℝ) (ζ' w' : ℝ → ℝ),
        0 ≤ τ_d' →
        IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ' w' (Set.Icc 0 τ_d') →
        ζ' 0 = -((i : ℝ) - 1) →
        w' 0 = 0 →
        ζ' τ_d' = 0 →
        (∀ τ ∈ Set.Icc 0 τ_d', ζ' τ ≤ 0) →
        τ_d' = τ_d ∧ Set.EqOn ζ' ζ (Set.Icc 0 τ_d) ∧ Set.EqOn w' w (Set.Icc 0 τ_d) := by
  have hi_neg : -((i : ℝ) - 1) < 0 := by
    have hiR : (2 : ℝ) ≤ (i : ℝ) := Nat.ofNat_le_cast.mpr hi; linarith
  exact existsUnique_innerTransit_exit_of_neg hi_neg hγ hm hc hcAvg hlam hp

/-! ### Distinguished-Limit Inertial Scaling and `ε^2`-Timescale Mismatch -/

/-- Distinguished-limit rescaling identity for the inner peloton-transit layer: under
`t = t_a + ε^{3/2} τ` and `x(t) = t + γ ε^2 ζ((t - t_a) / ε^{3/2})`, `dx/dt = 1 + γ ε^{1/2} ζ'(τ)
→ 1` as `ε → 0⁺` while `ε m d^2x/dt^2 = γ m ζ''(τ)` identically for every `ε > 0`. -/
theorem innerTransit_distinguished_limit {γ m t_a τ a : ℝ} {ζ w : ℝ → ℝ}
    (hζ : HasDerivAt ζ (w τ) τ) (hw : HasDerivAt w a τ) :
    (∀ ε : ℝ, 0 < ε →
      let s := ε ^ ((3 : ℝ) / 2)
      let t := t_a + s * τ
      HasDerivAt (fun u ↦ u + γ * ε ^ 2 * ζ ((u - t_a) / s))
          (1 + γ * ε ^ ((1 : ℝ) / 2) * w τ) t ∧
        ∃ xpp, HasDerivAt (fun u ↦ 1 + γ * ε ^ ((1 : ℝ) / 2) * w ((u - t_a) / s)) xpp t ∧
          ε * m * xpp = γ * m * a) ∧
      Filter.Tendsto (fun ε : ℝ ↦ 1 + γ * ε ^ ((1 : ℝ) / 2) * w τ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine ⟨fun ε hε ↦ ?_, ?_⟩
  · intro s t
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hε _
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have htau_eq : (t - t_a) / s = τ := by
      dsimp only [t]; rw [add_sub_cancel_left, mul_div_cancel_left₀ τ hs_ne]
    have hinner : HasDerivAt (fun u ↦ (u - t_a) / s) s⁻¹ t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ u - t_a) 1 t := (hasDerivAt_id t).sub_const t_a
      simpa only [one_div] using hsub.div_const s
    have hpow1 : ε ^ (2 : ℝ) / s = ε ^ ((1 : ℝ) / 2) := by
      dsimp only [s]; rw [← Real.rpow_sub hε]; norm_num
    have hpow2 : ε * (ε ^ ((1 : ℝ) / 2) / s) = 1 := by
      dsimp only [s]
      rw [← Real.rpow_sub hε]
      norm_num
      have h1 : ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      calc
        ε * (ε ^ (-1 : ℝ)) = ε ^ (1 : ℝ) * ε ^ (-1 : ℝ) := by rw [← h1]
        _ = ε ^ ((1 : ℝ) + (-1 : ℝ)) := (Real.rpow_add hε _ _).symm
        _ = 1 := by norm_num
    have hζ_t : HasDerivAt ζ (w τ) ((t - t_a) / s) := by rwa [htau_eq]
    have hx : HasDerivAt (fun u ↦ u + γ * ε ^ 2 * ζ ((u - t_a) / s))
        (1 + γ * ε ^ ((1 : ℝ) / 2) * w τ) t := by
      have hc := (hζ_t.comp t hinner).const_mul (γ * ε ^ 2)
      refine ((hasDerivAt_id t).add hc).congr_deriv ?_
      have he2 : (ε ^ 2 : ℝ) = ε ^ (2 : ℝ) := (Real.rpow_two ε).symm
      calc
        1 + γ * ε ^ 2 * (w τ * s⁻¹) = 1 + γ * (ε ^ (2 : ℝ) / s) * w τ := by
          rw [he2]; ring
        _ = 1 + γ * ε ^ ((1 : ℝ) / 2) * w τ := by rw [hpow1]
    have hw_t : HasDerivAt w a ((t - t_a) / s) := by rwa [htau_eq]
    have hv : HasDerivAt (fun u ↦ 1 + γ * ε ^ ((1 : ℝ) / 2) * w ((u - t_a) / s))
        (γ * (ε ^ ((1 : ℝ) / 2) / s) * a) t :=
      (((hw_t.comp t hinner).const_mul (γ * ε ^ ((1 : ℝ) / 2))).const_add 1).congr_deriv (by ring)
    refine ⟨hx, γ * (ε ^ ((1 : ℝ) / 2) / s) * a, hv, ?_⟩
    calc
      ε * m * (γ * (ε ^ ((1 : ℝ) / 2) / s) * a) =
          (ε * (ε ^ ((1 : ℝ) / 2) / s)) * (γ * m * a) := by ring
      _ = γ * m * a := by rw [hpow2, one_mul]
  · have hrpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ ε ^ ((1 : ℝ) / 2)) 0 :=
        Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2) (Or.inr (by norm_num))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ((hrpow.const_mul γ).mul_const (w τ)).const_add 1

/-- Under the scaling `s = ε^2` and `t = t_a + s * τ` with `x(u) = u + γ * ε^2 * ζ((u - t_a) / s)`,
`dx/du = 1 + γ * w(τ)` at `t`, while the acceleration `xpp` of `u ↦ 1 + γ * w((u - t_a) / s)` at
`t` satisfies `ε * m * xpp = ε⁻¹ * (γ * m * a) ≠ γ * m * a` whenever `0 < ε`, `ε ≠ 1`, and
`γ * m * a ≠ 0`. -/
theorem paperPrintedInnerTimescale_inertial_mismatch {ε γ m t_a τ a : ℝ} {ζ w : ℝ → ℝ}
    (hζ : HasDerivAt ζ (w τ) τ) (hw : HasDerivAt w a τ)
    (hε : 0 < ε) (hε1 : ε ≠ 1) (hma : γ * m * a ≠ 0) :
    let s := ε ^ 2
    let t := t_a + s * τ
    HasDerivAt (fun u ↦ u + γ * ε ^ 2 * ζ ((u - t_a) / s)) (1 + γ * w τ) t ∧
      ∃ xpp, HasDerivAt (fun u ↦ 1 + γ * w ((u - t_a) / s)) xpp t ∧
        ε * m * xpp = ε⁻¹ * (γ * m * a) ∧
        ε * m * xpp ≠ γ * m * a := by
  intro s t
  have hs_ne : s ≠ 0 := pow_ne_zero 2 hε.ne'
  have htau_eq : (t - t_a) / s = τ := by
    dsimp only [t]; rw [add_sub_cancel_left, mul_div_cancel_left₀ τ hs_ne]
  have hinner : HasDerivAt (fun u ↦ (u - t_a) / s) s⁻¹ t := by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - t_a) 1 t := (hasDerivAt_id t).sub_const t_a
    simpa only [one_div] using hsub.div_const s
  have hζ_t : HasDerivAt ζ (w τ) ((t - t_a) / s) := by rwa [htau_eq]
  have hx : HasDerivAt (fun u ↦ u + γ * ε ^ 2 * ζ ((u - t_a) / s)) (1 + γ * w τ) t := by
    refine ((hasDerivAt_id t).add ((hζ_t.comp t hinner).const_mul (γ * ε ^ 2))).congr_deriv ?_
    dsimp only [s]; field_simp [hε.ne']
  have hw_t : HasDerivAt w a ((t - t_a) / s) := by rwa [htau_eq]
  have hv : HasDerivAt (fun u ↦ 1 + γ * w ((u - t_a) / s)) (γ * a * s⁻¹) t :=
    (((hw_t.comp t hinner).const_mul γ).const_add 1).congr_deriv (by ring)
  have hscale : ε * m * (γ * a * s⁻¹) = ε⁻¹ * (γ * m * a) := by
    dsimp only [s]; field_simp [hε.ne']
  have hne : ε * m * (γ * a * s⁻¹) ≠ γ * m * a := by
    rw [hscale]
    intro heq
    have h1 : (ε⁻¹ - 1) * (γ * m * a) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hinv | hzero
    · exact hε1 (inv_eq_one.mp (sub_eq_zero.mp hinv))
    · exact hma hzero
  exact ⟨hx, γ * a * s⁻¹, hv, hscale, hne⟩

/-- Concrete benchmark discrepancy (`ε = 1 / 200`, `γ = 1`, `m = 1`, `t_a = 1 / 2`, `i = 5`,
`cMin = 1 / 20`, `cMax = 9 / 10`, `lam = 1 / 4`, `5` peloton rows, `pAttack = 18 / 5`)
instantiating `existsUnique_innerTransit_exit` and exhibiting at `τ = 0` that the `ε^2` inner
timescale yields `ε * m * xpp ≠ γ * m * a` alongside `0 < τ_d` and `0 < w τ_d`. -/
theorem paperPrintedInnerTimescale_benchmark_discrepancy :
    let cMin : ℝ := 1 / 20
    let cMax : ℝ := 9 / 10
    let lam : ℝ := 1 / 4
    let cDragAvg : ℝ := pelotonMeanDrag cMin cMax lam 5
    let pAttack : ℝ := 18 / 5
    let ε : ℝ := 1 / 200
    let γ : ℝ := 1
    let m : ℝ := 1
    let t_a : ℝ := 1 / 2
    let s : ℝ := ε ^ 2
    ∃ τ_d : ℝ, ∃ ζ w : ℝ → ℝ,
      0 < τ_d ∧
      IsInnerTransitSolution γ m pAttack cMin cMax cDragAvg lam ζ w (Set.Icc 0 τ_d) ∧
      ζ 0 = -((5 : ℝ) - 1) ∧
      w 0 = 0 ∧
      ζ τ_d = 0 ∧
      0 < w τ_d ∧
      ∃ a xpp : ℝ,
        HasDerivAt w a 0 ∧
        γ * m * a = pAttack - innerPelotonDrag cMin cMax cDragAvg lam (ζ 0) ∧
        HasDerivAt (fun u ↦ 1 + γ * w ((u - t_a) / s)) xpp t_a ∧
        ε * m * xpp ≠ γ * m * a := by
  intro cMin cMax lam cDragAvg pAttack ε γ m t_a s
  have hcAvg_pos : 0 < cDragAvg :=
    pelotonMeanDrag_pos (by norm_num) (by norm_num) lam (by norm_num)
  have hcAvg_gt : (1 / 4 : ℝ) < cDragAvg := by
    dsimp only [cDragAvg]
    rw [pelotonMeanDrag_def, pelotonAvg_def]
    have hsum_ge : riderDimDrag cMin cMax lam 1 + riderDimDrag cMin cMax lam 2 ≤
        ∑ j ∈ Finset.Icc 1 5, riderDimDrag cMin cMax lam j := by
      have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Icc 1 5 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact Finset.mem_Icc.mpr (by norm_num)
      have hpair : ∑ j ∈ ({1, 2} : Finset ℕ), riderDimDrag cMin cMax lam j =
          riderDimDrag cMin cMax lam 1 + riderDimDrag cMin cMax lam 2 :=
        Finset.sum_pair (by norm_num)
      rw [← hpair]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        (riderDimDrag_pos (by norm_num) (by norm_num) lam j).le
    have hr1 : riderDimDrag cMin cMax lam 1 = 9 / 10 := riderDimDrag_one cMin cMax lam
    have hr2 : (11 / 16 : ℝ) ≤ riderDimDrag cMin cMax lam 2 := by
      rw [riderDimDrag_eq_exp cMin cMax lam (by norm_num : 1 ≤ 2)]
      dsimp only [cMin, cMax, lam]
      have hexp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4) * ((2 : ℝ) - 1)) := by
        have heq : -(1 / 4 : ℝ) * ((2 : ℝ) - 1) = -(1 / 4 : ℝ) := by norm_num
        rw [heq]; linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      linarith
    have hcast : ((5 : ℕ) : ℝ)⁻¹ = 1 / 5 := by norm_num
    rw [hcast]
    linarith
  have hp_gt : cMax / cDragAvg < pAttack := by
    rw [div_lt_iff₀ hcAvg_pos]
    dsimp only [cMax, pAttack]
    linarith
  rcases existsUnique_innerTransit_exit (i := 5) (by norm_num)
      (γ := γ) (m := m) (pAttack := pAttack) (cMin := cMin) (cMax := cMax)
      (cDragAvg := cDragAvg) (lam := lam)
      (by norm_num) (by norm_num) (by norm_num) hcAvg_pos (by norm_num) hp_gt with
    ⟨τ_d, ζ, w, hτd_pos, hsol, hζ0, hw0, hζd, _, hw_τd_pos, _, _⟩
  rcases hsol 0 ⟨le_rfl, hτd_pos.le⟩ with ⟨hζ_d0, a, hw_d0, hode0⟩
  have hdrag0_lt : innerPelotonDrag cMin cMax cDragAvg lam (ζ 0) < cMax / cDragAvg := by
    rw [hζ0]
    exact (innerPelotonDrag_bounds_of_neg (by norm_num) hcAvg_pos (by norm_num) (by norm_num)).2
  have hma_pos : 0 < γ * m * a := by
    rw [hode0]; exact sub_pos.mpr (hdrag0_lt.trans hp_gt)
  rcases (paperPrintedInnerTimescale_inertial_mismatch (ε := ε) (t_a := t_a)
      hζ_d0 hw_d0 (by norm_num) (by norm_num) hma_pos.ne').2 with ⟨xpp, hv, _, hne⟩
  rw [mul_zero, add_zero] at hv
  exact ⟨τ_d, ζ, w, hτd_pos, hsol, hζ0, hw0, hζd, hw_τd_pos, a, xpp, hw_d0, hode0, hv, hne⟩

end Papers.arxiv_2507_02992
