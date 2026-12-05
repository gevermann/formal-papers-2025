module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Apte, Eunou Lee, Kunal Marwaha, Ojas
   Parekh, James Sud, "Improved Algorithms for Quantum MaxCut via Partially Entangled
   Matchings", arXiv:2504.15276, https://arxiv.org/abs/2504.15276. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Numerical Optimization Lemma for the EPR Approximation Ratio

This module proves Lemma 4 (`lemma:epr_numerical_inequality`, Appendix B) of `arXiv:2504.15276`:
for `φ = (1 + √5) / 2`, the worst-case edge approximation ratio of Algorithm 1 over `x ∈ [0, 1]`
equals `φ / 2 = (1 + √5) / 4 > 0.809`.

## Main definitions

* `eprEdgeEnergy`: the single-edge lower bound `T(θ, x)` from Eq. (10).
* `eprRatioFun`: the EPR edge ratio function from Lemma 4 (`eq:epr_min_problem`).

## Main results

* `epr_ratio_at_zero`: `eprRatioFun 0 = Real.goldenRatio / 2`.
* `epr_ratio_ge_half_goldenRatio`: `Real.goldenRatio / 2 ≤ eprRatioFun x` for all `x ∈ [0, 1]`.
* `lemma_epr_numerical_inequality`: `IsLeast (eprRatioFun '' Set.Icc 0 1) (Real.goldenRatio / 2)`.
* `half_goldenRatio_gt`: `(0.809 : ℝ) < Real.goldenRatio / 2`.
-/

public section

open Real Set

namespace Papers.arxiv_2504_15276

/-- Single-edge EPR energy lower bound `T(θ, x)` from Eq. (10) (`eq:epr_fm_algo_energy`). -/
@[expose] noncomputable def eprEdgeEnergy (θ x : ℝ) : ℝ :=
  (1 / 2) * (1 + Real.exp (-2 * θ * (1 - x)) +
    2 * Real.sqrt (1 - Real.exp (-2 * θ * x)) * Real.exp (-θ * (1 - x)))

/-- Explicit exponential formula for `eprEdgeEnergy`. -/
theorem eprEdgeEnergy_eq_exp (θ x : ℝ) :
    eprEdgeEnergy θ x =
      (1 / 2) * (1 + Real.exp (-2 * θ * (1 - x)) +
        2 * Real.sqrt (1 - Real.exp (-2 * θ * x)) * Real.exp (-θ * (1 - x))) := rfl

/-- The EPR approximation ratio objective function on `x ∈ [0, 1]` from Lemma 4
(`eq:epr_min_problem`). -/
noncomputable def eprRatioFun (x : ℝ) : ℝ :=
  (1 / (2 * (1 + x))) *
    (1 + Real.goldenRatio ^ (-(1 - x)) +
      2 * Real.sqrt (1 - Real.goldenRatio ^ (-x)) * Real.goldenRatio ^ (-(1 / 2 : ℝ) * (1 - x)))

/-- At `θ = (ln φ) / 2`, `eprEdgeEnergy θ x / (1 + x) = eprRatioFun x`. -/
theorem eprEdgeEnergy_div_eq_eprRatioFun (x : ℝ) :
    eprEdgeEnergy (Real.log Real.goldenRatio / 2) x / (1 + x) = eprRatioFun x := by
  have hc : 0 < Real.goldenRatio := Real.goldenRatio_pos
  unfold eprEdgeEnergy eprRatioFun
  have h1 : Real.exp (-2 * (Real.log Real.goldenRatio / 2) * (1 - x)) =
      Real.goldenRatio ^ (-(1 - x)) := by
    rw [Real.rpow_def_of_pos hc]; congr 1; ring
  have h2 : Real.exp (-2 * (Real.log Real.goldenRatio / 2) * x) =
      Real.goldenRatio ^ (-x) := by
    rw [Real.rpow_def_of_pos hc]; congr 1; ring
  have h3 : Real.exp (-(Real.log Real.goldenRatio / 2) * (1 - x)) =
      Real.goldenRatio ^ (-(1 / 2 : ℝ) * (1 - x)) := by
    rw [Real.rpow_def_of_pos hc]; congr 1; ring
  rw [h1, h2, h3]
  generalize Real.goldenRatio = c
  simp only [one_div, mul_inv]
  ring

/-- `φ > 1.6` and `φ < 1.62`. -/
private theorem goldenRatio_bounds :
    (1.6 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < 1.62 := by
  have hlo : (2.2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < 2.24 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [Real.goldenRatio]
  constructor <;> linarith

/-- `φ^3 = 2 φ + 1`. -/
private theorem goldenRatio_cube : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
  have h := Real.goldenRatio_sq
  calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
    _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [h]
    _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
    _ = 2 * Real.goldenRatio + 1 := by linarith

/-- `0 < ln φ < 1/2`. -/
private theorem log_goldenRatio_bounds :
    0 < Real.log Real.goldenRatio ∧ Real.log Real.goldenRatio < 1 / 2 := by
  obtain ⟨hlo, hhi⟩ := goldenRatio_bounds
  have hpos : 0 < Real.log Real.goldenRatio := Real.log_pos (by linarith)
  have hsq : Real.goldenRatio ^ 2 < Real.exp 1 := by
    rw [Real.goldenRatio_sq]
    linarith [Real.exp_one_gt_d9]
  have hlog : Real.log (Real.goldenRatio ^ 2) < 1 := by
    calc Real.log (Real.goldenRatio ^ 2) < Real.log (Real.exp 1) :=
          Real.log_lt_log (by positivity) hsq
      _ = 1 := Real.log_exp 1
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact ⟨hpos, by linarith⟩

/-- A differentiable function on `[a, b]` with monotone derivative on `(a, b)` attains its maximum
at one of the endpoints `a` or `b`. -/
private theorem le_max_endpoints_of_monotoneOn_deriv {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : MonotoneOn f' (Ioo a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ max (f a) (f b) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · exact le_max_left _ _
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · exact le_max_right _ _
  have hcont1 : ContinuousOn f (Icc a x) := hcont.mono (Icc_subset_Icc_right hx.2)
  have hcont2 : ContinuousOn f (Icc x b) := hcont.mono (Icc_subset_Icc_left hx.1)
  have hd1 : ∀ y ∈ Ioo a x, HasDerivAt f (f' y) y := fun y hy =>
    hderiv y ⟨hy.1, hy.2.trans hxb⟩
  have hd2 : ∀ y ∈ Ioo x b, HasDerivAt f (f' y) y := fun y hy =>
    hderiv y ⟨hax.trans hy.1, hy.2⟩
  obtain ⟨ξ₁, hξ₁, hslope1⟩ := exists_hasDerivAt_eq_slope f f' hax hcont1 hd1
  obtain ⟨ξ₂, hξ₂, hslope2⟩ := exists_hasDerivAt_eq_slope f f' hxb hcont2 hd2
  have hle : f' ξ₁ ≤ f' ξ₂ :=
    hmono ⟨hξ₁.1, hξ₁.2.trans hxb⟩ ⟨hax.trans hξ₂.1, hξ₂.2⟩ (hξ₁.2.trans hξ₂.1).le
  rw [hslope1, hslope2] at hle
  have hxa : 0 < x - a := sub_pos.mpr hax
  have hbx : 0 < b - x := sub_pos.mpr hxb
  rw [div_le_div_iff₀ hxa hbx] at hle
  have h1 : f a ≤ max (f a) (f b) := le_max_left _ _
  have h2 : f b ≤ max (f a) (f b) := le_max_right _ _
  nlinarith

/-- Auxiliary function `f(x)` from Appendix B (`main.tex` line 705). -/
private noncomputable def auxF (x : ℝ) : ℝ :=
  let c := Real.goldenRatio
  let L := Real.log c
  c ^ 2 * (x + c) ^ 2 - 4 * c * x - 4 + (c ^ 2)⁻¹ * Real.exp (2 * L * x) -
    2 * Real.exp (L * x) * (x + c)

/-- First derivative `f'(x)`. -/
private noncomputable def auxF' (x : ℝ) : ℝ :=
  let c := Real.goldenRatio
  let L := Real.log c
  2 * c ^ 2 * (x + c) - 4 * c + 2 * L * (c ^ 2)⁻¹ * Real.exp (2 * L * x) -
    2 * Real.exp (L * x) * (L * (x + c) + 1)

/-- Second derivative `f''(x)` (`main.tex` line 711). -/
private noncomputable def auxF'' (x : ℝ) : ℝ :=
  let c := Real.goldenRatio
  let L := Real.log c
  2 * c ^ 2 + 4 * L ^ 2 * (c ^ 2)⁻¹ * Real.exp (2 * L * x) -
    2 * L * Real.exp (L * x) * (L * (x + c) + 2)

/-- Substituted function `g(z)` (`main.tex` line 715) satisfying `g(c^x) = f''(x)`. -/
private noncomputable def auxG (z : ℝ) : ℝ :=
  let c := Real.goldenRatio
  let L := Real.log c
  2 * c ^ 2 + 4 * L ^ 2 * (c ^ 2)⁻¹ * z ^ 2 - 2 * L * z * (c * L + Real.log z + 2)

/-- First derivative `g'(z)` (`main.tex` line 722). -/
private noncomputable def auxG' (z : ℝ) : ℝ :=
  let c := Real.goldenRatio
  let L := Real.log c
  8 * L ^ 2 * (c ^ 2)⁻¹ * z - 2 * L * (c * L + Real.log z + 3)

/-- Second derivative `g''(z)` (`main.tex` line 726). -/
private noncomputable def auxG'' (z : ℝ) : ℝ :=
  let c := Real.goldenRatio
  let L := Real.log c
  8 * L ^ 2 * (c ^ 2)⁻¹ - 2 * L / z

private theorem hasDerivAt_auxF (x : ℝ) : HasDerivAt auxF (auxF' x) x := by
  unfold auxF auxF'
  dsimp only
  generalize Real.goldenRatio = c
  set L := Real.log c
  have h1 : HasDerivAt (fun t => c ^ 2 * (t + c) ^ 2) (2 * c ^ 2 * (x + c)) x := by
    have h := (((hasDerivAt_id' x).add_const c).pow 2).const_mul (c ^ 2)
    convert h using 1; ring
  have h2 : HasDerivAt (fun t => 4 * c * t) (4 * c) x := by
    have h := (hasDerivAt_id' x).const_mul (4 * c)
    convert h using 1; ring
  have h3 : HasDerivAt (fun t => (c ^ 2)⁻¹ * Real.exp (2 * L * t))
      (2 * L * (c ^ 2)⁻¹ * Real.exp (2 * L * x)) x := by
    have h := (((hasDerivAt_id' x).const_mul (2 * L)).exp).const_mul (c ^ 2)⁻¹
    convert h using 1; ring
  have h4 : HasDerivAt (fun t => 2 * Real.exp (L * t) * (t + c))
      (2 * Real.exp (L * x) * (L * (x + c) + 1)) x := by
    have he := (((hasDerivAt_id' x).const_mul L).exp).const_mul (2 : ℝ)
    have hp := (hasDerivAt_id' x).add_const c
    convert he.mul hp using 1; ring
  exact (((h1.sub h2).sub_const 4).add h3).sub h4

private theorem hasDerivAt_auxF' (x : ℝ) : HasDerivAt auxF' (auxF'' x) x := by
  unfold auxF' auxF''
  dsimp only
  generalize Real.goldenRatio = c
  set L := Real.log c
  have h1 : HasDerivAt (fun t => 2 * c ^ 2 * (t + c)) (2 * c ^ 2) x := by
    have h := ((hasDerivAt_id' x).add_const c).const_mul (2 * c ^ 2)
    convert h using 1; ring
  have h2 : HasDerivAt (fun t => 2 * L * (c ^ 2)⁻¹ * Real.exp (2 * L * t))
      (4 * L ^ 2 * (c ^ 2)⁻¹ * Real.exp (2 * L * x)) x := by
    have h := (((hasDerivAt_id' x).const_mul (2 * L)).exp).const_mul (2 * L * (c ^ 2)⁻¹)
    convert h using 1; ring
  have h3 : HasDerivAt (fun t => 2 * Real.exp (L * t) * (L * (t + c) + 1))
      (2 * L * Real.exp (L * x) * (L * (x + c) + 2)) x := by
    have he := (((hasDerivAt_id' x).const_mul L).exp).const_mul (2 : ℝ)
    have hp : HasDerivAt (fun t => L * (t + c) + 1) L x := by
      have h := (((hasDerivAt_id' x).add_const c).const_mul L).add_const 1
      convert h using 1; ring
    convert he.mul hp using 1; ring
  exact ((h1.sub_const (4 * c)).add h2).sub h3

private theorem hasDerivAt_auxG {z : ℝ} (hz : z ≠ 0) : HasDerivAt auxG (auxG' z) z := by
  unfold auxG auxG'
  dsimp only
  generalize Real.goldenRatio = c
  set L := Real.log c
  have h1 : HasDerivAt (fun t => 4 * L ^ 2 * (c ^ 2)⁻¹ * t ^ 2)
      (8 * L ^ 2 * (c ^ 2)⁻¹ * z) z := by
    have h := ((hasDerivAt_id' z).pow 2).const_mul (4 * L ^ 2 * (c ^ 2)⁻¹)
    convert h using 1; ring
  have h2 : HasDerivAt (fun t => 2 * L * t * (c * L + Real.log t + 2))
      (2 * L * (c * L + Real.log z + 3)) z := by
    have hl : HasDerivAt (fun t => 2 * L * t) (2 * L) z := by
      have h := (hasDerivAt_id' z).const_mul (2 * L)
      convert h using 1; ring
    have hr : HasDerivAt (fun t => c * L + Real.log t + 2) z⁻¹ z :=
      ((hasDerivAt_log hz).const_add (c * L)).add_const 2
    convert hl.mul hr using 1
    field_simp [hz]
    ring
  exact (h1.const_add (2 * c ^ 2)).sub h2

private theorem hasDerivAt_auxG' {z : ℝ} (hz : z ≠ 0) : HasDerivAt auxG' (auxG'' z) z := by
  unfold auxG' auxG''
  dsimp only
  generalize Real.goldenRatio = c
  set L := Real.log c
  have h1 : HasDerivAt (fun t => 8 * L ^ 2 * (c ^ 2)⁻¹ * t)
      (8 * L ^ 2 * (c ^ 2)⁻¹) z := by
    have h := (hasDerivAt_id' z).const_mul (8 * L ^ 2 * (c ^ 2)⁻¹)
    convert h using 1; ring
  have h2 : HasDerivAt (fun t => 2 * L * (c * L + Real.log t + 3)) (2 * L / z) z := by
    have hr : HasDerivAt (fun t => c * L + Real.log t + 3) z⁻¹ z :=
      ((hasDerivAt_log hz).const_add (c * L)).add_const 3
    convert hr.const_mul (2 * L) using 1
    ring
  exact h1.sub h2

private theorem auxG''_monotoneOn : MonotoneOn auxG'' (Ioi (0 : ℝ)) := by
  intro x hx y hy hxy
  unfold auxG''
  dsimp only
  have hL : 0 < Real.log Real.goldenRatio := log_goldenRatio_bounds.1
  have hdiv : 2 * Real.log Real.goldenRatio / y ≤ 2 * Real.log Real.goldenRatio / x :=
    div_le_div_of_nonneg_left (by positivity) hx hxy
  linarith

private theorem auxG'_one_neg : auxG' 1 < 0 := by
  unfold auxG'
  dsimp only
  have hc_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  obtain ⟨hclo, hchi⟩ := goldenRatio_bounds
  obtain ⟨hLpos, hLhi⟩ := log_goldenRatio_bounds
  generalize Real.goldenRatio = c at hc_pos hclo hchi hLpos hLhi ⊢
  set L := Real.log c
  rw [Real.log_one, add_zero]
  have hcsq : (2 : ℝ) < c ^ 2 := by nlinarith
  have h1 : 8 * L ^ 2 * (c ^ 2)⁻¹ * 1 < 2 * L := by
    have hmul : 8 * L ^ 2 < 2 * L * c ^ 2 := by nlinarith
    calc 8 * L ^ 2 * (c ^ 2)⁻¹ * 1 = 8 * L ^ 2 / c ^ 2 := by ring
      _ < 2 * L := (div_lt_iff₀ (by positivity)).mpr hmul
  nlinarith

private theorem auxG'_goldenRatio_neg : auxG' Real.goldenRatio < 0 := by
  unfold auxG'
  dsimp only
  have hc_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  obtain ⟨hclo, hchi⟩ := goldenRatio_bounds
  obtain ⟨hLpos, hLhi⟩ := log_goldenRatio_bounds
  generalize Real.goldenRatio = c at hc_pos hclo hchi hLpos hLhi ⊢
  set L := Real.log c
  have hinv : (c ^ 2)⁻¹ * c = c⁻¹ := by field_simp [hc_pos.ne']
  rw [mul_assoc, hinv]
  have h1 : 8 * L ^ 2 * c⁻¹ < 3 * L := by
    have hmul : 8 * L ^ 2 < 3 * L * c := by nlinarith
    calc 8 * L ^ 2 * c⁻¹ = 8 * L ^ 2 / c := by ring
      _ < 3 * L := (div_lt_iff₀ hc_pos).mpr hmul
  nlinarith

private theorem auxG_goldenRatio_pos : 0 < auxG Real.goldenRatio := by
  unfold auxG
  dsimp only
  have hc_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  obtain ⟨hclo, hchi⟩ := goldenRatio_bounds
  obtain ⟨hLpos, hLhi⟩ := log_goldenRatio_bounds
  generalize Real.goldenRatio = c at hc_pos hsq hclo hchi hLpos hLhi ⊢
  set L := Real.log c
  have hinv : (c ^ 2)⁻¹ * c ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have halg : 2 * c ^ 2 + 4 * L ^ 2 * (c ^ 2)⁻¹ * c ^ 2 - 2 * L * c * (c * L + L + 2) =
      2 * (c - L) ^ 2 - 4 * c * L ^ 2 := by
    rw [mul_assoc (4 * L ^ 2), hinv, mul_one]
    linear_combination -2 * L ^ 2 * hsq
  rw [halg]
  nlinarith

private theorem auxG_nonneg {z : ℝ} (hz : z ∈ Icc (1 : ℝ) Real.goldenRatio) : 0 ≤ auxG z := by
  obtain ⟨hclo, _⟩ := goldenRatio_bounds
  have h1c : (1 : ℝ) < Real.goldenRatio := by linarith
  have hG'_cont : ContinuousOn auxG' (Icc 1 Real.goldenRatio) := fun y hy =>
    (hasDerivAt_auxG' (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hG'_neg : ∀ y ∈ Icc (1 : ℝ) Real.goldenRatio, auxG' y ≤ 0 := fun y hy => by
    have hle := le_max_endpoints_of_monotoneOn_deriv h1c hG'_cont
      (fun t ht => hasDerivAt_auxG' (by linarith [ht.1]))
      (auxG''_monotoneOn.mono fun t ht => show (0 : ℝ) < t by linarith [ht.1]) hy
    exact hle.trans (max_le auxG'_one_neg.le auxG'_goldenRatio_neg.le)
  have hanti : AntitoneOn auxG (Icc 1 Real.goldenRatio) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y hy => (hasDerivAt_auxG (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        exact (hasDerivAt_auxG (by linarith [hy.1])).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [interior_Icc] at hy
        rw [(hasDerivAt_auxG (by linarith [hy.1])).deriv]
        exact hG'_neg y ⟨hy.1.le, hy.2.le⟩)
  exact auxG_goldenRatio_pos.le.trans (hanti hz ⟨h1c.le, le_rfl⟩ hz.2)

private theorem auxF''_eq_auxG (x : ℝ) :
    auxF'' x = auxG (Real.exp (Real.log Real.goldenRatio * x)) := by
  unfold auxF'' auxG
  dsimp only
  rw [Real.log_exp]
  have h2 : Real.exp (2 * Real.log Real.goldenRatio * x) =
      Real.exp (Real.log Real.goldenRatio * x) ^ 2 := by
    rw [show 2 * Real.log Real.goldenRatio * x = (2 : ℕ) * (Real.log Real.goldenRatio * x) by ring,
      Real.exp_nat_mul]
  rw [h2]
  generalize Real.goldenRatio = c
  generalize Real.exp (Real.log c * x) = e
  ring

private theorem auxF_zero : auxF 0 = 0 := by
  unfold auxF
  dsimp only
  have hc_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  generalize Real.goldenRatio = c at hc_pos hsq ⊢
  simp only [mul_zero, Real.exp_zero, zero_add, mul_one, sub_zero]
  field_simp [hc_pos.ne']
  linear_combination (c ^ 4 + c ^ 3 + 2 * c ^ 2 + c - 1) * hsq

private theorem auxF_one : auxF 1 = 0 := by
  unfold auxF
  dsimp only
  have hc_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  generalize Real.goldenRatio = c at hc_pos hsq ⊢
  have hexp1 : Real.exp (Real.log c * 1) = c := by rw [mul_one, Real.exp_log hc_pos]
  have hexp2 : Real.exp (2 * Real.log c * 1) = c ^ 2 := by
    rw [show 2 * Real.log c * 1 = (2 : ℕ) * Real.log c by ring, Real.exp_nat_mul,
      Real.exp_log hc_pos]
  have hinv : (c ^ 2)⁻¹ * c ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  rw [hexp1, hexp2, hinv]
  linear_combination (c ^ 2 + 3 * c + 3) * hsq

private theorem auxF_nonpos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : auxF x ≤ 0 := by
  have hLpos : 0 < Real.log Real.goldenRatio := log_goldenRatio_bounds.1
  have hF''_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ auxF'' t := fun t ht => by
    rw [auxF''_eq_auxG]
    refine auxG_nonneg ⟨?_, ?_⟩
    · exact Real.one_le_exp (mul_nonneg hLpos.le ht.1)
    · calc Real.exp (Real.log Real.goldenRatio * t)
          ≤ Real.exp (Real.log Real.goldenRatio * 1) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hLpos.le)
        _ = Real.goldenRatio := by rw [mul_one, Real.exp_log Real.goldenRatio_pos]
  have hmono : MonotoneOn auxF' (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ => (hasDerivAt_auxF' t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_auxF' t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hasDerivAt_auxF' t).deriv]
        exact hF''_nonneg t ⟨ht.1.le, ht.2.le⟩)
  have hle := le_max_endpoints_of_monotoneOn_deriv (by norm_num : (0 : ℝ) < 1)
    (fun t _ => (hasDerivAt_auxF t).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_auxF t)
    (hmono.mono Ioo_subset_Icc_self) hx
  rw [auxF_zero, auxF_one, max_self] at hle
  exact hle

/-- At `x = 0`, `eprRatioFun 0 = φ / 2`. -/
theorem epr_ratio_at_zero : eprRatioFun 0 = Real.goldenRatio / 2 := by
  unfold eprRatioFun
  have hc : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  generalize Real.goldenRatio = c at hc hsq ⊢
  simp only [add_zero, sub_zero, neg_zero, Real.rpow_zero, sub_self, Real.sqrt_zero, mul_zero,
    zero_mul, Real.rpow_neg_one]
  field_simp [hc.ne']
  linarith

/-- For all `x ∈ [0, 1]`, `φ / 2 ≤ eprRatioFun x` (Appendix B of `arXiv:2504.15276`). -/
theorem epr_ratio_ge_half_goldenRatio {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Real.goldenRatio / 2 ≤ eprRatioFun x := by
  have hc_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hc_gt1 : 1 < Real.goldenRatio := by linarith [goldenRatio_bounds.1]
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hcube : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := goldenRatio_cube
  have hLpos : 0 < Real.log Real.goldenRatio := log_goldenRatio_bounds.1
  have hf := auxF_nonpos hx
  unfold auxF at hf
  dsimp only at hf
  unfold eprRatioFun
  generalize Real.goldenRatio = c at hc_pos hc_gt1 hsq hcube hLpos hf ⊢
  set L := Real.log c
  set cx : ℝ := Real.exp (L * x)
  have hcx_ge1 : 1 ≤ cx := Real.one_le_exp (mul_nonneg hLpos.le hx.1)
  have hcx_pos : 0 < cx := by linarith
  have hexp2 : Real.exp (2 * L * x) = cx ^ 2 := by
    rw [show 2 * L * x = (2 : ℕ) * (L * x) by ring, Real.exp_nat_mul]
  rw [hexp2] at hf
  have hstep1 : (c * (x + c) - cx / c) ^ 2 ≤ 4 * c * x + 4 := by
    have hEq : (c * (x + c) - cx / c) ^ 2 =
        c ^ 2 * (x + c) ^ 2 + (c ^ 2)⁻¹ * cx ^ 2 - 2 * cx * (x + c) := by
      field_simp [hc_pos.ne']; ring
    linarith
  have hcx1_pos : 0 < c * x + 1 := by nlinarith [hx.1]
  have hstep2 : c * (x + c) - cx / c ≤ 2 * Real.sqrt (c * x + 1) := by
    have hsq_rhs : (2 * Real.sqrt (c * x + 1)) ^ 2 = 4 * c * x + 4 := by
      rw [mul_pow, Real.sq_sqrt hcx1_pos.le]; ring
    nlinarith [Real.sqrt_nonneg (c * x + 1)]
  have hstep3 : c * (Real.sqrt (c * x + 1) - 1) ^ 2 ≤ cx - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hstep2 hc_pos.le
    have h1 : c * (c * (x + c) - cx / c) = c ^ 2 * x + c ^ 3 - cx := by
      field_simp [hc_pos.ne']
    have h2 : c * (Real.sqrt (c * x + 1) - 1) ^ 2 =
        c ^ 2 * x + 2 * c - 2 * c * Real.sqrt (c * x + 1) := by
      have hs : Real.sqrt (c * x + 1) ^ 2 = c * x + 1 := Real.sq_sqrt hcx1_pos.le
      linear_combination c * hs
    linarith
  have hstep4 : Real.sqrt c * (Real.sqrt (c * x + 1) - 1) ≤ Real.sqrt (cx - 1) := by
    have hge1 : 1 ≤ Real.sqrt (c * x + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (c * x + 1) := Real.sqrt_le_sqrt (by nlinarith [hx.1])
    have hlhs_nonneg : 0 ≤ Real.sqrt c * (Real.sqrt (c * x + 1) - 1) :=
      mul_nonneg (Real.sqrt_nonneg c) (sub_nonneg.mpr hge1)
    rw [← Real.sqrt_sq hlhs_nonneg]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_pow, Real.sq_sqrt hc_pos.le]
    exact hstep3
  have hstep5 : c ^ 2 * x + c ≤ (Real.sqrt c + Real.sqrt (cx - 1)) ^ 2 := by
    have hprod : Real.sqrt c * Real.sqrt (c * x + 1) = Real.sqrt (c ^ 2 * x + c) := by
      rw [← Real.sqrt_mul hc_pos.le]; congr 1; ring
    have hle : Real.sqrt (c ^ 2 * x + c) ≤ Real.sqrt c + Real.sqrt (cx - 1) := by linarith
    have hsq1 : Real.sqrt (c ^ 2 * x + c) ^ 2 = c ^ 2 * x + c :=
      Real.sq_sqrt (by nlinarith [hx.1])
    nlinarith [Real.sqrt_nonneg (c ^ 2 * x + c)]
  have hstep6 : c ^ 2 * (1 + x) ≤ c + cx + 2 * Real.sqrt (c * (cx - 1)) := by
    have hexp : (Real.sqrt c + Real.sqrt (cx - 1)) ^ 2 =
        c + (cx - 1) + 2 * Real.sqrt (c * (cx - 1)) := by
      rw [add_sq, Real.sq_sqrt hc_pos.le, Real.sq_sqrt (by linarith),
        mul_assoc, ← Real.sqrt_mul hc_pos.le]
      ring
    nlinarith
  have h1px : 0 < 1 + x := by linarith [hx.1]
  have hrpow1 : c ^ (-(1 - x)) = cx / c := by
    rw [Real.rpow_def_of_pos hc_pos, show L * -(1 - x) = L * x - L by ring,
      Real.exp_sub, Real.exp_log hc_pos]
  have hrpow2 : Real.sqrt (1 - c ^ (-x)) * c ^ (-(1 / 2 : ℝ) * (1 - x)) =
      Real.sqrt (c * (cx - 1)) / c := by
    have hnx : c ^ (-x) = cx⁻¹ := by
      rw [Real.rpow_def_of_pos hc_pos, show L * -x = -(L * x) by ring, Real.exp_neg]
    have hrpow_half : c ^ (-(1 / 2 : ℝ) * (1 - x)) = Real.sqrt (cx / c) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hc_pos,
        Real.rpow_def_of_pos (div_pos hcx_pos hc_pos), Real.log_div hcx_pos.ne' hc_pos.ne',
        Real.log_exp]
      congr 1; ring
    rw [hnx, hrpow_half, ← Real.sqrt_mul (by
      have : cx⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hcx_ge1; linarith)]
    have hinner : (1 - cx⁻¹) * (cx / c) = (c * (cx - 1)) / c ^ 2 := by
      field_simp [hcx_pos.ne', hc_pos.ne']
    rw [hinner, Real.sqrt_div (by nlinarith), Real.sqrt_sq hc_pos.le]
  rw [hrpow1, mul_assoc (2 : ℝ), hrpow2]
  rw [show c / 2 = (c * (1 + x)) / (2 * (1 + x)) by field_simp [h1px.ne'],
    show 1 / (2 * (1 + x)) * (1 + cx / c + 2 * (Real.sqrt (c * (cx - 1)) / c)) =
      (1 + cx / c + 2 * (Real.sqrt (c * (cx - 1)) / c)) / (2 * (1 + x)) by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hdiv := div_le_div_of_nonneg_right hstep6 hc_pos.le
  have hlhs_eq : c ^ 2 * (1 + x) / c = c * (1 + x) := by field_simp [hc_pos.ne']
  have hrhs_eq : (c + cx + 2 * Real.sqrt (c * (cx - 1))) / c =
      1 + cx / c + 2 * (Real.sqrt (c * (cx - 1)) / c) := by field_simp [hc_pos.ne']
  linarith

/-- **Lemma 4 (`lemma:epr_numerical_inequality`)**: the minimum of `eprRatioFun` over `[0, 1]` is
`φ / 2 = (1 + √5) / 4`. -/
theorem lemma_epr_numerical_inequality :
    IsLeast (eprRatioFun '' Icc (0 : ℝ) 1) (Real.goldenRatio / 2) := by
  refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩, epr_ratio_at_zero⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact epr_ratio_ge_half_goldenRatio hx

/-- Corollary form of Lemma 4 in terms of `sInf`. -/
theorem sInf_eprRatioFun_eq_half_goldenRatio :
    sInf (eprRatioFun '' Icc (0 : ℝ) 1) = Real.goldenRatio / 2 :=
  lemma_epr_numerical_inequality.csInf_eq

/-- Numerical lower bound `0.809 < φ / 2` (`main.tex` Theorem 1). -/
theorem half_goldenRatio_gt : (0.809 : ℝ) < Real.goldenRatio / 2 := by
  have h5 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.goldenRatio]
  linarith

end Papers.arxiv_2504_15276
