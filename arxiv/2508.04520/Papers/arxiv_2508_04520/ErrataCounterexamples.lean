module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Papers.arxiv_2508_04520.Coefficients
public import Papers.arxiv_2508_04520.OuterPhase
public import Papers.arxiv_2508_04520.OscillatoryContour
public import Papers.arxiv_2508_04520.OscillatoryTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2508.04520`

Formalizes zero-`sorry`, standard-Lean-axiom counterexamples to source discrepancies in
`Jacobi-polynomials-leading-term.tex` (`arXiv:2508.04520v1`):

1. Remark 1 (`\label{Remf}`, line 484): the claimed bound `f(z) - f(z_+) ≥ δ` on `Γ_1 ∪ Γ_3`
   fails near `θ = η`, where `f(z) - f(z_+) = δ^2 < δ` since `0 < δ ≤ 1/2`.
2. Lemma 9 (`\label{Le:g2}`, lines 1368–1392): the lower bounds `|z - cos γ| ≥ 1 ± cos γ` fail on
   `Γ_{∓1}^+` (requiring `1 ± cos γ - ε`), and strict `< 1` fails at the endpoints `α = 0` or
   `β = 0`.
3. Section 4 (`\label{APP:A}`, lines 1723 and 1751): the displayed formula for `a_1(e^γ)` omits
   `e^γ` on `(α - β)`, and the displayed formula for `b_4(e^γ)` omits the factor `2` in the
   denominator.
4. Theorems 1–2 (`\label{Th:C1}`, `\label{Th:C2}`, lines 245–246 and 275): the claim that
   `S_p` and `T_p` have the same degree fails at `p = 2` for parameter pairs `(-1 < β ≤ α ≤ 0)`.
5. Theorem 2 (`\label{Th:C2}`, `\label{Eq:PnC2}`, line 264): the displayed `+ sin(Nγ + κ)` sign
   fails (e.g., at `α = β = 0`, `γ = π / 4`, `p = 2`), because
   `Re(z e^{iθ}) = Re(z) cos θ - Im(z) sin θ`.
-/

public section

noncomputable section

open Complex Filter Metric Polynomial Set
open scoped Topology

namespace Papers.arxiv_2508_04520

/-! ### 1. Remark 1 (`\label{Remf}`, line 484) -/

/-- For any `γ > 0`, the boundary parameter `η = arg (outerSteepestZ γ (outerDelta γ) - cosh γ)`
lies in `(0, π)`, solves `w(cosh γ + sinh γ * exp (I * η)) = δ`, and gives
`Re (f(z(η)) - f(z_+)) = δ^2 < δ`. -/
theorem remark1_eta_boundary_value {γ : ℝ} (hγ : 0 < γ) :
    let η : ℝ := Complex.arg (outerSteepestZ γ (outerDelta γ) - (Real.cosh γ : ℂ))
    η ∈ Set.Ioo 0 Real.pi ∧
      outerCircleZ γ η = outerSteepestZ γ (outerDelta γ) ∧
      outerW γ (outerCircleZ γ η) = (outerDelta γ : ℂ) ∧
      (outerPhase γ (outerCircleZ γ η) - outerPhase γ (Real.exp γ)).re = outerDelta γ ^ 2 ∧
      outerDelta γ ^ 2 < outerDelta γ := by
  have hδ_pos : 0 < outerDelta γ := outerDelta_pos hγ
  have hδ_le : outerDelta γ ≤ 1 / 2 := outerDelta_le_half γ
  have hδ2 : outerDelta γ ^ 2 < 2 * γ :=
    sq_lt_two_mul_of_mem_Icc_outerDelta hγ ⟨by linarith, le_rfl⟩
  let w : ℂ := outerSteepestZ γ (outerDelta γ) - (Real.cosh γ : ℂ)
  let η : ℝ := Complex.arg w
  have hw_im : 0 < w.im := by
    simpa [w, Complex.sub_im, Complex.ofReal_im] using im_outerSteepestZ_pos hδ_pos hδ2
  have hη_mem : η ∈ Set.Ioo 0 Real.pi := by
    refine ⟨?_, Complex.arg_lt_pi_iff.mpr (Or.inr hw_im.ne')⟩
    exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw_im.le) fun h0 ↦
      hw_im.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
  have hnorm : ‖w‖ = Real.sinh γ := norm_outerSteepestZ_sub_cosh hγ hδ2
  have hcircle : outerCircleZ γ η = outerSteepestZ γ (outerDelta γ) := by
    have hpol := Complex.norm_mul_exp_arg_mul_I w
    rw [outerCircleZ_def, ← hnorm, mul_comm Complex.I (η : ℂ)]
    change (Real.cosh γ : ℂ) + (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = _
    rw [hpol]; dsimp [w]; ring
  have hw_eq : outerW γ (outerCircleZ γ η) = (outerDelta γ : ℂ) := by
    rw [hcircle]; exact outerW_outerSteepestZ hγ hδ2
  have hre : (outerPhase γ (outerCircleZ γ η) - outerPhase γ (Real.exp γ)).re =
      outerDelta γ ^ 2 := by
    rw [hcircle, outerPhase_outerSteepestZ_sub_exp hγ hδ2]
    norm_cast
  have hsq_lt : outerDelta γ ^ 2 < outerDelta γ := by nlinarith
  exact ⟨hη_mem, hcircle, hw_eq, hre, hsq_lt⟩

/-- For every `γ > 0`, there exists `θ ∈ (η, π)` (strictly on `Γ_3 ⊆ Γ_1 ∪ Γ_3`, where `η` is the
Remark 1 boundary angle `w(cosh γ + sinh γ e^{iη}) = δ`) at which `Re (f(z(θ)) - f(z_+)) < δ`. -/
theorem remark1_literal_delta_counterexample_of_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ (η θ : ℝ), η ∈ Set.Ioo 0 Real.pi ∧
      outerW γ (outerCircleZ γ η) = (outerDelta γ : ℂ) ∧
      θ ∈ Set.Ioo η Real.pi ∧
      (outerPhase γ (outerCircleZ γ θ) - outerPhase γ (Real.exp γ)).re < outerDelta γ := by
  let η : ℝ := Complex.arg (outerSteepestZ γ (outerDelta γ) - (Real.cosh γ : ℂ))
  obtain ⟨hη_mem, _, hw_eq, hre_eq, hsq_lt⟩ := remark1_eta_boundary_value hγ
  let φ : ℝ → ℝ := fun θ ↦ γ - Real.log (Real.cosh γ + Real.sinh γ * Real.cos θ)
  have hs_pos : 0 < Real.sinh γ := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -γ < γ by linarith)]
  have hpos : ∀ θ : ℝ, 0 < Real.cosh γ + Real.sinh γ * Real.cos θ := fun θ ↦ by
    have hcs : Real.cosh γ - Real.sinh γ = Real.exp (-γ) := by rw [Real.cosh_eq, Real.sinh_eq]; ring
    nlinarith [hs_pos, Real.neg_one_le_cos θ, Real.exp_pos (-γ)]
  have hφ_cont : ContinuousAt φ η := by
    refine continuousAt_const.sub (ContinuousAt.log ?_ (hpos η).ne')
    exact continuousAt_const.add (continuousAt_const.mul Real.continuous_cos.continuousAt)
  have hφ_η : φ η < outerDelta γ := by
    have h1 := outerPhase_outerCircleZ_sub_exp hγ ⟨by linarith [hη_mem.1, Real.pi_pos], hη_mem.2⟩
    have h2 : (outerPhase γ (outerCircleZ γ η) - outerPhase γ (Real.exp γ)).re = φ η := by
      rw [h1]; rfl
    linarith [hre_eq, hsq_lt]
  have hev : ∀ᶠ θ in 𝓝 η, φ θ < outerDelta γ := hφ_cont.eventually_lt continuousAt_const hφ_η
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhds_iff.mp hev
  let θ : ℝ := min ((η + Real.pi) / 2) (η + δ' / 2)
  have hθ_gt : η < θ := lt_min (by linarith [hη_mem.2]) (by linarith)
  have hθ_lt : θ < Real.pi := lt_of_le_of_lt (min_le_left _ _) (by linarith [hη_mem.2])
  have hθ_dist : dist θ η < δ' := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ_gt)]
    exact lt_of_le_of_lt (sub_le_sub_right (min_le_right _ _) _) (by linarith)
  have hθ_mem : θ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨by linarith [hη_mem.1, hθ_gt], hθ_lt⟩
  have hφ_θ : φ θ = (outerPhase γ (outerCircleZ γ θ) - outerPhase γ (Real.exp γ)).re := by
    rw [outerPhase_outerCircleZ_sub_exp hγ hθ_mem]; rfl
  refine ⟨η, θ, hη_mem, hw_eq, ⟨hθ_gt, hθ_lt⟩, ?_⟩
  rw [← hφ_θ]
  exact hball hθ_dist

/-- Counterexample refuting the literal inequality `Re (f(z) - f(z_+)) ≥ δ` on `Γ_1 ∪ Γ_3` in
Remark 1 (`\label{Remf}`, line 484). -/
theorem remark1_literal_delta_counterexample :
    ∃ (γ η θ : ℝ), 0 < γ ∧ η ∈ Set.Ioo 0 Real.pi ∧
      outerW γ (outerCircleZ γ η) = (outerDelta γ : ℂ) ∧
      θ ∈ Set.Ioo η Real.pi ∧
      ¬ (outerDelta γ ≤ (outerPhase γ (outerCircleZ γ θ) - outerPhase γ (Real.exp γ)).re) := by
  obtain ⟨η, θ, hη, hw, hθ, hlt⟩ := remark1_literal_delta_counterexample_of_pos (γ := 1 / 10)
    (by norm_num)
  exact ⟨1 / 10, η, θ, by norm_num, hη, hw, hθ, not_le.mpr hlt⟩

/-! ### 2. Lemma 9 (`\label{Le:g2}`, lines 1368–1392) -/

/-- Counterexample on `Γ_{-1}^+` showing `|z - cos γ| ≥ 1 + cos γ` in Lemma 9 (`\label{Le:g2}`)
fails for `γ = π / 2` and `0 < ε < oscEpsBound (π / 2)`. -/
theorem lemma9_minusOne_sub_cos_counterexample {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < oscEpsBound (Real.pi / 2)) :
    ∃ θ ∈ Set.Ioo 0 Real.pi,
      ¬ (1 + Real.cos (Real.pi / 2) ≤
        ‖oscMinusOneArcParam ε θ - Real.cos (Real.pi / 2)‖) := by
  obtain ⟨θ, hθ, hlt⟩ := exists_norm_oscMinusOneArcParam_sub_cos_lt hε0 hε
  exact ⟨θ, hθ, not_le.mpr hlt⟩

/-- Counterexample on `Γ_1^+` showing `|z - cos γ| ≥ 1 - cos γ` in Lemma 9 (`\label{Le:g2}`)
fails for `γ = π / 2` and `0 < ε < oscEpsBound (π / 2)`. -/
theorem lemma9_plusOne_sub_cos_counterexample {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < oscEpsBound (Real.pi / 2)) :
    ∃ θ ∈ Set.Ioo 0 Real.pi,
      ¬ (1 - Real.cos (Real.pi / 2) ≤
        ‖oscPlusOneArcParam ε θ - Real.cos (Real.pi / 2)‖) := by
  obtain ⟨θ, hθ, hlt⟩ := exists_norm_oscPlusOneArcParam_sub_cos_lt hε0 hε
  exact ⟨θ, hθ, not_le.mpr hlt⟩

/-- Counterexample at the permitted endpoints `α = 0` and `β = 0` (`-1 < β ≤ α ≤ 0`) showing that
the strict inequalities `|z - 1|^α < 1` and `|z + 1|^β < 1` in Lemma 9 (`\label{Le:g2}`) fail on
`Γ_{-1}^+`, `Γ_1^+`, and `Γ_o^+`. -/
theorem lemma9_strict_lt_one_counterexample_at_zero (γ ε θ : ℝ) :
    ¬ (‖oscMinusOneArcParam ε θ - 1‖ ^ (0 : ℝ) < 1) ∧
      ¬ (‖oscPlusOneArcParam ε θ + 1‖ ^ (0 : ℝ) < 1) ∧
      ¬ (‖oscOuterArcParam γ θ - 1‖ ^ (0 : ℝ) < 1) ∧
      ¬ (‖oscOuterArcParam γ θ + 1‖ ^ (0 : ℝ) < 1) := by
  simp [Real.rpow_zero]

/-! ### 3. Section 4 (`\label{APP:A}`, lines 1723 and 1751) -/

/-- Counterexample to the literal formula for `a_1(e^γ)` in Section 4 (line 1723), which omits a
factor of `e^γ` on `(α - β)`. -/
theorem coeffAReal_one_literal_omits_exp_counterexample :
    coeffAReal 0 (-1 / 2) 1 (Real.exp 1) ≠
      ((2 - 0 - (-1 / 2)) * (Real.exp 1) ^ 2 - (0 - (-1 / 2))) /
        ((Real.exp 1) ^ 2 - 1) := by
  have he1 : Real.exp 1 ≠ 1 := (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  have hem1 : Real.exp 1 ≠ -1 := by linarith [Real.exp_pos 1]
  have hden : (Real.exp 1) ^ 2 - 1 ≠ 0 := by
    have hgt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith
  rw [coeffAReal_one 0 (-1 / 2) he1 hem1]
  intro h
  have hnum := (div_left_inj₀ hden).mp h
  have h' : Real.exp 1 = 1 := by linarith
  exact he1 h'

/-- Counterexample to the literal formula for `b_4(e^γ)` in Section 4 (line 1751), which omits
the factor `2` in the denominator. -/
theorem coeffBReal_four_literal_omits_two_counterexample {γ : ℝ} (hγ : 0 < γ) :
    coeffBReal 4 (Real.exp γ) ≠
      (Real.exp γ) ^ 4 * (7 * (Real.exp γ) ^ 2 + 1) / ((Real.exp γ) ^ 2 - 1) ^ 3 := by
  have hegt : 1 < Real.exp γ := Real.one_lt_exp_iff.mpr hγ
  have he1 : Real.exp γ ≠ 1 := hegt.ne'
  have hem1 : Real.exp γ ≠ -1 := by linarith
  have hden_pos : 0 < (Real.exp γ) ^ 2 - 1 := by nlinarith
  have hden : ((Real.exp γ) ^ 2 - 1) ^ 3 ≠ 0 := (pow_pos hden_pos 3).ne'
  rw [coeffBReal_four he1 hem1]
  intro h
  have h2 : (Real.exp γ) ^ 4 * (7 * (Real.exp γ) ^ 2 + 1) / (2 * ((Real.exp γ) ^ 2 - 1) ^ 3) =
      2 * ((Real.exp γ) ^ 4 * (7 * (Real.exp γ) ^ 2 + 1) / (2 * ((Real.exp γ) ^ 2 - 1) ^ 3)) := by
    calc (Real.exp γ) ^ 4 * (7 * (Real.exp γ) ^ 2 + 1) / (2 * ((Real.exp γ) ^ 2 - 1) ^ 3)
        = (Real.exp γ) ^ 4 * (7 * (Real.exp γ) ^ 2 + 1) / ((Real.exp γ) ^ 2 - 1) ^ 3 := h
      _ = 2 * ((Real.exp γ) ^ 4 * (7 * (Real.exp γ) ^ 2 + 1) /
          (2 * ((Real.exp γ) ^ 2 - 1) ^ 3)) := by field_simp [hden]
  have hpos : 0 < (Real.exp γ) ^ 4 * (7 * (Real.exp γ) ^ 2 + 1) /
      (2 * ((Real.exp γ) ^ 2 - 1) ^ 3) :=
    div_pos (mul_pos (pow_pos (Real.exp_pos γ) 4) (by positivity))
      (mul_pos two_pos (pow_pos hden_pos 3))
  linarith

/-! ### 4. Polynomial Degree-Equivalence Claim in Theorems 1–2 (lines 245–246, 275) -/

private lemma coeff_four_asymptoticNumPoly_two_eq (α β : ℝ) :
    let N := asymptoticNumPoly α β 2
    N.coeff 4 =
      (5 * (N.eval 4 + N.eval (-4)) - 12 * (N.eval 3 + N.eval (-3)) +
        7 * (N.eval 2 + N.eval (-2))) / 840 := by
  intro N
  have hdeg : N.natDegree < 5 := Nat.lt_succ_of_le (natDegree_asymptoticNumPoly_le α β 2)
  have hev (x : ℝ) : N.eval x =
      N.coeff 0 + N.coeff 1 * x + N.coeff 2 * x ^ 2 +
        N.coeff 3 * x ^ 3 + N.coeff 4 * x ^ 4 := by
    rw [eval_eq_sum_range' hdeg]
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one]
    ring
  rw [hev 4, hev (-4), hev 3, hev (-3), hev 2, hev (-2)]
  ring

private lemma eval_asymptoticNumPoly_two_eq (α β : ℝ) {x : ℝ}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    (asymptoticNumPoly α β 2).eval x = (x ^ 2 - 1) ^ 2 * asymptoticCoeffReal α β 2 x := by
  have hx12 : (x ^ 2 - 1) ^ 2 ≠ 0 := by
    have : x ^ 2 - 1 ≠ 0 := by
      rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hx1) (by grind)
    exact pow_ne_zero 2 this
  have hrat := asymptoticCoeffReal_eq_num_div_den α β 2 hx0 hx1 hx2
  rw [asymptoticDenPoly_def, eval_pow, eval_sub, eval_pow, eval_X, eval_one] at hrat
  exact (mul_div_cancel₀ _ hx12).symm.trans (congrArg _ hrat.symm)

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_ascPochhammer_eval :
    ∀ n : ℕ, Continuous (fun x : ℝ ↦ (ascPochhammer ℝ n).eval x)
  | 0 => by simp only [ascPochhammer_zero, eval_one]; exact continuous_const
  | n + 1 => by
      simp only [ascPochhammer_succ_eval]
      exact (continuous_ascPochhammer_eval n).mul (continuous_id.add continuous_const)

private lemma continuous_coeffAReal_diag (k : ℕ) (t : ℝ) :
    Continuous (fun s : ℝ ↦ coeffAReal (s / 2) (s / 2) k t) := by
  simp only [coeffAReal_def]
  refine continuous_sum_finset _ fun i _ ↦ continuous_sum_finset _ fun j _ ↦ ?_
  have hp (n : ℕ) : Continuous (fun s : ℝ ↦ (ascPochhammer ℝ n).eval (-s / 2)) :=
    (continuous_ascPochhammer_eval n).comp (continuous_id.neg.div_const 2)
  simpa [neg_div] using
    (((continuous_const.mul (hp i)).mul (hp j)).mul continuous_const).div_const _

private lemma continuous_lauwerierPolyReal_coeff_diag (t : ℝ) :
    ∀ m r : ℕ, Continuous (fun s : ℝ ↦ (lauwerierPolyReal (s / 2) (s / 2) t m).coeff r)
  | 0, _ => by simp only [lauwerierPolyReal_zero, coeff_one]; exact continuous_const
  | m + 1, 0 => by simpa [coeff_lauwerierPolyReal_zero] using continuous_coeffAReal_diag (m + 1) t
  | m + 1, r + 1 => by
      simp only [coeff_lauwerierPolyReal_succ]
      refine (continuous_const.mul (continuous_sum_finset _ fun k _ ↦ ?_)).neg
      exact continuous_const.mul (continuous_lauwerierPolyReal_coeff_diag t (m + 1 - k) r)

private lemma continuous_asymptoticCoeffReal_two_diag (t : ℝ) :
    Continuous (fun s : ℝ ↦ asymptoticCoeffReal (s / 2) (s / 2) 2 t) := by
  simp only [asymptoticCoeffReal_def]
  refine continuous_const.mul (continuous_sum_finset _ fun r _ ↦ ?_)
  exact ((continuous_lauwerierPolyReal_coeff_diag t 4 r).mul continuous_const).mul continuous_const

private lemma continuous_coeff_four_asymptoticNumPoly_two_diag :
    Continuous (fun s : ℝ ↦ (asymptoticNumPoly (s / 2) (s / 2) 2).coeff 4) := by
  have heq : (fun s : ℝ ↦ (asymptoticNumPoly (s / 2) (s / 2) 2).coeff 4) = fun s : ℝ ↦
      (5 * (225 * asymptoticCoeffReal (s / 2) (s / 2) 2 4 +
          225 * asymptoticCoeffReal (s / 2) (s / 2) 2 (-4)) -
        12 * (64 * asymptoticCoeffReal (s / 2) (s / 2) 2 3 +
          64 * asymptoticCoeffReal (s / 2) (s / 2) 2 (-3)) +
        7 * (9 * asymptoticCoeffReal (s / 2) (s / 2) 2 2 +
          9 * asymptoticCoeffReal (s / 2) (s / 2) 2 (-2))) / 840 := by
    ext s; rw [coeff_four_asymptoticNumPoly_two_eq]
    simp (discharger := norm_num) only [eval_asymptoticNumPoly_two_eq]; norm_num
  rw [heq]; have hc := continuous_asymptoticCoeffReal_two_diag
  exact (((continuous_const.mul ((continuous_const.mul (hc 4)).add
    (continuous_const.mul (hc (-4))))).sub (continuous_const.mul
    ((continuous_const.mul (hc 3)).add (continuous_const.mul (hc (-3)))))).add
    (continuous_const.mul ((continuous_const.mul (hc 2)).add
    (continuous_const.mul (hc (-2)))))).div_const 840

private lemma asymptoticCoeffReal_two_expand (α β t : ℝ) :
    asymptoticCoeffReal α β 2 t = ((t ^ 2 - 1) / t ^ 2) ^ 2 *
      ((lauwerierPolyReal α β t 4).coeff 0 * (3 / 4) +
        (lauwerierPolyReal α β t 4).coeff 1 * ((t ^ 2 - 1) / t ^ 2) * (15 / 8) +
        (lauwerierPolyReal α β t 4).coeff 2 * ((t ^ 2 - 1) / t ^ 2) ^ 2 * (105 / 16) +
        (lauwerierPolyReal α β t 4).coeff 3 * ((t ^ 2 - 1) / t ^ 2) ^ 3 * (945 / 32) +
        (lauwerierPolyReal α β t 4).coeff 4 * ((t ^ 2 - 1) / t ^ 2) ^ 4 * (10395 / 64)) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hg1 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hg2 : Real.Gamma (5 / 2 : ℝ) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg1]; ring
  have hg3 : Real.Gamma (7 / 2 : ℝ) = 15 / 8 * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg2]; ring
  have hg4 : Real.Gamma (9 / 2 : ℝ) = 105 / 16 * Real.sqrt Real.pi := by
    rw [show (9 / 2 : ℝ) = 7 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg3]; ring
  have hg5 : Real.Gamma (11 / 2 : ℝ) = 945 / 32 * Real.sqrt Real.pi := by
    rw [show (11 / 2 : ℝ) = 9 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg4]; ring
  have hg6 : Real.Gamma (13 / 2 : ℝ) = 10395 / 64 * Real.sqrt Real.pi := by
    rw [show (13 / 2 : ℝ) = 11 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg5]; ring
  rw [asymptoticCoeffReal_def]
  simp only [Nat.reduceMul, Nat.cast_ofNat, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one,
    show (2 : ℝ) + 0 + 1 / 2 = 5 / 2 by norm_num, show (2 : ℝ) + 1 + 1 / 2 = 7 / 2 by norm_num,
    show (2 : ℝ) + 2 + 1 / 2 = 9 / 2 by norm_num, show (2 : ℝ) + 3 + 1 / 2 = 11 / 2 by norm_num,
    show (2 : ℝ) + 4 + 1 / 2 = 13 / 2 by norm_num, hg2, hg3, hg4, hg5, hg6]
  field_simp [hpi]

private lemma coeff_lauwerierPolyReal_4_coeffs (α β t : ℝ) :
    (lauwerierPolyReal α β t 4).coeff 0 = coeffAReal α β 4 t ∧
      (lauwerierPolyReal α β t 4).coeff 1 =
        -(coeffBReal 3 t * coeffAReal α β 3 t + coeffBReal 4 t * coeffAReal α β 2 t +
          coeffBReal 5 t * coeffAReal α β 1 t + coeffBReal 6 t) ∧
      (lauwerierPolyReal α β t 4).coeff 2 =
        1 / 2 * (coeffBReal 3 t * (coeffBReal 3 t * coeffAReal α β 2 t +
          coeffBReal 4 t * coeffAReal α β 1 t + coeffBReal 5 t) +
          coeffBReal 4 t * (coeffBReal 3 t * coeffAReal α β 1 t + coeffBReal 4 t) +
          coeffBReal 5 t * coeffBReal 3 t) ∧
      (lauwerierPolyReal α β t 4).coeff 3 =
        -1 / 6 * (coeffBReal 3 t * (coeffBReal 3 t * (coeffBReal 3 t * coeffAReal α β 1 t +
          coeffBReal 4 t) + coeffBReal 4 t * coeffBReal 3 t) +
          coeffBReal 4 t * coeffBReal 3 t ^ 2) ∧
      (lauwerierPolyReal α β t 4).coeff 4 = coeffBReal 3 t ^ 4 / 24 := by
  have h11 : (lauwerierPolyReal α β t 1).coeff 1 = -coeffBReal 3 t := by
    rw [coeff_lauwerierPolyReal_succ α β t 0 0]; simp
  have h21 : (lauwerierPolyReal α β t 2).coeff 1 =
      -(coeffBReal 3 t * coeffAReal α β 1 t + coeffBReal 4 t) := by
    rw [coeff_lauwerierPolyReal_succ α β t 1 0, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by decide)]
    simp only [Nat.reduceAdd, Nat.reduceSub, coeff_lauwerierPolyReal_zero, coeffAReal_zero]; ring
  have h31 : (lauwerierPolyReal α β t 3).coeff 1 =
      -(coeffBReal 3 t * coeffAReal α β 2 t + coeffBReal 4 t * coeffAReal α β 1 t +
        coeffBReal 5 t) := by
    rw [coeff_lauwerierPolyReal_succ α β t 2 0, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, coeff_lauwerierPolyReal_zero, coeffAReal_zero]; norm_num; ring
  have h01 : (lauwerierPolyReal α β t 0).coeff 1 = 0 := by simp [coeff_one]
  have h02 : (lauwerierPolyReal α β t 0).coeff 2 = 0 := by simp [coeff_one]
  have h03 : (lauwerierPolyReal α β t 0).coeff 3 = 0 := by simp [coeff_one]
  have h12 : (lauwerierPolyReal α β t 1).coeff 2 = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_lauwerierPolyReal_le α β t 1).trans_lt (by decide))
  have h13 : (lauwerierPolyReal α β t 1).coeff 3 = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_lauwerierPolyReal_le α β t 1).trans_lt (by decide))
  have h23 : (lauwerierPolyReal α β t 2).coeff 3 = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_lauwerierPolyReal_le α β t 2).trans_lt (by decide))
  have h22 : (lauwerierPolyReal α β t 2).coeff 2 = coeffBReal 3 t ^ 2 / 2 := by
    rw [coeff_lauwerierPolyReal_succ α β t 1 1, show Finset.Icc 1 2 = {1, 2} from rfl,
      Finset.sum_pair (by decide)]
    simp only [Nat.reduceAdd, Nat.reduceSub, h11, h01]; ring
  have h32 : (lauwerierPolyReal α β t 3).coeff 2 =
      1 / 2 * (coeffBReal 3 t * (coeffBReal 3 t * coeffAReal α β 1 t + coeffBReal 4 t) +
        coeffBReal 4 t * coeffBReal 3 t) := by
    rw [coeff_lauwerierPolyReal_succ α β t 2 1, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, h21, h11, h01, mul_zero, add_zero]; norm_num; ring
  have h33 : (lauwerierPolyReal α β t 3).coeff 3 = -coeffBReal 3 t ^ 3 / 6 := by
    rw [coeff_lauwerierPolyReal_succ α β t 2 2, show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, h22, h12, h02, mul_zero, add_zero]; norm_num; ring
  refine ⟨coeff_lauwerierPolyReal_zero α β t 4, ?_, ?_, ?_, ?_⟩
  · rw [coeff_lauwerierPolyReal_succ α β t 3 0, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, coeff_lauwerierPolyReal_zero, coeffAReal_zero]; norm_num; ring
  · rw [coeff_lauwerierPolyReal_succ α β t 3 1, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, h31, h21, h11, h01, mul_zero, add_zero]; norm_num; ring
  · rw [coeff_lauwerierPolyReal_succ α β t 3 2, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, h32, h22, h12, h02, mul_zero, add_zero]; norm_num; ring
  · rw [coeff_lauwerierPolyReal_succ α β t 3 3, show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd,
      Nat.reduceSub, h33, h23, h13, h03, mul_zero, add_zero]; norm_num; ring

private lemma coeff_four_asymptoticNumPoly_two_zero :
    (asymptoticNumPoly 0 0 2).coeff 4 = 1 / 128 := by
  rw [coeff_four_asymptoticNumPoly_two_eq]
  simp (discharger := norm_num) only [eval_asymptoticNumPoly_two_eq,
    asymptoticCoeffReal_two_expand, (coeff_lauwerierPolyReal_4_coeffs 0 0 _).1,
    (coeff_lauwerierPolyReal_4_coeffs 0 0 _).2.1, (coeff_lauwerierPolyReal_4_coeffs 0 0 _).2.2.1,
    (coeff_lauwerierPolyReal_4_coeffs 0 0 _).2.2.2.1,
    (coeff_lauwerierPolyReal_4_coeffs 0 0 _).2.2.2.2]
  simp only [coeffAReal_def, coeffBReal_def, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, ascPochhammer_zero, ascPochhammer_one, ascPochhammer_succ_eval,
    eval_one, eval_X]
  norm_num

private lemma coeff_four_asymptoticNumPoly_two_neg_tenth :
    (asymptoticNumPoly (-1 / 10) (-1 / 10) 2).coeff 4 = -191 / 80000 := by
  rw [coeff_four_asymptoticNumPoly_two_eq]
  simp (discharger := norm_num) only [eval_asymptoticNumPoly_two_eq,
    asymptoticCoeffReal_two_expand, (coeff_lauwerierPolyReal_4_coeffs (-1 / 10) (-1 / 10) _).1,
    (coeff_lauwerierPolyReal_4_coeffs (-1 / 10) (-1 / 10) _).2.1,
    (coeff_lauwerierPolyReal_4_coeffs (-1 / 10) (-1 / 10) _).2.2.1,
    (coeff_lauwerierPolyReal_4_coeffs (-1 / 10) (-1 / 10) _).2.2.2.1,
    (coeff_lauwerierPolyReal_4_coeffs (-1 / 10) (-1 / 10) _).2.2.2.2]
  simp only [coeffAReal_def, coeffBReal_def, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, ascPochhammer_zero, ascPochhammer_one, ascPochhammer_succ_eval,
    eval_one, eval_X]
  norm_num

/-- Counterexample refuting the degree-equivalence claim in Theorems 1–2 (`\label{Th:C1}`,
`\label{Th:C2}`, lines 245–246 and 275): at `p = 2`, there exist admissible parameters
`-1 < β ≤ α ≤ 0` for which `deg S_2 < deg T_2 = 4`. -/
theorem exists_natDegree_asymptoticNumPoly_two_lt :
    ∃ (α β : ℝ), -1 < β ∧ β ≤ α ∧ α ≤ 0 ∧
      (asymptoticNumPoly α β 2).natDegree < (asymptoticDenPoly 2).natDegree := by
  let P : ℝ → ℝ := fun s ↦ (asymptoticNumPoly (s / 2) (s / 2) 2).coeff 4
  have hcont : ContinuousOn P (Set.Icc (-1 / 5 : ℝ) 0) :=
    continuous_coeff_four_asymptoticNumPoly_two_diag.continuousOn
  have hP0 : (0 : ℝ) ∈ Set.Icc (P (-1 / 5)) (P 0) := ⟨by
    dsimp [P]; rw [show (-1 / 5 : ℝ) / 2 = -1 / 10 by norm_num,
      coeff_four_asymptoticNumPoly_two_neg_tenth]; norm_num, by
    dsimp [P]; rw [zero_div, coeff_four_asymptoticNumPoly_two_zero]; norm_num⟩
  obtain ⟨s, hs, hPs⟩ := intermediate_value_Icc (by norm_num : (-1 / 5 : ℝ) ≤ 0) hcont hP0
  refine ⟨s / 2, s / 2, by linarith [hs.1], le_rfl, by linarith [hs.2], ?_⟩
  rw [natDegree_asymptoticDenPoly, show 2 * 2 = 4 from rfl]
  refine lt_of_le_of_ne (natDegree_asymptoticNumPoly_le (s / 2) (s / 2) 2) fun heq ↦ ?_
  exact (natDegree_asymptoticNumPoly_eq_iff (s / 2) (s / 2) (by decide : 1 ≤ 2)).mp
    (by rw [natDegree_asymptoticDenPoly]; exact heq) hPs

/-! ### 5. Theorem 2 (`\label{Th:C2}`, `\label{Eq:PnC2}`, line 264) -/

private lemma asymptoticCoeff_zero_zero_one_exp_pi_div_four :
    asymptoticCoeff 0 0 1 (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) =
      (-1 / 4 : ℂ) - (1 / 8 : ℂ) * Complex.I := by
  set t : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  have ht2 : t ^ 2 = Complex.I := by
    dsimp [t]
    rw [← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
        (Real.pi : ℂ) / 2 * Complex.I
        by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hI_ne_one : Complex.I ≠ (1 : ℂ) := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  have ht1 : t ≠ 1 := fun h ↦ by
    have := congrArg (· ^ 2) h
    rw [ht2, one_pow] at this
    exact hI_ne_one this
  have htm1 : t ≠ -1 := fun h ↦ by
    have := congrArg (· ^ 2) h
    rw [ht2, neg_one_sq] at this
    exact hI_ne_one this
  rw [asymptoticCoeff_one_zero_zero ht0 ht1 htm1, ht2]
  have hden : (8 : ℂ) * (Complex.I - 1) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    intro h0
    exact hI_ne_one (sub_eq_zero.mp h0)
  rw [div_eq_iff hden]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma sin_oscPhase_eight_mul_add_one :
    ∀ k : ℕ, Real.sin (oscN (8 * k + 1) 0 0 * (Real.pi / 4) + oscKappa 0) =
      Real.sin (Real.pi / 8)
  | 0 => by
      rw [oscN_def, oscKappa_def]
      congr 1; norm_num; ring
  | k + 1 => by
      have ih := sin_oscPhase_eight_mul_add_one k
      have h_step : oscN (8 * (k + 1) + 1) 0 0 * (Real.pi / 4) + oscKappa 0 =
          (oscN (8 * k + 1) 0 0 * (Real.pi / 4) + oscKappa 0) + 2 * Real.pi := by
        simp only [oscN_def, oscKappa_def]
        push_cast; ring
      rw [h_step, Real.sin_add, Real.sin_two_pi, Real.cos_two_pi, mul_one, mul_zero, add_zero]
      exact ih

/-- Counterexample refuting the literal `+ sin` sign in Eq. `\eqref{Eq:PnC2}` (`\label{Th:C2}`,
line 264) at `α = β = 0`, `γ = π / 4`, `p = 2`:
(1) `Im(A_1(e^{iπ/4})) = -1 / 8 ≠ 0`;
(2) at `n = 1`, the `+ sin` formula with `oscError 1 0 0 (π / 4) 2` fails;
(3) there exists `n ≥ 1` (`n ≡ 1 (mod 8)`) for which NO error term `err` satisfying
`|err| ≤ oscCHat n 0 0 (π / 4) 2 / n ^ 2` can make the literal `+ sin` formula hold. -/
theorem theorem2_plus_sin_counterexample :
    let t := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
    (asymptoticCoeff 0 0 1 t).im = -1 / 8 ∧
      (Polynomial.jacobiPoly ℝ 0 0 1).eval (Real.cos (Real.pi / 4)) ≠
        1 / (Real.sin (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) *
            Real.cos (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) *
            Real.sqrt ((1 : ℝ) * Real.pi)) *
          (Real.cos (oscN 1 0 0 * (Real.pi / 4) + oscKappa 0) *
              (∑ j ∈ Finset.range 2, (asymptoticCoeff 0 0 j t).re / (1 : ℝ) ^ j) +
            Real.sin (oscN 1 0 0 * (Real.pi / 4) + oscKappa 0) *
              (∑ j ∈ Finset.range 2, (asymptoticCoeff 0 0 j t).im / (1 : ℝ) ^ j) +
            oscError 1 0 0 (Real.pi / 4) 2) ∧
      ∃ n : ℕ, 1 ≤ n ∧ ∀ err : ℝ,
        (Polynomial.jacobiPoly ℝ 0 0 n).eval (Real.cos (Real.pi / 4)) =
          1 / (Real.sin (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) *
              Real.cos (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) *
              Real.sqrt ((n : ℝ) * Real.pi)) *
            (Real.cos (oscN n 0 0 * (Real.pi / 4) + oscKappa 0) *
                (∑ j ∈ Finset.range 2, (asymptoticCoeff 0 0 j t).re / (n : ℝ) ^ j) +
              Real.sin (oscN n 0 0 * (Real.pi / 4) + oscKappa 0) *
                (∑ j ∈ Finset.range 2, (asymptoticCoeff 0 0 j t).im / (n : ℝ) ^ j) +
              err) →
        oscCHat n 0 0 (Real.pi / 4) 2 / (n : ℝ) ^ 2 < |err| := by
  intro t
  have him : (asymptoticCoeff 0 0 1 t).im = -1 / 8 := by
    rw [show t = Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) from rfl,
      asymptoticCoeff_zero_zero_one_exp_pi_div_four]
    simp
    norm_num
  have hsum_im (n : ℕ) (hn : 1 ≤ n) :
      (∑ j ∈ Finset.range 2, (asymptoticCoeff 0 0 j t).im / (n : ℝ) ^ j) = -1 / (8 * (n : ℝ)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, asymptoticCoeff_zero, Complex.one_im,
      zero_div, zero_add, pow_one, him]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hsin8 : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos8 : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpref_pos (n : ℕ) (hn : 1 ≤ n) :
      0 < 1 / (Real.sin (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) *
        Real.cos (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) * Real.sqrt ((n : ℝ) * Real.pi)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact one_div_pos.mpr (mul_pos (mul_pos (Real.rpow_pos_of_pos hsin8 _)
      (Real.rpow_pos_of_pos hcos8 _)) (Real.sqrt_pos.mpr (mul_pos hn_pos Real.pi_pos)))
  refine ⟨him, ?_, ?_⟩
  · intro heq
    obtain ⟨htrue, _⟩ := jacobiPoly_eval_cos_asymptotic (n := 1) (α := 0) (β := 0)
      (γ := Real.pi / 4) le_rfl (by norm_num) le_rfl le_rfl (by positivity)
      (by linarith [Real.pi_pos]) 2
    rw [show (Real.pi / 4) / 2 = Real.pi / 8 by ring] at htrue
    simp only [Nat.cast_one] at htrue
    have hdiff := htrue.symm.trans heq
    have hpref1 : 0 < 1 / (Real.sin (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) *
        Real.cos (Real.pi / 8) ^ ((0 : ℝ) + 1 / 2) * Real.sqrt (1 * Real.pi)) := by
      simpa only [Nat.cast_one] using hpref_pos 1 le_rfl
    have hcan := mul_left_cancel₀ hpref1.ne' hdiff
    have hsin_eq := sin_oscPhase_eight_mul_add_one 0
    simp only [Nat.mul_zero, zero_add] at hsin_eq
    have hsum1 : (∑ j ∈ Finset.range 2, (asymptoticCoeff 0 0 j t).im / (1 : ℝ) ^ j) =
        -1 / 8 := by
      simpa using hsum_im 1 le_rfl
    change _ = _ at hcan
    dsimp only [t] at hcan hsum1
    rw [hsum1, hsin_eq] at hcan
    have hre1 : (asymptoticCoeff 0 0 1 (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))).im =
        -1 / 8 := him
    have hsin_ne : Real.sin (Real.pi / 8) ≠ 0 := hsin8.ne'
    linarith
  · let C0 : ℝ := ‖asymptoticCoeff 0 0 2 t‖ +
      oscCPlus 0 0 (Real.pi / 4) 3 * Real.Gamma ((2 : ℝ) + 3 / 2)
    have hC0_nn : 0 ≤ C0 := add_nonneg (norm_nonneg _) (mul_nonneg
      (oscCPlus_nonneg (by positivity) (by linarith [Real.pi_pos]) (by norm_num) (by norm_num) 3)
      (Real.Gamma_pos_of_pos (by norm_num)).le)
    obtain ⟨k, hk⟩ := exists_nat_gt (8 * C0 / Real.sin (Real.pi / 8))
    refine ⟨8 * k + 1, by omega, fun err heq ↦ ?_⟩
    set n : ℕ := 8 * k + 1
    have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    obtain ⟨htrue, hbd⟩ := jacobiPoly_eval_cos_asymptotic (α := 0) (β := 0) (γ := Real.pi / 4)
      hn (by norm_num) le_rfl le_rfl (by positivity) (by linarith [Real.pi_pos]) 2
    rw [show (Real.pi / 4) / 2 = Real.pi / 8 by ring] at htrue
    have hdiff := htrue.symm.trans heq
    have hcan := mul_left_cancel₀ (hpref_pos n hn).ne' hdiff
    have hsin_eq := sin_oscPhase_eight_mul_add_one k
    dsimp only [t] at hcan
    rw [show (∑ j ∈ Finset.range 2,
        (asymptoticCoeff 0 0 j (Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)))).im /
          (n : ℝ) ^ j) = -1 / (8 * (n : ℝ)) from hsum_im n hn, hsin_eq] at hcan
    have herr_eq : err =
      oscError n 0 0 (Real.pi / 4) 2 + Real.sin (Real.pi / 8) / (4 * (n : ℝ)) := by
      have hsub : Real.sin (Real.pi / 8) * (-1 / (8 * (n : ℝ))) =
          -(Real.sin (Real.pi / 8) / (8 * (n : ℝ))) := by ring
      have hdiv : Real.sin (Real.pi / 8) / (4 * (n : ℝ)) =
          2 * (Real.sin (Real.pi / 8) / (8 * (n : ℝ))) := by ring
      rw [hsub] at hcan
      rw [hdiv]
      linarith
    have hC_le : oscCHat n 0 0 (Real.pi / 4) 2 ≤ C0 := by
      rw [oscCHat_def]
      refine add_le_add ?_ ?_
      · refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, mul_comm Complex.I ((oscN n 0 0 * (Real.pi / 4) + oscKappa 0 : ℝ) : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · exact div_le_self (mul_nonneg (oscCPlus_nonneg (by positivity) (by linarith [Real.pi_pos])
          (by norm_num) (by norm_num) 3) (Real.Gamma_pos_of_pos (by norm_num)).le)
          (by exact_mod_cast hn)
    have hn_gt : 8 * C0 / Real.sin (Real.pi / 8) < (n : ℝ) := by
      have hkn : (k : ℝ) ≤ (n : ℝ) := by dsimp [n]; push_cast; linarith
      exact hk.trans_le hkn
    have h2C0 : C0 / (n : ℝ) ^ 2 + C0 / (n : ℝ) ^ 2 < Real.sin (Real.pi / 8) / (4 * (n : ℝ)) := by
      rw [show C0 / (n : ℝ) ^ 2 + C0 / (n : ℝ) ^ 2 = 2 * C0 / (n : ℝ) ^ 2 by ring,
        div_lt_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
      have hmul : 8 * C0 < (n : ℝ) * Real.sin (Real.pi / 8) := (div_lt_iff₀ hsin8).mp hn_gt
      nlinarith
    have habs_sin : Real.sin (Real.pi / 8) / (4 * (n : ℝ)) ≤
        |err| + |oscError n 0 0 (Real.pi / 4) 2| := by
      have htri : |Real.sin (Real.pi / 8) / (4 * (n : ℝ))| =
          |err - oscError n 0 0 (Real.pi / 4) 2| := by congr 1; linarith
      rw [abs_of_pos (div_pos hsin8 (by positivity))] at htri
      linarith [htri, abs_sub err (oscError n 0 0 (Real.pi / 4) 2)]
    have hbd' : oscCHat n 0 0 (Real.pi / 4) 2 / (n : ℝ) ^ 2 ≤ C0 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hC_le (sq_nonneg _)
    linarith

end Papers.arxiv_2508_04520

end
end
