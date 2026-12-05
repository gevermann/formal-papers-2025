module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Thomas Le Corre, Adrien Séguret, Ana Bušić, "Mean Field Control of Thermostatically Controlled
Loads as Piecewise Deterministic Markov Processes", arXiv:2511.01500 (2025-11-03),
https://arxiv.org/abs/2511.01500. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2511_01500.StateSpace
public import Papers.arxiv_2511_01500.CostConjugate

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Formalization Notes Counterexamples for Mean-Field PDMP Control

This module formalizes compiling counterexamples on genuine carriers (under standard Lean axioms)
for the five mathematical discrepancies identified in compiled
`main.tex` (up to `\end{document}`):

1. **HJB jump sum index (`\eqref{e:PhiInt}`)**: `MeanFieldPDMP.erratum_phiInt_diag_vanishes`,
   `MeanFieldPDMP.erratum_phiInt_literal_sum_eq_zero`, and
   `MeanFieldPDMP.erratum_phiInt_boundary_jump_nonzero`.
2. **Double-counted baseline intensity in optimal feedback (`\eqref{e:alpha}`)**:
   `MeanFieldPDMP.erratum_alpha_double_count_suboptimal`.
3. **Swapped mode indices in lower-boundary ramp (`\eqref{e:alphaH}`)**:
   `MeanFieldPDMP.literalBoundaryIntensity`, `MeanFieldPDMP.repairedBoundaryIntensity`,
   `MeanFieldPDMP.repairedBoundaryControl`, `MeanFieldPDMP.repairedBoundaryControl_mem`, and
   `MeanFieldPDMP.erratum_alphaH_mode_swap_discontinuous`.
4. **Non-coercivity of coupling cost without strong convexity (`(A2)`)**:
   `MeanFieldPDMP.erratum_A2_noncoercive_unbounded_below`.
5. **Discontinuity at zero without `l 0 = 0` (`(A4)`)**:
   `MeanFieldPDMP.erratum_A4_nonzero_at_origin_breaks_conjugate_deriv`.

## Source correspondence

- `main.tex`, Section III: `(A2)` (L229), `(A4)`
  (L233–248), `\eqref{e:alpha}` (L292–297), and `\eqref{e:PhiInt}` (L300–309).
- `main.tex`, Section V: boundary-forcing jump
  intensity `\eqref{e:alphaH}` (L439–452).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_01500.MeanFieldPDMP

/-! ### 1. Erratum in HJB Integral Equation (`\eqref{e:PhiInt}`) -/

section ErratumPhiInt

/-- For any admissible baseline jump intensity `αHat ∈ admissibleControlSet I T`, every diagonal
entry `αHat p i i` vanishes identically. -/
theorem erratum_phiInt_diag_vanishes {I : Type*} [Fintype I] {T : ℝ}
    {αHat : ControlMap I T} (hαHat : αHat ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) :
    αHat p i i = 0 :=
  controlMap_diag hαHat p i

/-- Consequently, writing `\hat{\alpha}_i(\tau, i, \phi_{t,\theta}(i, \tau))` inside the sum over
`j ≠ i` in `\eqref{e:PhiInt}` causes the entire baseline jump-coupling sum to vanish. -/
theorem erratum_phiInt_literal_sum_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {T : ℝ}
    {αHat : ControlMap I T} (hαHat : αHat ∈ admissibleControlSet I T)
    (p : Set.Icc (0 : ℝ) T × ℝ) (i : I) (φ : I → ℝ) :
    ∑ j ∈ Finset.univ.erase i, αHat p i i * (φ i - φ j) = 0 := by
  simp [erratum_phiInt_diag_vanishes hαHat p i]

/-- For a two-mode water heater (`I = Fin 2`, where `0 = OFF` and `1 = ON`) with the lower
boundary intensity `αHat (t, 50) 0 1 = 12` from `\eqref{e:alphaH}` and distinct mode values
`φ 0 ≠ φ 1`, the true transition sum `∑ j ≠ 0, αHat (t, 50) 0 j * (φ 0 - φ j)` equals
`12 * (φ 0 - φ 1)` and is nonzero. -/
theorem erratum_phiInt_boundary_jump_nonzero {T : ℝ}
    {αHat : ControlMap (Fin 2) T} (t : Set.Icc (0 : ℝ) T)
    (hbdry : αHat (t, 50) 0 1 = 12) {φ : Fin 2 → ℝ} (hφ : φ 0 ≠ φ 1) :
    (∑ j ∈ Finset.univ.erase (0 : Fin 2), αHat (t, 50) 0 j * (φ 0 - φ j)) =
      12 * (φ 0 - φ 1) ∧
    (∑ j ∈ Finset.univ.erase (0 : Fin 2), αHat (t, 50) 0 j * (φ 0 - φ j)) ≠ 0 := by
  have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [herase, Finset.sum_singleton, hbdry]
  exact ⟨rfl, mul_ne_zero (by norm_num) (sub_ne_zero.mpr hφ)⟩

end ErratumPhiInt

/-! ### 2. Erratum in Optimal Feedback Control (`\eqref{e:alpha}`) -/

section ErratumAlpha

/-- Because the controlled PDMP jump intensity is `α + αHat` while the jump cost `L` is evaluated
only on the controlled component `α`, adding `αHat_j` inside `α_j[λ]` in `\eqref{e:alpha}` produces
total PDMP jump rate `H'(x) + 2 * αHat_j` and strictly violates the Fenchel–Young optimality
condition `jumpCost_sub_mul_eq_neg_jumpHamiltonian_iff` whenever `αHat_j > 0`. -/
theorem erratum_alpha_double_count_suboptimal {μ_l C_l : ℝ} {l : ℝ → ℝ}
    (hl : IsJumpCost μ_l C_l l) (x aHat : ℝ) (haHat : 0 < aHat) :
    let aLit := jumpOptRate l x + aHat
    aLit + aHat = jumpOptRate l x + 2 * aHat ∧
      0 ≤ aLit ∧
      l aLit - x * aLit ≠ -jumpHamiltonian l x ∧
      -jumpHamiltonian l x < l aLit - x * aLit := by
  intro aLit
  have haLit_nonneg : 0 ≤ aLit := add_nonneg (jumpOptRate_nonneg hl x) haHat.le
  have hne : aLit ≠ jumpOptRate l x := by
    dsimp only [aLit]
    linarith
  have hnot_opt : l aLit - x * aLit ≠ -jumpHamiltonian l x :=
    (jumpCost_sub_mul_eq_neg_jumpHamiltonian_iff hl haLit_nonneg).not.mpr hne
  have hquad := jumpCost_sub_mul_add_jumpHamiltonian_ge hl haLit_nonneg (x := x)
  have hsub : aLit - jumpOptRate l x = aHat := by
    dsimp only [aLit]
    ring
  rw [hsub] at hquad
  have hpos_gap : 0 < μ_l / 2 * aHat ^ 2 := mul_pos (half_pos hl.pos_mu) (sq_pos_of_pos haHat)
  exact ⟨by dsimp only [aLit]; ring, haLit_nonneg, hnot_opt, by linarith⟩

end ErratumAlpha

/-! ### 3. Erratum in Boundary-Forcing Intensity (`\eqref{e:alphaH}`) -/

section ErratumAlphaH

/-- Literal boundary-forcing jump intensity written in `\eqref{e:alphaH}` for a two-mode water
heater (`0 = OFF`, `1 = ON`), where the fourth branch on `[θ_min, θ_min + dθ]` specifies
`i = 1, j = 0` instead of `i = 0, j = 1`. -/
@[expose] def literalBoundaryIntensity (θ_min θ_max dθ θ : ℝ) (i j : Fin 2) : ℝ :=
  if i = 1 ∧ j = 0 then
    if θ_max ≤ θ then 12
    else if θ_max - dθ ≤ θ then 12 * (θ - θ_max + dθ) / dθ
    else if θ_min ≤ θ ∧ θ ≤ θ_min + dθ then 12 * (θ_min + dθ - θ) / dθ
    else 0
  else if i = 0 ∧ j = 1 then
    if θ ≤ θ_min then 12 else 0
  else 0

/-- Defining equality for `literalBoundaryIntensity`. -/
theorem literalBoundaryIntensity_def (θ_min θ_max dθ θ : ℝ) (i j : Fin 2) :
    literalBoundaryIntensity θ_min θ_max dθ θ i j =
      if i = 1 ∧ j = 0 then
        if θ_max ≤ θ then 12
        else if θ_max - dθ ≤ θ then 12 * (θ - θ_max + dθ) / dθ
        else if θ_min ≤ θ ∧ θ ≤ θ_min + dθ then 12 * (θ_min + dθ - θ) / dθ
        else 0
      else if i = 0 ∧ j = 1 then
        if θ ≤ θ_min then 12 else 0
      else 0 := rfl

/-- Repaired continuous piecewise-linear boundary-forcing jump intensity for a two-mode water
heater (`0 = OFF`, `1 = ON`), placing the lower comfort ramp `[θ_min, θ_min + dθ]` on the
switch-ON transition `i = 0, j = 1`. -/
@[expose] def repairedBoundaryIntensity (θ_min θ_max dθ θ : ℝ) (i j : Fin 2) : ℝ :=
  if i = 1 ∧ j = 0 then
    if θ_max ≤ θ then 12
    else if θ_max - dθ ≤ θ then 12 * (θ - θ_max + dθ) / dθ
    else 0
  else if i = 0 ∧ j = 1 then
    if θ ≤ θ_min then 12
    else if θ ≤ θ_min + dθ then 12 * (θ_min + dθ - θ) / dθ
    else 0
  else 0

/-- Defining equality for `repairedBoundaryIntensity`. -/
theorem repairedBoundaryIntensity_def (θ_min θ_max dθ θ : ℝ) (i j : Fin 2) :
    repairedBoundaryIntensity θ_min θ_max dθ θ i j =
      if i = 1 ∧ j = 0 then
        if θ_max ≤ θ then 12
        else if θ_max - dθ ≤ θ then 12 * (θ - θ_max + dθ) / dθ
        else 0
      else if i = 0 ∧ j = 1 then
        if θ ≤ θ_min then 12
        else if θ ≤ θ_min + dθ then 12 * (θ_min + dθ - θ) / dθ
        else 0
      else 0 := rfl

private lemma repairedBoundaryIntensity_std_eq (θ : ℝ) (i j : Fin 2) :
    repairedBoundaryIntensity 50 65 1 θ i j =
      if i = 1 ∧ j = 0 then max 0 (min 12 (12 * (θ - 64)))
      else if i = 0 ∧ j = 1 then max 0 (min 12 (12 * (51 - θ)))
      else 0 := by
  rw [repairedBoundaryIntensity_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
    and_self, and_false, false_and, ↓reduceIte]
  · split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · split_ifs with h1 h2
    · rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

private lemma continuous_repairedBoundaryIntensity_std (i j : Fin 2) :
    Continuous (fun θ : ℝ ↦ repairedBoundaryIntensity 50 65 1 θ i j) := by
  have heq : (fun θ : ℝ ↦ repairedBoundaryIntensity 50 65 1 θ i j) =
      fun θ : ℝ ↦
        if i = 1 ∧ j = 0 then max 0 (min 12 (12 * (θ - 64)))
        else if i = 0 ∧ j = 1 then max 0 (min 12 (12 * (51 - θ)))
        else 0 :=
    funext fun θ ↦ repairedBoundaryIntensity_std_eq θ i j
  rw [heq]
  split_ifs
  · exact continuous_const.max (continuous_const.min (continuous_const.mul
      (continuous_id.sub continuous_const)))
  · exact continuous_const.max (continuous_const.min (continuous_const.mul
      (continuous_const.sub continuous_id)))
  · exact continuous_const

/-- The repaired water-heater boundary intensity `repairedBoundaryIntensity 50 65 1` packaged as
an admissible `ControlMap (Fin 2) T`. -/
@[expose] def repairedBoundaryControl (T : ℝ) : ControlMap (Fin 2) T where
  toFun p i j := repairedBoundaryIntensity 50 65 1 p.2 i j
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_repairedBoundaryIntensity_std i j).comp continuous_snd
  map_bounded' := by
    refine ⟨24, fun p q ↦ ?_⟩
    have hbd (r : Set.Icc (0 : ℝ) T × ℝ) :
        ‖fun i j ↦ repairedBoundaryIntensity 50 65 1 r.2 i j‖ ≤ 12 := by
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ ?_
      refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j ↦ ?_
      rw [repairedBoundaryIntensity_std_eq, Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (min_le_left _ _)
      · rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le (by norm_num) (min_le_left _ _)
      · simp
    calc dist (fun i j ↦ repairedBoundaryIntensity 50 65 1 p.2 i j)
          (fun i j ↦ repairedBoundaryIntensity 50 65 1 q.2 i j)
        ≤ ‖fun i j ↦ repairedBoundaryIntensity 50 65 1 p.2 i j‖ +
            ‖fun i j ↦ repairedBoundaryIntensity 50 65 1 q.2 i j‖ := dist_le_norm_add_norm _ _
      _ ≤ 12 + 12 := add_le_add (hbd p) (hbd q)
      _ = 24 := by norm_num

@[simp, grind =]
theorem repairedBoundaryControl_apply (T : ℝ) (p : Set.Icc (0 : ℝ) T × ℝ) (i j : Fin 2) :
    repairedBoundaryControl T p i j = repairedBoundaryIntensity 50 65 1 p.2 i j := rfl

/-- `repairedBoundaryControl T` belongs to `admissibleControlSet (Fin 2) T` and attains intensity
`12` at the lower comfort boundary `θ = 50` for switching ON (`0 → 1`). -/
theorem repairedBoundaryControl_mem (T : ℝ) :
    repairedBoundaryControl T ∈ admissibleControlSet (Fin 2) T ∧
      ∀ t : Set.Icc (0 : ℝ) T, repairedBoundaryControl T (t, 50) 0 1 = 12 := by
  refine ⟨⟨fun p i j ↦ ?_, fun p i ↦ ?_⟩, fun t ↦ ?_⟩
  · rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_std_eq]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_left _ _
    · exact le_rfl
  · rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_std_eq]
    fin_cases i <;> simp
  · rw [repairedBoundaryControl_apply, repairedBoundaryIntensity_def]
    simp

/-- At `θ_min = 50`, `θ_max = 65`, `dθ = 1`, the literal formula in `\eqref{e:alphaH}` exhibits a
jump discontinuity of size `12` in the ON-switching intensity `(0 → 1)` at `θ = 50` (`12` at
`θ = 50` versus `0` on `(50, 51]`) and erroneously activates OFF-switching `(1 → 0)` with
intensity `12` at `θ = 50`, whereas `repairedBoundaryIntensity 50 65 1` is continuous everywhere
on `ℝ` for all mode pairs `(i, j)`. -/
theorem erratum_alphaH_mode_swap_discontinuous :
    literalBoundaryIntensity 50 65 1 50 0 1 = 12 ∧
      (∀ θ ∈ Set.Ioc (50 : ℝ) 51, literalBoundaryIntensity 50 65 1 θ 0 1 = 0) ∧
      ¬ ContinuousAt (fun θ : ℝ ↦ literalBoundaryIntensity 50 65 1 θ 0 1) 50 ∧
      literalBoundaryIntensity 50 65 1 50 1 0 = 12 ∧
      ∀ i j : Fin 2, Continuous (fun θ : ℝ ↦ repairedBoundaryIntensity 50 65 1 θ i j) := by
  refine ⟨?_, ?_, ?_, ?_, continuous_repairedBoundaryIntensity_std⟩
  · rw [literalBoundaryIntensity_def]
    simp
  · intro θ hθ
    rw [literalBoundaryIntensity_def]
    have hnot_le : ¬ θ ≤ 50 := not_le.mpr hθ.1
    simp [hnot_le]
  · intro hcont
    have htend : Tendsto (fun n : ℕ ↦ (50 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 50) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h1 :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine h1.congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      convert (tendsto_const_nhds (x := (50 : ℝ)) (f := atTop)).add h0 using 1
      rw [add_zero]
    have hcomp :
        Tendsto (fun n : ℕ ↦ literalBoundaryIntensity 50 65 1 (50 + 1 / ((n : ℝ) + 2)) 0 1)
          atTop (𝓝 (literalBoundaryIntensity 50 65 1 50 0 1)) :=
      hcont.tendsto.comp htend
    have hval : (fun n : ℕ ↦ literalBoundaryIntensity 50 65 1 (50 + 1 / ((n : ℝ) + 2)) 0 1) =
        fun _ ↦ 0 := by
      ext n
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := div_pos zero_lt_one hden
      have hnot_le : ¬ (50 : ℝ) + 1 / ((n : ℝ) + 2) ≤ 50 := by linarith
      rw [literalBoundaryIntensity_def]
      simp only [zero_ne_one, one_ne_zero, and_self, ↓reduceIte, hnot_le]
    rw [hval, literalBoundaryIntensity_def] at hcomp
    simp only [↓reduceIte, le_rfl] at hcomp
    exact absurd (tendsto_nhds_unique hcomp tendsto_const_nhds) (by norm_num)
  · rw [literalBoundaryIntensity_def]
    simp
    norm_num

end ErratumAlphaH

/-! ### 4. Erratum in Coupling Cost Assumption `(A2)` -/

section ErratumA2

private noncomputable def sqrtQuad (e : ℝ) : ℝ := Real.sqrt (1 + e ^ 2)

private lemma sqrtQuad_pos (e : ℝ) : 0 < sqrtQuad e :=
  Real.sqrt_pos.mpr (by positivity)

private lemma sqrtQuad_ge_one (e : ℝ) : 1 ≤ sqrtQuad e := by
  change 1 ≤ Real.sqrt (1 + e ^ 2)
  have hle : (1 : ℝ) ≤ 1 + e ^ 2 := by linarith [sq_nonneg e]
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + e ^ 2) := Real.sqrt_le_sqrt hle

private lemma hasDerivAt_sqrtQuad (e : ℝ) :
    HasDerivAt sqrtQuad (e / sqrtQuad e) e := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * e) e := by
    simpa using ((hasDerivAt_pow 2 e).const_add (1 : ℝ))
  have h2 := h1.sqrt (by positivity : 1 + e ^ 2 ≠ 0)
  convert h2 using 1
  · rfl
  · change e / Real.sqrt (1 + e ^ 2) = 2 * e / (2 * Real.sqrt (1 + e ^ 2))
    have hne : Real.sqrt (1 + e ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]

private lemma deriv_sqrtQuad (e : ℝ) : deriv sqrtQuad e = e / sqrtQuad e :=
  (hasDerivAt_sqrtQuad e).deriv

private lemma hasDerivAt_deriv_sqrtQuad (e : ℝ) :
    HasDerivAt (deriv sqrtQuad) (1 / (sqrtQuad e) ^ 3) e := by
  have heq : deriv sqrtQuad = fun x ↦ x / sqrtQuad x := funext deriv_sqrtQuad
  rw [heq]
  have hpos := sqrtQuad_pos e
  have hdiv := (hasDerivAt_id e).div (hasDerivAt_sqrtQuad e) hpos.ne'
  convert hdiv using 1
  · rfl
  · simp only [id_eq]
    have hsq : (sqrtQuad e) ^ 2 = 1 + e ^ 2 := Real.sq_sqrt (by positivity)
    have hne : sqrtQuad e ≠ 0 := hpos.ne'
    field_simp [hne]
    linarith [hsq]

private lemma strictConvexOn_sqrtQuad : StrictConvexOn ℝ Set.univ sqrtQuad := by
  refine strictConvexOn_of_deriv2_pos convex_univ ?_ fun e _ ↦ ?_
  · exact (Differentiable.continuous fun x ↦ (hasDerivAt_sqrtQuad x).differentiableAt).continuousOn
  · have hd2 : deriv^[2] sqrtQuad e = deriv (deriv sqrtQuad) e := rfl
    rw [hd2, (hasDerivAt_deriv_sqrtQuad e).deriv]
    exact div_pos zero_lt_one (pow_pos (sqrtQuad_pos e) 3)

private lemma deriv_sqrtQuad_lipschitz (e₁ e₂ : ℝ) :
    |deriv sqrtQuad e₁ - deriv sqrtQuad e₂| ≤ 1 * |e₁ - e₂| := by
  have hdiff : Differentiable ℝ (deriv sqrtQuad) := fun e ↦
    (hasDerivAt_deriv_sqrtQuad e).differentiableAt
  have hbound : ∀ e : ℝ, ‖deriv (deriv sqrtQuad) e‖₊ ≤ (1 : ℝ≥0) := fun e ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, (hasDerivAt_deriv_sqrtQuad e).deriv,
      Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (pow_pos (sqrtQuad_pos e) 3))]
    have hge1 : 1 ≤ (sqrtQuad e) ^ 3 := one_le_pow₀ (sqrtQuad_ge_one e)
    exact div_le_one_of_le₀ hge1 (by positivity)
  have hlip := (lipschitzWith_of_nnNorm_deriv_le hdiff hbound).dist_le_mul e₁ e₂
  simpa only [NNReal.coe_one, Real.dist_eq] using hlip

/-- Under literal `(A2)` without strong convexity, `f(t, e) = √(1 + e²)` on `[0, 1]` is `C²`,
strictly convex in `e`, and has `1`-Lipschitz gradient uniformly in `t`, yet for the constant
multiplier `lam = 2` in `L²([0, 1])` the dual objective `F(v) - ⟪lam, v⟫` is unbounded below
and admits no minimizer `v[lam]`. -/
theorem erratum_A2_noncoercive_unbounded_below :
    let f : ℝ → ℝ → ℝ := fun _ e ↦ Real.sqrt (1 + e ^ 2)
    let lam : L2Interval 1 :=
      (memLp_two_Icc_of_bdd (C := 2) aestronglyMeasurable_const (fun _ _ ↦ by norm_num)).toLp
        (fun _ ↦ (2 : ℝ))
    (∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧
      (∀ t : ℝ, StrictConvexOn ℝ Set.univ (f t)) ∧
      (∀ t : ℝ, ∀ e₁ e₂ : ℝ, |deriv (f t) e₁ - deriv (f t) e₂| ≤ 1 * |e₁ - e₂|) ∧
      (∀ B : ℝ, ∃ v : L2Interval 1, aggCost 1 f v - inner ℝ lam v < B) ∧
      ¬ ∃ v₀ : L2Interval 1, IsMinOn (fun v ↦ aggCost 1 f v - inner ℝ lam v) Set.univ v₀ := by
  intro f lam
  have hf_eq : ∀ t : ℝ, f t = sqrtQuad := fun _ ↦ rfl
  have hcd : ∀ t : ℝ, ContDiff ℝ 2 (f t) := fun t ↦ by
    rw [hf_eq t]
    exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun e ↦ by positivity
  have hsc : ∀ t : ℝ, StrictConvexOn ℝ Set.univ (f t) := fun t ↦ by
    rw [hf_eq t]
    exact strictConvexOn_sqrtQuad
  have hlip : ∀ t : ℝ, ∀ e₁ e₂ : ℝ, |deriv (f t) e₁ - deriv (f t) e₂| ≤ 1 * |e₁ - e₂| :=
    fun t e₁ e₂ ↦ by
      rw [hf_eq t]
      exact deriv_sqrtQuad_lipschitz e₁ e₂
  have hunbdd : ∀ B : ℝ, ∃ v : L2Interval 1, aggCost 1 f v - inner ℝ lam v < B := by
    intro B
    let c : ℝ := max 0 (2 - B)
    have hc0 : 0 ≤ c := le_max_left _ _
    have hcB : 2 - B ≤ c := le_max_right _ _
    let hv_mem : MemLp (fun _ : ℝ ↦ c) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      memLp_two_Icc_of_bdd (C := c) aestronglyMeasurable_const fun _ _ ↦ (abs_of_nonneg hc0).le
    let v : L2Interval 1 := hv_mem.toLp (fun _ ↦ c)
    let hlam_mem : MemLp (fun _ : ℝ ↦ (2 : ℝ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      memLp_two_Icc_of_bdd (C := 2) aestronglyMeasurable_const fun _ _ ↦ by norm_num
    have hvol : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal zero_le_one]
    have hagg : aggCost 1 f v = Real.sqrt (1 + c ^ 2) := by
      rw [aggCost_def]
      have hae : (fun t ↦ f t (v t)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
          fun _ ↦ Real.sqrt (1 + c ^ 2) := by
        filter_upwards [hv_mem.coeFn_toLp] with t ht
        rw [ht]
      rw [integral_congr_ae hae, integral_const, hvol, one_smul]
    have hinner : inner ℝ lam v = 2 * c := by
      rw [L2.inner_def]
      have hae : (fun t ↦ inner ℝ (lam t) (v t)) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
          fun _ ↦ 2 * c := by
        filter_upwards [hv_mem.coeFn_toLp, hlam_mem.coeFn_toLp] with t hvt hlamt
        rw [hlamt, hvt, Real.inner_apply]
      rw [integral_congr_ae hae, integral_const, hvol, one_smul]
    have hsqrt_le : Real.sqrt (1 + c ^ 2) ≤ 1 + c := by
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, by nlinarith⟩
    refine ⟨v, ?_⟩
    linarith
  refine ⟨hcd, hsc, hlip, hunbdd, ?_⟩
  rintro ⟨v₀, hv₀⟩
  obtain ⟨v, hv⟩ := hunbdd (aggCost 1 f v₀ - inner ℝ lam v₀)
  exact not_lt_of_ge (hv₀ (mem_univ v)) hv

end ErratumA2

/-! ### 5. Erratum in Jump Cost Assumption `(A4)` -/

section ErratumA4

private lemma deriv_half_sq_add_one : deriv (fun y : ℝ ↦ y ^ 2 / 2 + 1) = id := by
  ext y
  have hd : HasDerivAt (fun z : ℝ ↦ z ^ 2 / 2 + 1) y y := by
    convert (((hasDerivAt_pow 2 y).div_const 2).add_const (1 : ℝ)) using 1
    ring
  exact hd.deriv

/-- Under literal `(A4)` without `l 0 = 0`, `l y = y ^ 2 / 2 + 1` is smooth, strictly increasing,
`1`-strongly convex, and quadratically bounded on `[0, ∞)`, yet `L 0 := 0` (`jumpCostExt l 0 = 0`)
makes `jumpHamiltonian l x = 0` for all `x ≤ 1`, so `deriv (jumpHamiltonian l) (1 / 2) = 0` while
`jumpOptRate l (1 / 2) = 1 / 2`. -/
theorem erratum_A4_nonzero_at_origin_breaks_conjugate_deriv :
    let l : ℝ → ℝ := fun y ↦ y ^ 2 / 2 + 1
    l 0 = 1 ∧
      jumpCostExt l 0 = 0 ∧
      (∀ x ≤ (1 : ℝ), jumpHamiltonian l x = 0) ∧
      jumpHamiltonian l 1 = 0 ∧
      jumpHamiltonian l (1 / 2) = 0 ∧
      deriv (jumpHamiltonian l) (1 / 2) = 0 ∧
      jumpOptRate l (1 / 2) = 1 / 2 ∧
      deriv (jumpHamiltonian l) (1 / 2) ≠ jumpOptRate l (1 / 2) := by
  intro l
  have hvanish : ∀ x ≤ (1 : ℝ), jumpHamiltonian l x = 0 := by
    intro x hx
    have hle : TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x ≤ (0 : EReal) := by
      refine TauCeti.fenchelConjugate_le (B := innerₗ ℝ) (f := jumpCostExt l) fun y ↦ ?_
      rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
      · rw [jumpCostExt_of_neg l hy_neg]
        simp
      · rw [jumpCostExt_zero]
        simp
      · rw [jumpCostExt_of_pos l hy_pos, innerₗ_apply_apply, Real.inner_apply, mul_comm,
          ← EReal.coe_sub, EReal.coe_nonpos]
        dsimp only [l]
        nlinarith [sq_nonneg (y - 1)]
    have hge : (0 : EReal) ≤ TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x := by
      have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (jumpCostExt l) (0 : ℝ) x
      simpa [jumpCostExt_zero] using h0
    have heq0 : TauCeti.fenchelConjugate (innerₗ ℝ) (jumpCostExt l) x = 0 := le_antisymm hle hge
    rw [jumpHamiltonian_def, heq0, EReal.toReal_zero]
  have hderiv0 : deriv (jumpHamiltonian l) (1 / 2) = 0 := by
    have hev : jumpHamiltonian l =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)] with x hx
      exact hvanish x hx.le
    rw [hev.deriv_eq, deriv_const]
  have hrate : jumpOptRate l (1 / 2) = 1 / 2 := by
    rw [jumpOptRate_def, deriv_half_sq_add_one,
      TauCeti.halfLineLatencyInv_eq_iff
        ⟨continuous_id.continuousOn, fun _ _ _ _ h ↦ h, tendsto_id⟩]
    exact Or.inr ⟨by norm_num, rfl⟩
  refine ⟨by dsimp only [l]; norm_num, jumpCostExt_zero l, hvanish, hvanish 1 le_rfl,
    hvanish (1 / 2) (by norm_num), hderiv0, hrate, ?_⟩
  rw [hderiv0, hrate]
  norm_num

end ErratumA4

end Papers.arxiv_2511_01500.MeanFieldPDMP

end
