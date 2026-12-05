module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Jawecki, "Computing the unitary best
   approximant to the exponential function", arXiv:2504.10062, https://arxiv.org/abs/2504.10062.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2504_10062.ErrorSandwich

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Section 4.1: Stopping Criterion, Initial Nodes, and the BRASIL Step

This module formalizes Subsection 4.1 (`alg:bribiteration`, `eq:xinit`, and `alg:BRASIL`) of
Tobias Jawecki, *"Computing the unitary best approximant to the exponential function"*
(`arXiv:2504.10062`), including:

* Algorithm 1 (`alg:bribiteration`) stopping-criterion soundness and error sandwich/convergence.
* Initial interpolation nodes (`(4.1)`): convex combination of Chebyshev roots `θ_j` and
  equispaced nodes `-1 + j / (n + 1)`, with `(-1, 1)` membership, strict monotonicity, mirror
  symmetry, and `ω → 0` / `ω → (n + 1) π` limits.
* Algorithm 2 (`alg:BRASIL`) node correction: the repaired affine-rescaled step onto `(-1, 1)`
  (`brasilStep`) preserving `(-1, 1)`, strict monotonicity, fixed-point consistency at constant
  error, and mirror symmetry (plus `brasilStepUnrescaled` recording the literal printed formula).

## Source correspondence

`manuscript.tex`:
* Algorithm `\label{alg:bribiteration}` (`L655`–`L681`):
  `Papers.arxiv_2504_10062.alg1PhaseAngles`, `Papers.arxiv_2504_10062.alg1_stopping_sound`.
* Eq. `\label{eq:xinit}` (`(4.1)`, `L689`–`L693`):
  `Papers.arxiv_2504_10062.chebyshevNode`, `Papers.arxiv_2504_10062.equispacedNode`,
  `Papers.arxiv_2504_10062.initInterpNodes`,
  `Papers.arxiv_2504_10062.chebyshevNode_isRoot_T`,
  `Papers.arxiv_2504_10062.initInterpNodes_mem_Ioo`,
  `Papers.arxiv_2504_10062.initInterpNodes_strictMono`,
  `Papers.arxiv_2504_10062.initInterpNodes_sym`.
* Algorithm `\label{alg:BRASIL}` (`L721`–`L737`):
  `Papers.arxiv_2504_10062.brasilStep`, `Papers.arxiv_2504_10062.brasilStepUnrescaled`,
  `Papers.arxiv_2504_10062.brasilStep_mem_Ioo`,
  `Papers.arxiv_2504_10062.brasilStep_strictMono`,
  `Papers.arxiv_2504_10062.brasilStep_eq_self_of_const_eps`,
  `Papers.arxiv_2504_10062.brasilStep_sym`.

## Formalization Notes

* Line 734 (`alg:BRASIL`): the printed cumulative sum `∑_{k=1}^j ℓ_k / ∑_{m=1}^{2n+2} ℓ_m` omits
  the affine rescaling `-1 + 2 * (...)` from `[0, 1]` to `[-1, 1]`, breaking mirror symmetry and
  pushing nodes out of `(-1, 0]`; `brasilStep` formalizes the repaired `[-1, 1]`-preserving step,
  while `brasilStepUnrescaled` records the literal printed formula (erratum counterexample in
  `Errata.lean`).
-/

public section

namespace Papers.arxiv_2504_10062

open scoped Polynomial Real

/-! ### Algorithm 1 (`alg:bribiteration`): Stopping Criterion Soundness -/

/-- Phase error angles computed in Line 7 of Algorithm 1:
`φ_j = Complex.arg (r(i η_j) / exp(i ω η_j))`. -/
noncomputable def alg1PhaseAngles (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) (j : Fin (2 * n + 2)) : ℝ :=
  Complex.arg (r.eval (RingHom.id ℂ) (Complex.I * η j) / Complex.exp (Complex.I * ω * η j))

/-- Definitional unfolding of `alg1PhaseAngles`. -/
theorem alg1PhaseAngles_def (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) (j : Fin (2 * n + 2)) :
    alg1PhaseAngles n ω r η j =
      Complex.arg
        (r.eval (RingHom.id ℂ) (Complex.I * η j) / Complex.exp (Complex.I * ω * η j)) := by
  rfl

/-- **Soundness of Algorithm 1 stopping criterion (`alg:bribiteration`, L672)**: whenever the
interpolatory setting holds with sub-maximal uniform error `max_j ε_j < 2`, alternating computed
phase angles `alg1PhaseAngles`, and `uniformityError < tol_δ`, the phase error alternates at `η`
and the error of `RatFunc.unitaryBestApproximant n ω` satisfies the strict `(1 - tol_δ)` sandwich
and `< tol_δ` relative-distance bound. -/
theorem alg1_stopping_sound {n : ℕ} {ω tol_δ : ℝ} (hω0 : 0 < ω)
    (hω_lt : ω < (n + 1 : ℝ) * Real.pi) {r : RatFunc ℂ}
    {x : Fin (2 * n + 1) → ℝ} {η : Fin (2 * n + 2) → ℝ}
    (hset : IsInterpErrorMaxSetting n ω r x η)
    (hmax_lt : Finset.univ.sup' Finset.univ_nonempty (subintervalError n ω r η) < 2)
    (hphi_alt : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin (2 * n + 2),
        alg1PhaseAngles n ω r η j = s * (-1 : ℝ) ^ (j : ℕ) * |alg1PhaseAngles n ω r η j|)
    (hdelta_lt : uniformityError n ω r η < tol_δ) :
    RatFunc.imagUniformError ω r < 2 ∧
    RatFunc.IsAlternatingPhasePoints n ω r η ∧
    0 < RatFunc.imagUniformError ω r ∧
    (1 - tol_δ) * RatFunc.imagUniformError ω r <
      RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ∧
    RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω) ≤
      RatFunc.imagUniformError ω r ∧
    |RatFunc.imagUniformError ω r -
        RatFunc.imagUniformError ω (RatFunc.unitaryBestApproximant n ω)| /
      RatFunc.imagUniformError ω r < tol_δ := by
  have herr_lt : RatFunc.imagUniformError ω r < 2 := by
    rw [imagUniformError_eq_max_eps hset]
    exact hmax_lt
  have hu := hset.isImagUnitary
  have hphi_eq : ∀ j : Fin (2 * n + 2),
      RatFunc.phaseFun r (η j) - ω * η j = alg1PhaseAngles n ω r η j := fun j ↦ by
    rw [alg1PhaseAngles_def]
    exact (eq_phaseerrangle hu herr_lt (hset.eta_mem_Icc j)).1
  have halt : RatFunc.IsAlternatingPhasePoints n ω r η := by
    rw [RatFunc.isAlternatingPhasePoints_def]
    refine ⟨hset.strictMono_eta, hset.eta_mem_Icc, ?_⟩
    rcases hphi_alt with ⟨s, hs, halt_s⟩
    exact ⟨s, hs, fun j ↦ by simpa only [hphi_eq j] using halt_s j⟩
  obtain ⟨hpos, hlow, hup, hrel⟩ := cor_errsandwich_bounds hω0 hω_lt hset herr_lt halt
  refine ⟨herr_lt, halt, hpos, ?_, hup, hrel.trans_lt hdelta_lt⟩
  have hmul : (1 - tol_δ) * RatFunc.imagUniformError ω r <
      (1 - uniformityError n ω r η) * RatFunc.imagUniformError ω r :=
    mul_lt_mul_of_pos_right (by linarith) hpos
  exact hmul.trans_le hlow

/-! ### Initial Interpolation Nodes (`(4.1)`) -/

/-- `j`-th ascending Chebyshev node of degree `2n + 1` in `(-1, 1)` (0-indexed `j : Fin (2n + 1)`):
`θ_j = -cos ((2 j + 1) π / (2 (2n + 1)))`. -/
noncomputable def chebyshevNode (n : ℕ) (j : Fin (2 * n + 1)) : ℝ :=
  -Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ)))

/-- Definitional unfolding of `chebyshevNode`. -/
theorem chebyshevNode_def (n : ℕ) (j : Fin (2 * n + 1)) :
    chebyshevNode n j =
      -Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ))) := by
  rfl

/-- Mirror symmetry of Chebyshev nodes: `chebyshevNode n (Fin.rev j) = -chebyshevNode n j`. -/
theorem chebyshevNode_sym (n : ℕ) (j : Fin (2 * n + 1)) :
    chebyshevNode n (Fin.rev j) = -chebyshevNode n j := by
  rw [chebyshevNode_def, chebyshevNode_def]
  have hrev : (Fin.rev j : ℝ) = 2 * (n : ℝ) - j := by
    have hj : (j : ℕ) < 2 * n + 1 := j.isLt
    have hnat : (2 * n + 1 - (j + 1) : ℕ) + j = 2 * n := by omega
    have hcast : ((2 * n + 1 - (j + 1) : ℕ) : ℝ) + (j : ℝ) = 2 * (n : ℝ) := by
      exact_mod_cast hnat
    have hvr : (Fin.rev j : ℕ) = 2 * n + 1 - (j + 1) := by simp [Fin.val_rev]
    rw [hvr]
    linarith
  have harg : (2 * (Fin.rev j : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ)) =
      Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ)) := by
    rw [hrev]
    have hden : (2 * (2 * n + 1 : ℝ)) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [harg, Real.cos_pi_sub, neg_neg]

private lemma chebyshevNode_angle_mem_Ioo (n : ℕ) (j : Fin (2 * n + 1)) :
    (2 * (j : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ)) ∈ Set.Ioo 0 Real.pi := by
  have hj_le : (j : ℝ) ≤ 2 * n := by exact_mod_cast (by have := j.isLt; omega : j.1 ≤ 2 * n)
  have hden : 0 < 2 * (2 * n + 1 : ℝ) := by positivity
  constructor
  · positivity
  · rw [div_lt_iff₀ hden]
    have h1 : 2 * (j : ℝ) + 1 < 2 * (2 * n + 1 : ℝ) := by linarith
    simpa [mul_comm] using mul_lt_mul_of_pos_right h1 Real.pi_pos

/-- Every Chebyshev node lies in `Set.Ioo (-1) 1`. -/
theorem chebyshevNode_mem_Ioo (n : ℕ) (j : Fin (2 * n + 1)) :
    chebyshevNode n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [chebyshevNode_def]
  have hang := chebyshevNode_angle_mem_Ioo n j
  have hcos_lt : Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ))) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hang.1.le, hang.2.le⟩ hang.1
    simpa [Real.cos_zero] using h
  have hneg_one_lt : -1 < Real.cos ((2 * (j : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ))) := by
    have h := Real.strictAntiOn_cos ⟨hang.1.le, hang.2.le⟩ ⟨Real.pi_pos.le, le_refl Real.pi⟩ hang.2
    simpa [Real.cos_pi] using h
  exact ⟨by linarith, by linarith⟩

/-- Strict monotonicity of the Chebyshev nodes `chebyshevNode n`. -/
theorem chebyshevNode_strictMono (n : ℕ) : StrictMono (chebyshevNode n) := by
  intro a b hab
  rw [chebyshevNode_def, chebyshevNode_def]
  have ha := chebyshevNode_angle_mem_Ioo n a
  have hb := chebyshevNode_angle_mem_Ioo n b
  have hab_r : (a : ℝ) < b := by exact_mod_cast Fin.lt_def.mp hab
  have hlt : (2 * (a : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ)) <
      (2 * (b : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℝ)) := by
    have hden : 0 < 2 * (2 * n + 1 : ℝ) := by positivity
    rw [div_lt_div_iff_of_pos_right hden]
    exact mul_lt_mul_of_pos_right (by linarith) Real.pi_pos
  have hcos := Real.strictAntiOn_cos ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩ hlt
  linarith

/-- Every `chebyshevNode n j` is a root of the Chebyshev polynomial `T ℝ (2 * n + 1)`, and
`Set.range (chebyshevNode n)` equals the full root set of `T ℝ (2 * n + 1)`. -/
theorem chebyshevNode_isRoot_T (n : ℕ) :
    (∀ j : Fin (2 * n + 1),
      (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).IsRoot (chebyshevNode n j)) ∧
    Set.range (chebyshevNode n) =
      {x : ℝ | (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).IsRoot x} := by
  have hcos_eq : ∀ j : Fin (2 * n + 1),
      chebyshevNode n j =
        Real.cos ((2 * ((Fin.rev j : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℕ))) := fun j ↦ by
    rw [← neg_neg (chebyshevNode n j), ← chebyshevNode_sym n j, chebyshevNode_def, neg_neg]
    push_cast
    rfl
  have hroot : ∀ j : Fin (2 * n + 1),
      (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).IsRoot (chebyshevNode n j) := fun j ↦ by
    rw [Polynomial.IsRoot.def, hcos_eq j]
    have hT : (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).eval
        (Real.cos ((2 * ((Fin.rev j : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℕ)))) =
        Real.cos (((2 * n + 1 : ℕ) : ℝ) *
          ((2 * ((Fin.rev j : ℕ) : ℝ) + 1) * Real.pi / (2 * (2 * n + 1 : ℕ)))) := by
      simp
    rw [hT]
    have hden : (2 * n + 1 : ℝ) ≠ 0 := by positivity
    rw [show ((2 * n + 1 : ℕ) : ℝ) *
        ((2 * ((Fin.rev j : ℕ) : ℝ) + 1) * Real.pi / (2 * ((2 * n + 1 : ℕ) : ℝ))) =
        ((Fin.rev j : ℕ) : ℝ) * Real.pi + Real.pi / 2 by
      push_cast
      field_simp [hden]]
    simp [Real.cos_add]
  refine ⟨hroot, Set.ext fun x ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨j, rfl⟩
    exact hroot j
  · intro hx
    have hTne : (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)) ≠ 0 := by
      intro h0
      have := Polynomial.Chebyshev.degree_T ℝ (2 * n + 1 : ℕ)
      rw [h0, Polynomial.degree_zero] at this
      exact absurd this (by simp)
    have hmem : x ∈ (Polynomial.Chebyshev.T ℝ (2 * n + 1 : ℕ)).roots :=
      (Polynomial.mem_roots hTne).mpr hx
    rw [Polynomial.Chebyshev.roots_T_real] at hmem
    simp only [Finset.mem_val, Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨k, hk, hkx⟩ := hmem
    let kfin : Fin (2 * n + 1) := ⟨k, hk⟩
    refine ⟨Fin.rev kfin, ?_⟩
    rw [hcos_eq (Fin.rev kfin), Fin.rev_rev]
    exact hkx

/-- `j`-th ascending equispaced node `-1 + (j + 1) / (n + 1)` in `(-1, 1)` (corresponding to
`-1 + j / (n + 1)` for 1-indexed `j = 1, ..., 2n + 1`). -/
noncomputable def equispacedNode (n : ℕ) (j : Fin (2 * n + 1)) : ℝ :=
  -1 + ((j : ℝ) + 1) / (n + 1 : ℝ)

/-- Definitional unfolding of `equispacedNode`. -/
theorem equispacedNode_def (n : ℕ) (j : Fin (2 * n + 1)) :
    equispacedNode n j = -1 + ((j : ℝ) + 1) / (n + 1 : ℝ) := by
  rfl

/-- Mirror symmetry of equispaced nodes: `equispacedNode n (Fin.rev j) = -equispacedNode n j`. -/
theorem equispacedNode_sym (n : ℕ) (j : Fin (2 * n + 1)) :
    equispacedNode n (Fin.rev j) = -equispacedNode n j := by
  rw [equispacedNode_def, equispacedNode_def]
  have hj : (j : ℕ) < 2 * n + 1 := j.isLt
  have hnat : (2 * n + 1 - (j + 1) : ℕ) + j = 2 * n := by omega
  have hcast : ((Fin.rev j : ℕ) : ℝ) + (j : ℝ) = 2 * (n : ℝ) := by
    simpa [Fin.val_rev] using congrArg (Nat.cast : ℕ → ℝ) hnat
  have hden : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hden]
  linarith

/-- Every equispaced node lies in `Set.Ioo (-1) 1`. -/
theorem equispacedNode_mem_Ioo (n : ℕ) (j : Fin (2 * n + 1)) :
    equispacedNode n j ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [equispacedNode_def]
  have hden : (0 : ℝ) < n + 1 := by positivity
  have hj_lt : (j : ℝ) + 1 < 2 * (n + 1 : ℝ) := by
    have : (j : ℕ) < 2 * n + 1 := j.isLt
    exact_mod_cast (by omega : j.1 + 1 < 2 * (n + 1))
  constructor
  · have : 0 < ((j : ℝ) + 1) / (n + 1 : ℝ) := by positivity
    linarith
  · have : ((j : ℝ) + 1) / (n + 1 : ℝ) < 2 := (div_lt_iff₀ hden).mpr hj_lt
    linarith

/-- Strict monotonicity of `equispacedNode n`. -/
theorem equispacedNode_strictMono (n : ℕ) : StrictMono (equispacedNode n) := by
  intro a b hab
  rw [equispacedNode_def, equispacedNode_def]
  have hden : (0 : ℝ) < n + 1 := by positivity
  have hab_r : (a : ℝ) < b := by exact_mod_cast Fin.lt_def.mp hab
  linarith [div_lt_div_of_pos_right (by linarith : (a : ℝ) + 1 < b + 1) hden]

/-- Initial interpolation nodes `x_j^init = (1 - ξ) θ_j + ξ (-1 + (j + 1) / (n + 1))` with
`ξ = ω / ((n + 1) π)` from Equation `(4.1)`. -/
noncomputable def initInterpNodes (n : ℕ) (ω : ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  let xi := ω / ((n + 1 : ℝ) * Real.pi)
  (1 - xi) * chebyshevNode n j + xi * equispacedNode n j

/-- Definitional unfolding of `initInterpNodes`. -/
theorem initInterpNodes_def (n : ℕ) (ω : ℝ) (j : Fin (2 * n + 1)) :
    initInterpNodes n ω j =
      (1 - ω / ((n + 1 : ℝ) * Real.pi)) * chebyshevNode n j +
        (ω / ((n + 1 : ℝ) * Real.pi)) * equispacedNode n j := by
  rfl

/-- Mirror symmetry of `initInterpNodes`:
`initInterpNodes n ω (Fin.rev j) = -initInterpNodes n ω j`. -/
theorem initInterpNodes_sym (n : ℕ) (ω : ℝ) (j : Fin (2 * n + 1)) :
    initInterpNodes n ω (Fin.rev j) = -initInterpNodes n ω j := by
  rw [initInterpNodes_def, initInterpNodes_def, chebyshevNode_sym, equispacedNode_sym]
  ring

/-- For `0 ≤ ω ≤ (n + 1) π`, every initial node `initInterpNodes n ω j` lies in `Set.Ioo (-1) 1`.
-/
theorem initInterpNodes_mem_Ioo {n : ℕ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω_le : ω ≤ (n + 1 : ℝ) * Real.pi) (j : Fin (2 * n + 1)) :
    initInterpNodes n ω j ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [initInterpNodes_def]
  set xi : ℝ := ω / ((n + 1 : ℝ) * Real.pi)
  have hden : 0 < (n + 1 : ℝ) * Real.pi := by positivity
  have hxi0 : 0 ≤ xi := div_nonneg hω0 hden.le
  have hxi1 : xi ≤ 1 := (div_le_one hden).mpr hω_le
  have hc := chebyshevNode_mem_Ioo n j
  have he := equispacedNode_mem_Ioo n j
  constructor
  · rcases eq_or_lt_of_le hxi0 with h0 | h0
    · rw [← h0]; simpa using hc.1
    · rcases eq_or_lt_of_le hxi1 with h1 | h1
      · rw [h1]; simpa using he.1
      · have : (1 - xi) * (-1) < (1 - xi) * chebyshevNode n j :=
          mul_lt_mul_of_pos_left hc.1 (by linarith)
        have : xi * (-1) < xi * equispacedNode n j :=
          mul_lt_mul_of_pos_left he.1 h0
        linarith
  · rcases eq_or_lt_of_le hxi0 with h0 | h0
    · rw [← h0]; simpa using hc.2
    · rcases eq_or_lt_of_le hxi1 with h1 | h1
      · rw [h1]; simpa using he.2
      · have : (1 - xi) * chebyshevNode n j < (1 - xi) * 1 :=
          mul_lt_mul_of_pos_left hc.2 (by linarith)
        have : xi * equispacedNode n j < xi * 1 :=
          mul_lt_mul_of_pos_left he.2 h0
        linarith

/-- For `0 ≤ ω ≤ (n + 1) π`, `initInterpNodes n ω` is strictly increasing. -/
theorem initInterpNodes_strictMono {n : ℕ} {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω_le : ω ≤ (n + 1 : ℝ) * Real.pi) : StrictMono (initInterpNodes n ω) := by
  intro a b hab
  rw [initInterpNodes_def, initInterpNodes_def]
  set xi : ℝ := ω / ((n + 1 : ℝ) * Real.pi)
  have hden : 0 < (n + 1 : ℝ) * Real.pi := by positivity
  have hxi0 : 0 ≤ xi := div_nonneg hω0 hden.le
  have hxi1 : xi ≤ 1 := (div_le_one hden).mpr hω_le
  have hc := chebyshevNode_strictMono n hab
  have he := equispacedNode_strictMono n hab
  rcases eq_or_lt_of_le hxi0 with h0 | h0
  · rw [← h0]; simpa using hc
  · rcases eq_or_lt_of_le hxi1 with h1 | h1
    · rw [h1]; simpa using he
    · have h1' : (1 - xi) * chebyshevNode n a < (1 - xi) * chebyshevNode n b :=
        mul_lt_mul_of_pos_left hc (by linarith)
      have h2' : xi * equispacedNode n a < xi * equispacedNode n b :=
        mul_lt_mul_of_pos_left he h0
      linarith

/-- Limiting endpoints of `(4.1)`: at `ω = 0`, `initInterpNodes` equals `chebyshevNode`; at
`ω = (n + 1) π`, it equals `equispacedNode`; and both limits hold continuously as `ω → 0` and
`ω → (n + 1) π`. -/
theorem initInterpNodes_endpoints_and_tendsto (n : ℕ) (j : Fin (2 * n + 1)) :
    initInterpNodes n 0 j = chebyshevNode n j ∧
    initInterpNodes n ((n + 1 : ℝ) * Real.pi) j = equispacedNode n j ∧
    Filter.Tendsto (fun ω ↦ initInterpNodes n ω j) (nhds 0) (nhds (chebyshevNode n j)) ∧
    Filter.Tendsto (fun ω ↦ initInterpNodes n ω j)
      (nhds ((n + 1 : ℝ) * Real.pi)) (nhds (equispacedNode n j)) := by
  have h0 : initInterpNodes n 0 j = chebyshevNode n j := by simp [initInterpNodes_def]
  have hcut : initInterpNodes n ((n + 1 : ℝ) * Real.pi) j = equispacedNode n j := by
    have hne : (n + 1 : ℝ) * Real.pi ≠ 0 := by positivity
    simp [initInterpNodes_def, div_self hne]
  have hcont : Continuous (fun ω : ℝ ↦ initInterpNodes n ω j) := by
    simp only [initInterpNodes_def]
    exact ((continuous_const.sub (continuous_id.div_const _)).mul continuous_const).add
      ((continuous_id.div_const _).mul continuous_const)
  refine ⟨h0, hcut, ?_, ?_⟩
  · simpa [h0] using hcont.tendsto 0
  · simpa [hcut] using hcont.tendsto ((n + 1 : ℝ) * Real.pi)

/-! ### Algorithm 2 (`alg:BRASIL`): Node Correction -/

/-- Extended boundary-augmented interpolation nodes `[-1, x_0, ..., x_{2n}, 1]`. -/
def nodeExt (n : ℕ) (x : Fin (2 * n + 1) → ℝ) (k : Fin (2 * n + 3)) : ℝ :=
  if hk0 : k.1 = 0 then -1
  else if hkl : k.1 = 2 * n + 2 then 1
  else x ⟨k.1 - 1, by omega⟩

@[simp]
theorem nodeExt_zero (n : ℕ) (x : Fin (2 * n + 1) → ℝ) : nodeExt n x 0 = -1 := by
  simp [nodeExt]

@[simp]
theorem nodeExt_last (n : ℕ) (x : Fin (2 * n + 1) → ℝ) :
    nodeExt n x (Fin.last (2 * n + 2)) = 1 := by
  simp [nodeExt]

@[simp]
theorem nodeExt_succ_castSucc (n : ℕ) (x : Fin (2 * n + 1) → ℝ) (j : Fin (2 * n + 1)) :
    nodeExt n x j.castSucc.succ = x j := by
  have hj : j.1 < 2 * n + 1 := j.isLt
  rw [nodeExt]
  split_ifs with h1 h2
  · simp at h1
  · simp at h2; omega
  · congr 1

/-- Mean intermediate error `ε̄` in Line 1 of Algorithm 2 (`alg:BRASIL`). -/
noncomputable def brasilMeanEps (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) : ℝ :=
  (∑ j : Fin (2 * n + 2), ε j) / (2 * n + 2 : ℝ)

/-- Definitional unfolding of `brasilMeanEps`. -/
theorem brasilMeanEps_def (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) :
    brasilMeanEps n ε = (∑ j : Fin (2 * n + 2), ε j) / (2 * n + 2 : ℝ) := by rfl

/-- Maximum absolute deviation `γ̄` in Line 2 of Algorithm 2 (`alg:BRASIL`). -/
noncomputable def brasilMaxAbsDev (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |ε j - brasilMeanEps n ε|)

/-- Definitional unfolding of `brasilMaxAbsDev`. -/
theorem brasilMaxAbsDev_def (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) :
    brasilMaxAbsDev n ε =
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |ε j - brasilMeanEps n ε|) := by rfl

/-- Step factor `σ = min σ_max (κ * γ̄ / (n * ε̄))` in Line 3 of Algorithm 2 (`alg:BRASIL`),
guarded against zero denominator `n * ε̄ = 0`. -/
noncomputable def brasilSigma (n : ℕ) (ε : Fin (2 * n + 2) → ℝ) (σ_max κ : ℝ) : ℝ :=
  min σ_max
    (if (n : ℝ) * brasilMeanEps n ε = 0 then 0
     else κ * brasilMaxAbsDev n ε / ((n : ℝ) * brasilMeanEps n ε))

/-- Rescaled subinterval lengths `ℓ_k` in Line 5 of Algorithm 2 (`alg:BRASIL`), guarded against
`γ̄ = 0`. -/
noncomputable def brasilLengths (n : ℕ) (x : Fin (2 * n + 1) → ℝ)
    (ε : Fin (2 * n + 2) → ℝ) (σ_max κ : ℝ) (k : Fin (2 * n + 2)) : ℝ :=
  (1 - brasilSigma n ε σ_max κ) ^
      (if brasilMaxAbsDev n ε = 0 then 0
       else (ε k - brasilMeanEps n ε) / brasilMaxAbsDev n ε) *
    (nodeExt n x k.succ - nodeExt n x k.castSucc)

/-- Literal printed Line 6 formula of Algorithm 2 (`alg:BRASIL`, L734), which omits the affine
rescaling from `[0, 1]` to `[-1, 1]` and therefore leaves nodes in `[0, 1]` (analyzed in
`Errata.lean`). -/
noncomputable def brasilStepUnrescaled (n : ℕ) (x : Fin (2 * n + 1) → ℝ)
    (ε : Fin (2 * n + 2) → ℝ) (σ_max κ : ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ j.1),
      brasilLengths n x ε σ_max κ k) /
    (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m)

/-- Definitional unfolding of `brasilStepUnrescaled`. -/
theorem brasilStepUnrescaled_def (n : ℕ) (x : Fin (2 * n + 1) → ℝ)
    (ε : Fin (2 * n + 2) → ℝ) (σ_max κ : ℝ) (j : Fin (2 * n + 1)) :
    brasilStepUnrescaled n x ε σ_max κ j =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ j.1),
          brasilLengths n x ε σ_max κ k) /
        (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m) := by
  rfl

/-- Repaired BRASIL interpolation-node correction mapping `[0, 1]` affinely onto `[-1, 1]`:
`x_j' = -1 + 2 * (∑_{k=0}^j ℓ_k / ∑_{m=0}^{2n+1} ℓ_m)`. -/
noncomputable def brasilStep (n : ℕ) (x : Fin (2 * n + 1) → ℝ)
    (ε : Fin (2 * n + 2) → ℝ) (σ_max κ : ℝ) (j : Fin (2 * n + 1)) : ℝ :=
  -1 + 2 * ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ j.1),
      brasilLengths n x ε σ_max κ k) /
    (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m))

/-- Definitional unfolding of `brasilStep`. -/
theorem brasilStep_def (n : ℕ) (x : Fin (2 * n + 1) → ℝ)
    (ε : Fin (2 * n + 2) → ℝ) (σ_max κ : ℝ) (j : Fin (2 * n + 1)) :
    brasilStep n x ε σ_max κ j =
      -1 + 2 * ((∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ j.1),
          brasilLengths n x ε σ_max κ k) /
        (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m)) := by
  rfl

private lemma nodeExt_strictMono {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) :
    StrictMono (nodeExt n x) := by
  have hstep : ∀ k : Fin (2 * n + 2), nodeExt n x k.castSucc < nodeExt n x k.succ := fun k ↦ by
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
    · have hk' : k = 0 := Fin.ext hk0
      subst hk'
      rw [Fin.castSucc_zero, nodeExt_zero]
      have hs : (0 : Fin (2 * n + 2)).succ = (0 : Fin (2 * n + 1)).castSucc.succ := by ext; simp
      rw [hs, nodeExt_succ_castSucc]
      exact (hx_mem 0).1
    · by_cases hk_last : k.1 = 2 * n + 1
      · have hk' : k = Fin.last (2 * n + 1) := Fin.ext hk_last
        subst hk'
        have hc : (Fin.last (2 * n + 1) : Fin (2 * n + 2)).castSucc =
            (Fin.last (2 * n) : Fin (2 * n + 1)).castSucc.succ := by
          rw [Fin.ext_iff]
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]
        have hs : (Fin.last (2 * n + 1) : Fin (2 * n + 2)).succ = Fin.last (2 * n + 2) := by
          rw [Fin.ext_iff]; simp
        rw [hc, hs, nodeExt_succ_castSucc, nodeExt_last]
        exact (hx_mem _).2
      · let j₁ : Fin (2 * n + 1) := ⟨k.1 - 1, by omega⟩
        let j₂ : Fin (2 * n + 1) := ⟨k.1, by omega⟩
        have hc : k.castSucc = j₁.castSucc.succ := by
          rw [Fin.ext_iff]; simp [j₁]; omega
        have hs : k.succ = j₂.castSucc.succ := by
          rw [Fin.ext_iff]; simp [j₂]
        rw [hc, hs, nodeExt_succ_castSucc, nodeExt_succ_castSucc]
        exact hx_mono (Fin.lt_def.mpr (by dsimp [j₁, j₂]; omega))
  exact Fin.strictMono_iff_lt_succ.mpr hstep

private lemma brasilLengths_pos {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {ε : Fin (2 * n + 2) → ℝ} {σ_max κ : ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hσ1 : σ_max < 1) (k : Fin (2 * n + 2)) :
    0 < brasilLengths n x ε σ_max κ k := by
  have h1s : 0 < 1 - brasilSigma n ε σ_max κ := by
    have : brasilSigma n ε σ_max κ ≤ σ_max := min_le_left _ _
    linarith
  have hdx : 0 < nodeExt n x k.succ - nodeExt n x k.castSucc :=
    sub_pos.mpr (nodeExt_strictMono hx_mono hx_mem Fin.castSucc_lt_succ)
  unfold brasilLengths
  exact mul_pos (Real.rpow_pos_of_pos h1s _) hdx

/-- The repaired BRASIL step maps strictly increasing nodes in `(-1, 1)` into `(-1, 1)`. -/
theorem brasilStep_mem_Ioo {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {ε : Fin (2 * n + 2) → ℝ} {σ_max κ : ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hσ1 : σ_max < 1) (j : Fin (2 * n + 1)) :
    brasilStep n x ε σ_max κ j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hpos : ∀ k, 0 < brasilLengths n x ε σ_max κ k :=
    brasilLengths_pos hx_mono hx_mem hσ1
  set S : Finset (Fin (2 * n + 2)) := Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ j.1)
  have h0_mem : (0 : Fin (2 * n + 2)) ∈ S := by simp [S]
  have hnum_pos : 0 < ∑ k ∈ S, brasilLengths n x ε σ_max κ k :=
    Finset.sum_pos (fun k _ ↦ hpos k) ⟨0, h0_mem⟩
  have hlast_not : j.succ ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, not_le]
    omega
  have htot_lt : ∑ k ∈ S, brasilLengths n x ε σ_max κ k <
      ∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m :=
    Finset.sum_lt_sum_of_subset (Finset.subset_univ S) (Finset.mem_univ j.succ)
      hlast_not (hpos j.succ) (fun m _ _ ↦ (hpos m).le)
  have htot_pos : 0 < ∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m :=
    hnum_pos.trans htot_lt
  rw [brasilStep_def]
  have hfrac_pos : 0 < (∑ k ∈ S, brasilLengths n x ε σ_max κ k) /
      (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m) :=
    div_pos hnum_pos htot_pos
  have hfrac_lt : (∑ k ∈ S, brasilLengths n x ε σ_max κ k) /
      (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m) < 1 :=
    (div_lt_one htot_pos).mpr htot_lt
  constructor <;> linarith

/-- The repaired BRASIL step preserves strict monotonicity of interpolation nodes. -/
theorem brasilStep_strictMono {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {ε : Fin (2 * n + 2) → ℝ} {σ_max κ : ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1)
    (hσ1 : σ_max < 1) :
    StrictMono (brasilStep n x ε σ_max κ) := by
  have hpos : ∀ k, 0 < brasilLengths n x ε σ_max κ k :=
    brasilLengths_pos hx_mono hx_mem hσ1
  have htot_pos : 0 < ∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m :=
    Finset.sum_pos (fun k _ ↦ hpos k) ⟨0, Finset.mem_univ 0⟩
  intro a b hab
  set Sa : Finset (Fin (2 * n + 2)) := Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ a.1)
  set Sb : Finset (Fin (2 * n + 2)) := Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ b.1)
  have hab_val : a.1 < b.1 := Fin.lt_def.mp hab
  have hsub : Sa ⊆ Sb := fun k hk ↦ by
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega
  have hb_in : b.castSucc ∈ Sb := by simp [Sb]
  have hb_not : b.castSucc ∉ Sa := by
    simp only [Sa, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, not_le]
    exact hab_val
  have hsum_lt : ∑ k ∈ Sa, brasilLengths n x ε σ_max κ k <
      ∑ k ∈ Sb, brasilLengths n x ε σ_max κ k :=
    Finset.sum_lt_sum_of_subset hsub hb_in hb_not (hpos b.castSucc) (fun k _ _ ↦ (hpos k).le)
  rw [brasilStep_def, brasilStep_def]
  have hdiv_lt : (∑ k ∈ Sa, brasilLengths n x ε σ_max κ k) /
        (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m) <
      (∑ k ∈ Sb, brasilLengths n x ε σ_max κ k) /
        (∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m) :=
    div_lt_div_of_pos_right hsum_lt htot_pos
  linarith

/-- If all subinterval errors are equal (`γ̄ = 0`), `brasilStep` returns the input nodes `x`
unchanged when `0 ≤ σ_max`. -/
theorem brasilStep_eq_self_of_const_eps {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {ε : Fin (2 * n + 2) → ℝ} {σ_max κ : ℝ}
    (hσ0 : 0 ≤ σ_max) (hconst : ∀ k : Fin (2 * n + 2), ε k = ε 0) :
    brasilStep n x ε σ_max κ = x := by
  have hmean : brasilMeanEps n ε = ε 0 := by
    rw [brasilMeanEps, Finset.sum_congr rfl (fun k _ ↦ hconst k), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hden : (2 * n + 2 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hden]
  have hmax0 : brasilMaxAbsDev n ε = 0 := by
    rw [brasilMaxAbsDev]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by simp [hconst k, hmean]) ?_
    exact Finset.le_sup'_of_le _ (Finset.mem_univ 0) (abs_nonneg _)
  have hlen : ∀ k : Fin (2 * n + 2),
      brasilLengths n x ε σ_max κ k = nodeExt n x k.succ - nodeExt n x k.castSucc := fun k ↦ by
    have hsig0 : brasilSigma n ε σ_max κ = 0 := by
      rw [brasilSigma]
      split_ifs
      · exact min_eq_right hσ0
      · rw [hmax0, mul_zero, zero_div]
        exact min_eq_right hσ0
    simp only [brasilLengths, hmax0, ↓reduceIte, hsig0, sub_zero, Real.one_rpow, one_mul]
  have htel : ∀ m : ℕ, (hm : m < 2 * n + 2) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ m),
          (nodeExt n x k.succ - nodeExt n x k.castSucc) =
        nodeExt n x ⟨m + 1, by omega⟩ - (-1) := by
    intro m hm
    induction m with
    | zero =>
        have hf : Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ 0) = {0} := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, Fin.val_zero]
          omega
        rw [hf, Finset.sum_singleton, Fin.castSucc_zero, nodeExt_zero]
        have hs0 : (0 : Fin (2 * n + 2)).succ = ⟨1, by omega⟩ := by ext; rfl
        rw [hs0]
    | succ m ih =>
        let klast : Fin (2 * n + 2) := ⟨m + 1, hm⟩
        have hf : Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ m + 1) =
            insert klast (Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, klast]
          omega
        have hk_not : klast ∉ Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ m) := by
          simp [klast]
        rw [hf, Finset.sum_insert hk_not, ih (by omega)]
        have hk_c : klast.castSucc = ⟨m + 1, by omega⟩ := by ext; rfl
        have hk_s : klast.succ = ⟨m + 2, by omega⟩ := by ext; rfl
        rw [hk_c, hk_s]
        ring
  have htot : ∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m = 2 := by
    rw [Finset.sum_congr rfl (fun m _ ↦ hlen m)]
    have hf : (Finset.univ : Finset (Fin (2 * n + 2))) =
        Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ 2 * n + 1) := by
      ext k; simp; omega
    rw [hf, htel (2 * n + 1) (by omega)]
    have hlast : (⟨2 * n + 1 + 1, by omega⟩ : Fin (2 * n + 3)) = Fin.last (2 * n + 2) := by
      ext; rfl
    rw [hlast, nodeExt_last]
    norm_num
  ext j
  rw [brasilStep_def, htot, Finset.sum_congr rfl (fun k _ ↦ hlen k), htel j.1 (by omega)]
  have hnode : nodeExt n x ⟨j.1 + 1, by omega⟩ = x j := by
    have heq : (⟨j.1 + 1, by omega⟩ : Fin (2 * n + 3)) = j.castSucc.succ := by ext; simp
    rw [heq, nodeExt_succ_castSucc]
  rw [hnode]
  ring

/-- **Mirror symmetry preservation under BRASIL step**: if `x` is strictly increasing in `(-1, 1)`
with `x (Fin.rev j) = -x j`, `σ_max < 1`, and `ε (Fin.rev k) = ε k`, then
`brasilStep n x ε σ_max κ (Fin.rev j) = -brasilStep n x ε σ_max κ j`. -/
theorem brasilStep_sym {n : ℕ} {x : Fin (2 * n + 1) → ℝ}
    {ε : Fin (2 * n + 2) → ℝ} {σ_max κ : ℝ}
    (hx_mono : StrictMono x) (hx_mem : ∀ j, x j ∈ Set.Ioo (-1 : ℝ) 1) (hσ1 : σ_max < 1)
    (hx_sym : ∀ j : Fin (2 * n + 1), x (Fin.rev j) = -x j)
    (hε_sym : ∀ k : Fin (2 * n + 2), ε (Fin.rev k) = ε k)
    (j : Fin (2 * n + 1)) :
    brasilStep n x ε σ_max κ (Fin.rev j) = -brasilStep n x ε σ_max κ j := by
  have hnode_sym : ∀ i : Fin (2 * n + 3), nodeExt n x (Fin.rev i) = -nodeExt n x i := fun i ↦ by
    by_cases hi0 : i.1 = 0
    · have hi' : i = 0 := Fin.ext hi0
      subst hi'
      rw [Fin.rev_zero, nodeExt_last, nodeExt_zero, neg_neg]
    · by_cases hil : i.1 = 2 * n + 2
      · have hi' : i = Fin.last (2 * n + 2) := Fin.ext hil
        subst hi'
        rw [Fin.rev_last, nodeExt_zero, nodeExt_last]
      · let j0 : Fin (2 * n + 1) := ⟨i.1 - 1, by omega⟩
        have hi_eq : i = j0.castSucc.succ := by
          rw [Fin.ext_iff]
          simp only [Fin.val_succ, Fin.val_castSucc]
          dsimp [j0]
          omega
        have hrev_eq : Fin.rev i = (Fin.rev j0).castSucc.succ := by
          have hi_lt := i.isLt
          rw [Fin.ext_iff]
          simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
          dsimp [j0]
          omega
        rw [hrev_eq, hi_eq, nodeExt_succ_castSucc, nodeExt_succ_castSucc, hx_sym j0]
  have hlen_sym : ∀ k : Fin (2 * n + 2),
      brasilLengths n x ε σ_max κ (Fin.rev k) = brasilLengths n x ε σ_max κ k := fun k ↦ by
    unfold brasilLengths
    have hk := k.isLt
    have hc : (Fin.rev k).succ = Fin.rev k.castSucc := by
      rw [Fin.ext_iff]; simp only [Fin.val_succ, Fin.val_rev, Fin.val_castSucc]; omega
    have hs : (Fin.rev k).castSucc = Fin.rev k.succ := by
      rw [Fin.ext_iff]; simp only [Fin.val_castSucc, Fin.val_rev, Fin.val_succ]; omega
    rw [hε_sym k, hc, hs, hnode_sym k.castSucc, hnode_sym k.succ]
    ring_nf
  set S_all : ℝ := ∑ m : Fin (2 * n + 2), brasilLengths n x ε σ_max κ m
  have hS_pos : 0 < S_all := Finset.sum_pos
    (fun k _ ↦ brasilLengths_pos hx_mono hx_mem hσ1 k) ⟨0, Finset.mem_univ 0⟩
  set S_j : Finset (Fin (2 * n + 2)) :=
    Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ j.1)
  set S_rev : Finset (Fin (2 * n + 2)) :=
    Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ k.1 ≤ (Fin.rev j).1)
  have hcomp : S_rev.image Fin.rev = S_jᶜ := by
    ext k
    simp only [Finset.mem_image, S_rev, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_compl, S_j, not_le]
    constructor
    · rintro ⟨m, hm, rfl⟩
      simp only [Fin.val_rev] at hm ⊢
      have hm1 : m.1 < 2 * n + 2 := m.isLt
      have hj1 : j.1 < 2 * n + 1 := j.isLt
      omega
    · intro hk
      refine ⟨Fin.rev k, ?_, Fin.rev_rev k⟩
      simp only [Fin.val_rev]
      have hk1 : k.1 < 2 * n + 2 := k.isLt
      have hj1 : j.1 < 2 * n + 1 := j.isLt
      omega
  have hsum_rev : ∑ k ∈ S_rev, brasilLengths n x ε σ_max κ k =
      S_all - ∑ k ∈ S_j, brasilLengths n x ε σ_max κ k := by
    have hsum1 : ∑ k ∈ S_rev, brasilLengths n x ε σ_max κ k =
        ∑ k ∈ S_rev, brasilLengths n x ε σ_max κ (Fin.rev k) :=
      Finset.sum_congr rfl fun k _ ↦ (hlen_sym k).symm
    rw [hsum1, ← Finset.sum_image (f := brasilLengths n x ε σ_max κ)
      (fun a _ b _ h ↦ Fin.rev_injective h), hcomp]
    have hadd := Finset.sum_add_sum_compl S_j (brasilLengths n x ε σ_max κ)
    dsimp [S_all]
    linarith
  rw [brasilStep_def, brasilStep_def]
  change -1 + 2 * ((∑ k ∈ S_rev, brasilLengths n x ε σ_max κ k) / S_all) =
      -(-1 + 2 * ((∑ k ∈ S_j, brasilLengths n x ε σ_max κ k) / S_all))
  rw [hsum_rev]
  field_simp [hS_pos.ne']
  ring

end Papers.arxiv_2504_10062
