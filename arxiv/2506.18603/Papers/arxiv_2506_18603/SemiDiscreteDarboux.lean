module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18603.SemiDiscreteCascade
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Semi-Discrete Darboux Expansion Theorems (Section 6, Part 1)

This module formalizes the semi-discrete analogues of Lemmas 1–3 and Theorem 7 (Section 6, lines
815–825) of Sergey V. Smirnov, *"Darboux formulae for linear
hyperbolic equations in discrete case"* (`arXiv:2506.18603v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18603.sdFactorH`, `Papers.arxiv_2506_18603.sdFactorK`: semi-discrete
  integrating and recurrence factors for factorizable equations.
* `Papers.arxiv_2506_18603.exists_sdExpansionN_of_hInv_eq_zero`,
  `Papers.arxiv_2506_18603.exists_sdExpansionX_of_kInv_eq_zero`: semi-discrete Lemma 1.
* `Papers.arxiv_2506_18603.exists_hInv_eq_zero_le_of_sdExpansionN`,
  `Papers.arxiv_2506_18603.exists_kInv_eq_zero_le_of_sdExpansionX`: semi-discrete Lemma 2.
* `Papers.arxiv_2506_18603.laplaceForward_sdGeneral_expansion`,
  `Papers.arxiv_2506_18603.laplaceBackward_sdGeneral_expansion`: semi-discrete Lemma 3.
* `Papers.arxiv_2506_18603.theorem7_forward`, `Papers.arxiv_2506_18603.theorem7_converse`,
  `Papers.arxiv_2506_18603.theorem7_converse_exact`,
  `Papers.arxiv_2506_18603.theorem7_nonminimal_order_counterexample`: Theorem 7 and minimal-order
  sharpness counterexample.

## Formalization Notes

In Section 6 (lines 815–825), the converse direction of Theorem 7 requires the expansion
`(r, s)` to be minimal (`A_0 ≠ 0, A_r ≠ 0, B_0 ≠ 0, B_s ≠ 0` and non-vanishing intermediate
Laplace invariants `h_j ≠ 0` for `j < r`, `k_{-i} ≠ 0` for `i < s`); without minimality, the
Laplace series can terminate strictly earlier (`theorem7_nonminimal_order_counterexample`).
-/

public section

open Matrix

namespace Papers.arxiv_2506_18603

/-! ### 4. Semi-Discrete Analogues of Lemmas 1–3 and Theorem 7 -/

private lemma isSmooth_a {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth) :
    IsSemiDiscreteSmooth L.a := (L.isSmooth_iff.mp hL).1

private lemma isSmooth_b {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth) (n : ℤ) :
    IsSmoothReal (L.b n) := (isSemiDiscreteSmooth_iff _).mp (L.isSmooth_iff.mp hL).2.1 n

private lemma isSmoothReal_const (c : ℝ) : IsSmoothReal (fun _ : ℝ ↦ c) :=
  (isSmoothReal_iff _).mpr contDiff_const

private lemma isSmoothReal_sub {f g : ℝ → ℝ} (hf : IsSmoothReal f) (hg : IsSmoothReal g) :
    IsSmoothReal (f - g) :=
  (isSmoothReal_iff _).mpr (((isSmoothReal_iff _).mp hf).sub ((isSmoothReal_iff _).mp hg))

private lemma isSmoothReal_mul {f g : ℝ → ℝ} (hf : IsSmoothReal f) (hg : IsSmoothReal g) :
    IsSmoothReal (f * g) :=
  (isSmoothReal_iff _).mpr (((isSmoothReal_iff _).mp hf).mul ((isSmoothReal_iff _).mp hg))

private lemma isSmoothReal_neg {f : ℝ → ℝ} (hf : IsSmoothReal f) :
    IsSmoothReal (-f) :=
  (isSmoothReal_iff _).mpr ((isSmoothReal_iff _).mp hf).neg

private lemma isSemiDiscreteSmooth_sub {ψ₁ ψ₂ : ℤ → ℝ → ℝ}
    (h1 : IsSemiDiscreteSmooth ψ₁) (h2 : IsSemiDiscreteSmooth ψ₂) :
    IsSemiDiscreteSmooth (ψ₁ - ψ₂) :=
  (isSemiDiscreteSmooth_iff _).mpr fun n ↦
    isSmoothReal_sub ((isSemiDiscreteSmooth_iff _).mp h1 n) ((isSemiDiscreteSmooth_iff _).mp h2 n)

/-- Integrating factor `exp (-∫_0^x b_{n-1}(t) dt)` solving `(∂_x + b_{n-1}) ψ = 0`. -/
noncomputable def sdFactorH (L : SemiDiscreteHyperbolicOp) (n : ℤ) (x : ℝ) : ℝ :=
  Real.exp (-∫ t in (0 : ℝ)..x, L.b (n - 1) t)

/-- Definitional unfolding of `sdFactorH`. -/
@[simp, grind =] theorem sdFactorH_apply (L : SemiDiscreteHyperbolicOp) (n : ℤ) (x : ℝ) :
    sdFactorH L n x = Real.exp (-∫ t in (0 : ℝ)..x, L.b (n - 1) t) := by
  delta sdFactorH; rfl

private lemma isSemiDiscreteSmooth_sdFactorH {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth) :
    IsSemiDiscreteSmooth (sdFactorH L) :=
  (isSemiDiscreteSmooth_iff _).mpr fun n ↦
    isSmoothReal_eq ((isSmoothReal_iff _).mpr
      ((isSmoothReal_iff _).mp (isSmoothReal_antiDeriv (isSmooth_b hL (n - 1)))).neg.exp)
      (sdFactorH_apply L n)

private lemma forwardDarbouxOp_sdFactorH_mul {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    L.forwardDarbouxOp (fun n' x' ↦ sdFactorH L n' x' * N n') n x = 0 := by
  have hd : HasDerivAt (fun x' ↦ sdFactorH L n x' * N n)
      (-L.b (n - 1) x * sdFactorH L n x * N n) x := by
    simpa [sdFactorH_apply, mul_comm, mul_assoc] using
      (hasDerivAt_antiDeriv (isSmooth_b hL (n - 1)) x).neg.exp.mul_const (N n)
  rw [L.forwardDarbouxOp_apply, hd.deriv]; ring

/-- Solution of `(∂_x + b_{n-1}) ψ = 0` via the integrating factor `sdFactorH`. -/
theorem eq_sdFactorH_mul_of_forwardDarbouxOp_eq_zero {L : SemiDiscreteHyperbolicOp}
    (hL : L.IsSmooth) {ψ : ℤ → ℝ → ℝ} (hψ : IsSemiDiscreteSmooth ψ)
    (hfwd : ∀ n x, L.forwardDarbouxOp ψ n x = 0) (n : ℤ) (x : ℝ) :
    ψ n x = sdFactorH L n x * ψ n 0 := by
  let E : ℝ → ℝ := fun x' ↦ ∫ t in (0 : ℝ)..x', L.b (n - 1) t
  let g : ℝ → ℝ := fun x' ↦ Real.exp (E x') * ψ n x'
  have hg : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have ht := hfwd n t; rw [L.forwardDarbouxOp_apply] at ht
    refine ((hasDerivAt_antiDeriv (isSmooth_b hL (n - 1)) t).exp.mul
      (sd_diff hψ n t).hasDerivAt).congr_deriv ?_
    change Real.exp (E t) * L.b (n - 1) t * ψ n t + Real.exp (E t) * deriv (ψ n) t = 0
    linear_combination Real.exp (E t) * ht
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) x 0
  have hE0 : E 0 = 0 := intervalIntegral.integral_same
  simp only [g, hE0, Real.exp_zero, one_mul] at hc
  rw [sdFactorH_apply, Real.exp_neg, eq_inv_mul_iff_mul_eq₀ (Real.exp_ne_zero _)]; exact hc

/-- Homogeneous recurrence factor `solveRec1D (-a_•(x)) 1 n` solving `(T_n + a_n) ψ = 0`. -/
noncomputable def sdFactorK (L : SemiDiscreteHyperbolicOp) (n : ℤ) (x : ℝ) : ℝ :=
  solveRec1D (fun n' ↦ -L.a n' x) 1 n

/-- Definitional unfolding of `sdFactorK`. -/
@[simp, grind =] theorem sdFactorK_apply (L : SemiDiscreteHyperbolicOp) (n : ℤ) (x : ℝ) :
    sdFactorK L n x = solveRec1D (fun n' ↦ -L.a n' x) 1 n := by
  delta sdFactorK; rfl

private lemma sdFactorK_ne_zero {L : SemiDiscreteHyperbolicOp} (hnd : L.IsNonDegenerate)
    (n : ℤ) (x : ℝ) : sdFactorK L n x ≠ 0 :=
  solveRec1D_ne_zero (fun n' ↦ neg_ne_zero.mpr (nd_at hnd n' x)) one_ne_zero n

private lemma isSemiDiscreteSmooth_sdFactorK {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (hnd : L.IsNonDegenerate) : IsSemiDiscreteSmooth (sdFactorK L) :=
  (isSemiDiscreteSmooth_iff _).mpr fun n ↦
    isSmoothReal_eq (isSmoothReal_solveRec1D
      ((isSemiDiscreteSmooth_iff _).mpr fun m ↦
        isSmoothReal_neg ((isSemiDiscreteSmooth_iff _).mp (isSmooth_a hL) m))
      (fun m x ↦ neg_ne_zero.mpr (nd_at hnd m x)) 1 n) (sdFactorK_apply L n)

private lemma backwardDarbouxOp_sdFactorK_mul {L : SemiDiscreteHyperbolicOp}
    (hnd : L.IsNonDegenerate) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.backwardDarbouxOp (fun n' x' ↦ sdFactorK L n' x' * X x') n x = 0 := by
  have hr0 : ∀ n', -L.a n' x ≠ 0 := fun n' ↦ neg_ne_zero.mpr (nd_at hnd n' x)
  simp only [L.backwardDarbouxOp_apply, sdFactorK_apply, solveRec1D_add_one hr0 1 n]; ring

private lemma eq_sdFactorK_mul_of_backwardDarbouxOp_eq_zero {L : SemiDiscreteHyperbolicOp}
    (hnd : L.IsNonDegenerate) {ψ : ℤ → ℝ → ℝ} (hbwd : ∀ n x, L.backwardDarbouxOp ψ n x = 0)
    (n : ℤ) (x : ℝ) : ψ n x = sdFactorK L n x * ψ 0 x := by
  have hr0 : ∀ n', -L.a n' x ≠ 0 := fun n' ↦ neg_ne_zero.mpr (nd_at hnd n' x)
  have hrec : ∀ n', ψ (n' + 1) x = -L.a n' x * ψ n' x := fun n' ↦ by
    have h := hbwd n' x; rw [L.backwardDarbouxOp_apply] at h; linarith
  rw [eq_solveRec1D_of_add_one (u := fun n' ↦ ψ n' x) hr0 hrec n,
    solveRec1D_eq_mul_one (fun n' ↦ -L.a n' x) (ψ 0 x) n, mul_comm, sdFactorK_apply]

private noncomputable def sdCascadeCoeffsN (L : SemiDiscreteHyperbolicOp) :
    ∀ r : ℕ, (ℤ → ℝ → ℝ) → Fin (r + 1) → ℤ → ℝ → ℝ
  | 0, β, _ => β
  | r + 1, β, k => sdFwdInvCoeffN L (sdCascadeCoeffsN L.laplaceForward r β) k

private lemma sdCascadeCoeffsN_smooth_and_nz (L : SemiDiscreteHyperbolicOp) (r : ℕ)
    (β : ℤ → ℝ → ℝ) (hL : L.IsSmooth) (hnd : L.IsNonDegenerate) (hβS : IsSemiDiscreteSmooth β)
    (hβ0 : ∀ n x, β n x ≠ 0) (hh : ∀ j < r, ∀ n x, (L.laplaceSeriesPos j).hInv n x ≠ 0) :
    (∀ i, IsSemiDiscreteSmooth (sdCascadeCoeffsN L r β i)) ∧
    (∀ n x, sdCascadeCoeffsN L r β 0 n x ≠ 0) ∧
    (∀ n x, sdCascadeCoeffsN L r β (Fin.last r) n x ≠ 0) := by
  induction r generalizing L with
  | zero => exact ⟨fun _ ↦ hβS, hβ0, hβ0⟩
  | succ r ih =>
    have hh0 := hh 0 (Nat.zero_lt_succ r)
    have hh0' : ∀ n x, L.hInv n x ≠ 0 := fun n x ↦ by
      simpa [L.laplaceSeriesPos_zero] using hh0 n x
    obtain ⟨hS, h0, hlast⟩ := ih L.laplaceForward (sd_laplaceForward_isSmooth hL hnd hh0')
      (SemiDiscreteHyperbolicOp.laplaceForward_isNonDegenerate hnd) fun j hj n x ↦ by
        rw [← laplaceSeriesPos_shift]; exact hh (j + 1) (by omega) n x
    refine ⟨fun i ↦ isSemiDiscreteSmooth_sdFwdInvCoeffN hL hnd hh0' hS i, fun n x ↦ ?_,
      fun n x ↦ ?_⟩
    · simp only [sdCascadeCoeffsN, sdFwdInvCoeffN_apply, sdBwdCoeffN_apply, sdShiftCoeff_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (nd_at hnd n x) (hh0' n x))))
        (mul_ne_zero (nd_at hnd n x) (h0 n x))
    · simp only [sdCascadeCoeffsN, sdFwdInvCoeffN_apply, sdBwdCoeffN_apply, sdShiftCoeff_last]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (nd_at hnd n x) (hh0' n x))))
        (hlast (n + 1) x)

private lemma semiDiscreteCascadeInvPos_mul_N (L : SemiDiscreteHyperbolicOp) (r : ℕ)
    (β : ℤ → ℝ → ℝ) (N : ℤ → ℝ) :
    semiDiscreteCascadeInvPos L r (fun n x ↦ β n x * N n) =
      semiDiscreteDarbouxExpansionN (sdCascadeCoeffsN L r β) N := by
  induction r generalizing L with
  | zero => ext n x; simp [sdCascadeCoeffsN, semiDiscreteDarbouxExpansionN_apply]
  | succ r ih =>
    rw [semiDiscreteCascadeInvPos_shift, ih L.laplaceForward]
    ext n x; exact forwardDarbouxInvOp_sdExpansionN L (sdCascadeCoeffsN L.laplaceForward r β) N n x

private noncomputable def sdCascadeCoeffsX (L : SemiDiscreteHyperbolicOp) :
    ∀ s : ℕ, (ℤ → ℝ → ℝ) → Fin (s + 1) → ℤ → ℝ → ℝ
  | 0, α, _ => α
  | s + 1, α, m => sdBwdInvCoeffX L (sdCascadeCoeffsX L.laplaceBackward s α) m

private lemma sdCascadeCoeffsX_isSmooth (L : SemiDiscreteHyperbolicOp) (s : ℕ) (α : ℤ → ℝ → ℝ)
    (hL : L.IsSmooth) (hnd : L.IsNonDegenerate) (hαS : IsSemiDiscreteSmooth α)
    (hk : ∀ i < s, ∀ n x, (L.laplaceSeriesNeg i).kInv n x ≠ 0) :
    ∀ j, IsSemiDiscreteSmooth (sdCascadeCoeffsX L s α j) := by
  induction s generalizing L with
  | zero => intro _; exact hαS
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hk0' : ∀ n x, L.kInv n x ≠ 0 := fun n x ↦ by
      simpa [L.laplaceSeriesNeg_zero] using hk0 n x
    exact isSemiDiscreteSmooth_sdBwdInvCoeffX hL hnd hk0'
      (ih L.laplaceBackward (sd_laplaceBackward_isSmooth hL hnd hk0')
        (SemiDiscreteHyperbolicOp.laplaceBackward_isNonDegenerate hnd hk0') fun i hi n x ↦ by
          rw [← laplaceSeriesNeg_shift]; exact hk (i + 1) (by omega) n x)

private lemma sdCascadeCoeffsX_last_ne_zero (L : SemiDiscreteHyperbolicOp) (s : ℕ)
    (α : ℤ → ℝ → ℝ) (hnd : L.IsNonDegenerate) (hα0 : ∀ n x, α n x ≠ 0)
    (hk : ∀ i < s, ∀ n x, (L.laplaceSeriesNeg i).kInv n x ≠ 0) (n : ℤ) (x : ℝ) :
    sdCascadeCoeffsX L s α (Fin.last s) n x ≠ 0 := by
  induction s generalizing L with
  | zero => exact hα0 n x
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hk0' : ∀ n x, L.kInv n x ≠ 0 := fun n x ↦ by
      simpa [L.laplaceSeriesNeg_zero] using hk0 n x
    have hlast := ih L.laplaceBackward
      (SemiDiscreteHyperbolicOp.laplaceBackward_isNonDegenerate hnd hk0') fun i hi n' x' ↦ by
        rw [← laplaceSeriesNeg_shift]; exact hk (i + 1) (by omega) n' x'
    simp only [sdCascadeCoeffsX, sdBwdInvCoeffX_apply, sdShiftCoeff_last]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (nd_at hnd n x) (hk0' n x)))) hlast

private lemma semiDiscreteCascadeInvNeg_mul_X (L : SemiDiscreteHyperbolicOp) (s : ℕ)
    (α : ℤ → ℝ → ℝ) (hL : L.IsSmooth) (hnd : L.IsNonDegenerate) (hαS : IsSemiDiscreteSmooth α)
    (hk : ∀ i < s, ∀ n x, (L.laplaceSeriesNeg i).kInv n x ≠ 0) (X : ℝ → ℝ) (hX : IsSmoothReal X) :
    semiDiscreteCascadeInvNeg L s (fun n x ↦ α n x * X x) =
      semiDiscreteDarbouxExpansionX (sdCascadeCoeffsX L s α) X := by
  induction s generalizing L with
  | zero => ext n x; simp [sdCascadeCoeffsX, semiDiscreteDarbouxExpansionX_apply]
  | succ s ih =>
    have hk0 := hk 0 (Nat.zero_lt_succ s)
    have hk0' : ∀ n x, L.kInv n x ≠ 0 := fun n x ↦ by
      simpa [L.laplaceSeriesNeg_zero] using hk0 n x
    have hk1 : ∀ i < s, ∀ n x, (L.laplaceBackward.laplaceSeriesNeg i).kInv n x ≠ 0 :=
      fun i hi n x ↦ by rw [← laplaceSeriesNeg_shift]; exact hk (i + 1) (by omega) n x
    have hL1 := sd_laplaceBackward_isSmooth hL hnd hk0'
    have hnd1 := SemiDiscreteHyperbolicOp.laplaceBackward_isNonDegenerate hnd hk0'
    have hBS := sdCascadeCoeffsX_isSmooth L.laplaceBackward s α hL1 hnd1 hαS hk1
    rw [semiDiscreteCascadeInvNeg_shift, ih L.laplaceBackward hL1 hnd1 hk1]
    ext n x
    exact backwardDarbouxInvOp_sdExpansionX L (sdCascadeCoeffsX L.laplaceBackward s α) X n x
      (fun j ↦ sd_diff (hBS j) n x) (fun j ↦ sm_diff (isSmoothReal_iterDeriv hX j.val) x)

/-- **Lemma 1 (positive termination)**: if `h_r = 0` at `L_r = L₀.laplaceSeriesPos r`, then
`L₀ ψ = 0` admits a pure-`N` Darboux expansion of order `r` with nowhere-zero boundary
coefficients `A 0` and `A (Fin.last r)`. -/
theorem exists_sdExpansionN_of_hInv_eq_zero (L₀ : SemiDiscreteHyperbolicOp) (r : ℕ)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate)
    (hh_nz : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hh_term : ∀ n x, (L₀.laplaceSeriesPos r).hInv n x = 0) :
    ∃ A : Fin (r + 1) → ℤ → ℝ → ℝ,
      (∀ i, IsSemiDiscreteSmooth (A i)) ∧
      (∀ n x, A 0 n x ≠ 0) ∧ (∀ n x, A (Fin.last r) n x ≠ 0) ∧
      (∀ N : ℤ → ℝ, L₀.IsSolution (semiDiscreteDarbouxExpansionN A N)) := by
  let Lr := L₀.laplaceSeriesPos r
  have hLrS := sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd r hh_nz
  have hLrnd := SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd r
  let β := sdFactorH Lr
  have hβS := isSemiDiscreteSmooth_sdFactorH hLrS
  obtain ⟨hAS, hA0, hAr⟩ := sdCascadeCoeffsN_smooth_and_nz L₀ r β hL₀ hnd hβS
    (fun _ _ ↦ Real.exp_ne_zero _) hh_nz
  refine ⟨sdCascadeCoeffsN L₀ r β, hAS, hA0, hAr, fun N ↦ ?_⟩
  rw [← semiDiscreteCascadeInvPos_mul_N L₀ r β N]
  have hsolLr : Lr.IsSolution (fun n x ↦ β n x * N n) := (Lr.isSolution_iff _).mpr fun n x ↦ by
    rw [Lr.eval_eq_opT_forwardDarbouxOp_add_hInv _ n x (nd_at hLrnd n x), Lr.opT_apply,
      forwardDarbouxOp_sdFactorH_mul hLrS N (n + 1) x,
      forwardDarbouxOp_sdFactorH_mul hLrS N n x, hh_term n x]; ring
  exact hsolLr.semiDiscreteCascadeInvPos
    (fun j hj n x ↦ mul_ne_zero
      (nd_at (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd j) n x)
      (hh_nz j hj n x))
    (fun j hj n x ↦ sd_diff (isSmooth_a (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd j
      fun i hi ↦ hh_nz i (by omega))) n x)
    (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_hTilde
      (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd j fun i hi ↦ hh_nz i (by omega))) n x)
    (fun j hj n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadeInvPos
      (L₀.laplaceSeriesPos (j + 1))
      (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd (j + 1) fun i hi ↦ hh_nz i (by omega))
      (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd (j + 1)) (r - (j + 1))
      (fun i hi n' x' ↦ by
        rw [laplaceSeriesPos_add_idx]; exact hh_nz (j + 1 + i) (by omega) n' x')
      _ ((isSemiDiscreteSmooth_iff _).mpr fun n' ↦
        isSmoothReal_mul ((isSemiDiscreteSmooth_iff _).mp hβS n') (isSmoothReal_const (N n')))) n x)

/-- **Lemma 1 (negative termination)**: if `k_{-s} = 0` at `L_{-s} = L₀.laplaceSeriesNeg s`,
then `L₀ ψ = 0` admits a pure-`X` Darboux expansion of order `s` with nowhere-zero top
coefficient `B (Fin.last s)`. -/
theorem exists_sdExpansionX_of_kInv_eq_zero (L₀ : SemiDiscreteHyperbolicOp) (s : ℕ)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate)
    (hk_nz : ∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0)
    (hk_term : ∀ n x, (L₀.laplaceSeriesNeg s).kInv n x = 0) :
    ∃ B : Fin (s + 1) → ℤ → ℝ → ℝ,
      (∀ j, IsSemiDiscreteSmooth (B j)) ∧
      (∀ n x, B (Fin.last s) n x ≠ 0) ∧
      (∀ X : ℝ → ℝ, IsSmoothReal X → L₀.IsSolution (semiDiscreteDarbouxExpansionX B X)) := by
  let Ls := L₀.laplaceSeriesNeg s
  have hLsS := sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd s hk_nz
  have hLsnd := laplaceSeriesNeg_isNonDegenerate hnd hk_nz s le_rfl
  let α := sdFactorK Ls
  have hαS := isSemiDiscreteSmooth_sdFactorK hLsS hLsnd
  refine ⟨sdCascadeCoeffsX L₀ s α, sdCascadeCoeffsX_isSmooth L₀ s α hL₀ hnd hαS hk_nz,
    sdCascadeCoeffsX_last_ne_zero L₀ s α hnd (sdFactorK_ne_zero hLsnd) hk_nz, fun X hX ↦ ?_⟩
  rw [← semiDiscreteCascadeInvNeg_mul_X L₀ s α hL₀ hnd hαS hk_nz X hX]
  have hsolLs : Ls.IsSolution (fun n x ↦ α n x * X x) := (Ls.isSolution_iff _).mpr fun n x ↦ by
    rw [Ls.eval_eq_opX_backwardDarbouxOp_add_kInv _ n x (nd_at hLsnd n x)
      ((sd_diff hαS (n + 1) x).mul (sm_diff hX x)) (sd_diff (isSmooth_a hLsS) n x)
      ((sd_diff hαS n x).mul (sm_diff hX x)), Ls.opX_apply,
      show Ls.backwardDarbouxOp (fun n' x' ↦ α n' x' * X x') n = fun _ ↦ 0 from
        funext (backwardDarbouxOp_sdFactorK_mul hLsnd X n), deriv_const]
    dsimp only [Ls]; rw [hk_term n x]; simp
  exact hsolLs.semiDiscreteCascadeInvNeg
    (fun i hi n x ↦ mul_ne_zero
      (nd_at (laplaceSeriesNeg_isNonDegenerate hnd hk_nz i (Nat.le_of_lt hi)) n x) (hk_nz i hi n x))
    (fun i hi n x ↦ sd_diff (isSmooth_a (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd i
      fun j hj ↦ hk_nz j (by omega))) n x)
    (fun i hi n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadeInvNeg
      (L₀.laplaceSeriesNeg i)
      (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd i fun j hj ↦ hk_nz j (by omega))
      (laplaceSeriesNeg_isNonDegenerate hnd hk_nz i (Nat.le_of_lt hi)) (s - i)
      (fun j hj n' x' ↦ by rw [laplaceSeriesNeg_add_idx]; exact hk_nz (i + j) (by omega) n' x')
      _ ((isSemiDiscreteSmooth_iff _).mpr fun n' ↦
        isSmoothReal_mul ((isSemiDiscreteSmooth_iff _).mp hαS n') hX)) n x)

/-- Vanishing of all `N`-expansion evaluation coefficients for a solution family. -/
theorem evalCoeffN_eq_zero {L₀ : SemiDiscreteHyperbolicOp} {r : ℕ}
    {A : Fin (r + 1) → ℤ → ℝ → ℝ} (hA : ∀ i, IsSemiDiscreteSmooth (A i))
    (hsol : ∀ N : ℤ → ℝ, L₀.IsSolution (semiDiscreteDarbouxExpansionN A N)) :
    ∀ k : Fin (r + 2), ∀ n x, sdEvalCoeffN L₀ A k n x = 0 := fun k n x ↦
  eq_zero_of_sum_shift_pointwise n (fun N ↦ by
    rw [← eval_sdExpansionN L₀ A N n x (fun i ↦ sd_diff (hA i) n x)
      (fun i ↦ sd_diff (hA i) (n + 1) x)]
    exact sol_at (hsol N) n x) k

/-- Vanishing of all `X`-expansion evaluation coefficients for a solution family. -/
theorem evalCoeffX_eq_zero {L₀ : SemiDiscreteHyperbolicOp} {s : ℕ}
    {B : Fin (s + 1) → ℤ → ℝ → ℝ} (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (hsol : ∀ X : ℝ → ℝ, IsSmoothReal X → L₀.IsSolution (semiDiscreteDarbouxExpansionX B X)) :
    ∀ m : Fin (s + 2), ∀ n x, sdEvalCoeffX L₀ B m n x = 0 := fun m n x ↦
  eq_zero_of_sum_iterDeriv_eq_zero x (fun X hX ↦ by
    rw [← eval_sdExpansionX L₀ B X n x (fun j ↦ sd_diff (hB j) n x)
      (fun j ↦ sd_diff (hB j) (n + 1) x)
      (fun j ↦ sm_diff (isSmoothReal_iterDeriv hX j.val) x)]
    exact sol_at (hsol X hX) n x) m

/-- Top coefficient `A_r` of a pure-`N` Darboux expansion lies in `ker(∂_x + b_{n-1})`. -/
theorem forwardDarbouxOp_sdLast_eq_zero {L₀ : SemiDiscreteHyperbolicOp} {r : ℕ}
    {A : Fin (r + 1) → ℤ → ℝ → ℝ}
    (heval : ∀ k : Fin (r + 2), ∀ n x, sdEvalCoeffN L₀ A k n x = 0) (n : ℤ) (x : ℝ) :
    L₀.forwardDarbouxOp (A (Fin.last r)) n x = 0 := by
  have h0 := heval (Fin.last (r + 1)) (n - 1) x
  rw [sdEvalCoeffN_apply, sdShiftCoeff_last, sub_add_cancel] at h0; exact h0

/-- Top coefficient `B_s` of a pure-`X` Darboux expansion lies in `ker(T_n + a_n)`. -/
theorem backwardDarbouxOp_sdLast_eq_zero {L₀ : SemiDiscreteHyperbolicOp} {s : ℕ}
    {B : Fin (s + 1) → ℤ → ℝ → ℝ}
    (heval : ∀ m : Fin (s + 2), ∀ n x, sdEvalCoeffX L₀ B m n x = 0) (n : ℤ) (x : ℝ) :
    L₀.backwardDarbouxOp (B (Fin.last s)) n x = 0 := by
  have h0 := heval (Fin.last (s + 1)) n x
  rw [sdEvalCoeffX_apply, sdShiftCoeff_last] at h0; exact h0

/-- Relation for the penultimate `N`-expansion coefficient under `∂_x + b_{n-1}`. -/
theorem forwardDarbouxOp_sdPenult_eq {L₀ : SemiDiscreteHyperbolicOp} {r : ℕ}
    {A : Fin (r + 2) → ℤ → ℝ → ℝ}
    (heval : ∀ k : Fin (r + 3), ∀ n x, sdEvalCoeffN L₀ A k n x = 0) (n : ℤ) (x : ℝ) :
    L₀.forwardDarbouxOp (A (Fin.last r).castSucc) n x =
      -L₀.hTilde (n - 1) x * A (Fin.last (r + 1)) (n - 1) x := by
  have htop := forwardDarbouxOp_sdLast_eq_zero heval (n - 1) x
  rw [L₀.forwardDarbouxOp_apply] at htop
  have hpen := heval ⟨r + 1, by omega⟩ (n - 1) x
  simp only [sdEvalCoeffN_apply, sdShiftCoeff_apply, Nat.zero_lt_succ, ↓reduceIte,
    Nat.add_sub_cancel, sub_add_cancel, Nat.lt_succ_self, ↓reduceDIte] at hpen
  have hcast : (⟨r, by omega⟩ : Fin (r + 2)) = (Fin.last r).castSucc := by ext; simp [Fin.last]
  have hlast : (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := by ext; simp [Fin.last]
  rw [hcast, hlast] at hpen; rw [L₀.hTilde_apply]
  linear_combination hpen - L₀.a (n - 1) x * htop

/-- Relation for the penultimate `X`-expansion coefficient under `T_n + a_n`. -/
theorem backwardDarbouxOp_sdPenult_eq {L₀ : SemiDiscreteHyperbolicOp} (hL₀ : L₀.IsSmooth)
    {s : ℕ} {B : Fin (s + 2) → ℤ → ℝ → ℝ} (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (heval : ∀ m : Fin (s + 3), ∀ n x, sdEvalCoeffX L₀ B m n x = 0) (n : ℤ) (x : ℝ) :
    L₀.backwardDarbouxOp (B (Fin.last s).castSucc) n x =
      -L₀.kTilde n x * B (Fin.last (s + 1)) n x := by
  have hpen := heval ⟨s + 1, by omega⟩ n x
  simp only [sdEvalCoeffX_apply, sdShiftCoeff_apply, Nat.zero_lt_succ, ↓reduceIte,
    Nat.add_sub_cancel, Nat.lt_succ_self, ↓reduceDIte] at hpen
  have hcast : (⟨s, by omega⟩ : Fin (s + 2)) = (Fin.last s).castSucc := by ext; simp [Fin.last]
  have hlast : (⟨s + 1, by omega⟩ : Fin (s + 2)) = Fin.last (s + 1) := by ext; simp [Fin.last]
  rw [hcast, hlast] at hpen
  have hev := L₀.eval_eq_opX_backwardDarbouxOp_add_kTilde (B (Fin.last (s + 1))) n x
    (sd_diff (hB _) (n + 1) x) (sd_diff (isSmooth_a hL₀) n x) (sd_diff (hB _) n x)
  have hox : L₀.opX (L₀.backwardDarbouxOp (B (Fin.last (s + 1)))) n x = 0 := by
    rw [L₀.opX_apply, show L₀.backwardDarbouxOp (B (Fin.last (s + 1))) n = fun _ ↦ 0 from
      funext (backwardDarbouxOp_sdLast_eq_zero heval n), deriv_const]; simp
  rw [hox, zero_add] at hev; linarith

/-- **Lemma 2 (positive termination)**: if `L₀` admits a pure-`N` Darboux expansion of order `r`
with nowhere-zero top coefficient `A (Fin.last r)`, then `h_p = 0` for some `p ≤ r`. -/
theorem exists_hInv_eq_zero_le_of_sdExpansionN (L₀ : SemiDiscreteHyperbolicOp) (r : ℕ)
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate)
    (hA : ∀ i, IsSemiDiscreteSmooth (A i)) (hAr : ∀ n x, A (Fin.last r) n x ≠ 0)
    (hsol : ∀ N : ℤ → ℝ, L₀.IsSolution (semiDiscreteDarbouxExpansionN A N))
    (hh_dich : ∀ j < r,
      (∀ n x, (L₀.laplaceSeriesPos j).hInv n x = 0) ∨
        (∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0)) :
    ∃ p ≤ r,
      (∀ n x, (L₀.laplaceSeriesPos p).hInv n x = 0) ∧
        (∀ j < p, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0) := by
  induction r generalizing L₀ with
  | zero =>
    refine ⟨0, le_rfl, fun n x ↦ ?_, fun j hj ↦ by omega⟩
    rw [L₀.laplaceSeriesPos_zero]
    have hev := evalCoeffN_eq_zero hA hsol
    have h0 := hev 0 n x; rw [sdEvalCoeffN_apply, sdShiftCoeff_zero] at h0
    have htop := forwardDarbouxOp_sdLast_eq_zero hev n x
    rw [L₀.forwardDarbouxOp_apply, show (Fin.last 0 : Fin 1) = 0 from rfl] at htop
    have hsub : deriv (A 0 n) x = -L₀.b (n - 1) x * A 0 n x := by linarith
    rw [hsub] at h0
    have hmul : L₀.a n x * L₀.hInv n x * A 0 n x = 0 := by
      rw [L₀.hInv_apply]; field_simp [nd_at hnd n x]; linarith
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hAr n x))).resolve_left
      (nd_at hnd n x)
  | succ r ih =>
    rcases hh_dich 0 (Nat.zero_lt_succ r) with hh0 | hh0
    · exact ⟨0, Nat.zero_le _, hh0, fun j hj ↦ by omega⟩
    · have hh0' : ∀ n x, L₀.hInv n x ≠ 0 := fun n x ↦ by
        simpa [L₀.laplaceSeriesPos_zero] using hh0 n x
      have hhT := hT_nz hnd hh0'
      have hev := evalCoeffN_eq_zero hA hsol
      have htop := forwardDarbouxOp_sdLast_eq_zero hev
      let A₁ : Fin (r + 1) → ℤ → ℝ → ℝ := fun i ↦ L₀.forwardDarbouxOp (A i.castSucc)
      have hA₁r : ∀ n x, A₁ (Fin.last r) n x ≠ 0 := fun n x ↦ by
        change L₀.forwardDarbouxOp (A (Fin.last r).castSucc) n x ≠ 0
        rw [forwardDarbouxOp_sdPenult_eq hev n x]
        exact mul_ne_zero (neg_ne_zero.mpr (hhT (n - 1) x)) (hAr (n - 1) x)
      have hsol₁ : ∀ N : ℤ → ℝ, L₀.laplaceForward.IsSolution (semiDiscreteDarbouxExpansionN A₁ N) :=
        fun N ↦ by
          have hrew : semiDiscreteDarbouxExpansionN A₁ N =
              L₀.forwardDarbouxOp (semiDiscreteDarbouxExpansionN A N) :=
            funext₂ fun n x ↦ (forwardDarbouxOp_sdExpansionN_succ L₀ A N n x
              (fun i ↦ sd_diff (hA i) n x) (htop n x)).symm
          rw [hrew]; exact (hsol N).forwardDarbouxOp hhT (fun n x ↦ sd_diff (isSmooth_a hL₀) n x)
            (fun n x ↦ sd_diff (isSemiDiscreteSmooth_hTilde hL₀) n x)
            (fun n x ↦ sd_diff (isSemiDiscreteSmooth_sdExpansionN hA N) n x)
            (fun n x ↦ sd_diff (isSemiDiscreteSmooth_forwardDarbouxOp hL₀
              (isSemiDiscreteSmooth_sdExpansionN hA N)) n x)
      obtain ⟨p, hp, hhp, hlt⟩ := ih L₀.laplaceForward A₁
        (sd_laplaceForward_isSmooth hL₀ hnd hh0')
        (SemiDiscreteHyperbolicOp.laplaceForward_isNonDegenerate hnd)
        (fun i ↦ isSemiDiscreteSmooth_forwardDarbouxOp hL₀ (hA i.castSucc)) hA₁r hsol₁
        fun j hj ↦ by
          have h := hh_dich (j + 1) (Nat.succ_lt_succ hj)
          simpa only [laplaceSeriesPos_shift] using h
      refine ⟨p + 1, Nat.succ_le_succ hp, ?_, fun j hj ↦ ?_⟩
      · rw [laplaceSeriesPos_shift]; exact hhp
      · cases j with
        | zero => exact hh0
        | succ j => rw [laplaceSeriesPos_shift]; exact hlt j (by omega)

/-- **Lemma 2 (negative termination)**: if `L₀` admits a pure-`X` Darboux expansion of order `s`
with nowhere-zero top coefficient `B (Fin.last s)`, then `k_{-q} = 0` for some `q ≤ s`. -/
theorem exists_kInv_eq_zero_le_of_sdExpansionX (L₀ : SemiDiscreteHyperbolicOp) (s : ℕ)
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate)
    (hB : ∀ j, IsSemiDiscreteSmooth (B j)) (hBs : ∀ n x, B (Fin.last s) n x ≠ 0)
    (hsol : ∀ X : ℝ → ℝ, IsSmoothReal X → L₀.IsSolution (semiDiscreteDarbouxExpansionX B X))
    (hk_dich : ∀ i < s,
      (∀ n x, (L₀.laplaceSeriesNeg i).kInv n x = 0) ∨
        (∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0)) :
    ∃ q ≤ s,
      (∀ n x, (L₀.laplaceSeriesNeg q).kInv n x = 0) ∧
        (∀ i < q, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0) := by
  induction s generalizing L₀ with
  | zero =>
    refine ⟨0, le_rfl, fun n x ↦ ?_, fun i hi ↦ by omega⟩
    rw [L₀.laplaceSeriesNeg_zero]
    have hev := evalCoeffX_eq_zero hB hsol
    have h0 := hev 0 n x; rw [sdEvalCoeffX_apply, sdShiftCoeff_zero] at h0
    have hev0 := L₀.eval_eq_opX_backwardDarbouxOp_add_kInv (B 0) n x (nd_at hnd n x)
      (sd_diff (hB 0) (n + 1) x) (sd_diff (isSmooth_a hL₀) n x) (sd_diff (hB 0) n x)
    have hox : L₀.opX (L₀.backwardDarbouxOp (B 0)) n x = 0 := by
      rw [L₀.opX_apply, show L₀.backwardDarbouxOp (B 0) n = fun _ ↦ 0 from
        funext (backwardDarbouxOp_sdLast_eq_zero hev n), deriv_const]; simp
    rw [h0, hox, zero_add] at hev0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev0.symm).resolve_right (hBs n x))).resolve_left
      (nd_at hnd n x)
  | succ s ih =>
    rcases hk_dich 0 (Nat.zero_lt_succ s) with hk0 | hk0
    · exact ⟨0, Nat.zero_le _, hk0, fun i hi ↦ by omega⟩
    · have hk0' : ∀ n x, L₀.kInv n x ≠ 0 := fun n x ↦ by
        simpa [L₀.laplaceSeriesNeg_zero] using hk0 n x
      have hkT := kT_nz hnd hk0'
      have hev := evalCoeffX_eq_zero hB hsol
      have htop := backwardDarbouxOp_sdLast_eq_zero hev
      let B₁ : Fin (s + 1) → ℤ → ℝ → ℝ := fun j ↦ L₀.backwardDarbouxOp (B j.castSucc)
      have hB₁s : ∀ n x, B₁ (Fin.last s) n x ≠ 0 := fun n x ↦ by
        change L₀.backwardDarbouxOp (B (Fin.last s).castSucc) n x ≠ 0
        rw [backwardDarbouxOp_sdPenult_eq hL₀ hB hev n x]
        exact mul_ne_zero (neg_ne_zero.mpr (hkT n x)) (hBs n x)
      have hsol₁ : ∀ X : ℝ → ℝ, IsSmoothReal X →
          L₀.laplaceBackward.IsSolution (semiDiscreteDarbouxExpansionX B₁ X) := fun X hX ↦ by
        have hrew : semiDiscreteDarbouxExpansionX B₁ X =
            L₀.backwardDarbouxOp (semiDiscreteDarbouxExpansionX B X) :=
          funext₂ fun n x ↦ (backwardDarbouxOp_sdExpansionX_succ L₀ B X n x (htop n x)).symm
        rw [hrew]; exact (hsol X hX).backwardDarbouxOp hkT (fun n x ↦ sd_diff (isSmooth_a hL₀) n x)
          (fun n x ↦ sd_diff (isSemiDiscreteSmooth_sdExpansionX hB hX) n x)
      obtain ⟨q, hq, hkq, hlt⟩ := ih L₀.laplaceBackward B₁
        (sd_laplaceBackward_isSmooth hL₀ hnd hk0')
        (SemiDiscreteHyperbolicOp.laplaceBackward_isNonDegenerate hnd hk0')
        (fun j ↦ isSemiDiscreteSmooth_backwardDarbouxOp hL₀ (hB j.castSucc)) hB₁s hsol₁
        fun i hi ↦ by
          have h := hk_dich (i + 1) (Nat.succ_lt_succ hi)
          simpa only [laplaceSeriesNeg_shift] using h
      refine ⟨q + 1, Nat.succ_le_succ hq, ?_, fun i hi ↦ ?_⟩
      · rw [laplaceSeriesNeg_shift]; exact hkq
      · cases i with
        | zero => exact hk0
        | succ i => rw [laplaceSeriesNeg_shift]; exact hlt i (by omega)

/-- **Lemma 3 (forward Laplace shift)**: if `L₀` is smooth, non-degenerate, `L₀.hInv` vanishes
nowhere, and smooth solutions of `L₀ ψ = 0` are characterized by `semiDiscreteDarbouxExpansion A B`
of orders `(r + 1, s)`, then smooth solutions of `L₀.laplaceForward φ = 0` are characterized by
orders `(r, s + 1)`. -/
theorem laplaceForward_sdGeneral_expansion (L₀ : SemiDiscreteHyperbolicOp) (r s : ℕ)
    (A : Fin (r + 2) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate) (hh : ∀ n x, L₀.hInv n x ≠ 0)
    (hA : ∀ i, IsSemiDiscreteSmooth (A i)) (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (hA0 : ∀ n x, A 0 n x ≠ 0) (hAr1 : ∀ n x, A (Fin.last (r + 1)) n x ≠ 0)
    (hBs : ∀ n x, B (Fin.last s) n x ≠ 0)
    (hgen : ∀ ψ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth ψ →
      (L₀.IsSolution ψ ↔ ∃ N X, IsSmoothReal X ∧ ψ = semiDiscreteDarbouxExpansion A B N X)) :
    ∃ (Ahat : Fin (r + 1) → ℤ → ℝ → ℝ) (Bhat : Fin (s + 2) → ℤ → ℝ → ℝ),
      (∀ i, IsSemiDiscreteSmooth (Ahat i)) ∧ (∀ j, IsSemiDiscreteSmooth (Bhat j)) ∧
      (∀ n x, Ahat 0 n x ≠ 0) ∧ (∀ n x, Ahat (Fin.last r) n x ≠ 0) ∧
      (∀ n x, Bhat (Fin.last (s + 1)) n x ≠ 0) ∧
      (∀ φ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth φ →
        (L₀.laplaceForward.IsSolution φ ↔
          ∃ N X, IsSmoothReal X ∧ φ = semiDiscreteDarbouxExpansion Ahat Bhat N X)) := by
  have hhT := hT_nz hnd hh
  have hev := evalCoeffN_eq_zero hA fun N ↦
    (funext₂ fun n x ↦ (semiDiscreteDarbouxExpansion_zero_right A B N n x).symm :
      semiDiscreteDarbouxExpansionN A N = semiDiscreteDarbouxExpansion A B N 0) ▸
    (hgen _ (isSemiDiscreteSmooth_sdExpansion hA hB N (isSmoothReal_const 0))).mpr
      ⟨N, 0, isSmoothReal_const 0, rfl⟩
  have htop := forwardDarbouxOp_sdLast_eq_zero hev
  let Ahat : Fin (r + 1) → ℤ → ℝ → ℝ := fun i ↦ L₀.forwardDarbouxOp (A i.castSucc)
  let Bhat := sdFwdCoeffX L₀ B
  refine ⟨Ahat, Bhat, fun i ↦ isSemiDiscreteSmooth_forwardDarbouxOp hL₀ (hA i.castSucc),
    isSemiDiscreteSmooth_sdFwdCoeffX hL₀ hB, fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_,
    fun φ hφ ↦ ?_⟩
  · have h0 := hev 0 n x; rw [sdEvalCoeffN_apply, sdShiftCoeff_zero] at h0
    have hmul : L₀.a n x * Ahat 0 n x = -L₀.hTilde n x * A 0 n x := by
      dsimp only [Ahat]; simp only [Fin.castSucc_zero, L₀.forwardDarbouxOp_apply, L₀.hTilde_apply]
      linarith
    exact (mul_ne_zero_iff.mp (hmul ▸ mul_ne_zero (neg_ne_zero.mpr (hhT n x)) (hA0 n x))).2
  · change L₀.forwardDarbouxOp (A (Fin.last r).castSucc) n x ≠ 0
    rw [forwardDarbouxOp_sdPenult_eq hev n x]
    exact mul_ne_zero (neg_ne_zero.mpr (hhT (n - 1) x)) (hAr1 (n - 1) x)
  · dsimp only [Bhat]; rw [sdFwdCoeffX_apply, sdShiftCoeff_last]; exact hBs n x
  · have hden : ∀ n x, L₀.a n x * L₀.hInv n x ≠ 0 := fun n x ↦ mul_ne_zero (nd_at hnd n x) (hh n x)
    have hda : ∀ n x, DifferentiableAt ℝ (L₀.a n) x := fun n x ↦ sd_diff (isSmooth_a hL₀) n x
    have hdh : ∀ n x, DifferentiableAt ℝ (L₀.hTilde n) x := fun n x ↦
      sd_diff (isSemiDiscreteSmooth_hTilde hL₀) n x
    constructor
    · intro hφsol
      obtain ⟨N, X, hX, hNM⟩ := (hgen _ (isSemiDiscreteSmooth_forwardDarbouxInvOp hL₀ hnd hh hφ)).mp
        (hφsol.forwardDarbouxInvOp hden hda hdh fun n x ↦ sd_diff hφ n x)
      refine ⟨N, X, hX, ?_⟩; ext n x
      rw [← L₀.forwardDarbouxOp_forwardDarbouxInvOp φ n x (hden n x) (hda n x) (hdh n x)
        (sd_diff hφ (n + 1) x) (sd_diff hφ n x) (sol_at hφsol n x), hNM]
      exact forwardDarbouxOp_sdExpansion_succ L₀ A B N X n x (fun i ↦ sd_diff (hA i) n x)
        (fun j ↦ sd_diff (hB j) n x) (fun j ↦ sm_diff (isSmoothReal_iterDeriv hX j.val) x)
        (htop n x)
    · rintro ⟨N, X, hX, rfl⟩
      have hrew : semiDiscreteDarbouxExpansion Ahat Bhat N X =
          L₀.forwardDarbouxOp (semiDiscreteDarbouxExpansion A B N X) :=
        funext₂ fun n x ↦ (forwardDarbouxOp_sdExpansion_succ L₀ A B N X n x
          (fun i ↦ sd_diff (hA i) n x) (fun j ↦ sd_diff (hB j) n x)
          (fun j ↦ sm_diff (isSmoothReal_iterDeriv hX j.val) x) (htop n x)).symm
      have hexS := isSemiDiscreteSmooth_sdExpansion hA hB N hX
      rw [hrew]; exact ((hgen _ hexS).mpr ⟨N, X, hX, rfl⟩).forwardDarbouxOp hhT hda hdh
        (fun n x ↦ sd_diff hexS n x)
        (fun n x ↦ sd_diff (isSemiDiscreteSmooth_forwardDarbouxOp hL₀ hexS) n x)

/-- **Lemma 3 (backward Laplace shift)**: if `L₀` is smooth, non-degenerate, `L₀.kInv` vanishes
nowhere, and smooth solutions of `L₀ ψ = 0` are characterized by `semiDiscreteDarbouxExpansion A B`
of orders `(r, s + 1)`, then smooth solutions of `L₀.laplaceBackward φ = 0` are characterized by
orders `(r + 1, s)`. -/
theorem laplaceBackward_sdGeneral_expansion (L₀ : SemiDiscreteHyperbolicOp) (r s : ℕ)
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 2) → ℤ → ℝ → ℝ)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate) (hk : ∀ n x, L₀.kInv n x ≠ 0)
    (hA : ∀ i, IsSemiDiscreteSmooth (A i)) (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (hA0 : ∀ n x, A 0 n x ≠ 0) (hAr : ∀ n x, A (Fin.last r) n x ≠ 0)
    (hBs1 : ∀ n x, B (Fin.last (s + 1)) n x ≠ 0)
    (hgen : ∀ ψ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth ψ →
      (L₀.IsSolution ψ ↔ ∃ N X, IsSmoothReal X ∧ ψ = semiDiscreteDarbouxExpansion A B N X)) :
    ∃ (Atilde : Fin (r + 2) → ℤ → ℝ → ℝ) (Btilde : Fin (s + 1) → ℤ → ℝ → ℝ),
      (∀ i, IsSemiDiscreteSmooth (Atilde i)) ∧ (∀ j, IsSemiDiscreteSmooth (Btilde j)) ∧
      (∀ n x, Atilde 0 n x ≠ 0) ∧ (∀ n x, Atilde (Fin.last (r + 1)) n x ≠ 0) ∧
      (∀ n x, Btilde (Fin.last s) n x ≠ 0) ∧
      (∀ φ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth φ →
        (L₀.laplaceBackward.IsSolution φ ↔
          ∃ N X, IsSmoothReal X ∧ φ = semiDiscreteDarbouxExpansion Atilde Btilde N X)) := by
  have hkT := kT_nz hnd hk
  have hev := evalCoeffX_eq_zero hB fun X hX ↦
    (funext₂ fun n x ↦ (semiDiscreteDarbouxExpansion_zero_left A B X n x).symm :
      semiDiscreteDarbouxExpansionX B X = semiDiscreteDarbouxExpansion A B 0 X) ▸
    (hgen _ (isSemiDiscreteSmooth_sdExpansion hA hB 0 hX)).mpr ⟨0, X, hX, rfl⟩
  have htop := backwardDarbouxOp_sdLast_eq_zero hev
  let Atilde := sdBwdCoeffN L₀ A
  let Btilde : Fin (s + 1) → ℤ → ℝ → ℝ := fun j ↦ L₀.backwardDarbouxOp (B j.castSucc)
  refine ⟨Atilde, Btilde, isSemiDiscreteSmooth_sdBwdCoeffN hL₀ hA,
    fun j ↦ isSemiDiscreteSmooth_backwardDarbouxOp hL₀ (hB j.castSucc),
    fun n x ↦ ?_, fun n x ↦ ?_, fun n x ↦ ?_, fun φ hφ ↦ ?_⟩
  · dsimp only [Atilde]; rw [sdBwdCoeffN_apply, sdShiftCoeff_zero]
    exact mul_ne_zero (nd_at hnd n x) (hA0 n x)
  · dsimp only [Atilde]; rw [sdBwdCoeffN_apply, sdShiftCoeff_last]; exact hAr (n + 1) x
  · change L₀.backwardDarbouxOp (B (Fin.last s).castSucc) n x ≠ 0
    rw [backwardDarbouxOp_sdPenult_eq hL₀ hB hev n x]
    exact mul_ne_zero (neg_ne_zero.mpr (hkT n x)) (hBs1 n x)
  · have hden : ∀ n x, L₀.a n x * L₀.kInv n x ≠ 0 := fun n x ↦ mul_ne_zero (nd_at hnd n x) (hk n x)
    have hda : ∀ n x, DifferentiableAt ℝ (L₀.a n) x := fun n x ↦ sd_diff (isSmooth_a hL₀) n x
    constructor
    · intro hφsol
      have hinvS := isSemiDiscreteSmooth_backwardDarbouxInvOp hL₀ hnd hk hφ
      obtain ⟨N, X, hX, hNM⟩ := (hgen _ hinvS).mp
        (hφsol.backwardDarbouxInvOp hden hda fun n x ↦ sd_diff hinvS n x)
      refine ⟨N, X, hX, ?_⟩; ext n x
      rw [← L₀.backwardDarbouxOp_backwardDarbouxInvOp φ n x (hden n x) (hden (n + 1) x)
        (sol_at hφsol n x), hNM]
      exact backwardDarbouxOp_sdExpansion_succ L₀ A B N X n x (htop n x)
    · rintro ⟨N, X, hX, rfl⟩
      have hrew : semiDiscreteDarbouxExpansion Atilde Btilde N X =
          L₀.backwardDarbouxOp (semiDiscreteDarbouxExpansion A B N X) :=
        funext₂ fun n x ↦ (backwardDarbouxOp_sdExpansion_succ L₀ A B N X n x (htop n x)).symm
      have hexS := isSemiDiscreteSmooth_sdExpansion hA hB N hX
      rw [hrew]; exact ((hgen _ hexS).mpr ⟨N, X, hX, rfl⟩).backwardDarbouxOp hkT hda
        (fun n x ↦ sd_diff hexS n x)

private noncomputable def sdSolveHO_pos {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ) : ℕ → ℝ
  | n => if n < k + 1 then 0 else
      let t := n - (k + 1)
      (f (t : ℤ) - ∑ j : Fin (k + 1), C j.castSucc (t : ℤ) * sdSolveHO_pos C f (t + j.val)) /
        C (Fin.last (k + 1)) (t : ℤ)
termination_by n => n

private noncomputable def sdSolveHO_neg {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ) : ℕ → ℝ
  | t => (f (Int.negSucc t) - ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
      (if t ≤ j.val then sdSolveHO_pos C f (j.val - t)
       else sdSolveHO_neg C f (t - j.val - 1))) / C 0 (Int.negSucc t)
termination_by t => t

private noncomputable def sdSolveHO {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ) : ℤ → ℝ
  | Int.ofNat n => sdSolveHO_pos C f n
  | Int.negSucc t => sdSolveHO_neg C f t

private lemma exists_sdSolveHO {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ)
    (hC0 : ∀ n, C 0 n ≠ 0) (hClast : ∀ n, C (Fin.last (k + 1)) n ≠ 0) :
    ∃ N : ℤ → ℝ, ∀ n : ℤ, ∑ j : Fin (k + 2), C j n * N (n + (j.val : ℤ)) = f n := by
  refine ⟨sdSolveHO C f, fun n ↦ ?_⟩; cases n with
  | ofNat t =>
    rw [Fin.sum_univ_castSucc]
    have hrec : sdSolveHO_pos C f (t + (k + 1)) =
        (f (t : ℤ) - ∑ j : Fin (k + 1), C j.castSucc (t : ℤ) * sdSolveHO_pos C f (t + j.val)) /
          C (Fin.last (k + 1)) (t : ℤ) := by
      rw [sdSolveHO_pos]; simp only [show ¬ t + (k + 1) < k + 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
    have hsum : (∑ j : Fin (k + 1), C j.castSucc (Int.ofNat t) *
          sdSolveHO C f (Int.ofNat t + (j.castSucc.val : ℤ))) =
        ∑ j : Fin (k + 1), C j.castSucc (t : ℤ) * sdSolveHO_pos C f (t + j.val) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have heq : Int.ofNat t + (j.castSucc.val : ℤ) = Int.ofNat (t + j.val) := by
          simp only [Fin.val_castSucc, Int.ofNat_eq_natCast]; omega
        rw [heq]; rfl
    have hlast : sdSolveHO C f (Int.ofNat t + ((Fin.last (k + 1)).val : ℤ)) =
        sdSolveHO_pos C f (t + (k + 1)) := by
      have heq : Int.ofNat t + ((Fin.last (k + 1)).val : ℤ) = Int.ofNat (t + (k + 1)) := by
        simp only [Fin.val_last, Int.ofNat_eq_natCast]; omega
      rw [heq]; rfl
    rw [hsum, hlast, hrec]
    change _ + C (Fin.last (k + 1)) (t : ℤ) * _ = f (t : ℤ)
    field_simp [hClast (t : ℤ)]; ring
  | negSucc t =>
    rw [Fin.sum_univ_succ]
    have h0 : sdSolveHO C f (Int.negSucc t + ((0 : Fin (k + 2)).val : ℤ)) =
        sdSolveHO_neg C f t := by
      simp only [Fin.val_zero, Int.ofNat_zero, add_zero]; rfl
    have hrec : sdSolveHO_neg C f t =
        (f (Int.negSucc t) - ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          (if t ≤ j.val then sdSolveHO_pos C f (j.val - t)
           else sdSolveHO_neg C f (t - j.val - 1))) / C 0 (Int.negSucc t) := by
      conv_lhs => rw [sdSolveHO_neg]
    have hsum : (∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          sdSolveHO C f (Int.negSucc t + (j.succ.val : ℤ))) =
        ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          (if t ≤ j.val then sdSolveHO_pos C f (j.val - t)
           else sdSolveHO_neg C f (t - j.val - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1; by_cases h : t ≤ j.val
      · have heq : Int.negSucc t + (j.succ.val : ℤ) = Int.ofNat (j.val - t) := by
          simp only [Fin.val_succ, Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
        rw [heq]; simp [h, sdSolveHO]
      · have heq : Int.negSucc t + (j.succ.val : ℤ) = Int.negSucc (t - j.val - 1) := by
          simp only [Fin.val_succ, Int.negSucc_eq]; omega
        rw [heq]; simp [h, sdSolveHO]
    rw [h0, hrec, hsum]; field_simp [hC0 (Int.negSucc t)]; ring

private lemma semiDiscreteCascadeNeg_expansionN (L₀ : SemiDiscreteHyperbolicOp) (s : ℕ)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate)
    (hk : ∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0)
    {r : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ) (hA : ∀ i, IsSemiDiscreteSmooth (A i))
    (hA0 : ∀ n x, A 0 n x ≠ 0) (hAr : ∀ n x, A (Fin.last r) n x ≠ 0) :
    ∃ A' : Fin (r + s + 1) → ℤ → ℝ → ℝ,
      (∀ i, IsSemiDiscreteSmooth (A' i)) ∧
      (∀ n x, A' 0 n x ≠ 0) ∧ (∀ n x, A' (Fin.last (r + s)) n x ≠ 0) ∧
      (∀ N : ℤ → ℝ, semiDiscreteCascadeNeg L₀ s (semiDiscreteDarbouxExpansionN A N) =
        semiDiscreteDarbouxExpansionN A' N) := by
  induction s with
  | zero => exact ⟨A, hA, hA0, hAr, fun _ ↦ semiDiscreteCascadeNeg_zero L₀ _⟩
  | succ s ih =>
    obtain ⟨As, hAsS, hAs0, hAsr, hAseq⟩ := ih fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)
    let Ls := L₀.laplaceSeriesNeg s
    have hLsS := sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd s fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)
    have hLsnd := laplaceSeriesNeg_isNonDegenerate hnd
      (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)) s le_rfl
    refine ⟨sdBwdCoeffN Ls As, isSemiDiscreteSmooth_sdBwdCoeffN hLsS hAsS, fun n x ↦ ?_,
      fun n x ↦ ?_, fun N ↦ ?_⟩
    · rw [sdBwdCoeffN_apply, sdShiftCoeff_zero]; exact mul_ne_zero (nd_at hLsnd n x) (hAs0 n x)
    · change sdBwdCoeffN Ls As (Fin.last ((r + s) + 1)) n x ≠ 0
      rw [sdBwdCoeffN_apply, sdShiftCoeff_last]; exact hAsr (n + 1) x
    · ext n x; rw [semiDiscreteCascadeNeg_succ, hAseq N]
      exact backwardDarbouxOp_sdExpansionN Ls As N n x

private lemma eq_zero_of_opX_eq_zero_at_zero {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    {φ : ℤ → ℝ → ℝ} (hφ : IsSemiDiscreteSmooth φ)
    (hop : ∀ n x, L.opX φ n x = 0) (h0 : ∀ n, φ n 0 = 0) (n : ℤ) (x : ℝ) : φ n x = 0 := by
  let E : ℝ → ℝ := fun x' ↦ ∫ t in (0 : ℝ)..x', L.b n t
  let g : ℝ → ℝ := fun x' ↦ Real.exp (E x') * φ n x'
  have hg : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have ht := hop n t; rw [L.opX_apply] at ht
    refine ((hasDerivAt_antiDeriv (isSmooth_b hL n) t).exp.mul
      (sd_diff hφ n t).hasDerivAt).congr_deriv ?_
    change Real.exp (E t) * L.b n t * φ n t + Real.exp (E t) * deriv (φ n) t = 0
    linear_combination Real.exp (E t) * ht
  have hc := is_const_of_deriv_eq_zero (fun t ↦ (hg t).differentiableAt) (fun t ↦ (hg t).deriv) x 0
  have hE0 : E 0 = 0 := intervalIntegral.integral_same
  simp only [g, hE0, Real.exp_zero, one_mul, h0 n] at hc
  exact (mul_eq_zero.mp hc).resolve_left (Real.exp_ne_zero _)

/-- **Theorem 7 (forward direction)**: if `L₀` is smooth and non-degenerate with finite Laplace
series `h_r = 0` (`h_j ≠ 0` for `j < r`) and `k_{-s} = 0` (`k_{-i} ≠ 0` for `i < s`), then there
exist smooth coefficients `A₀, ..., A_r` and `B₀, ..., B_s` with `A₀, A_r, B_s ≠ 0` everywhere such
that `semiDiscreteDarbouxExpansion A B N X` solves `L₀ ψ = 0` and represents every smooth
solution of `L₀ ψ = 0`. -/
theorem theorem7_forward (r s : ℕ) (L₀ : SemiDiscreteHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hnd : L₀.IsNonDegenerate)
    (hh_nz : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hh_term : ∀ n x, (L₀.laplaceSeriesPos r).hInv n x = 0)
    (hk_nz : ∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0)
    (hk_term : ∀ n x, (L₀.laplaceSeriesNeg s).kInv n x = 0) :
    ∃ (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ),
      (∀ i, IsSemiDiscreteSmooth (A i)) ∧ (∀ j, IsSemiDiscreteSmooth (B j)) ∧
      (∀ n x, A 0 n x ≠ 0) ∧ (∀ n x, A (Fin.last r) n x ≠ 0) ∧
      (∀ n x, B (Fin.last s) n x ≠ 0) ∧
      (∀ ψ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth ψ →
        (L₀.IsSolution ψ ↔ ∃ N X, IsSmoothReal X ∧ ψ = semiDiscreteDarbouxExpansion A B N X)) := by
  obtain ⟨A, hAS, hA0, hAr, hAsol⟩ := exists_sdExpansionN_of_hInv_eq_zero L₀ r hL₀ hnd hh_nz hh_term
  let Ls := L₀.laplaceSeriesNeg s
  have hLsS := sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd s hk_nz
  have hLsnd := laplaceSeriesNeg_isNonDegenerate hnd hk_nz s le_rfl
  let α := sdFactorK Ls
  have hαS := isSemiDiscreteSmooth_sdFactorK hLsS hLsnd
  let B := sdCascadeCoeffsX L₀ s α
  have hBS := sdCascadeCoeffsX_isSmooth L₀ s α hL₀ hnd hαS hk_nz
  have hBs := sdCascadeCoeffsX_last_ne_zero L₀ s α hnd (sdFactorK_ne_zero hLsnd) hk_nz
  have hBsol : ∀ X : ℝ → ℝ, IsSmoothReal X →
      L₀.IsSolution (semiDiscreteDarbouxExpansionX B X) := fun X hX ↦ by
    rw [← semiDiscreteCascadeInvNeg_mul_X L₀ s α hL₀ hnd hαS hk_nz X hX]
    have hsolLs : Ls.IsSolution (fun n x ↦ α n x * X x) := (Ls.isSolution_iff _).mpr fun n x ↦ by
      rw [Ls.eval_eq_opX_backwardDarbouxOp_add_kInv _ n x (nd_at hLsnd n x)
        ((sd_diff hαS (n + 1) x).mul (sm_diff hX x)) (sd_diff (isSmooth_a hLsS) n x)
        ((sd_diff hαS n x).mul (sm_diff hX x)), Ls.opX_apply,
        show Ls.backwardDarbouxOp (fun n' x' ↦ α n' x' * X x') n = fun _ ↦ 0 from
          funext (backwardDarbouxOp_sdFactorK_mul hLsnd X n), deriv_const]
      dsimp only [Ls]; rw [hk_term n x]; simp
    exact hsolLs.semiDiscreteCascadeInvNeg
      (fun i hi n x ↦ mul_ne_zero
        (nd_at (laplaceSeriesNeg_isNonDegenerate hnd hk_nz i (Nat.le_of_lt hi)) n x)
        (hk_nz i hi n x))
      (fun i hi n x ↦ sd_diff (isSmooth_a (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd i
        fun j hj ↦ hk_nz j (by omega))) n x)
      (fun i hi n x ↦ sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadeInvNeg
        (L₀.laplaceSeriesNeg i)
        (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd i fun j hj ↦ hk_nz j (by omega))
        (laplaceSeriesNeg_isNonDegenerate hnd hk_nz i (Nat.le_of_lt hi)) (s - i)
        (fun j hj n' x' ↦ by rw [laplaceSeriesNeg_add_idx]; exact hk_nz (i + j) (by omega) n' x')
        _ ((isSemiDiscreteSmooth_iff _).mpr fun n' ↦
          isSmoothReal_mul ((isSemiDiscreteSmooth_iff _).mp hαS n') hX)) n x)
  obtain ⟨A', hA'S, hA'0, hA'r, hA'eq⟩ :=
    semiDiscreteCascadeNeg_expansionN L₀ s hL₀ hnd hk_nz A hAS hA0 hAr
  let C := sdBwdCoeffN Ls A'
  have hC0 : ∀ n, C 0 n 0 ≠ 0 := fun n ↦ by
    dsimp only [C]; rw [sdBwdCoeffN_apply, sdShiftCoeff_zero]
    exact mul_ne_zero (nd_at hLsnd n 0) (hA'0 n 0)
  have hClast : ∀ n, C (Fin.last (r + s + 1)) n 0 ≠ 0 := fun n ↦ by
    dsimp only [C]; rw [sdBwdCoeffN_apply, sdShiftCoeff_last]; exact hA'r (n + 1) 0
  have hdenNeg : ∀ i < s, ∀ n x,
      (L₀.laplaceSeriesNeg i).a n x * (L₀.laplaceSeriesNeg i).kInv n x ≠ 0 :=
    fun i hi n x ↦ mul_ne_zero
      (nd_at (laplaceSeriesNeg_isNonDegenerate hnd hk_nz i (Nat.le_of_lt hi)) n x) (hk_nz i hi n x)
  have hdaNeg : ∀ i < s, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesNeg i).a n) x :=
    fun i hi n x ↦ sd_diff (isSmooth_a (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd i
      fun j hj ↦ hk_nz j (by omega))) n x
  refine ⟨A, B, hAS, hBS, hA0, hAr, hBs, fun ψ hψS ↦ ⟨fun hψsol ↦ ?_, ?_⟩⟩
  · let φs := semiDiscreteCascadeNeg L₀ s ψ
    obtain ⟨N, hN⟩ := exists_sdSolveHO (fun j n ↦ C j n 0)
      (fun n ↦ Ls.backwardDarbouxOp φs n 0) hC0 hClast
    let η := semiDiscreteDarbouxExpansionN A N
    have hηS := isSemiDiscreteSmooth_sdExpansionN hAS N
    let w := semiDiscreteCascadeNeg L₀ s (ψ - η)
    have hwS := isSemiDiscreteSmooth_semiDiscreteCascadeNeg L₀ hL₀ hnd s hk_nz (ψ - η)
      (isSemiDiscreteSmooth_sub hψS hηS)
    have hwsol : Ls.IsSolution w :=
      (isSolution_sub hψS hηS hψsol (hAsol N)).semiDiscreteCascadeNeg hdenNeg hdaNeg
        fun n x ↦ ((sd_diff hψS n x).sub (sd_diff hηS n x))
    have hDw0 : ∀ n : ℤ, Ls.backwardDarbouxOp w n 0 = 0 := fun n ↦ by
      have hwsub : w = φs - semiDiscreteDarbouxExpansionN A' N := by
        rw [show w = semiDiscreteCascadeNeg L₀ s (ψ - η) from rfl,
          semiDiscreteCascadeNeg_sub, hA'eq N]
      rw [hwsub]; have h1 := hN n; dsimp only [C] at h1
      have h2 := backwardDarbouxOp_sdExpansionN Ls A' N n 0
      simp only [Ls.backwardDarbouxOp_apply, Pi.sub_apply, semiDiscreteDarbouxExpansionN_apply]
        at h1 h2 ⊢
      linarith
    have hDw : ∀ n x, Ls.backwardDarbouxOp w n x = 0 :=
      eq_zero_of_opX_eq_zero_at_zero hLsS (isSemiDiscreteSmooth_backwardDarbouxOp hLsS hwS)
        (fun n' x' ↦ by
          have hev := Ls.eval_eq_opX_backwardDarbouxOp_add_kInv w n' x' (nd_at hLsnd n' x')
            (sd_diff hwS (n' + 1) x') (sd_diff (isSmooth_a hLsS) n' x') (sd_diff hwS n' x')
          rw [sol_at hwsol n' x', hk_term n' x', mul_zero, zero_mul, add_zero] at hev
          exact hev.symm)
        hDw0
    let X : ℝ → ℝ := fun x ↦ w 0 x
    have hXS : IsSmoothReal X := (isSemiDiscreteSmooth_iff _).mp hwS 0
    have hw_eq : w = semiDiscreteCascadeNeg L₀ s (semiDiscreteDarbouxExpansionX B X) := by
      rw [← semiDiscreteCascadeInvNeg_mul_X L₀ s α hL₀ hnd hαS hk_nz X hXS,
        semiDiscreteCascadeNeg_semiDiscreteCascadeInvNeg]
      · ext n x; exact eq_sdFactorK_mul_of_backwardDarbouxOp_eq_zero hLsnd hDw n x
      · exact (Ls.isSolution_iff _).mpr fun n x ↦ by
          rw [Ls.eval_eq_opX_backwardDarbouxOp_add_kInv _ n x (nd_at hLsnd n x)
            ((sd_diff hαS (n + 1) x).mul (sm_diff hXS x)) (sd_diff (isSmooth_a hLsS) n x)
            ((sd_diff hαS n x).mul (sm_diff hXS x)), Ls.opX_apply,
            show Ls.backwardDarbouxOp (fun n' x' ↦ α n' x' * X x') n = fun _ ↦ 0 from
              funext (backwardDarbouxOp_sdFactorK_mul hLsnd X n), deriv_const]
          dsimp only [Ls]; rw [hk_term n x]; simp
      · exact hdenNeg
      · exact hdaNeg
      · intro i hi n x; exact sd_diff (isSemiDiscreteSmooth_semiDiscreteCascadeInvNeg
          (L₀.laplaceSeriesNeg i)
          (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd i fun j hj ↦ hk_nz j (by omega))
          (laplaceSeriesNeg_isNonDegenerate hnd hk_nz i (Nat.le_of_lt hi)) (s - i)
          (fun j hj n' x' ↦ by rw [laplaceSeriesNeg_add_idx]; exact hk_nz (i + j) (by omega) n' x')
          _ ((isSemiDiscreteSmooth_iff _).mpr fun n' ↦
            isSmoothReal_mul ((isSemiDiscreteSmooth_iff _).mp hαS n') hXS)) n x
    have hinv := congrArg (semiDiscreteCascadeInvNeg L₀ s) hw_eq
    rw [semiDiscreteCascadeInvNeg_semiDiscreteCascadeNeg (isSolution_sub hψS hηS hψsol (hAsol N))
          hdenNeg hdaNeg (fun n x ↦ (sd_diff hψS n x).sub (sd_diff hηS n x)),
        semiDiscreteCascadeInvNeg_semiDiscreteCascadeNeg (hBsol X hXS) hdenNeg hdaNeg
          (fun n x ↦ sd_diff (isSemiDiscreteSmooth_sdExpansionX hBS hXS) n x)] at hinv
    refine ⟨N, X, hXS, ?_⟩; ext n x
    have hnm := congrFun (congrFun hinv n) x; simp only [Pi.sub_apply] at hnm
    rw [semiDiscreteDarbouxExpansion_eq_add]; linarith
  · rintro ⟨N, X, hX, rfl⟩
    have heq : semiDiscreteDarbouxExpansion A B N X =
        semiDiscreteDarbouxExpansionN A N + semiDiscreteDarbouxExpansionX B X :=
      funext₂ (semiDiscreteDarbouxExpansion_eq_add A B N X)
    rw [heq]; exact isSolution_add (isSemiDiscreteSmooth_sdExpansionN hAS N)
      (isSemiDiscreteSmooth_sdExpansionX hBS hX) (hAsol N) (hBsol X hX)

/-- **Theorem 7 (general converse)**: if `L₀` is smooth and non-degenerate and admits a
solution family `semiDiscreteDarbouxExpansion A B N X` of orders `(r, s)` with nowhere-zero top
coefficients `A (Fin.last r)` and `B (Fin.last s)`, then `h_p = 0` and `k_{-q} = 0` for some
`p ≤ r` and `q ≤ s`. -/
theorem theorem7_converse (r s : ℕ) (L₀ : SemiDiscreteHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hnd : L₀.IsNonDegenerate)
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (hA : ∀ i, IsSemiDiscreteSmooth (A i)) (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (hAr : ∀ n x, A (Fin.last r) n x ≠ 0) (hBs : ∀ n x, B (Fin.last s) n x ≠ 0)
    (hh_dich : ∀ j < r,
      (∀ n x, (L₀.laplaceSeriesPos j).hInv n x = 0) ∨
        (∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0))
    (hk_dich : ∀ i < s,
      (∀ n x, (L₀.laplaceSeriesNeg i).kInv n x = 0) ∨
        (∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0))
    (hsol : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
      L₀.IsSolution (semiDiscreteDarbouxExpansion A B N X)) :
    ∃ p ≤ r, ∃ q ≤ s,
      (∀ n x, (L₀.laplaceSeriesPos p).hInv n x = 0) ∧
      (∀ j < p, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0) ∧
      (∀ n x, (L₀.laplaceSeriesNeg q).kInv n x = 0) ∧
      (∀ i < q, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0) :=
  let ⟨p, hp, hhp, hltp⟩ := exists_hInv_eq_zero_le_of_sdExpansionN L₀ r A hL₀ hnd hA hAr
    (fun N ↦ (funext₂ fun n x ↦ (semiDiscreteDarbouxExpansion_zero_right A B N n x).symm :
      semiDiscreteDarbouxExpansionN A N = semiDiscreteDarbouxExpansion A B N 0) ▸
      hsol N 0 (isSmoothReal_const 0)) hh_dich
  let ⟨q, hq, hkq, hltq⟩ := exists_kInv_eq_zero_le_of_sdExpansionX L₀ s B hL₀ hnd hB hBs
    (fun X hX ↦ (funext₂ fun n x ↦ (semiDiscreteDarbouxExpansion_zero_left A B X n x).symm :
      semiDiscreteDarbouxExpansionX B X = semiDiscreteDarbouxExpansion A B 0 X) ▸
      hsol 0 X hX) hk_dich
  ⟨p, hp, q, hq, hhp, hltp, hkq, hltq⟩

/-- **Theorem 7 (minimal-order exact converse)**: when `h_j ≠ 0` for `j < r` and `k_{-i} ≠ 0`
for `i < s`, any solution family `semiDiscreteDarbouxExpansion A B N X` of orders `(r, s)` with
nowhere-zero top coefficients forces `h_r = 0` and `k_{-s} = 0` identically. -/
theorem theorem7_converse_exact (r s : ℕ) (L₀ : SemiDiscreteHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hnd : L₀.IsNonDegenerate)
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (hA : ∀ i, IsSemiDiscreteSmooth (A i)) (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (hAr : ∀ n x, A (Fin.last r) n x ≠ 0) (hBs : ∀ n x, B (Fin.last s) n x ≠ 0)
    (hh_nz : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hk_nz : ∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0)
    (hsol : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
      L₀.IsSolution (semiDiscreteDarbouxExpansion A B N X)) :
    (∀ n x, (L₀.laplaceSeriesPos r).hInv n x = 0) ∧
      (∀ n x, (L₀.laplaceSeriesNeg s).kInv n x = 0) := by
  obtain ⟨p, hp, q, hq, hhp, _, hkq, _⟩ := theorem7_converse r s L₀ hL₀ hnd A B hA hB hAr hBs
    (fun j hj ↦ Or.inr (hh_nz j hj)) (fun i hi ↦ Or.inr (hk_nz i hi)) hsol
  have hpr : p = r := by by_contra hne; exact hh_nz p (lt_of_le_of_ne hp hne) 0 0 (hhp 0 0)
  have hqs : q = s := by by_contra hne; exact hk_nz q (lt_of_le_of_ne hq hne) 0 0 (hkq 0 0)
  subst hpr; subst hqs; exact ⟨hhp, hkq⟩

/-- Sharpness counterexample showing minimality of `(r, s)` is necessary for exact termination:
for `L₀ = (T_n - 1) ∂_x` (`a = -1, b = 0, c = 0`), the general smooth solution has order
`(r, s) = (1, 0)` with all coefficients `1 ≠ 0`, yet `L₀.hInv = 0` everywhere. -/
theorem theorem7_nonminimal_order_counterexample :
    ∃ (L₀ : SemiDiscreteHyperbolicOp) (A : Fin 2 → ℤ → ℝ → ℝ) (B : Fin 1 → ℤ → ℝ → ℝ),
      L₀.IsSmooth ∧ L₀.IsNonDegenerate ∧
      (∀ n x, A 0 n x ≠ 0) ∧ (∀ n x, A (Fin.last 1) n x ≠ 0) ∧
      (∀ n x, B 0 n x ≠ 0) ∧
      (∀ ψ : ℤ → ℝ → ℝ, IsSemiDiscreteSmooth ψ →
        (L₀.IsSolution ψ ↔ ∃ N X, IsSmoothReal X ∧ ψ = semiDiscreteDarbouxExpansion A B N X)) ∧
      (∀ n x, L₀.hInv n x = 0) := by
  let L₀ : SemiDiscreteHyperbolicOp := { a := fun _ _ ↦ -1, b := fun _ _ ↦ 0, c := fun _ _ ↦ 0 }
  let A : Fin 2 → ℤ → ℝ → ℝ := fun _ _ _ ↦ 1
  let B : Fin 1 → ℤ → ℝ → ℝ := fun _ _ _ ↦ 1
  have hexp : ∀ N X n x, semiDiscreteDarbouxExpansion A B N X n x = N n + N (n + 1) + X x :=
    fun N X n x ↦ by
      rw [semiDiscreteDarbouxExpansion_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      dsimp only [A, B]; simp
  refine ⟨L₀, A, B,
    (L₀.isSmooth_iff).mpr
      ⟨(isSemiDiscreteSmooth_iff _).mpr fun _ ↦ isSmoothReal_const (-1),
       (isSemiDiscreteSmooth_iff _).mpr fun _ ↦ isSmoothReal_const 0,
       (isSemiDiscreteSmooth_iff _).mpr fun _ ↦ isSmoothReal_const 0⟩,
    (L₀.isNonDegenerate_iff).mpr fun _ _ ↦ by norm_num [L₀],
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero,
    fun ψ hψS ↦ ⟨fun hψ ↦ ?_, ?_⟩, fun _ _ ↦ by rw [L₀.hInv_apply]; dsimp only [L₀]; norm_num⟩
  · have hdiff : ∀ n x, ψ (n + 1) x - ψ n x = ψ (n + 1) 0 - ψ n 0 := fun n x ↦ by
      have hd : ∀ t, deriv (fun x' ↦ ψ (n + 1) x' - ψ n x') t = 0 := fun t ↦ by
        have h0 := ((sd_diff hψS (n + 1) t).hasDerivAt.sub (sd_diff hψS n t).hasDerivAt).deriv
        have hev := sol_at hψ n t; simp only [L₀.eval_apply, L₀] at hev
        change deriv (ψ (n + 1) - ψ n) t = 0; rw [h0]; linarith
      exact is_const_of_deriv_eq_zero
        ((((isSmoothReal_iff _).mp ((isSemiDiscreteSmooth_iff _).mp hψS (n + 1))).differentiable
          (by simp)).sub
          (((isSmoothReal_iff _).mp ((isSemiDiscreteSmooth_iff _).mp hψS n)).differentiable
            (by simp))) hd x 0
    have hsplit : ∀ n x, ψ n x = (ψ n 0 - ψ 0 0) + ψ 0 x := fun n x ↦ by
      have hsub : ψ n x - ψ 0 x = ψ n 0 - ψ 0 0 := by
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih => linarith [hdiff (k : ℤ) x]
        | pred k ih =>
          have hs := hdiff (-(k : ℤ) - 1) x
          rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hs; linarith
      linarith
    let N := solveInhom1D (fun _ ↦ -1) (fun n' ↦ ψ n' 0 - ψ 0 0)
    refine ⟨N, ψ 0, (isSemiDiscreteSmooth_iff _).mp hψS 0, ?_⟩; ext n x; rw [hexp N (ψ 0) n x]
    have hrec := solveInhom1D_add_one (r := fun _ ↦ (-1 : ℝ)) (fun _ ↦ by norm_num)
      (fun n' ↦ ψ n' 0 - ψ 0 0) n
    change N (n + 1) = -1 * N n + (ψ n 0 - ψ 0 0) at hrec
    have hnx := hsplit n x; linarith
  · rintro ⟨N, X, hX, rfl⟩; refine (L₀.isSolution_iff _).mpr fun n x ↦ ?_
    rw [L₀.eval_apply]
    have hd : ∀ m, deriv (fun x' ↦ N m + N (m + 1) + X x') x = deriv X x := fun m ↦ by
      simp [add_assoc]
    rw [show semiDiscreteDarbouxExpansion A B N X (n + 1) =
          fun x' ↦ N (n + 1) + N (n + 1 + 1) + X x' from funext (hexp N X (n + 1)),
      show semiDiscreteDarbouxExpansion A B N X n = fun x' ↦ N n + N (n + 1) + X x'
        from funext (hexp N X n), hd (n + 1), hd n]
    simp only [L₀]; ring


end Papers.arxiv_2506_18603
end
