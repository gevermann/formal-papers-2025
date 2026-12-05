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

public import Papers.arxiv_2506_18603.SemiDiscreteLaplace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Smoothness, Laplace Series Cascades, and Semi-Discrete Darboux Expansions

This module formalizes the analytical and algebraic foundations for Section 6
of Sergey V. Smirnov, *"Darboux formulae for linear hyperbolic equations in discrete case"*
(`arXiv:2506.18603v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18603.IsSmoothReal`,
  `Papers.arxiv_2506_18603.IsSemiDiscreteSmooth`,
  `Papers.arxiv_2506_18603.SemiDiscreteHyperbolicOp.IsSmooth`: smoothness predicates for
  single-variable functions, semi-discrete fields, and semi-discrete hyperbolic operators.
* `Papers.arxiv_2506_18603.semiDiscreteDarbouxExpansionN`,
  `Papers.arxiv_2506_18603.semiDiscreteDarbouxExpansionX`,
  `Papers.arxiv_2506_18603.semiDiscreteDarbouxExpansion`: semi-discrete Darboux expansions and
  linear-independence theorems (`eq_zero_of_sum_iterDeriv_eq_zero`,
  `eq_zero_of_semiDiscrete_expansion_eq_zero`).
* `Papers.arxiv_2506_18603.forwardDarbouxOp_sdExpansionN`,
  `Papers.arxiv_2506_18603.forwardDarbouxOp_sdExpansionX`,
  `Papers.arxiv_2506_18603.forwardDarbouxOp_sdExpansion_succ`,
  `Papers.arxiv_2506_18603.backwardDarbouxOp_sdExpansionX`,
  `Papers.arxiv_2506_18603.backwardDarbouxOp_sdExpansionN`,
  `Papers.arxiv_2506_18603.backwardDarbouxOp_sdExpansion_succ`,
  `Papers.arxiv_2506_18603.forwardDarbouxInvOp_sdExpansion`,
  `Papers.arxiv_2506_18603.backwardDarbouxInvOp_sdExpansion`: operator-action theorems on
  semi-discrete Darboux expansions.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2506_18603

/-! ### 1. Smoothness, Antiderivatives, Laplace Series, and Linear ODEs -/

/-- Smoothness (`C^∞`) for a single-variable real function. -/
def IsSmoothReal (f : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) f

/-- Characterization of `IsSmoothReal`. -/
@[simp, grind =] theorem isSmoothReal_iff (f : ℝ → ℝ) :
    IsSmoothReal f ↔ ContDiff ℝ (⊤ : ℕ∞) f := Iff.rfl

/-- Smoothness in the continuous variable `x` for a semi-discrete function `ℤ → ℝ → ℝ`. -/
def IsSemiDiscreteSmooth (ψ : ℤ → ℝ → ℝ) : Prop := ∀ n : ℤ, IsSmoothReal (ψ n)

/-- Characterization of `IsSemiDiscreteSmooth`. -/
@[simp, grind =] theorem isSemiDiscreteSmooth_iff (ψ : ℤ → ℝ → ℝ) :
    IsSemiDiscreteSmooth ψ ↔ ∀ n : ℤ, IsSmoothReal (ψ n) := Iff.rfl

/-- Smoothness of all coefficient functions of a `SemiDiscreteHyperbolicOp`. -/
def SemiDiscreteHyperbolicOp.IsSmooth (L : SemiDiscreteHyperbolicOp) : Prop :=
  IsSemiDiscreteSmooth L.a ∧ IsSemiDiscreteSmooth L.b ∧ IsSemiDiscreteSmooth L.c

/-- Characterization of `SemiDiscreteHyperbolicOp.IsSmooth`. -/
@[simp, grind =] theorem SemiDiscreteHyperbolicOp.isSmooth_iff
    (L : SemiDiscreteHyperbolicOp) :
    L.IsSmooth ↔
      IsSemiDiscreteSmooth L.a ∧ IsSemiDiscreteSmooth L.b ∧ IsSemiDiscreteSmooth L.c :=
  Iff.rfl

/-- Pointwise non-vanishing of `L.a` from `L.IsNonDegenerate`. -/
theorem nd_at {L : SemiDiscreteHyperbolicOp} (hnd : L.IsNonDegenerate) (n : ℤ) (x : ℝ) :
    L.a n x ≠ 0 := (L.isNonDegenerate_iff.mp hnd) n x

/-- Pointwise evaluation vanishing from `L.IsSolution ψ`. -/
theorem sol_at {L : SemiDiscreteHyperbolicOp} {ψ : ℤ → ℝ → ℝ} (hsol : L.IsSolution ψ)
    (n : ℤ) (x : ℝ) : L.eval ψ n x = 0 := ((L.isSolution_iff ψ).mp hsol) n x

/-- Pointwise differentiability of a smooth real function. -/
theorem sm_diff {f : ℝ → ℝ} (hf : IsSmoothReal f) (x : ℝ) : DifferentiableAt ℝ f x :=
  hf.differentiable (by simp) x

/-- Pointwise differentiability in `x` of a semi-discrete smooth function. -/
theorem sd_diff {ψ : ℤ → ℝ → ℝ} (hψ : IsSemiDiscreteSmooth ψ) (n : ℤ) (x : ℝ) :
    DifferentiableAt ℝ (ψ n) x := sm_diff (hψ n) x

/-- Pointwise non-vanishing of `L.hTilde` from non-degeneracy and non-vanishing `L.hInv`. -/
theorem hT_nz {L : SemiDiscreteHyperbolicOp} (hnd : L.IsNonDegenerate)
    (hh : ∀ n x, L.hInv n x ≠ 0) (n : ℤ) (x : ℝ) : L.hTilde n x ≠ 0 :=
  (L.hTilde_eq_mul_hInv (nd_at hnd n x)).symm ▸ mul_ne_zero (nd_at hnd n x) (hh n x)

/-- Pointwise non-vanishing of `L.kTilde` from non-degeneracy and non-vanishing `L.kInv`. -/
theorem kT_nz {L : SemiDiscreteHyperbolicOp} (hnd : L.IsNonDegenerate)
    (hk : ∀ n x, L.kInv n x ≠ 0) (n : ℤ) (x : ℝ) : L.kTilde n x ≠ 0 :=
  (L.kTilde_eq_mul_kInv (nd_at hnd n x)).symm ▸ mul_ne_zero (nd_at hnd n x) (hk n x)

/-- Transfer of `IsSmoothReal` across pointwise function equality. -/
theorem isSmoothReal_eq {f g : ℝ → ℝ} (hf : IsSmoothReal f) (h : ∀ x, g x = f x) :
    IsSmoothReal g := (funext h).symm ▸ hf

/-- Smoothness of arbitrary iterated derivatives `deriv^[k] f` of a smooth function `f`. -/
theorem isSmoothReal_iterDeriv {f : ℝ → ℝ} (hf : IsSmoothReal f) :
    ∀ k : ℕ, IsSmoothReal (deriv^[k] f)
  | 0 => hf
  | k + 1 => Function.iterate_succ_apply deriv k f ▸
      isSmoothReal_iterDeriv ((contDiff_infty_iff_deriv (𝕜 := ℝ)).mp hf).2 k

/-- Smoothness of the definite antiderivative `x ↦ ∫ t in 0..x, f t` of a smooth function. -/
theorem isSmoothReal_antiDeriv {f : ℝ → ℝ} (hf : IsSmoothReal f) :
    IsSmoothReal (fun x ↦ ∫ t in (0 : ℝ)..x, f t) := by
  have heq : (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, f t) =
      fun x : ℝ ↦ x * ∫ u in (0 : ℝ)..1, f (u * x) := funext fun x ↦ by
    simpa only [smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (a := (0 : ℝ)) (b := (1 : ℝ)) f x).symm
  rw [isSmoothReal_iff, heq]
  exact contDiff_id.mul (hf.comp (contDiff_snd.mul contDiff_fst)).parametric_intervalIntegral

/-- Fundamental theorem of calculus derivative of `x ↦ ∫ t in 0..x, f t` for smooth `f`. -/
theorem hasDerivAt_antiDeriv {f : ℝ → ℝ} (hf : IsSmoothReal f) (x : ℝ) :
    HasDerivAt (fun x' ↦ ∫ t in (0 : ℝ)..x', f t) (f x) x :=
  (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

/-- Smoothness of the determinant of a matrix with smooth entries. -/
theorem isSmoothReal_det {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, IsSmoothReal (fun x ↦ M x i j)) : IsSmoothReal (fun x ↦ (M x).det) :=
  isSmoothReal_eq
    (ContDiff.sum (s := Finset.univ) fun (σ : Equiv.Perm (Fin N)) _ ↦
      (contDiff_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ))).mul
        (contDiff_prod (t := Finset.univ) fun i _ ↦ hM (σ i) i))
    fun x ↦ by simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]

/-- Smoothness of every entry of the adjugate of a matrix with smooth entries. -/
theorem isSmoothReal_adjugate {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℝ}
    (hM : ∀ i j, IsSmoothReal (fun x ↦ M x i j)) (i j : Fin N) :
    IsSmoothReal (fun x ↦ (M x).adjugate i j) := by
  rw [show (fun x ↦ (M x).adjugate i j) =
      fun x ↦ ((M x).updateRow j (Pi.single i (1 : ℝ))).det
    from funext fun x ↦ Matrix.adjugate_apply _ _ _]
  refine isSmoothReal_det fun r c ↦ ?_; by_cases hr : r = j
  · subst hr
    exact isSmoothReal_eq (contDiff_const (c := (Pi.single i (1 : ℝ) : Fin N → ℝ) c))
      fun x ↦ by simp
  · exact isSmoothReal_eq (hM r c) fun x ↦ by simp [hr]

/-- Index cast along a propositional equality `m = n`. -/
def finCast {m n : ℕ} (h : m = n) (i : Fin m) : Fin n := ⟨i.val, h ▸ i.isLt⟩

/-- Definitional unfolding of `finCast`. -/
@[simp, grind =] theorem finCast_apply {m n : ℕ} (h : m = n) (i : Fin m) :
    finCast h i = ⟨i.val, h ▸ i.isLt⟩ := by delta finCast; rfl

/-- Sum reindexing along `finCast h`. -/
theorem sum_fin_cast_eq {m n : ℕ} (h : m = n) (f : Fin n → ℝ) :
    (∑ i : Fin m, f (finCast h i)) = ∑ j : Fin n, f j := by subst h; rfl

/-- Smoothness in `x` of `solveRec1D` for smooth nowhere-vanishing multipliers. -/
theorem isSmoothReal_solveRec1D {r : ℤ → ℝ → ℝ} (hrS : IsSemiDiscreteSmooth r)
    (hr0 : ∀ n x, r n x ≠ 0) (u₀ : ℝ) (n : ℤ) :
    IsSmoothReal (fun x ↦ solveRec1D (fun n' ↦ r n' x) u₀ n) := by
  induction n using Int.induction_on with
  | zero => exact isSmoothReal_eq contDiff_const fun x ↦ solveRec1D_zero _ u₀
  | succ k ih =>
    exact isSmoothReal_eq ((hrS (k : ℤ)).mul ih)
      fun x ↦ solveRec1D_add_one (fun n' ↦ hr0 n' x) u₀ (k : ℤ)
  | pred k ih =>
    exact isSmoothReal_eq (((hrS (-(k : ℤ) - 1)).inv (hr0 (-(k : ℤ) - 1))).mul ih)
      fun x ↦ solveRec1D_sub_one (fun n' ↦ hr0 n' x) u₀ (-(k : ℤ))

/-- Smoothness of `L.hTilde` when `L` is smooth. -/
theorem isSemiDiscreteSmooth_hTilde {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth) :
    IsSemiDiscreteSmooth L.hTilde := fun n ↦
  isSmoothReal_eq ((hL.2.2 n).sub ((hL.1 n).mul (hL.2.1 (n - 1)))) (L.hTilde_apply n)

/-- Smoothness of `L.kTilde` when `L` is smooth. -/
theorem isSemiDiscreteSmooth_kTilde {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth) :
    IsSemiDiscreteSmooth L.kTilde := fun n ↦ isSmoothReal_eq
  (((hL.2.2 n).sub (isSmoothReal_iterDeriv (hL.1 n) 1)).sub ((hL.1 n).mul (hL.2.1 n)))
  (L.kTilde_apply n)

private lemma isSemiDiscreteSmooth_hInv {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (hnd : L.IsNonDegenerate) : IsSemiDiscreteSmooth L.hInv := fun n ↦ isSmoothReal_eq
  (((hL.2.2 n).div (hL.1 n) (nd_at hnd n)).sub (hL.2.1 (n - 1))) (L.hInv_apply n)

private lemma isSemiDiscreteSmooth_kInv {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (hnd : L.IsNonDegenerate) : IsSemiDiscreteSmooth L.kInv := fun n ↦ isSmoothReal_eq
  ((((hL.2.2 n).div (hL.1 n) (nd_at hnd n)).sub
    ((isSmoothReal_iterDeriv (hL.1 n) 1).div (hL.1 n) (nd_at hnd n))).sub (hL.2.1 n))
  (L.kInv_apply n)

/-- Smoothness of `L.laplaceForward` when `L` is smooth, non-degenerate, and `L.hInv ≠ 0`. -/
theorem sd_laplaceForward_isSmooth {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (hnd : L.IsNonDegenerate) (hh : ∀ n x, L.hInv n x ≠ 0) : L.laplaceForward.IsSmooth :=
  have hhT := isSemiDiscreteSmooth_hTilde hL
  have hb : IsSemiDiscreteSmooth L.laplaceForward.b := fun n ↦ isSmoothReal_eq
    ((hL.2.1 (n - 1)).sub ((isSmoothReal_iterDeriv (hhT n) 1).div (hhT n) (hT_nz hnd hh n)))
    (L.laplaceForward_b n)
  ⟨fun n ↦ isSmoothReal_eq (hL.1 n) (L.laplaceForward_a n), hb, fun n ↦
    isSmoothReal_eq (((hhT n).add ((hL.1 n).mul (hb n))).add (isSmoothReal_iterDeriv (hL.1 n) 1))
      fun x ↦ by simp⟩

/-- Smoothness of `L.laplaceBackward` when `L` is smooth, non-degenerate, and `L.kInv ≠ 0`. -/
theorem sd_laplaceBackward_isSmooth {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (hnd : L.IsNonDegenerate) (hk : ∀ n x, L.kInv n x ≠ 0) : L.laplaceBackward.IsSmooth :=
  have hkT := isSemiDiscreteSmooth_kTilde hL
  have ha : IsSemiDiscreteSmooth L.laplaceBackward.a := fun n ↦ isSmoothReal_eq
    ((hL.1 n).mul ((hkT (n + 1)).div (hkT n) (kT_nz hnd hk n))) (L.laplaceBackward_a n)
  ⟨ha, fun n ↦ isSmoothReal_eq (hL.2.1 (n + 1)) (L.laplaceBackward_b n), fun n ↦
    isSmoothReal_eq ((hkT (n + 1)).add ((ha n).mul (hL.2.1 n)))
      fun x ↦ by rw [L.laplaceBackward_c, L.laplaceBackward_a]⟩

/-- Shift identity `L₀.laplaceSeriesPos (j + 1) = L₀.laplaceForward.laplaceSeriesPos j`. -/
theorem laplaceSeriesPos_shift (L₀ : SemiDiscreteHyperbolicOp) :
    ∀ j : ℕ, L₀.laplaceSeriesPos (j + 1) = L₀.laplaceForward.laplaceSeriesPos j
  | 0 => by
    rw [L₀.laplaceSeriesPos_succ, L₀.laplaceSeriesPos_zero, L₀.laplaceForward.laplaceSeriesPos_zero]
  | j + 1 => by
    rw [L₀.laplaceSeriesPos_succ (j + 1), laplaceSeriesPos_shift L₀ j,
      ← L₀.laplaceForward.laplaceSeriesPos_succ]

/-- Shift identity `L₀.laplaceSeriesNeg (j + 1) = L₀.laplaceBackward.laplaceSeriesNeg j`. -/
theorem laplaceSeriesNeg_shift (L₀ : SemiDiscreteHyperbolicOp) :
    ∀ j : ℕ, L₀.laplaceSeriesNeg (j + 1) = L₀.laplaceBackward.laplaceSeriesNeg j
  | 0 => by
    rw [L₀.laplaceSeriesNeg_succ, L₀.laplaceSeriesNeg_zero,
      L₀.laplaceBackward.laplaceSeriesNeg_zero]
  | j + 1 => by
    rw [L₀.laplaceSeriesNeg_succ (j + 1), laplaceSeriesNeg_shift L₀ j,
      ← L₀.laplaceBackward.laplaceSeriesNeg_succ]

/-- Additivity of indices in `L₀.laplaceSeriesPos`. -/
theorem laplaceSeriesPos_add_idx (L₀ : SemiDiscreteHyperbolicOp) (a : ℕ) :
    ∀ b : ℕ, (L₀.laplaceSeriesPos a).laplaceSeriesPos b = L₀.laplaceSeriesPos (a + b)
  | 0 => by simp [(L₀.laplaceSeriesPos a).laplaceSeriesPos_zero]
  | b + 1 => by
    rw [(L₀.laplaceSeriesPos a).laplaceSeriesPos_succ, laplaceSeriesPos_add_idx L₀ a b,
      ← Nat.add_assoc, L₀.laplaceSeriesPos_succ]

/-- Additivity of indices in `L₀.laplaceSeriesNeg`. -/
theorem laplaceSeriesNeg_add_idx (L₀ : SemiDiscreteHyperbolicOp) (a : ℕ) :
    ∀ b : ℕ, (L₀.laplaceSeriesNeg a).laplaceSeriesNeg b = L₀.laplaceSeriesNeg (a + b)
  | 0 => by simp [(L₀.laplaceSeriesNeg a).laplaceSeriesNeg_zero]
  | b + 1 => by
    rw [(L₀.laplaceSeriesNeg a).laplaceSeriesNeg_succ, laplaceSeriesNeg_add_idx L₀ a b,
      ← Nat.add_assoc, L₀.laplaceSeriesNeg_succ]

/-- Non-degeneracy along the negative Laplace series up to index `s`. -/
theorem laplaceSeriesNeg_isNonDegenerate {L₀ : SemiDiscreteHyperbolicOp} {s : ℕ}
    (hL₀ : L₀.IsNonDegenerate) (hk : ∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0) :
    ∀ i ≤ s, (L₀.laplaceSeriesNeg i).IsNonDegenerate
  | 0, _ => by rw [L₀.laplaceSeriesNeg_zero]; exact hL₀
  | i + 1, hi => L₀.laplaceSeriesNeg_succ i ▸
      SemiDiscreteHyperbolicOp.laplaceBackward_isNonDegenerate
        (laplaceSeriesNeg_isNonDegenerate hL₀ hk i (Nat.le_of_succ_le hi)) (hk i hi)

/-- Smoothness of `L₀.laplaceSeriesPos r` when all preceding `hInv` vanish nowhere. -/
theorem sd_laplaceSeriesPos_isSmooth (L₀ : SemiDiscreteHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hnd : L₀.IsNonDegenerate) :
    ∀ r, (∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0) →
      (L₀.laplaceSeriesPos r).IsSmooth
  | 0, _ => by rw [L₀.laplaceSeriesPos_zero]; exact hL₀
  | r + 1, hh => L₀.laplaceSeriesPos_succ r ▸ sd_laplaceForward_isSmooth
      (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd r fun j hj ↦ hh j (Nat.lt_succ_of_lt hj))
      (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd r) (hh r (Nat.lt_succ_self r))

/-- Smoothness of `L₀.laplaceSeriesNeg s` when all preceding `kInv` vanish nowhere. -/
theorem sd_laplaceSeriesNeg_isSmooth (L₀ : SemiDiscreteHyperbolicOp) (hL₀ : L₀.IsSmooth)
    (hnd : L₀.IsNonDegenerate) :
    ∀ s, (∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0) →
      (L₀.laplaceSeriesNeg s).IsSmooth
  | 0, _ => by rw [L₀.laplaceSeriesNeg_zero]; exact hL₀
  | s + 1, hk => L₀.laplaceSeriesNeg_succ s ▸ sd_laplaceBackward_isSmooth
      (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd s fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))
      (laplaceSeriesNeg_isNonDegenerate hnd (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)) s le_rfl)
      (hk s (Nat.lt_succ_self s))

/-- Smoothness of `L.gaugeTransform ω` for smooth nowhere-vanishing gauge `ω`. -/
theorem gaugeTransform_isSmooth {L : SemiDiscreteHyperbolicOp} {ω : ℤ → ℝ → ℝ}
    (hL : L.IsSmooth) (hωS : IsSemiDiscreteSmooth ω) (hω0 : ∀ n x, ω n x ≠ 0) :
    (L.gaugeTransform ω).IsSmooth :=
  ⟨fun n ↦ isSmoothReal_eq (((hL.1 n).mul (hωS n)).div (hωS (n + 1)) (hω0 (n + 1)))
    (L.gaugeTransform_a ω n),
   fun n ↦ isSmoothReal_eq ((hL.2.1 n).add
    ((isSmoothReal_iterDeriv (hωS (n + 1)) 1).div (hωS (n + 1)) (hω0 (n + 1))))
    (L.gaugeTransform_b ω n),
   fun n ↦ isSmoothReal_eq ((((hL.2.2 n).mul (hωS n)).add
    ((hL.1 n).mul (isSmoothReal_iterDeriv (hωS n) 1))).div (hωS (n + 1)) (hω0 (n + 1)))
    (L.gaugeTransform_c ω n)⟩

/-- Composition of two gauge transformations multiplies their gauge functions. -/
theorem sd_gaugeTransform_gaugeTransform (L : SemiDiscreteHyperbolicOp) {u v : ℤ → ℝ → ℝ}
    (hu0 : ∀ n x, u n x ≠ 0) (hv0 : ∀ n x, v n x ≠ 0)
    (hdu : ∀ n x, DifferentiableAt ℝ (u n) x) (hdv : ∀ n x, DifferentiableAt ℝ (v n) x) :
    (L.gaugeTransform u).gaugeTransform v = L.gaugeTransform (fun n x ↦ u n x * v n x) := by
  ext n x
  · simp only [SemiDiscreteHyperbolicOp.gaugeTransform_a]; ring
  · have hd : deriv (fun x' ↦ u (n + 1) x' * v (n + 1) x') x =
        deriv (u (n + 1)) x * v (n + 1) x + u (n + 1) x * deriv (v (n + 1)) x :=
      ((hdu (n + 1) x).hasDerivAt.mul (hdv (n + 1) x).hasDerivAt).deriv
    simp only [SemiDiscreteHyperbolicOp.gaugeTransform_b]; rw [hd]
    have := hu0 (n + 1) x; have := hv0 (n + 1) x; field_simp; ring
  · have hd : deriv (fun x' ↦ u n x' * v n x') x =
        deriv (u n) x * v n x + u n x * deriv (v n) x :=
      ((hdu n x).hasDerivAt.mul (hdv n x).hasDerivAt).deriv
    simp only [SemiDiscreteHyperbolicOp.gaugeTransform_c, SemiDiscreteHyperbolicOp.gaugeTransform_a]
    rw [hd]; have := hu0 n x; have := hu0 (n + 1) x; have := hv0 n x; have := hv0 (n + 1) x
    field_simp; ring

/-- Smoothness preservation under `L.forwardDarbouxOp`. -/
theorem isSemiDiscreteSmooth_forwardDarbouxOp {L : SemiDiscreteHyperbolicOp}
    {ψ : ℤ → ℝ → ℝ} (hL : L.IsSmooth) (hψ : IsSemiDiscreteSmooth ψ) :
    IsSemiDiscreteSmooth (L.forwardDarbouxOp ψ) := fun n ↦ isSmoothReal_eq
  ((isSmoothReal_iterDeriv (hψ n) 1).add ((hL.2.1 (n - 1)).mul (hψ n)))
  (L.forwardDarbouxOp_apply ψ n)

/-- Smoothness preservation under `L.backwardDarbouxOp`. -/
theorem isSemiDiscreteSmooth_backwardDarbouxOp {L : SemiDiscreteHyperbolicOp}
    {ψ : ℤ → ℝ → ℝ} (hL : L.IsSmooth) (hψ : IsSemiDiscreteSmooth ψ) :
    IsSemiDiscreteSmooth (L.backwardDarbouxOp ψ) := fun n ↦ isSmoothReal_eq
  ((hψ (n + 1)).add ((hL.1 n).mul (hψ n))) (L.backwardDarbouxOp_apply ψ n)

/-- Smoothness preservation under `L.forwardDarbouxInvOp`. -/
theorem isSemiDiscreteSmooth_forwardDarbouxInvOp {L : SemiDiscreteHyperbolicOp}
    {φ : ℤ → ℝ → ℝ} (hL : L.IsSmooth) (hnd : L.IsNonDegenerate)
    (hh : ∀ n x, L.hInv n x ≠ 0) (hφ : IsSemiDiscreteSmooth φ) :
    IsSemiDiscreteSmooth (L.forwardDarbouxInvOp φ) := fun n ↦ isSmoothReal_eq
  ((((hL.1 n).mul (isSemiDiscreteSmooth_hInv hL hnd n)).inv
    fun x ↦ mul_ne_zero (nd_at hnd n x) (hh n x)).neg.mul
    (isSemiDiscreteSmooth_backwardDarbouxOp hL hφ n)) (L.forwardDarbouxInvOp_apply φ n)

/-- Smoothness preservation under `L.backwardDarbouxInvOp`. -/
theorem isSemiDiscreteSmooth_backwardDarbouxInvOp {L : SemiDiscreteHyperbolicOp}
    {φ : ℤ → ℝ → ℝ} (hL : L.IsSmooth) (hnd : L.IsNonDegenerate)
    (hk : ∀ n x, L.kInv n x ≠ 0) (hφ : IsSemiDiscreteSmooth φ) :
    IsSemiDiscreteSmooth (L.backwardDarbouxInvOp φ) := fun n ↦ isSmoothReal_eq
  ((((hL.1 n).mul (isSemiDiscreteSmooth_kInv hL hnd n)).inv
    fun x ↦ mul_ne_zero (nd_at hnd n x) (hk n x)).neg.mul
    ((isSmoothReal_iterDeriv (hφ n) 1).add ((hL.2.1 n).mul (hφ n))))
  fun x ↦ by rw [L.backwardDarbouxInvOp_apply, L.opX_apply]; rfl

/-- Smoothness preservation under `semiDiscreteCascadePos`. -/
theorem isSemiDiscreteSmooth_semiDiscreteCascadePos (L₀ : SemiDiscreteHyperbolicOp)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate) :
    ∀ r, (∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0) →
      ∀ ψ, IsSemiDiscreteSmooth ψ → IsSemiDiscreteSmooth (semiDiscreteCascadePos L₀ r ψ)
  | 0, _, _, hψ => semiDiscreteCascadePos_zero L₀ _ ▸ hψ
  | r + 1, hh, ψ, hψ => semiDiscreteCascadePos_succ L₀ r ψ ▸
      isSemiDiscreteSmooth_forwardDarbouxOp
        (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd r fun j hj ↦ hh j (Nat.lt_succ_of_lt hj))
        (isSemiDiscreteSmooth_semiDiscreteCascadePos L₀ hL₀ hnd r
          (fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)) ψ hψ)

/-- Smoothness preservation under `semiDiscreteCascadeNeg`. -/
theorem isSemiDiscreteSmooth_semiDiscreteCascadeNeg (L₀ : SemiDiscreteHyperbolicOp)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate) :
    ∀ s, (∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0) →
      ∀ ψ, IsSemiDiscreteSmooth ψ → IsSemiDiscreteSmooth (semiDiscreteCascadeNeg L₀ s ψ)
  | 0, _, _, hψ => semiDiscreteCascadeNeg_zero L₀ _ ▸ hψ
  | s + 1, hk, ψ, hψ => semiDiscreteCascadeNeg_succ L₀ s ψ ▸
      isSemiDiscreteSmooth_backwardDarbouxOp
        (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd s fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))
        (isSemiDiscreteSmooth_semiDiscreteCascadeNeg L₀ hL₀ hnd s
          (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)) ψ hψ)

/-- Smoothness preservation under `semiDiscreteCascadeInvPos`. -/
theorem isSemiDiscreteSmooth_semiDiscreteCascadeInvPos (L₀ : SemiDiscreteHyperbolicOp)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate) :
    ∀ r, (∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).hInv n x ≠ 0) →
      ∀ φ, IsSemiDiscreteSmooth φ → IsSemiDiscreteSmooth (semiDiscreteCascadeInvPos L₀ r φ)
  | 0, _, _, hφ => semiDiscreteCascadeInvPos_zero L₀ _ ▸ hφ
  | r + 1, hh, φ, hφ => semiDiscreteCascadeInvPos_succ L₀ r φ ▸
      isSemiDiscreteSmooth_semiDiscreteCascadeInvPos L₀ hL₀ hnd r
        (fun j hj ↦ hh j (Nat.lt_succ_of_lt hj)) _
        (isSemiDiscreteSmooth_forwardDarbouxInvOp
          (sd_laplaceSeriesPos_isSmooth L₀ hL₀ hnd r fun j hj ↦ hh j (Nat.lt_succ_of_lt hj))
          (SemiDiscreteHyperbolicOp.laplaceSeriesPos_isNonDegenerate hnd r)
          (hh r (Nat.lt_succ_self r)) hφ)

/-- Smoothness preservation under `semiDiscreteCascadeInvNeg`. -/
theorem isSemiDiscreteSmooth_semiDiscreteCascadeInvNeg (L₀ : SemiDiscreteHyperbolicOp)
    (hL₀ : L₀.IsSmooth) (hnd : L₀.IsNonDegenerate) :
    ∀ s, (∀ i < s, ∀ n x, (L₀.laplaceSeriesNeg i).kInv n x ≠ 0) →
      ∀ φ, IsSemiDiscreteSmooth φ → IsSemiDiscreteSmooth (semiDiscreteCascadeInvNeg L₀ s φ)
  | 0, _, _, hφ => semiDiscreteCascadeInvNeg_zero L₀ _ ▸ hφ
  | s + 1, hk, φ, hφ => semiDiscreteCascadeInvNeg_succ L₀ s φ ▸
      isSemiDiscreteSmooth_semiDiscreteCascadeInvNeg L₀ hL₀ hnd s
        (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)) _
        (isSemiDiscreteSmooth_backwardDarbouxInvOp
          (sd_laplaceSeriesNeg_isSmooth L₀ hL₀ hnd s fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))
          (laplaceSeriesNeg_isNonDegenerate hnd (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi)) s le_rfl)
          (hk s (Nat.lt_succ_self s)) hφ)

/-- Shift identity for `semiDiscreteCascadeInvPos`. -/
theorem semiDiscreteCascadeInvPos_shift (L₀ : SemiDiscreteHyperbolicOp) :
    ∀ r φ, semiDiscreteCascadeInvPos L₀ (r + 1) φ =
      L₀.forwardDarbouxInvOp (semiDiscreteCascadeInvPos L₀.laplaceForward r φ)
  | 0, _ => by simp [semiDiscreteCascadeInvPos_succ, semiDiscreteCascadeInvPos_zero,
      L₀.laplaceSeriesPos_zero]
  | r + 1, φ => by rw [semiDiscreteCascadeInvPos_succ, semiDiscreteCascadeInvPos_shift L₀ r,
      laplaceSeriesPos_shift L₀ r, ← semiDiscreteCascadeInvPos_succ]

/-- Shift identity for `semiDiscreteCascadeInvNeg`. -/
theorem semiDiscreteCascadeInvNeg_shift (L₀ : SemiDiscreteHyperbolicOp) :
    ∀ s φ, semiDiscreteCascadeInvNeg L₀ (s + 1) φ =
      L₀.backwardDarbouxInvOp (semiDiscreteCascadeInvNeg L₀.laplaceBackward s φ)
  | 0, _ => by simp [semiDiscreteCascadeInvNeg_succ, semiDiscreteCascadeInvNeg_zero,
      L₀.laplaceSeriesNeg_zero]
  | s + 1, φ => by rw [semiDiscreteCascadeInvNeg_succ, semiDiscreteCascadeInvNeg_shift L₀ s,
      laplaceSeriesNeg_shift L₀ s, ← semiDiscreteCascadeInvNeg_succ]

/-- Linearity of `semiDiscreteCascadeNeg` under subtraction. -/
theorem semiDiscreteCascadeNeg_sub (L₀ : SemiDiscreteHyperbolicOp) :
    ∀ k ψ₁ ψ₂, semiDiscreteCascadeNeg L₀ k (ψ₁ - ψ₂) =
      semiDiscreteCascadeNeg L₀ k ψ₁ - semiDiscreteCascadeNeg L₀ k ψ₂
  | 0, _, _ => by simp [semiDiscreteCascadeNeg_zero]
  | k + 1, ψ₁, ψ₂ => by
    rw [semiDiscreteCascadeNeg_succ, semiDiscreteCascadeNeg_succ, semiDiscreteCascadeNeg_succ,
      semiDiscreteCascadeNeg_sub L₀ k ψ₁ ψ₂]
    ext n x; simp [SemiDiscreteHyperbolicOp.backwardDarbouxOp_apply]; ring

/-- Annihilation of `0` by `semiDiscreteCascadePos`. -/
theorem semiDiscreteCascadePos_zero_fun (L₀ : SemiDiscreteHyperbolicOp) :
    ∀ k, semiDiscreteCascadePos L₀ k 0 = 0
  | 0 => semiDiscreteCascadePos_zero L₀ 0
  | k + 1 => by rw [semiDiscreteCascadePos_succ, semiDiscreteCascadePos_zero_fun L₀ k]
                ext n x; simp [SemiDiscreteHyperbolicOp.forwardDarbouxOp_apply]

/-- Annihilation of `0` by `semiDiscreteCascadeNeg`. -/
theorem semiDiscreteCascadeNeg_zero_fun (L₀ : SemiDiscreteHyperbolicOp) :
    ∀ k, semiDiscreteCascadeNeg L₀ k 0 = 0
  | 0 => semiDiscreteCascadeNeg_zero L₀ 0
  | k + 1 => by rw [semiDiscreteCascadeNeg_succ, semiDiscreteCascadeNeg_zero_fun L₀ k]
                ext n x; simp [SemiDiscreteHyperbolicOp.backwardDarbouxOp_apply]

/-- Linearity of `L.IsSolution` under subtraction of smooth fields. -/
theorem isSolution_sub {L : SemiDiscreteHyperbolicOp} {ψ₁ ψ₂ : ℤ → ℝ → ℝ}
    (h1 : IsSemiDiscreteSmooth ψ₁) (h2 : IsSemiDiscreteSmooth ψ₂)
    (hs1 : L.IsSolution ψ₁) (hs2 : L.IsSolution ψ₂) : L.IsSolution (ψ₁ - ψ₂) :=
  (L.isSolution_iff _).mpr fun n x ↦ by
    have hd0 := ((sd_diff h1 n x).hasDerivAt.sub (sd_diff h2 n x).hasDerivAt).deriv
    have hd1 := ((sd_diff h1 (n + 1) x).hasDerivAt.sub (sd_diff h2 (n + 1) x).hasDerivAt).deriv
    have hs := sol_at hs1 n x; have ht := sol_at hs2 n x
    simp only [SemiDiscreteHyperbolicOp.eval_apply, Pi.sub_apply] at hs ht ⊢
    rw [hd0, hd1]; linarith

/-- Linearity of `L.IsSolution` under addition of smooth fields. -/
theorem isSolution_add {L : SemiDiscreteHyperbolicOp} {ψ₁ ψ₂ : ℤ → ℝ → ℝ}
    (h1 : IsSemiDiscreteSmooth ψ₁) (h2 : IsSemiDiscreteSmooth ψ₂)
    (hs1 : L.IsSolution ψ₁) (hs2 : L.IsSolution ψ₂) : L.IsSolution (ψ₁ + ψ₂) :=
  (L.isSolution_iff _).mpr fun n x ↦ by
    have hd0 := ((sd_diff h1 n x).hasDerivAt.add (sd_diff h2 n x).hasDerivAt).deriv
    have hd1 := ((sd_diff h1 (n + 1) x).hasDerivAt.add (sd_diff h2 (n + 1) x).hasDerivAt).deriv
    have hs := sol_at hs1 n x; have ht := sol_at hs2 n x
    simp only [SemiDiscreteHyperbolicOp.eval_apply, Pi.add_apply] at hs ht ⊢
    rw [hd0, hd1]; linarith

private noncomputable def sdOdeCompanionCLM (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ) (t : ℝ) :
    (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ if h : i.val < m then v ⟨i.val + 1, by omega⟩
        else -(∑ k : Fin (m + 1), (c k.castSucc t / c (Fin.last (m + 1)) t) * v k)
      map_add' := fun u v ↦ by
        ext i; by_cases h : i.val < m <;>
          simp [h, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_comm]
      map_smul' := fun r v ↦ by
        ext i; by_cases h : i.val < m <;>
          simp [h, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }

private lemma sdOdeCompanionCLM_apply (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ) (t : ℝ)
    (v : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    sdOdeCompanionCLM m c t v i =
      if h : i.val < m then v ⟨i.val + 1, by omega⟩
      else -(∑ k : Fin (m + 1), (c k.castSucc t / c (Fin.last (m + 1)) t) * v k) := rfl

private lemma continuous_sdOdeCompanionCLM (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, Continuous (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0) :
    Continuous (sdOdeCompanionCLM m c) := by
  rw [continuous_clm_apply]; intro v; rw [continuous_pi_iff]; intro i; by_cases hi : i.val < m
  · simpa [sdOdeCompanionCLM_apply, hi] using continuous_const
  · simp only [sdOdeCompanionCLM_apply, hi, ↓reduceDIte]
    exact (continuous_finsetSum Finset.univ fun k _ ↦
      (((hc k.castSucc).div (hc (Fin.last (m + 1))) hc_top).mul continuous_const)).neg

private lemma sdDysonState_eq_iterDeriv {m : ℕ} {c : Fin (m + 2) → ℝ → ℝ}
    {w g : ℝ → Fin (m + 1) → ℝ} (hg0 : ∀ τ (j : Fin m), g τ j.castSucc = 0)
    (hw : ∀ τ, HasDerivAt w (sdOdeCompanionCLM m c τ (w τ) + g τ) τ) :
    ∀ (n : ℕ) (hn : n < m + 1) (t : ℝ), w t ⟨n, hn⟩ = deriv^[n] (fun τ ↦ w τ 0) t
  | 0, _, _ => rfl
  | n + 1, hn, t => by
    have hcomp := (hasDerivAt_pi.mp (hw t)) ⟨n, by omega⟩
    have hm : (sdOdeCompanionCLM m c t (w t) + g t) ⟨n, by omega⟩ = w t ⟨n + 1, hn⟩ := by
      simp only [Pi.add_apply, sdOdeCompanionCLM_apply, show n < m by omega, ↓reduceDIte]
      have h0 : g t ⟨n, by omega⟩ = 0 := hg0 t ⟨n, by omega⟩
      rw [h0, add_zero]
    rw [hm, show (fun s ↦ w s ⟨n, by omega⟩) = deriv^[n] (fun s ↦ w s 0) from
      funext (sdDysonState_eq_iterDeriv hg0 hw n (by omega))] at hcomp
    rw [Function.iterate_succ_apply', hcomp.deriv]

private lemma contDiff_of_contDiff_iterDeriv {m d : ℕ} {X : ℝ → ℝ}
    (hdiff : ∀ k ≤ m, Differentiable ℝ (deriv^[k] X))
    (htop : ContDiff ℝ d (deriv^[m] X)) : ContDiff ℝ (m + d : ℕ) X := by
  induction m generalizing X with
  | zero => simpa using htop
  | succ m ih =>
    rw [show (m + 1 + d : ℕ) = (m + d : ℕ) + 1 by omega, Nat.cast_add, Nat.cast_one,
      contDiff_succ_iff_deriv]
    exact ⟨hdiff 0 (Nat.zero_le _), by simp, ih
      (fun k hk ↦ by simpa only [← Function.iterate_succ_apply] using hdiff (k + 1) (by omega))
      (by simpa only [← Function.iterate_succ_apply] using htop)⟩

private lemma contDiff_iterDeriv {X : ℝ → ℝ} :
    ∀ k (d : ℕ), ContDiff ℝ (k + d : ℕ) X → ContDiff ℝ d (deriv^[k] X)
  | 0, _, h => by simpa using h
  | k + 1, d, h => by
    rw [Function.iterate_succ_apply]
    have h' : ContDiff ℝ ((k + d : ℕ) + 1 : ℕ) X := by convert h using 2; ring
    exact contDiff_iterDeriv k d ((contDiff_succ_iff_deriv (𝕜 := ℝ)).mp h').2.2

private lemma isSmoothReal_of_nthOrderODE {m : ℕ} (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmoothReal (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0)
    (f : ℝ → ℝ) (hf : IsSmoothReal f) (X : ℝ → ℝ)
    (hdiff : ∀ k ≤ m + 1, Differentiable ℝ (deriv^[k] X))
    (hode : ∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] X t) = f t) : IsSmoothReal X := by
  have heq : deriv^[m + 1] X = fun t ↦
      (f t - ∑ j : Fin (m + 1), c j.castSucc t * deriv^[j.val] X t) / c (Fin.last (m + 1)) t :=
    funext fun t ↦ by
      have h := hode t; rw [Fin.sum_univ_castSucc] at h
      simp only [Fin.val_last, Fin.val_castSucc] at h
      exact eq_div_of_mul_eq (hc_top t) (by linarith)
  have hstep : ∀ d : ℕ, ContDiff ℝ (m + 1 + d : ℕ) X := by
    intro d
    induction d with
    | zero =>
      exact contDiff_of_contDiff_iterDeriv (fun k hk ↦ hdiff k (by omega))
        (contDiff_zero.mpr (hdiff (m + 1) le_rfl).continuous)
    | succ d ih =>
      refine contDiff_of_contDiff_iterDeriv (fun k hk ↦ hdiff k (by omega)) (heq ▸ ?_)
      exact ((hf.of_le (by simp)).sub (ContDiff.sum (s := Finset.univ) fun j _ ↦
        ((hc j.castSucc).of_le (by simp)).mul (contDiff_iterDeriv j.val (d + 1)
          (ih.of_le (by exact_mod_cast
            (by have := j.isLt; omega : j.val + (d + 1) ≤ m + 1 + d)))))).div
        ((hc (Fin.last (m + 1))).of_le (by simp)) hc_top
  rw [isSmoothReal_iff, contDiff_infty]; intro n
  exact (hstep n).of_le (by exact_mod_cast (by omega : n ≤ m + 1 + n))

private lemma sdNthOrderODE_dyson (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmoothReal (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0)
    (f : ℝ → ℝ) (hf : IsSmoothReal f) (v₀ : Fin (m + 1) → ℝ) :
    let M := sdOdeCompanionCLM m c
    let g : ℝ → (Fin (m + 1) → ℝ) := fun t i ↦
      if i.val < m then 0 else f t / c (Fin.last (m + 1)) t
    let w : ℝ → (Fin (m + 1) → ℝ) := fun t ↦
      TauCeti.dysonSeriesLeft M t (v₀ + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s (g s))
    IsSmoothReal (fun t ↦ w t 0) ∧
      (∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] (fun τ ↦ w τ 0) t) = f t) ∧
      (∀ k : Fin (m + 1), ∀ t, w t k = deriv^[k.val] (fun τ ↦ w τ 0) t) := by
  let M := sdOdeCompanionCLM m c
  have hM := continuous_sdOdeCompanionCLM m c (fun i ↦ (hc i).continuous) hc_top
  let g : ℝ → (Fin (m + 1) → ℝ) := fun t i ↦
    if i.val < m then 0 else f t / c (Fin.last (m + 1)) t
  have hg : Continuous g := continuous_pi_iff.mpr fun i ↦ by
    by_cases hi : i.val < m
    · simpa [g, hi] using continuous_const
    · simp only [g, hi, ↓reduceIte]
      exact hf.continuous.div (hc (Fin.last (m + 1))).continuous hc_top
  let w : ℝ → (Fin (m + 1) → ℝ) := fun t ↦
    TauCeti.dysonSeriesLeft M t (v₀ + ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s (g s))
  have hw := TauCeti.hasDerivAt_dysonSeriesLeft_apply_add_integral hM hg v₀
  let X : ℝ → ℝ := fun t ↦ w t 0
  have hwt : ∀ k : Fin (m + 1), ∀ t, w t k = deriv^[k.val] X t := fun k t ↦
    sdDysonState_eq_iterDeriv (fun _ (j : Fin m) ↦ by simp [g, j.isLt]) hw k.val k.isLt t
  have hdiff_lt : ∀ (j : ℕ) (hj : j < m + 1), Differentiable ℝ (deriv^[j] X) := fun j hj ↦ by
    rw [show deriv^[j] X = fun t ↦ w t ⟨j, hj⟩ from (funext (hwt ⟨j, hj⟩)).symm]
    exact fun t ↦ ((hasDerivAt_pi.mp (hw t)) ⟨j, hj⟩).differentiableAt
  have hode : ∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] X t) = f t := fun t ↦ by
    have hcomp := (hasDerivAt_pi.mp (hw t)) ⟨m, Nat.lt_succ_self m⟩
    rw [show (fun τ ↦ w τ ⟨m, Nat.lt_succ_self m⟩) = deriv^[m] X from
      funext (hwt ⟨m, Nat.lt_succ_self m⟩)] at hcomp
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    rw [Function.iterate_succ_apply', hcomp.deriv]
    simp only [Pi.add_apply, sdOdeCompanionCLM_apply, g, lt_self_iff_false, ↓reduceDIte, ite_false]
    change (∑ j : Fin (m + 1), c j.castSucc t * deriv^[j.val] X t) +
      c (Fin.last (m + 1)) t * (-(∑ j : Fin (m + 1),
        (c j.castSucc t / c (Fin.last (m + 1)) t) * w t j) + f t / c (Fin.last (m + 1)) t) = f t
    have ht0 := hc_top t
    have hmul : c (Fin.last (m + 1)) t * (-(∑ j : Fin (m + 1),
        (c j.castSucc t / c (Fin.last (m + 1)) t) * w t j) + f t / c (Fin.last (m + 1)) t) =
        -(∑ j : Fin (m + 1), c j.castSucc t * deriv^[j.val] X t) + f t := by
      rw [mul_add, mul_neg, Finset.mul_sum, mul_div_cancel₀ _ ht0]; congr 1
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_); rw [hwt j t]; field_simp [ht0]
    rw [hmul]; ring
  refine ⟨isSmoothReal_of_nthOrderODE c hc hc_top f hf X (fun j hj ↦ ?_) hode, hode, hwt⟩
  by_cases hjlt : j < m + 1
  · exact hdiff_lt j hjlt
  · have hj_eq : j = m + 1 := by omega
    subst hj_eq
    rw [show deriv^[m + 1] X = fun t ↦
        (f t - ∑ i : Fin (m + 1), c i.castSucc t * deriv^[i.val] X t) / c (Fin.last (m + 1)) t from
      funext fun t ↦ by
        have h := hode t; rw [Fin.sum_univ_castSucc] at h
        simp only [Fin.val_last, Fin.val_castSucc] at h
        exact eq_div_of_mul_eq (hc_top t) (by linarith)]
    exact ((hf.differentiable (by simp)).sub (Differentiable.fun_sum fun i _ ↦
      ((hc i.castSucc).differentiable (by simp)).mul (hdiff_lt i.val i.isLt))).div
      ((hc (Fin.last (m + 1))).differentiable (by simp)) hc_top

/-- Existence of a global smooth solution to an inhomogeneous `(m + 1)`-st order linear ODE with
smooth coefficients and nowhere-vanishing leading coefficient. -/
theorem sdNthOrderODE_solve_inhomog_aux (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmoothReal (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0)
    (f : ℝ → ℝ) (hf : IsSmoothReal f) :
    ∃ X : ℝ → ℝ, IsSmoothReal X ∧
      ∀ t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] X t) = f t :=
  let ⟨hsm, hode, _⟩ := sdNthOrderODE_dyson m c hc hc_top f hf 0; ⟨_, hsm, hode⟩

/-- Existence of a smooth fundamental system of `m + 1` solutions with nowhere-vanishing Wronskian
for a homogeneous `(m + 1)`-st order linear ODE. -/
theorem sdNthOrderODE_fundamentalSystem (m : ℕ) (c : Fin (m + 2) → ℝ → ℝ)
    (hc : ∀ i, IsSmoothReal (c i)) (hc_top : ∀ t, c (Fin.last (m + 1)) t ≠ 0) :
    ∃ ξ : Fin (m + 1) → ℝ → ℝ, (∀ k, IsSmoothReal (ξ k)) ∧
      (∀ k t, (∑ i : Fin (m + 2), c i t * deriv^[i.val] (ξ k) t) = 0) ∧
      (∀ t, (Matrix.of fun k i : Fin (m + 1) ↦ deriv^[i.val] (ξ k) t).det ≠ 0) := by
  let M := sdOdeCompanionCLM m c
  have hM := continuous_sdOdeCompanionCLM m c (fun i ↦ (hc i).continuous) hc_top
  have hg0 : ∀ s, (fun i : Fin (m + 1) ↦
      if i.val < m then (0 : ℝ) else 0 / c (Fin.last (m + 1)) s) = 0 := fun _ ↦ by
    ext i; split_ifs <;> simp
  let ξ : Fin (m + 1) → ℝ → ℝ := fun k t ↦ TauCeti.dysonSeriesLeft M t (Pi.single k 1) 0
  have hξ_eq : ∀ k, ξ k = fun t ↦ TauCeti.dysonSeriesLeft M t ((Pi.single k 1) +
      ∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s
        (fun i : Fin (m + 1) ↦ if i.val < m then 0 else 0 / c (Fin.last (m + 1)) s)) 0 := by
    intro k; ext t
    have hzero : (∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s
        (fun i : Fin (m + 1) ↦ if i.val < m then 0 else 0 / c (Fin.last (m + 1)) s)) = 0 := by
      simp only [zero_div, ite_self]
      change (∫ s in (0 : ℝ)..t, TauCeti.dysonSeries (-M) s 0) = 0
      simp
    rw [hzero, add_zero]
  refine ⟨ξ, fun k ↦ (hξ_eq k).symm ▸
      (sdNthOrderODE_dyson m c hc hc_top 0 contDiff_const (Pi.single k 1)).1,
    fun k t ↦ (hξ_eq k).symm ▸
      (sdNthOrderODE_dyson m c hc hc_top 0 contDiff_const (Pi.single k 1)).2.1 t,
    fun t hdet ↦ ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hlin : TauCeti.dysonSeriesLeft M t v = 0 := by
    have hvsum : v = ∑ k : Fin (m + 1), v k • (Pi.single k (1 : ℝ)) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hvsum, map_sum]; ext i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hvi := congrFun hv i
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at hvi
    refine hvi.symm ▸ Finset.sum_congr rfl fun k _ ↦ ?_
    have hwt := (sdNthOrderODE_dyson m c hc hc_top 0 contDiff_const (Pi.single k 1)).2.2 i t
    simp only [Pi.zero_apply, hg0, map_zero, intervalIntegral.integral_zero, add_zero] at hwt
    rw [hwt]
  have hvv := congrArg (fun f : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) ↦ f v)
    (TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hM t)
  change TauCeti.dysonSeries (-M) t (TauCeti.dysonSeriesLeft M t v) = v at hvv
  rw [hlin, map_zero] at hvv; exact hv0 hvv.symm

/-! ### 2. Semi-Discrete Darboux Expansions and Linear Independence -/

/-- Pure-`N` semi-discrete Darboux shift expansion `\sum_{i=0}^r A_{i,n}(x) N_{n+i}`. -/
def semiDiscreteDarbouxExpansionN {r : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ)
    (N : ℤ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  ∑ i : Fin (r + 1), A i n x * N (n + (i.val : ℤ))

/-- Definitional unfolding of `semiDiscreteDarbouxExpansionN`. -/
@[simp, grind =] theorem semiDiscreteDarbouxExpansionN_apply {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxExpansionN A N n x =
      ∑ i : Fin (r + 1), A i n x * N (n + (i.val : ℤ)) := by
  delta semiDiscreteDarbouxExpansionN; rfl

/-- Pure-`X` semi-discrete Darboux derivative expansion `\sum_{j=0}^s B_{j,n}(x) X^{(j)}(x)`. -/
noncomputable def semiDiscreteDarbouxExpansionX {s : ℕ} (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (X : ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  ∑ j : Fin (s + 1), B j n x * deriv^[j.val] X x

/-- Definitional unfolding of `semiDiscreteDarbouxExpansionX`. -/
@[simp, grind =] theorem semiDiscreteDarbouxExpansionX_apply {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxExpansionX B X n x =
      ∑ j : Fin (s + 1), B j n x * deriv^[j.val] X x := by
  delta semiDiscreteDarbouxExpansionX; rfl

/-- Combined semi-discrete Darboux expansion of orders `(r, s)`:
`\sum_{i=0}^r A_{i,n}(x) N_{n+i} + \sum_{j=0}^s B_{j,n}(x) X^{(j)}(x)`. -/
noncomputable def semiDiscreteDarbouxExpansion {r s : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  (∑ i : Fin (r + 1), A i n x * N (n + (i.val : ℤ))) +
    (∑ j : Fin (s + 1), B j n x * deriv^[j.val] X x)

/-- Definitional unfolding of `semiDiscreteDarbouxExpansion`. -/
@[simp, grind =] theorem semiDiscreteDarbouxExpansion_apply {r s : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxExpansion A B N X n x =
      (∑ i : Fin (r + 1), A i n x * N (n + (i.val : ℤ))) +
        (∑ j : Fin (s + 1), B j n x * deriv^[j.val] X x) := by
  delta semiDiscreteDarbouxExpansion; rfl

/-- Decomposition of `semiDiscreteDarbouxExpansion` into pure-`N` and pure-`X` parts. -/
theorem semiDiscreteDarbouxExpansion_eq_add {r s : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ)
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxExpansion A B N X n x =
      semiDiscreteDarbouxExpansionN A N n x + semiDiscreteDarbouxExpansionX B X n x := by
  delta semiDiscreteDarbouxExpansion semiDiscreteDarbouxExpansionN semiDiscreteDarbouxExpansionX
  rfl

/-- Specialization of `semiDiscreteDarbouxExpansion` at `N = 0`. -/
theorem semiDiscreteDarbouxExpansion_zero_left {r s : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ)
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxExpansion A B 0 X n x = semiDiscreteDarbouxExpansionX B X n x := by
  simp [semiDiscreteDarbouxExpansion_apply, semiDiscreteDarbouxExpansionX_apply]

private lemma iterDeriv_zero : ∀ m : ℕ, deriv^[m] (fun _ : ℝ ↦ (0 : ℝ)) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterDeriv_zero m]; ext; simp

/-- Specialization of `semiDiscreteDarbouxExpansion` at `X = 0`. -/
theorem semiDiscreteDarbouxExpansion_zero_right {r s : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ)
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    semiDiscreteDarbouxExpansion A B N 0 n x = semiDiscreteDarbouxExpansionN A N n x := by
  have hsum0 : (∑ j : Fin (s + 1), B j n x * deriv^[j.val] (0 : ℝ → ℝ) x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      change B j n x * deriv^[j.val] (fun _ : ℝ ↦ (0 : ℝ)) x = 0; rw [iterDeriv_zero]; simp
  rw [semiDiscreteDarbouxExpansion_apply, hsum0, add_zero, semiDiscreteDarbouxExpansionN_apply]

/-- Smoothness in `x` of a pure-`N` expansion with smooth coefficients. -/
theorem isSemiDiscreteSmooth_sdExpansionN {r : ℕ} {A : Fin (r + 1) → ℤ → ℝ → ℝ}
    (hA : ∀ i, IsSemiDiscreteSmooth (A i)) (N : ℤ → ℝ) :
    IsSemiDiscreteSmooth (semiDiscreteDarbouxExpansionN A N) := fun n ↦
  isSmoothReal_eq (ContDiff.sum (s := Finset.univ) fun i _ ↦ (hA i n).mul contDiff_const)
    (semiDiscreteDarbouxExpansionN_apply A N n)

/-- Smoothness in `x` of a pure-`X` expansion with smooth coefficients and smooth `X`. -/
theorem isSemiDiscreteSmooth_sdExpansionX {s : ℕ} {B : Fin (s + 1) → ℤ → ℝ → ℝ}
    (hB : ∀ j, IsSemiDiscreteSmooth (B j)) {X : ℝ → ℝ} (hX : IsSmoothReal X) :
    IsSemiDiscreteSmooth (semiDiscreteDarbouxExpansionX B X) := fun n ↦
  isSmoothReal_eq
    (ContDiff.sum (s := Finset.univ) fun j _ ↦ (hB j n).mul (isSmoothReal_iterDeriv hX j.val))
    (semiDiscreteDarbouxExpansionX_apply B X n)

/-- Smoothness in `x` of a combined semi-discrete Darboux expansion. -/
theorem isSemiDiscreteSmooth_sdExpansion {r s : ℕ} {A : Fin (r + 1) → ℤ → ℝ → ℝ}
    {B : Fin (s + 1) → ℤ → ℝ → ℝ} (hA : ∀ i, IsSemiDiscreteSmooth (A i))
    (hB : ∀ j, IsSemiDiscreteSmooth (B j)) (N : ℤ → ℝ) {X : ℝ → ℝ} (hX : IsSmoothReal X) :
    IsSemiDiscreteSmooth (semiDiscreteDarbouxExpansion A B N X) := fun n ↦
  isSmoothReal_eq ((isSemiDiscreteSmooth_sdExpansionN hA N n).add
    (isSemiDiscreteSmooth_sdExpansionX hB hX n)) (semiDiscreteDarbouxExpansion_eq_add A B N X n)

private lemma iterDeriv_monomial_at (k i : ℕ) (x₀ : ℝ) :
    deriv^[i] (fun t ↦ (t - x₀) ^ k) x₀ = if i = k then (k.factorial : ℝ) else 0 := by
  induction k generalizing i with
  | zero => cases i with
    | zero => simp
    | succ i =>
      simp only [pow_zero]; rw [Function.iterate_succ_apply, deriv_const', iterDeriv_zero]; simp
  | succ k ih => cases i with
    | zero => simp
    | succ i =>
      have hsm : ∀ (c : ℝ) (g : ℝ → ℝ) (m : ℕ),
          deriv^[m] (fun t ↦ c * g t) = fun t ↦ c * deriv^[m] g t := fun c g m ↦ by
        induction m with
        | zero => rfl
        | succ m hm => ext t; simp [Function.iterate_succ_apply', hm]
      rw [Function.iterate_succ_apply,
        show deriv (fun t : ℝ ↦ (t - x₀) ^ (k + 1)) =
            fun t ↦ ((k + 1 : ℕ) : ℝ) * (t - x₀) ^ k from
          funext fun t ↦ by simp, hsm]
      change ((k + 1 : ℕ) : ℝ) * deriv^[i] (fun t ↦ (t - x₀) ^ k) x₀ = _
      rw [ih i]; by_cases h1 : i = k <;> simp [h1, Nat.factorial_succ]

/-- Pointwise linear independence of derivative evaluations `(X^{(j)}(x))` over smooth `X`. -/
theorem eq_zero_of_sum_iterDeriv_eq_zero {k : ℕ} {b : Fin k → ℝ} (x : ℝ)
    (h : ∀ X : ℝ → ℝ, IsSmoothReal X → (∑ j : Fin k, b j * deriv^[j.val] X x) = 0)
    (j : Fin k) : b j = 0 := by
  have htest := h (fun t ↦ (t - x) ^ j.val) ((contDiff_id.sub contDiff_const).pow j.val)
  simp_rw [iterDeriv_monomial_at j.val _ x] at htest
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      have hne : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv); simp [hne])
    (fun hm ↦ absurd (Finset.mem_univ j) hm)] at htest
  simp only [↓reduceIte] at htest
  exact (mul_eq_zero.mp htest).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val))

/-- Joint linear independence of shifted evaluations `N (n + i)` and derivative evaluations
`X^{(j)}(x)` over arbitrary `N : ℤ → ℝ` and smooth `X : ℝ → ℝ`. -/
theorem eq_zero_of_semiDiscrete_expansion_eq_zero {r s : ℕ}
    {A : Fin (r + 1) → ℤ → ℝ → ℝ} {B : Fin (s + 1) → ℤ → ℝ → ℝ}
    (h : ∀ (N : ℤ → ℝ) (X : ℝ → ℝ), IsSmoothReal X →
      ∀ (n : ℤ) (x : ℝ), semiDiscreteDarbouxExpansion A B N X n x = 0) :
    (∀ i n x, A i n x = 0) ∧ (∀ j n x, B j n x = 0) :=
  ⟨fun i n x ↦ eq_zero_of_sum_shift_pointwise n (fun N ↦ by
    simpa only [semiDiscreteDarbouxExpansion_zero_right, semiDiscreteDarbouxExpansionN_apply]
      using h N 0 contDiff_const n x) i,
   fun j n x ↦ eq_zero_of_sum_iterDeriv_eq_zero x (fun X hX ↦ by
    simpa only [semiDiscreteDarbouxExpansion_zero_left, semiDiscreteDarbouxExpansionX_apply]
      using h 0 X hX n x) j⟩

/-! ### 3. Operator Actions on Semi-Discrete Darboux Expansions -/

/-- Auxiliary coefficient shift combining `u_i f_{i+1}` and `v_i f_i` into a `Fin (k + 2)` sum. -/
def sdShiftCoeff {k : ℕ} (u v : Fin (k + 1) → ℝ) (j : Fin (k + 2)) : ℝ :=
  (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
    (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0)

/-- Definitional unfolding of `sdShiftCoeff`. -/
@[simp, grind =] theorem sdShiftCoeff_apply {k : ℕ} (u v : Fin (k + 1) → ℝ) (j : Fin (k + 2)) :
    sdShiftCoeff u v j =
      (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
        (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0) := by
  delta sdShiftCoeff; rfl

/-- Zeroth entry of `sdShiftCoeff`. -/
theorem sdShiftCoeff_zero {k : ℕ} (u v : Fin (k + 1) → ℝ) :
    sdShiftCoeff u v 0 = v 0 := by simp [sdShiftCoeff_apply]

/-- Top entry of `sdShiftCoeff`. -/
theorem sdShiftCoeff_last {k : ℕ} (u v : Fin (k + 1) → ℝ) :
    sdShiftCoeff u v (Fin.last (k + 1)) = u (Fin.last k) := by
  simp [sdShiftCoeff_apply, Fin.last]

private lemma sum_sdShiftCoeff_seq {k : ℕ} (u v : Fin (k + 1) → ℝ) (seq : ℕ → ℝ) :
    (∑ i : Fin (k + 1), u i * seq (i.val + 1)) + (∑ i : Fin (k + 1), v i * seq i.val) =
      ∑ j : Fin (k + 2), sdShiftCoeff u v j * seq j.val := by
  have hsplit : (∑ j : Fin (k + 2), sdShiftCoeff u v j * seq j.val) =
      (∑ j : Fin (k + 2), (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) * seq j.val) +
      (∑ j : Fin (k + 2), (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0) * seq j.val) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [sdShiftCoeff_apply]; ring
  rw [hsplit]; congr 1
  · rw [Fin.sum_univ_succ (f := fun j : Fin (k + 2) ↦
      (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) * seq j.val)]
    simp
  · rw [Fin.sum_univ_castSucc (f := fun j : Fin (k + 2) ↦
      (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0) * seq j.val)]
    simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_self_iff_false,
      zero_mul, add_zero]

private lemma sum_sdShiftCoeff_int {k : ℕ} (u v : Fin (k + 1) → ℝ) (N : ℤ → ℝ) (n : ℤ) :
    (∑ i : Fin (k + 1), u i * N (n + 1 + (i.val : ℤ))) +
      (∑ i : Fin (k + 1), v i * N (n + (i.val : ℤ))) =
      ∑ j : Fin (k + 2), sdShiftCoeff u v j * N (n + (j.val : ℤ)) := by
  refine Eq.trans ?_ (sum_sdShiftCoeff_seq u v (fun m ↦ N (n + (m : ℤ))))
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show n + ((i.val + 1 : ℕ) : ℤ) = n + 1 + (i.val : ℤ) by push_cast; ring]

/-- Coefficients obtained by applying `L.forwardDarbouxOp` to a pure-`X` expansion `B`. -/
noncomputable def sdFwdCoeffX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (m : Fin (s + 2)) (n : ℤ) (x : ℝ) : ℝ :=
  sdShiftCoeff (fun j ↦ B j n x) (fun j ↦ L.forwardDarbouxOp (B j) n x) m

/-- Definitional unfolding of `sdFwdCoeffX`. -/
@[simp, grind =] theorem sdFwdCoeffX_apply (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (m : Fin (s + 2)) (n : ℤ) (x : ℝ) :
    sdFwdCoeffX L B m n x =
      sdShiftCoeff (fun j ↦ B j n x) (fun j ↦ L.forwardDarbouxOp (B j) n x) m := by
  delta sdFwdCoeffX; rfl

/-- Coefficients obtained by applying `L.backwardDarbouxOp` to a pure-`N` expansion `A`. -/
def sdBwdCoeffN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (k : Fin (r + 2)) (n : ℤ) (x : ℝ) : ℝ :=
  sdShiftCoeff (fun i ↦ A i (n + 1) x) (fun i ↦ L.a n x * A i n x) k

/-- Definitional unfolding of `sdBwdCoeffN`. -/
@[simp, grind =] theorem sdBwdCoeffN_apply (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (k : Fin (r + 2)) (n : ℤ) (x : ℝ) :
    sdBwdCoeffN L A k n x =
      sdShiftCoeff (fun i ↦ A i (n + 1) x) (fun i ↦ L.a n x * A i n x) k := by
  delta sdBwdCoeffN; rfl

/-- Coefficients obtained by applying `L.forwardDarbouxInvOp` to a pure-`N` expansion `A`. -/
noncomputable def sdFwdInvCoeffN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (k : Fin (r + 2)) (n : ℤ) (x : ℝ) : ℝ :=
  -(L.a n x * L.hInv n x)⁻¹ * sdBwdCoeffN L A k n x

/-- Definitional unfolding of `sdFwdInvCoeffN`. -/
@[simp, grind =] theorem sdFwdInvCoeffN_apply (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (k : Fin (r + 2)) (n : ℤ) (x : ℝ) :
    sdFwdInvCoeffN L A k n x = -(L.a n x * L.hInv n x)⁻¹ * sdBwdCoeffN L A k n x := by
  delta sdFwdInvCoeffN; rfl

/-- Coefficients obtained by applying `L.backwardDarbouxInvOp` to a pure-`X` expansion `B`. -/
noncomputable def sdBwdInvCoeffX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (m : Fin (s + 2)) (n : ℤ) (x : ℝ) : ℝ :=
  -(L.a n x * L.kInv n x)⁻¹ * sdShiftCoeff (fun j ↦ B j n x) (fun j ↦ L.opX (B j) n x) m

/-- Definitional unfolding of `sdBwdInvCoeffX`. -/
@[simp, grind =] theorem sdBwdInvCoeffX_apply (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (m : Fin (s + 2)) (n : ℤ) (x : ℝ) :
    sdBwdInvCoeffX L B m n x =
      -(L.a n x * L.kInv n x)⁻¹ * sdShiftCoeff (fun j ↦ B j n x) (fun j ↦ L.opX (B j) n x) m := by
  delta sdBwdInvCoeffX; rfl

/-- Coefficients obtained by applying `L.eval` to a pure-`N` expansion `A`. -/
noncomputable def sdEvalCoeffN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (k : Fin (r + 2)) (n : ℤ) (x : ℝ) : ℝ :=
  sdShiftCoeff (fun i ↦ L.forwardDarbouxOp (A i) (n + 1) x)
    (fun i ↦ L.a n x * deriv (A i n) x + L.c n x * A i n x) k

/-- Definitional unfolding of `sdEvalCoeffN`. -/
@[simp, grind =] theorem sdEvalCoeffN_apply (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (k : Fin (r + 2)) (n : ℤ) (x : ℝ) :
    sdEvalCoeffN L A k n x =
      sdShiftCoeff (fun i ↦ L.forwardDarbouxOp (A i) (n + 1) x)
        (fun i ↦ L.a n x * deriv (A i n) x + L.c n x * A i n x) k := by
  delta sdEvalCoeffN; rfl

/-- Coefficients obtained by applying `L.eval` to a pure-`X` expansion `B`. -/
noncomputable def sdEvalCoeffX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (m : Fin (s + 2)) (n : ℤ) (x : ℝ) : ℝ :=
  sdShiftCoeff (fun j ↦ L.backwardDarbouxOp (B j) n x) (fun j ↦ L.eval (B j) n x) m

/-- Definitional unfolding of `sdEvalCoeffX`. -/
@[simp, grind =] theorem sdEvalCoeffX_apply (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (m : Fin (s + 2)) (n : ℤ) (x : ℝ) :
    sdEvalCoeffX L B m n x =
      sdShiftCoeff (fun j ↦ L.backwardDarbouxOp (B j) n x) (fun j ↦ L.eval (B j) n x) m := by
  delta sdEvalCoeffX; rfl

private lemma isSemiDiscreteSmooth_sdShiftCoeff {k : ℕ} {u v : Fin (k + 1) → ℤ → ℝ → ℝ}
    (hu : ∀ i, IsSemiDiscreteSmooth (u i)) (hv : ∀ i, IsSemiDiscreteSmooth (v i))
    (j : Fin (k + 2)) :
    IsSemiDiscreteSmooth (fun n x ↦ sdShiftCoeff (fun i ↦ u i n x) (fun i ↦ v i n x) j) := by
  intro n; by_cases h0 : 0 < j.val <;> by_cases h1 : j.val < k + 1
  · exact isSmoothReal_eq ((hu ⟨j.val - 1, by omega⟩ n).add (hv ⟨j.val, h1⟩ n))
      fun x ↦ by simp [sdShiftCoeff_apply, h0, h1]
  · exact isSmoothReal_eq (hu ⟨j.val - 1, by omega⟩ n)
      fun x ↦ by simp [sdShiftCoeff_apply, h0, h1]
  · exact isSmoothReal_eq (hv ⟨j.val, h1⟩ n)
      fun x ↦ by simp [sdShiftCoeff_apply, h0, h1]
  · exact isSmoothReal_eq (contDiff_const (c := (0 : ℝ)))
      fun x ↦ by simp [sdShiftCoeff_apply, h0, h1]

/-- Smoothness in `x` of `sdFwdCoeffX L B m`. -/
theorem isSemiDiscreteSmooth_sdFwdCoeffX {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    {s : ℕ} {B : Fin (s + 1) → ℤ → ℝ → ℝ} (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (m : Fin (s + 2)) : IsSemiDiscreteSmooth (sdFwdCoeffX L B m) :=
  isSemiDiscreteSmooth_sdShiftCoeff hB (fun j ↦ isSemiDiscreteSmooth_forwardDarbouxOp hL (hB j)) m

/-- Smoothness in `x` of `sdBwdCoeffN L A k`. -/
theorem isSemiDiscreteSmooth_sdBwdCoeffN {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    {r : ℕ} {A : Fin (r + 1) → ℤ → ℝ → ℝ} (hA : ∀ i, IsSemiDiscreteSmooth (A i))
    (k : Fin (r + 2)) : IsSemiDiscreteSmooth (sdBwdCoeffN L A k) :=
  isSemiDiscreteSmooth_sdShiftCoeff (fun i n ↦ hA i (n + 1)) (fun i n ↦ (hL.1 n).mul (hA i n)) k

/-- Smoothness in `x` of `sdFwdInvCoeffN L A k`. -/
theorem isSemiDiscreteSmooth_sdFwdInvCoeffN {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (hnd : L.IsNonDegenerate) (hh : ∀ n x, L.hInv n x ≠ 0) {r : ℕ}
    {A : Fin (r + 1) → ℤ → ℝ → ℝ} (hA : ∀ i, IsSemiDiscreteSmooth (A i))
    (k : Fin (r + 2)) : IsSemiDiscreteSmooth (sdFwdInvCoeffN L A k) := fun n ↦
  isSmoothReal_eq ((((hL.1 n).mul (isSemiDiscreteSmooth_hInv hL hnd n)).inv
    fun x ↦ mul_ne_zero (nd_at hnd n x) (hh n x)).neg.mul
    (isSemiDiscreteSmooth_sdBwdCoeffN hL hA k n)) (sdFwdInvCoeffN_apply L A k n)

/-- Smoothness in `x` of `sdBwdInvCoeffX L B m`. -/
theorem isSemiDiscreteSmooth_sdBwdInvCoeffX {L : SemiDiscreteHyperbolicOp} (hL : L.IsSmooth)
    (hnd : L.IsNonDegenerate) (hk : ∀ n x, L.kInv n x ≠ 0) {s : ℕ}
    {B : Fin (s + 1) → ℤ → ℝ → ℝ} (hB : ∀ j, IsSemiDiscreteSmooth (B j))
    (m : Fin (s + 2)) : IsSemiDiscreteSmooth (sdBwdInvCoeffX L B m) := fun n ↦
  isSmoothReal_eq ((((hL.1 n).mul (isSemiDiscreteSmooth_kInv hL hnd n)).inv
    fun x ↦ mul_ne_zero (nd_at hnd n x) (hk n x)).neg.mul
    (isSemiDiscreteSmooth_sdShiftCoeff hB (fun j n' ↦ isSmoothReal_eq
      ((isSmoothReal_iterDeriv (hB j n') 1).add ((hL.2.1 n').mul (hB j n')))
      (L.opX_apply (B j) n')) m n)) (sdBwdInvCoeffX_apply L B m n)

private lemma deriv_sdExpansionN {r : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ)
    (x : ℝ) (hd : ∀ i : Fin (r + 1), DifferentiableAt ℝ (A i n) x) :
    deriv (semiDiscreteDarbouxExpansionN A N n) x =
      ∑ i : Fin (r + 1), deriv (A i n) x * N (n + (i.val : ℤ)) :=
  (HasDerivAt.fun_sum fun i _ ↦ (hd i).hasDerivAt.mul_const _).deriv

private lemma deriv_sdExpansionX {s : ℕ} (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ)
    (x : ℝ) (hdB : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j n) x)
    (hdX : ∀ j : Fin (s + 1), DifferentiableAt ℝ (deriv^[j.val] X) x) :
    deriv (semiDiscreteDarbouxExpansionX B X n) x = ∑ j : Fin (s + 1),
      (deriv (B j n) x * deriv^[j.val] X x + B j n x * deriv^[j.val + 1] X x) := by
  have hterm : ∀ j ∈ Finset.univ,
      HasDerivAt (fun x' ↦ B j n x' * deriv^[j.val] X x')
        (deriv (B j n) x * deriv^[j.val] X x + B j n x * deriv^[j.val + 1] X x) x := fun j _ ↦ by
    convert (hdB j).hasDerivAt.mul (hdX j).hasDerivAt using 1
    rw [Function.iterate_succ_apply']
  exact (HasDerivAt.fun_sum hterm).deriv

private lemma deriv_sdExpansion {r s : ℕ} (A : Fin (r + 1) → ℤ → ℝ → ℝ)
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hdA : ∀ i : Fin (r + 1), DifferentiableAt ℝ (A i n) x)
    (hdB : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j n) x)
    (hdX : ∀ j : Fin (s + 1), DifferentiableAt ℝ (deriv^[j.val] X) x) :
    deriv (semiDiscreteDarbouxExpansion A B N X n) x =
      deriv (semiDiscreteDarbouxExpansionN A N n) x +
        deriv (semiDiscreteDarbouxExpansionX B X n) x :=
  ((DifferentiableAt.fun_sum fun i _ ↦ (hdA i).mul_const _).hasDerivAt.add
    (DifferentiableAt.fun_sum fun j _ ↦ (hdB j).mul (hdX j)).hasDerivAt).deriv

/-- Action of `L.forwardDarbouxOp` on a pure-`N` expansion preserves order `r`. -/
theorem forwardDarbouxOp_sdExpansionN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (hd : ∀ i : Fin (r + 1), DifferentiableAt ℝ (A i n) x) :
    L.forwardDarbouxOp (semiDiscreteDarbouxExpansionN A N) n x =
      semiDiscreteDarbouxExpansionN (fun i ↦ L.forwardDarbouxOp (A i)) N n x := by
  rw [L.forwardDarbouxOp_apply, deriv_sdExpansionN A N n x hd, semiDiscreteDarbouxExpansionN_apply,
    semiDiscreteDarbouxExpansionN_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [L.forwardDarbouxOp_apply]; ring

/-- Action of `L.forwardDarbouxOp` on a pure-`N` expansion drops order `r + 1 → r` when
`L.forwardDarbouxOp (A (Fin.last (r + 1))) n x = 0`. -/
theorem forwardDarbouxOp_sdExpansionN_succ (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 2) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (hd : ∀ i : Fin (r + 2), DifferentiableAt ℝ (A i n) x)
    (htop : L.forwardDarbouxOp (A (Fin.last (r + 1))) n x = 0) :
    L.forwardDarbouxOp (semiDiscreteDarbouxExpansionN A N) n x =
      semiDiscreteDarbouxExpansionN
        (fun i : Fin (r + 1) ↦ L.forwardDarbouxOp (A i.castSucc)) N n x := by
  rw [forwardDarbouxOp_sdExpansionN L A N n x hd, semiDiscreteDarbouxExpansionN_apply,
    Fin.sum_univ_castSucc, htop, zero_mul, add_zero, semiDiscreteDarbouxExpansionN_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc]

/-- Action of `L.forwardDarbouxOp` on a pure-`X` expansion raises order `s → s + 1`. -/
theorem forwardDarbouxOp_sdExpansionX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hdB : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j n) x)
    (hdX : ∀ j : Fin (s + 1), DifferentiableAt ℝ (deriv^[j.val] X) x) :
    L.forwardDarbouxOp (semiDiscreteDarbouxExpansionX B X) n x =
      semiDiscreteDarbouxExpansionX (sdFwdCoeffX L B) X n x := by
  rw [L.forwardDarbouxOp_apply, deriv_sdExpansionX B X n x hdB hdX,
    semiDiscreteDarbouxExpansionX_apply, semiDiscreteDarbouxExpansionX_apply]
  simp only [sdFwdCoeffX_apply]
  rw [← sum_sdShiftCoeff_seq _ _ (fun m ↦ deriv^[m] X x), Finset.mul_sum, Finset.sum_add_distrib]
  have hcomb : (∑ j : Fin (s + 1), deriv (B j n) x * deriv^[j.val] X x) +
      (∑ j : Fin (s + 1), L.b (n - 1) x * (B j n x * deriv^[j.val] X x)) =
      ∑ j : Fin (s + 1), L.forwardDarbouxOp (B j) n x * deriv^[j.val] X x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [L.forwardDarbouxOp_apply]; ring
  linarith [hcomb]

/-- Action of `L.forwardDarbouxOp` on a combined expansion of orders `(r + 1, s)`. -/
theorem forwardDarbouxOp_sdExpansion_succ (L : SemiDiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (r + 2) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hdA : ∀ i : Fin (r + 2), DifferentiableAt ℝ (A i n) x)
    (hdB : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j n) x)
    (hdX : ∀ j : Fin (s + 1), DifferentiableAt ℝ (deriv^[j.val] X) x)
    (htop : L.forwardDarbouxOp (A (Fin.last (r + 1))) n x = 0) :
    L.forwardDarbouxOp (semiDiscreteDarbouxExpansion A B N X) n x =
      semiDiscreteDarbouxExpansion
        (fun i : Fin (r + 1) ↦ L.forwardDarbouxOp (A i.castSucc)) (sdFwdCoeffX L B) N X n x := by
  rw [L.forwardDarbouxOp_apply, deriv_sdExpansion A B N X n x hdA hdB hdX,
    semiDiscreteDarbouxExpansion_eq_add,
    show deriv (semiDiscreteDarbouxExpansionN A N n) x +
      deriv (semiDiscreteDarbouxExpansionX B X n) x +
      L.b (n - 1) x * (semiDiscreteDarbouxExpansionN A N n x +
        semiDiscreteDarbouxExpansionX B X n x) =
      L.forwardDarbouxOp (semiDiscreteDarbouxExpansionN A N) n x +
        L.forwardDarbouxOp (semiDiscreteDarbouxExpansionX B X) n x by
      simp only [L.forwardDarbouxOp_apply]; ring,
    forwardDarbouxOp_sdExpansionN_succ L A N n x hdA htop,
    forwardDarbouxOp_sdExpansionX L B X n x hdB hdX, semiDiscreteDarbouxExpansion_eq_add]

/-- Action of `L.backwardDarbouxOp` on a pure-`X` expansion preserves order `s`. -/
theorem backwardDarbouxOp_sdExpansionX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.backwardDarbouxOp (semiDiscreteDarbouxExpansionX B X) n x =
      semiDiscreteDarbouxExpansionX (fun j ↦ L.backwardDarbouxOp (B j)) X n x := by
  simp only [L.backwardDarbouxOp_apply, semiDiscreteDarbouxExpansionX_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `L.backwardDarbouxOp` on a pure-`X` expansion drops order `s + 1 → s` when
`L.backwardDarbouxOp (B (Fin.last (s + 1))) n x = 0`. -/
theorem backwardDarbouxOp_sdExpansionX_succ (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 2) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (htop : L.backwardDarbouxOp (B (Fin.last (s + 1))) n x = 0) :
    L.backwardDarbouxOp (semiDiscreteDarbouxExpansionX B X) n x =
      semiDiscreteDarbouxExpansionX
        (fun j : Fin (s + 1) ↦ L.backwardDarbouxOp (B j.castSucc)) X n x := by
  rw [backwardDarbouxOp_sdExpansionX, semiDiscreteDarbouxExpansionX_apply,
    Fin.sum_univ_castSucc, htop, zero_mul, add_zero, semiDiscreteDarbouxExpansionX_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_castSucc]

/-- Action of `L.backwardDarbouxOp` on a pure-`N` expansion raises order `r → r + 1`. -/
theorem backwardDarbouxOp_sdExpansionN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    L.backwardDarbouxOp (semiDiscreteDarbouxExpansionN A N) n x =
      semiDiscreteDarbouxExpansionN (sdBwdCoeffN L A) N n x := by
  rw [L.backwardDarbouxOp_apply, semiDiscreteDarbouxExpansionN_apply,
    semiDiscreteDarbouxExpansionN_apply, semiDiscreteDarbouxExpansionN_apply, Finset.mul_sum]
  simp only [sdBwdCoeffN_apply]
  rw [← sum_sdShiftCoeff_int (fun i ↦ A i (n + 1) x) (fun i ↦ L.a n x * A i n x)]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Action of `L.backwardDarbouxOp` on a combined expansion of orders `(r, s + 1)`. -/
theorem backwardDarbouxOp_sdExpansion_succ (L : SemiDiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 2) → ℤ → ℝ → ℝ)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (htop : L.backwardDarbouxOp (B (Fin.last (s + 1))) n x = 0) :
    L.backwardDarbouxOp (semiDiscreteDarbouxExpansion A B N X) n x =
      semiDiscreteDarbouxExpansion (sdBwdCoeffN L A)
        (fun j : Fin (s + 1) ↦ L.backwardDarbouxOp (B j.castSucc)) N X n x := by
  rw [show L.backwardDarbouxOp (semiDiscreteDarbouxExpansion A B N X) n x =
      L.backwardDarbouxOp (semiDiscreteDarbouxExpansionN A N) n x +
        L.backwardDarbouxOp (semiDiscreteDarbouxExpansionX B X) n x by
      simp only [L.backwardDarbouxOp_apply, semiDiscreteDarbouxExpansion_eq_add]; ring,
    backwardDarbouxOp_sdExpansionN, backwardDarbouxOp_sdExpansionX_succ L B X n x htop,
    semiDiscreteDarbouxExpansion_eq_add]

/-- Action of `L.forwardDarbouxInvOp` on a pure-`X` expansion preserves order `s`. -/
theorem forwardDarbouxInvOp_sdExpansionX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.forwardDarbouxInvOp (semiDiscreteDarbouxExpansionX B X) n x =
      semiDiscreteDarbouxExpansionX
        (fun j n' x' ↦ -(L.a n' x' * L.hInv n' x')⁻¹ * L.backwardDarbouxOp (B j) n' x')
        X n x := by
  rw [L.forwardDarbouxInvOp_apply, backwardDarbouxOp_sdExpansionX,
    semiDiscreteDarbouxExpansionX_apply, semiDiscreteDarbouxExpansionX_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `L.forwardDarbouxInvOp` on a pure-`N` expansion raises order `r → r + 1`. -/
theorem forwardDarbouxInvOp_sdExpansionN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ) :
    L.forwardDarbouxInvOp (semiDiscreteDarbouxExpansionN A N) n x =
      semiDiscreteDarbouxExpansionN (sdFwdInvCoeffN L A) N n x := by
  rw [L.forwardDarbouxInvOp_apply, backwardDarbouxOp_sdExpansionN,
    semiDiscreteDarbouxExpansionN_apply, semiDiscreteDarbouxExpansionN_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [sdFwdInvCoeffN_apply]; ring

/-- Action of `L.forwardDarbouxInvOp` on a combined expansion raises `N`-order `r → r + 1`
and preserves `X`-order `s`. -/
theorem forwardDarbouxInvOp_sdExpansion (L : SemiDiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.forwardDarbouxInvOp (semiDiscreteDarbouxExpansion A B N X) n x =
      semiDiscreteDarbouxExpansion (sdFwdInvCoeffN L A)
        (fun j n' x' ↦ -(L.a n' x' * L.hInv n' x')⁻¹ * L.backwardDarbouxOp (B j) n' x')
        N X n x := by
  rw [show L.forwardDarbouxInvOp (semiDiscreteDarbouxExpansion A B N X) n x =
      L.forwardDarbouxInvOp (semiDiscreteDarbouxExpansionN A N) n x +
        L.forwardDarbouxInvOp (semiDiscreteDarbouxExpansionX B X) n x by
      simp only [L.forwardDarbouxInvOp_apply, L.backwardDarbouxOp_apply,
        semiDiscreteDarbouxExpansion_eq_add]; ring,
    forwardDarbouxInvOp_sdExpansionN, forwardDarbouxInvOp_sdExpansionX,
    semiDiscreteDarbouxExpansion_eq_add]

/-- Action of `L.backwardDarbouxInvOp` on a pure-`N` expansion preserves order `r`. -/
theorem backwardDarbouxInvOp_sdExpansionN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (hdA : ∀ i : Fin (r + 1), DifferentiableAt ℝ (A i n) x) :
    L.backwardDarbouxInvOp (semiDiscreteDarbouxExpansionN A N) n x =
      semiDiscreteDarbouxExpansionN
        (fun i n' x' ↦ -(L.a n' x' * L.kInv n' x')⁻¹ * L.opX (A i) n' x') N n x := by
  rw [L.backwardDarbouxInvOp_apply, L.opX_apply, deriv_sdExpansionN A N n x hdA,
    semiDiscreteDarbouxExpansionN_apply, semiDiscreteDarbouxExpansionN_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [L.opX_apply]; ring

/-- Action of `L.backwardDarbouxInvOp` on a pure-`X` expansion raises order `s → s + 1`. -/
theorem backwardDarbouxInvOp_sdExpansionX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hdB : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j n) x)
    (hdX : ∀ j : Fin (s + 1), DifferentiableAt ℝ (deriv^[j.val] X) x) :
    L.backwardDarbouxInvOp (semiDiscreteDarbouxExpansionX B X) n x =
      semiDiscreteDarbouxExpansionX (sdBwdInvCoeffX L B) X n x := by
  rw [L.backwardDarbouxInvOp_apply, L.opX_apply, deriv_sdExpansionX B X n x hdB hdX,
    semiDiscreteDarbouxExpansionX_apply, semiDiscreteDarbouxExpansionX_apply]
  simp only [sdBwdInvCoeffX_apply]
  rw [Finset.mul_sum, Finset.sum_add_distrib]
  have hcomb : (∑ j : Fin (s + 1), deriv (B j n) x * deriv^[j.val] X x) +
      (∑ j : Fin (s + 1), L.b n x * (B j n x * deriv^[j.val] X x)) =
      ∑ j : Fin (s + 1), L.opX (B j) n x * deriv^[j.val] X x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [L.opX_apply]; ring
  rw [show (∑ j : Fin (s + 1), deriv (B j n) x * deriv^[j.val] X x) +
      (∑ j : Fin (s + 1), B j n x * deriv^[j.val + 1] X x) +
      ∑ j : Fin (s + 1), L.b n x * (B j n x * deriv^[j.val] X x) =
      (∑ j : Fin (s + 1), B j n x * deriv^[j.val + 1] X x) +
      ((∑ j : Fin (s + 1), deriv (B j n) x * deriv^[j.val] X x) +
      ∑ j : Fin (s + 1), L.b n x * (B j n x * deriv^[j.val] X x)) by ring, hcomb,
    sum_sdShiftCoeff_seq _ _ (fun m ↦ deriv^[m] X x), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `L.backwardDarbouxInvOp` on a combined expansion preserves `N`-order `r`
and raises `X`-order `s → s + 1`. -/
theorem backwardDarbouxInvOp_sdExpansion (L : SemiDiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (B : Fin (s + 1) → ℤ → ℝ → ℝ)
    (N : ℤ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hdA : ∀ i : Fin (r + 1), DifferentiableAt ℝ (A i n) x)
    (hdB : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j n) x)
    (hdX : ∀ j : Fin (s + 1), DifferentiableAt ℝ (deriv^[j.val] X) x) :
    L.backwardDarbouxInvOp (semiDiscreteDarbouxExpansion A B N X) n x =
      semiDiscreteDarbouxExpansion
        (fun i n' x' ↦ -(L.a n' x' * L.kInv n' x')⁻¹ * L.opX (A i) n' x')
        (sdBwdInvCoeffX L B) N X n x := by
  rw [L.backwardDarbouxInvOp_apply, L.opX_apply, deriv_sdExpansion A B N X n x hdA hdB hdX,
    semiDiscreteDarbouxExpansion_eq_add,
    show -(L.a n x * L.kInv n x)⁻¹ * (deriv (semiDiscreteDarbouxExpansionN A N n) x +
      deriv (semiDiscreteDarbouxExpansionX B X n) x +
      L.b n x * (semiDiscreteDarbouxExpansionN A N n x +
        semiDiscreteDarbouxExpansionX B X n x)) =
      L.backwardDarbouxInvOp (semiDiscreteDarbouxExpansionN A N) n x +
        L.backwardDarbouxInvOp (semiDiscreteDarbouxExpansionX B X) n x by
      simp only [L.backwardDarbouxInvOp_apply, L.opX_apply]; ring,
    backwardDarbouxInvOp_sdExpansionN L A N n x hdA,
    backwardDarbouxInvOp_sdExpansionX L B X n x hdB hdX, semiDiscreteDarbouxExpansion_eq_add]

/-- Expansion of `L.eval` applied to a pure-`N` Darboux expansion. -/
theorem eval_sdExpansionN (L : SemiDiscreteHyperbolicOp) {r : ℕ}
    (A : Fin (r + 1) → ℤ → ℝ → ℝ) (N : ℤ → ℝ) (n : ℤ) (x : ℝ)
    (hd0 : ∀ i : Fin (r + 1), DifferentiableAt ℝ (A i n) x)
    (hd1 : ∀ i : Fin (r + 1), DifferentiableAt ℝ (A i (n + 1)) x) :
    L.eval (semiDiscreteDarbouxExpansionN A N) n x =
      ∑ k : Fin (r + 2), sdEvalCoeffN L A k n x * N (n + (k.val : ℤ)) := by
  rw [L.eval_apply, deriv_sdExpansionN A N (n + 1) x hd1, deriv_sdExpansionN A N n x hd0,
    semiDiscreteDarbouxExpansionN_apply, semiDiscreteDarbouxExpansionN_apply]
  simp only [sdEvalCoeffN_apply]
  rw [← sum_sdShiftCoeff_int]
  simp only [L.forwardDarbouxOp_apply, add_sub_cancel_right, Finset.mul_sum]
  have hs1 : (∑ i : Fin (r + 1),
        (deriv (A i (n + 1)) x + L.b n x * A i (n + 1) x) * N (n + 1 + (i.val : ℤ))) =
      (∑ i : Fin (r + 1), deriv (A i (n + 1)) x * N (n + 1 + (i.val : ℤ))) +
        ∑ i : Fin (r + 1), L.b n x * (A i (n + 1) x * N (n + 1 + (i.val : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hs2 : (∑ i : Fin (r + 1),
        (L.a n x * deriv (A i n) x + L.c n x * A i n x) * N (n + (i.val : ℤ))) =
      (∑ i : Fin (r + 1), L.a n x * (deriv (A i n) x * N (n + (i.val : ℤ)))) +
        ∑ i : Fin (r + 1), L.c n x * (A i n x * N (n + (i.val : ℤ))) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hs1, hs2]

/-- Expansion of `L.eval` applied to a pure-`X` Darboux expansion. -/
theorem eval_sdExpansionX (L : SemiDiscreteHyperbolicOp) {s : ℕ}
    (B : Fin (s + 1) → ℤ → ℝ → ℝ) (X : ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hd0 : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j n) x)
    (hd1 : ∀ j : Fin (s + 1), DifferentiableAt ℝ (B j (n + 1)) x)
    (hdX : ∀ j : Fin (s + 1), DifferentiableAt ℝ (deriv^[j.val] X) x) :
    L.eval (semiDiscreteDarbouxExpansionX B X) n x =
      ∑ m : Fin (s + 2), sdEvalCoeffX L B m n x * deriv^[m.val] X x := by
  rw [L.eval_apply, deriv_sdExpansionX B X (n + 1) x hd1 hdX, deriv_sdExpansionX B X n x hd0 hdX,
    semiDiscreteDarbouxExpansionX_apply, semiDiscreteDarbouxExpansionX_apply]
  simp only [sdEvalCoeffX_apply]
  rw [← sum_sdShiftCoeff_seq _ _ (fun m ↦ deriv^[m] X x)]
  simp only [L.backwardDarbouxOp_apply, L.eval_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

end Papers.arxiv_2506_18603
end
