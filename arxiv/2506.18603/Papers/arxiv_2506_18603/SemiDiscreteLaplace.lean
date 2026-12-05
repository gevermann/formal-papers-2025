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

public import Papers.arxiv_2506_18603.Continuous
public import Papers.arxiv_2506_18603.DiscreteLaplace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Semi-Discrete Hyperbolic Operators, Gauge Invariance, Toda Lattice, and Laplace Cascades

Formalizes Section 4 (`\label{sectdlapl}`, lines 367–410) of Sergey V. Smirnov, *"Darboux
formulae for linear hyperbolic equations in discrete case"* (`arXiv:2506.18603v1`), under
standard Lean axioms.

## Main declarations

* `SemiDiscreteHyperbolicOp`, `eval`, `IsSolution`, `IsNonDegenerate`, `kInv`, `hInv`, `kTilde`,
  `hTilde`, `forwardDarbouxOp`, `backwardDarbouxOp`, `opX`, `opT`, and Darboux factorizations.
* `gaugeTransform`, `gaugeTransform_eval`, `gaugeTransform_isSolution_iff`,
  `gaugeTransform_kInv`, `gaugeTransform_hInv`, `kTilde_hTilde_not_gaugeInvariant`.
* `laplaceForward`, `laplaceBackward`, `laplaceForward_intertwine`, `laplaceBackward_intertwine`,
  `gaugeTransform_laplaceForward`, `gaugeTransform_laplaceBackward`,
  `laplaceBackward_laplaceForward`, `laplaceForward_laplaceBackward`, `semiDiscreteToda_second_eq`.
* `forwardDarbouxInvOp`, `backwardDarbouxInvOp` and left/right-inverse and solution-preservation
  theorems (Proposition 5).
* `laplaceSeriesPos`, `laplaceSeriesNeg`, `semiDiscreteCascadePos`, `semiDiscreteCascadeInvPos`,
  `semiDiscreteCascadeNeg`, `semiDiscreteCascadeInvNeg` and cascade inversion theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_18603

/-! ### 1. Semi-Discrete Hyperbolic Operators, Laplace Invariants, and Factorizations -/

/-- Second-order hyperbolic differential-difference operator
$\mathcal{L} = \partial_x T_n + a_n(x)\partial_x + b_n(x)T_n + c_n(x)$. -/
@[ext] structure SemiDiscreteHyperbolicOp where
  /-- Coefficient $a_n(x)$ of $\partial_x$. -/
  a : ℤ → ℝ → ℝ
  /-- Coefficient $b_n(x)$ of $T_n$. -/
  b : ℤ → ℝ → ℝ
  /-- Zero-order coefficient $c_n(x)$. -/
  c : ℤ → ℝ → ℝ

namespace SemiDiscreteHyperbolicOp

section
variable (L : SemiDiscreteHyperbolicOp)

/-- Evaluation $(\mathcal{L}\psi)_n(x) = \partial_x\psi_{n+1} + a_n\partial_x\psi_n +
b_n\psi_{n+1} + c_n\psi_n$. -/
noncomputable def eval (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  deriv (ψ (n + 1)) x + L.a n x * deriv (ψ n) x + L.b n x * ψ (n + 1) x + L.c n x * ψ n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.eval`. -/
@[simp, grind =] theorem eval_apply (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : L.eval ψ n x =
    deriv (ψ (n + 1)) x + L.a n x * deriv (ψ n) x + L.b n x * ψ (n + 1) x + L.c n x * ψ n x :=
  by rfl
/-- Predicate stating that $\mathcal{L}\psi = 0$ identically on $\mathbb{Z} \times \mathbb{R}$. -/
def IsSolution (ψ : ℤ → ℝ → ℝ) : Prop := ∀ (n : ℤ) (x : ℝ), L.eval ψ n x = 0
/-- Characterization of `SemiDiscreteHyperbolicOp.IsSolution`. -/
@[simp, grind =] theorem isSolution_iff (ψ : ℤ → ℝ → ℝ) :
    L.IsSolution ψ ↔ ∀ (n : ℤ) (x : ℝ), L.eval ψ n x = 0 := Iff.rfl
/-- Standing non-degeneracy assumption $\forall n\, x,\, a_n(x) \ne 0$. -/
def IsNonDegenerate : Prop := ∀ (n : ℤ) (x : ℝ), L.a n x ≠ 0
/-- Characterization of `SemiDiscreteHyperbolicOp.IsNonDegenerate`. -/
@[simp, grind =] theorem isNonDegenerate_iff :
    L.IsNonDegenerate ↔ ∀ (n : ℤ) (x : ℝ), L.a n x ≠ 0 := Iff.rfl
/-- First Laplace invariant $k_n(x) = c_n(x)/a_n(x) - \partial_x a_n(x)/a_n(x) - b_n(x)$. -/
noncomputable def kInv (n : ℤ) (x : ℝ) : ℝ :=
  L.c n x / L.a n x - deriv (L.a n) x / L.a n x - L.b n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.kInv`. -/
@[simp, grind =] theorem kInv_apply (n : ℤ) (x : ℝ) :
    L.kInv n x = L.c n x / L.a n x - deriv (L.a n) x / L.a n x - L.b n x := by rfl
/-- Second Laplace invariant $h_n(x) = c_n(x)/a_n(x) - b_{n-1}(x)$. -/
noncomputable def hInv (n : ℤ) (x : ℝ) : ℝ := L.c n x / L.a n x - L.b (n - 1) x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.hInv`. -/
@[simp, grind =] theorem hInv_apply (n : ℤ) (x : ℝ) :
    L.hInv n x = L.c n x / L.a n x - L.b (n - 1) x := by rfl
/-- Unnormalized first residual $\tilde k_n(x) = c_n(x) - \partial_x a_n(x) - a_n(x) b_n(x)$. -/
noncomputable def kTilde (n : ℤ) (x : ℝ) : ℝ := L.c n x - deriv (L.a n) x - L.a n x * L.b n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.kTilde`. -/
@[simp, grind =] theorem kTilde_apply (n : ℤ) (x : ℝ) :
    L.kTilde n x = L.c n x - deriv (L.a n) x - L.a n x * L.b n x := by rfl
/-- Unnormalized second residual $\tilde h_n(x) = c_n(x) - a_n(x) b_{n-1}(x)$. -/
def hTilde (n : ℤ) (x : ℝ) : ℝ := L.c n x - L.a n x * L.b (n - 1) x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.hTilde`. -/
@[simp, grind =] theorem hTilde_apply (n : ℤ) (x : ℝ) :
    L.hTilde n x = L.c n x - L.a n x * L.b (n - 1) x := by rfl
/-- Relation $\tilde k_n = a_n k_n$ when $a_n \ne 0$. -/
theorem kTilde_eq_mul_kInv {n : ℤ} {x : ℝ} (ha : L.a n x ≠ 0) :
    L.kTilde n x = L.a n x * L.kInv n x := by simp only [kTilde_apply, kInv_apply]; field_simp
/-- Relation $\tilde h_n = a_n h_n$ when $a_n \ne 0$. -/
theorem hTilde_eq_mul_hInv {n : ℤ} {x : ℝ} (ha : L.a n x ≠ 0) :
    L.hTilde n x = L.a n x * L.hInv n x := by simp only [hTilde_apply, hInv_apply]; field_simp
/-- Difference between Laplace invariants: $h_n - k_n = b_n - b_{n-1} + \partial_x a_n / a_n$. -/
theorem hInv_sub_kInv (n : ℤ) (x : ℝ) :
    L.hInv n x - L.kInv n x = L.b n x - L.b (n - 1) x + deriv (L.a n) x / L.a n x := by
  simp only [hInv_apply, kInv_apply]; ring
/-- Logarithmic derivative form $k_n = c_n/a_n - (\ln a_n)'_x - b_n$. -/
theorem kInv_eq_sub_deriv_log {n : ℤ} {x : ℝ} (ha0 : L.a n x ≠ 0)
    (ha : DifferentiableAt ℝ (L.a n) x) :
    L.kInv n x = L.c n x / L.a n x - deriv (fun x' ↦ Real.log (L.a n x')) x - L.b n x := by
  rw [kInv_apply, (ha.hasDerivAt.log ha0).deriv]
/-- Forward Darboux operator $\mathcal{D} = \partial_x + b_{n-1}$. -/
noncomputable def forwardDarbouxOp (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  deriv (ψ n) x + L.b (n - 1) x * ψ n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.forwardDarbouxOp`. -/
@[simp, grind =] theorem forwardDarbouxOp_apply (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.forwardDarbouxOp ψ n x = deriv (ψ n) x + L.b (n - 1) x * ψ n x := by rfl
/-- Backward Darboux operator $\mathcal{D}' = T_n + a_n$. -/
def backwardDarbouxOp (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ := ψ (n + 1) x + L.a n x * ψ n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.backwardDarbouxOp`. -/
@[simp, grind =] theorem backwardDarbouxOp_apply (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.backwardDarbouxOp ψ n x = ψ (n + 1) x + L.a n x * ψ n x := by rfl
/-- First-order differential operator $\partial_x + b_n$. -/
noncomputable def opX (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ := deriv (ψ n) x + L.b n x * ψ n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.opX`. -/
@[simp, grind =] theorem opX_apply (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.opX ψ n x = deriv (ψ n) x + L.b n x * ψ n x := by rfl
/-- First-order shift operator $T_n + a_n$. -/
def opT (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ := ψ (n + 1) x + L.a n x * ψ n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.opT`. -/
@[simp, grind =] theorem opT_apply (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.opT ψ n x = ψ (n + 1) x + L.a n x * ψ n x := by rfl
/-- First Darboux factorization $\mathcal{L}\psi = (\partial_x + b_n)(T_n + a_n)\psi +
\tilde k_n \psi$. -/
theorem eval_eq_opX_backwardDarbouxOp_add_kTilde (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hψ1 : DifferentiableAt ℝ (ψ (n + 1)) x) (ha : DifferentiableAt ℝ (L.a n) x)
    (hψ0 : DifferentiableAt ℝ (ψ n) x) :
    L.eval ψ n x = L.opX (L.backwardDarbouxOp ψ) n x + L.kTilde n x * ψ n x := by
  have hd : deriv (L.backwardDarbouxOp ψ n) x =
      deriv (ψ (n + 1)) x + (deriv (L.a n) x * ψ n x + L.a n x * deriv (ψ n) x) :=
    (hψ1.hasDerivAt.add (ha.hasDerivAt.mul hψ0.hasDerivAt)).deriv
  rw [opX_apply, hd]; simp only [eval_apply, backwardDarbouxOp_apply, kTilde_apply]; ring
/-- First Darboux factorization $\mathcal{L}\psi = (\partial_x + b_n)(T_n + a_n)\psi +
a_n k_n \psi$. -/
theorem eval_eq_opX_backwardDarbouxOp_add_kInv (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (ha0 : L.a n x ≠ 0) (hψ1 : DifferentiableAt ℝ (ψ (n + 1)) x)
    (ha : DifferentiableAt ℝ (L.a n) x) (hψ0 : DifferentiableAt ℝ (ψ n) x) :
    L.eval ψ n x = L.opX (L.backwardDarbouxOp ψ) n x + L.a n x * L.kInv n x * ψ n x := by
  rw [L.eval_eq_opX_backwardDarbouxOp_add_kTilde ψ n x hψ1 ha hψ0, L.kTilde_eq_mul_kInv ha0]
/-- Second Darboux factorization $\mathcal{L}\psi = (T_n + a_n)(\partial_x + b_{n-1})\psi +
\tilde h_n \psi$. -/
theorem eval_eq_opT_forwardDarbouxOp_add_hTilde (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.eval ψ n x = L.opT (L.forwardDarbouxOp ψ) n x + L.hTilde n x * ψ n x := by
  simp only [eval_apply, opT_apply, forwardDarbouxOp_apply, hTilde_apply, add_sub_cancel_right]
  ring
/-- Second Darboux factorization $\mathcal{L}\psi = (T_n + a_n)(\partial_x + b_{n-1})\psi +
a_n h_n \psi$. -/
theorem eval_eq_opT_forwardDarbouxOp_add_hInv (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (ha0 : L.a n x ≠ 0) :
    L.eval ψ n x = L.opT (L.forwardDarbouxOp ψ) n x + L.a n x * L.hInv n x * ψ n x := by
  rw [L.eval_eq_opT_forwardDarbouxOp_add_hTilde ψ n x, L.hTilde_eq_mul_hInv ha0]

/-! ### 2. Gauge Transformations and Invariance of Laplace Invariants -/

/-- Gauge transformation $\bar{\mathcal{L}} = \omega_{n+1}^{-1} \mathcal{L} \omega_n$. -/
noncomputable def gaugeTransform (ω : ℤ → ℝ → ℝ) : SemiDiscreteHyperbolicOp where
  a n x := L.a n x * ω n x / ω (n + 1) x
  b n x := L.b n x + deriv (ω (n + 1)) x / ω (n + 1) x
  c n x := (L.c n x * ω n x + L.a n x * deriv (ω n) x) / ω (n + 1) x
/-- Coefficient `a` of `L.gaugeTransform ω`. -/
@[simp, grind =] theorem gaugeTransform_a (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    (L.gaugeTransform ω).a n x = L.a n x * ω n x / ω (n + 1) x := by rfl
/-- Coefficient `b` of `L.gaugeTransform ω`. -/
@[simp, grind =] theorem gaugeTransform_b (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    (L.gaugeTransform ω).b n x = L.b n x + deriv (ω (n + 1)) x / ω (n + 1) x := by rfl
/-- Coefficient `c` of `L.gaugeTransform ω`. -/
@[simp, grind =] theorem gaugeTransform_c (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    (L.gaugeTransform ω).c n x = (L.c n x * ω n x + L.a n x * deriv (ω n) x) / ω (n + 1) x := by
  rfl
end
/-- Gauge transformations with nowhere-vanishing weights preserve non-degeneracy. -/
theorem gaugeTransform_isNonDegenerate {L : SemiDiscreteHyperbolicOp} {ω : ℤ → ℝ → ℝ}
    (hL : L.IsNonDegenerate) (hω : ∀ (n : ℤ) (x : ℝ), ω n x ≠ 0) :
    (L.gaugeTransform ω).IsNonDegenerate := fun n x ↦
  div_ne_zero (mul_ne_zero (hL n x) (hω n x)) (hω (n + 1) x)
section
variable (L : SemiDiscreteHyperbolicOp)
private theorem deriv_gaugeTransform_a (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (hω1 : ω (n + 1) x ≠ 0)
    (hda : DifferentiableAt ℝ (L.a n) x) (hdω0 : DifferentiableAt ℝ (ω n) x)
    (hdω1 : DifferentiableAt ℝ (ω (n + 1)) x) : deriv ((L.gaugeTransform ω).a n) x =
      ((deriv (L.a n) x * ω n x + L.a n x * deriv (ω n) x) * ω (n + 1) x -
        L.a n x * ω n x * deriv (ω (n + 1)) x) / (ω (n + 1) x) ^ 2 :=
  ((hda.hasDerivAt.mul hdω0.hasDerivAt).div hdω1.hasDerivAt hω1).deriv
/-- Operator conjugation $(\bar{\mathcal{L}}\psi)_n(x) =
\omega_{n+1}(x)^{-1}(\mathcal{L}(\omega\psi))_n(x)$. -/
theorem gaugeTransform_eval (ω ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (hω1 : ω (n + 1) x ≠ 0)
    (hdω0 : DifferentiableAt ℝ (ω n) x) (hdω1 : DifferentiableAt ℝ (ω (n + 1)) x)
    (hdψ0 : DifferentiableAt ℝ (ψ n) x) (hdψ1 : DifferentiableAt ℝ (ψ (n + 1)) x) :
    (L.gaugeTransform ω).eval ψ n x =
      (ω (n + 1) x)⁻¹ * L.eval (fun n' x' ↦ ω n' x' * ψ n' x') n x := by
  have hd0 : deriv (fun x' ↦ ω n x' * ψ n x') x = deriv (ω n) x * ψ n x + ω n x * deriv (ψ n) x :=
    (hdω0.hasDerivAt.mul hdψ0.hasDerivAt).deriv
  have hd1 : deriv (fun x' ↦ ω (n + 1) x' * ψ (n + 1) x') x =
      deriv (ω (n + 1)) x * ψ (n + 1) x + ω (n + 1) x * deriv (ψ (n + 1)) x :=
    (hdω1.hasDerivAt.mul hdψ1.hasDerivAt).deriv
  simp only [eval_apply, gaugeTransform_a, gaugeTransform_b, gaugeTransform_c]
  rw [hd0, hd1]; field_simp; ring
/-- Solution equivalence $\bar{\mathcal{L}}\psi = 0 \iff \mathcal{L}(\omega\psi) = 0$. -/
theorem gaugeTransform_isSolution_iff (ω ψ : ℤ → ℝ → ℝ) (hω : ∀ (n : ℤ) (x : ℝ), ω n x ≠ 0)
    (hdω : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (ω n) x)
    (hdψ : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (ψ n) x) :
    (L.gaugeTransform ω).IsSolution ψ ↔ L.IsSolution (fun n x ↦ ω n x * ψ n x) := by
  simp only [isSolution_iff]; refine ⟨fun h n x ↦ ?_, fun h n x ↦ ?_⟩
  · have hev := L.gaugeTransform_eval ω ψ n x (hω (n + 1) x) (hdω n x) (hdω (n + 1) x)
      (hdψ n x) (hdψ (n + 1) x)
    rw [h n x] at hev; exact (mul_eq_zero.mp hev.symm).resolve_left (inv_ne_zero (hω (n + 1) x))
  · rw [L.gaugeTransform_eval ω ψ n x (hω (n + 1) x) (hdω n x) (hdω (n + 1) x)
      (hdψ n x) (hdψ (n + 1) x), h n x, mul_zero]
/-- Scaling of $\tilde k_n$ under gauge transformation:
$\bar{\tilde k}_n = (\omega_n / \omega_{n+1})\tilde k_n$. -/
theorem gaugeTransform_kTilde (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (hω1 : ω (n + 1) x ≠ 0)
    (hda : DifferentiableAt ℝ (L.a n) x) (hdω0 : DifferentiableAt ℝ (ω n) x)
    (hdω1 : DifferentiableAt ℝ (ω (n + 1)) x) :
    (L.gaugeTransform ω).kTilde n x = (ω n x / ω (n + 1) x) * L.kTilde n x := by
  rw [kTilde_apply, L.deriv_gaugeTransform_a ω n x hω1 hda hdω0 hdω1]
  simp only [gaugeTransform_a, gaugeTransform_b, gaugeTransform_c, kTilde_apply]; field_simp; ring
/-- Scaling of $\tilde h_n$ under gauge transformation:
$\bar{\tilde h}_n = (\omega_n / \omega_{n+1})\tilde h_n$. -/
theorem gaugeTransform_hTilde (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (hω0 : ω n x ≠ 0)
    (hω1 : ω (n + 1) x ≠ 0) :
    (L.gaugeTransform ω).hTilde n x = (ω n x / ω (n + 1) x) * L.hTilde n x := by
  simp only [hTilde_apply, gaugeTransform_a, gaugeTransform_b, gaugeTransform_c, sub_add_cancel]
  field_simp; ring
/-- Gauge invariance of the first semi-discrete Laplace invariant $k_n$. -/
theorem gaugeTransform_kInv (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (ha0 : L.a n x ≠ 0)
    (hω0 : ω n x ≠ 0) (hω1 : ω (n + 1) x ≠ 0) (hda : DifferentiableAt ℝ (L.a n) x)
    (hdω0 : DifferentiableAt ℝ (ω n) x) (hdω1 : DifferentiableAt ℝ (ω (n + 1)) x) :
    (L.gaugeTransform ω).kInv n x = L.kInv n x := by
  have ha_bar : (L.gaugeTransform ω).a n x ≠ 0 := div_ne_zero (mul_ne_zero ha0 hω0) hω1
  have hkt := L.gaugeTransform_kTilde ω n x hω1 hda hdω0 hdω1
  rw [(L.gaugeTransform ω).kTilde_eq_mul_kInv ha_bar, L.kTilde_eq_mul_kInv ha0, gaugeTransform_a]
    at hkt
  exact mul_left_cancel₀ ha_bar (by rw [gaugeTransform_a]; exact hkt.trans (by ring))
/-- Gauge invariance of the second semi-discrete Laplace invariant $h_n$. -/
theorem gaugeTransform_hInv (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (ha0 : L.a n x ≠ 0)
    (hω0 : ω n x ≠ 0) (hω1 : ω (n + 1) x ≠ 0) :
    (L.gaugeTransform ω).hInv n x = L.hInv n x := by
  simp only [hInv_apply, gaugeTransform_a, gaugeTransform_b, gaugeTransform_c, sub_add_cancel]
  field_simp; ring
end
/-- Non-invariance of $\tilde k_n$ and $\tilde h_n$ under gauge transformations
$\mathcal{L} \mapsto \omega_{n+1}^{-1}\mathcal{L}\omega_n$. -/
theorem kTilde_hTilde_not_gaugeInvariant :
    ∃ (L : SemiDiscreteHyperbolicOp) (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ),
      L.IsNonDegenerate ∧ (∀ (m : ℤ) (y : ℝ), ω m y ≠ 0) ∧
        (L.gaugeTransform ω).kTilde n x ≠ L.kTilde n x ∧
        (L.gaugeTransform ω).hTilde n x ≠ L.hTilde n x := by
  let L : SemiDiscreteHyperbolicOp := { a := fun _ _ ↦ 1, b := fun _ _ ↦ 0, c := fun _ _ ↦ 1 }
  let ω : ℤ → ℝ → ℝ := fun n _ ↦ (2 : ℝ) ^ n
  refine ⟨L, ω, 0, 0, fun _ _ ↦ one_ne_zero, fun m _ ↦ zpow_ne_zero m (by norm_num), ?_, ?_⟩
  · have ha : (L.gaugeTransform ω).a 0 = fun _ ↦ (1 : ℝ) * (2 : ℝ) ^ (0 : ℤ) / (2 : ℝ) ^ (1 : ℤ) :=
      rfl
    rw [kTilde_apply, ha, deriv_const]; norm_num [gaugeTransform_b, gaugeTransform_c, L, ω]
  · norm_num [hTilde_apply, gaugeTransform_a, gaugeTransform_b, gaugeTransform_c, L, ω, deriv_const]

/-! ### 3. Laplace Transformations, Gauge Commutation, and 2D Toda Lattice -/

section
variable (L : SemiDiscreteHyperbolicOp)
/-- Forward semi-discrete Laplace transform $\hat{\mathcal{L}}$ via
$\mathcal{D} = \partial_x + b_{n-1}$. -/
noncomputable def laplaceForward : SemiDiscreteHyperbolicOp where
  a := L.a
  b n x := L.b (n - 1) x - deriv (L.hTilde n) x / L.hTilde n x
  c n x := L.hTilde n x +
    L.a n x * (L.b (n - 1) x - deriv (L.hTilde n) x / L.hTilde n x) + deriv (L.a n) x
/-- Coefficient `a` of `L.laplaceForward`. -/
@[simp, grind =] theorem laplaceForward_a (n : ℤ) (x : ℝ) : L.laplaceForward.a n x = L.a n x := by
  rfl
/-- Coefficient `b` of `L.laplaceForward`. -/
@[simp, grind =] theorem laplaceForward_b (n : ℤ) (x : ℝ) :
    L.laplaceForward.b n x = L.b (n - 1) x - deriv (L.hTilde n) x / L.hTilde n x := by rfl
/-- Coefficient `c` of `L.laplaceForward`. -/
@[simp, grind =] theorem laplaceForward_c (n : ℤ) (x : ℝ) : L.laplaceForward.c n x = L.hTilde n x +
    L.a n x * (L.b (n - 1) x - deriv (L.hTilde n) x / L.hTilde n x) + deriv (L.a n) x := by rfl
/-- Backward semi-discrete Laplace transform $\check{\mathcal{L}}$ via
$\mathcal{D}' = T_n + a_n$. -/
noncomputable def laplaceBackward : SemiDiscreteHyperbolicOp where
  a n x := L.a n x * (L.kTilde (n + 1) x / L.kTilde n x)
  b n x := L.b (n + 1) x
  c n x := L.kTilde (n + 1) x + L.a n x * (L.kTilde (n + 1) x / L.kTilde n x) * L.b n x
/-- Coefficient `a` of `L.laplaceBackward`. -/
@[simp, grind =] theorem laplaceBackward_a (n : ℤ) (x : ℝ) :
    L.laplaceBackward.a n x = L.a n x * (L.kTilde (n + 1) x / L.kTilde n x) := by rfl
/-- Coefficient `b` of `L.laplaceBackward`. -/
@[simp, grind =] theorem laplaceBackward_b (n : ℤ) (x : ℝ) :
    L.laplaceBackward.b n x = L.b (n + 1) x := by rfl
/-- Coefficient `c` of `L.laplaceBackward`. -/
@[simp, grind =] theorem laplaceBackward_c (n : ℤ) (x : ℝ) : L.laplaceBackward.c n x =
    L.kTilde (n + 1) x + L.a n x * (L.kTilde (n + 1) x / L.kTilde n x) * L.b n x := by rfl
end
/-- Non-degeneracy is preserved by `laplaceForward`. -/
theorem laplaceForward_isNonDegenerate {L : SemiDiscreteHyperbolicOp} (hL : L.IsNonDegenerate) :
    L.laplaceForward.IsNonDegenerate := fun n x ↦ by rw [laplaceForward_a]; exact hL n x
/-- Non-degeneracy is preserved by `laplaceBackward` when $k_n(x) \ne 0$. -/
theorem laplaceBackward_isNonDegenerate {L : SemiDiscreteHyperbolicOp} (hL : L.IsNonDegenerate)
    (hk : ∀ (n : ℤ) (x : ℝ), L.kInv n x ≠ 0) : L.laplaceBackward.IsNonDegenerate := fun n x ↦ by
  rw [laplaceBackward_a, L.kTilde_eq_mul_kInv (hL (n + 1) x), L.kTilde_eq_mul_kInv (hL n x)]
  exact mul_ne_zero (hL n x)
    (div_ne_zero (mul_ne_zero (hL (n + 1) x) (hk (n + 1) x)) (mul_ne_zero (hL n x) (hk n x)))
section
variable (L : SemiDiscreteHyperbolicOp)
/-- First unnormalized Toda relation $\tilde k_{1,n} = \tilde h_{0,n}$. -/
theorem laplaceForward_kTilde (n : ℤ) (x : ℝ) : L.laplaceForward.kTilde n x = L.hTilde n x := by
  have ha : L.laplaceForward.a n = L.a n := funext fun _ ↦ L.laplaceForward_a n _
  rw [kTilde_apply, ha]; simp only [laplaceForward_b, laplaceForward_c]; ring
/-- First unnormalized Toda relation $\tilde h_{-1,n} = \tilde k_{0,n+1}$. -/
theorem laplaceBackward_hTilde (n : ℤ) (x : ℝ) :
    L.laplaceBackward.hTilde n x = L.kTilde (n + 1) x := by
  simp only [hTilde_apply, laplaceBackward_a, laplaceBackward_b, laplaceBackward_c,
    sub_add_cancel]; ring
/-- First equation of the semi-discrete 2D Toda lattice: $k_{j+1,n} = h_{j,n}$. -/
theorem laplaceForward_kInv {n : ℤ} {x : ℝ} (ha : L.a n x ≠ 0) :
    L.laplaceForward.kInv n x = L.hInv n x := by
  have hkT := L.laplaceForward.kTilde_eq_mul_kInv (by rwa [laplaceForward_a])
  rw [L.laplaceForward_kTilde, L.hTilde_eq_mul_hInv ha, laplaceForward_a] at hkT
  exact mul_left_cancel₀ ha hkT.symm
/-- Symmetric first Toda relation $h_{j-1,n} = k_{j,n}$. -/
theorem laplaceBackward_hInv {n : ℤ} {x : ℝ} (ha : L.a n x ≠ 0) (hk0 : L.kTilde n x ≠ 0)
    (hk1 : L.kTilde (n + 1) x ≠ 0) : L.laplaceBackward.hInv n x = L.kInv n x := by
  have ha1 : L.laplaceBackward.a n x ≠ 0 := by
    rw [laplaceBackward_a]; exact mul_ne_zero ha (div_ne_zero hk1 hk0)
  have hhT := L.laplaceBackward.hTilde_eq_mul_hInv ha1
  rw [L.laplaceBackward_hTilde, laplaceBackward_a] at hhT
  field_simp at hhT; rw [L.kTilde_eq_mul_kInv ha] at hhT; exact (mul_left_cancel₀ ha hhT).symm
/-- Forward intertwining identity $\hat{\mathcal{L}}(\mathcal{D}\psi) =
(\partial_x + \hat b_n)(\mathcal{L}\psi)$. -/
theorem laplaceForward_intertwine (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (hh : L.hTilde n x ≠ 0)
    (hdD1 : DifferentiableAt ℝ (L.forwardDarbouxOp ψ (n + 1)) x)
    (hda : DifferentiableAt ℝ (L.a n) x) (hdD0 : DifferentiableAt ℝ (L.forwardDarbouxOp ψ n) x)
    (hdL : DifferentiableAt ℝ (L.eval ψ n) x) (hdh : DifferentiableAt ℝ (L.hTilde n) x)
    (hdψ : DifferentiableAt ℝ (ψ n) x) :
    L.laplaceForward.eval (L.forwardDarbouxOp ψ) n x = L.laplaceForward.opX (L.eval ψ) n x := by
  have hda1 : DifferentiableAt ℝ (L.laplaceForward.a n) x := by
    change DifferentiableAt ℝ (fun x' ↦ L.laplaceForward.a n x') x
    simpa [laplaceForward_a] using hda
  rw [L.laplaceForward.eval_eq_opX_backwardDarbouxOp_add_kTilde (L.forwardDarbouxOp ψ) n x
    hdD1 hda1 hdD0, L.laplaceForward_kTilde]
  have hbf : L.laplaceForward.backwardDarbouxOp (L.forwardDarbouxOp ψ) n =
      fun x' ↦ L.eval ψ n x' - L.hTilde n x' * ψ n x' := by
    ext x'; have hfac := L.eval_eq_opT_forwardDarbouxOp_add_hTilde ψ n x'
    simp only [backwardDarbouxOp_apply, laplaceForward_a, ← opT_apply]; linarith
  have hderiv : deriv (L.laplaceForward.backwardDarbouxOp (L.forwardDarbouxOp ψ) n) x =
      deriv (L.eval ψ n) x - (deriv (L.hTilde n) x * ψ n x + L.hTilde n x * deriv (ψ n) x) := by
    rw [hbf]; exact (hdL.hasDerivAt.sub (hdh.hasDerivAt.mul hdψ.hasDerivAt)).deriv
  rw [opX_apply, hderiv, congr_fun hbf x]
  simp only [opX_apply, laplaceForward_b, forwardDarbouxOp_apply]; field_simp; ring
/-- Backward intertwining identity $\check{\mathcal{L}}(\mathcal{D}'\psi) =
(T_n + \check a_n)(\mathcal{L}\psi)$. -/
theorem laplaceBackward_intertwine (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) (hk : L.kTilde n x ≠ 0)
    (hdψ0 : DifferentiableAt ℝ (ψ n) x) (hdψ1 : DifferentiableAt ℝ (ψ (n + 1)) x)
    (hdψ2 : DifferentiableAt ℝ (ψ (n + 2)) x) (hda0 : DifferentiableAt ℝ (L.a n) x)
    (hda1 : DifferentiableAt ℝ (L.a (n + 1)) x) :
    L.laplaceBackward.eval (L.backwardDarbouxOp ψ) n x = L.laplaceBackward.opT (L.eval ψ) n x := by
  rw [L.laplaceBackward.eval_eq_opT_forwardDarbouxOp_add_hTilde (L.backwardDarbouxOp ψ) n x,
    L.laplaceBackward_hTilde]
  have hf0 : L.laplaceBackward.forwardDarbouxOp (L.backwardDarbouxOp ψ) n x =
      L.eval ψ n x - L.kTilde n x * ψ n x := by
    have hfac := L.eval_eq_opX_backwardDarbouxOp_add_kTilde ψ n x hdψ1 hda0 hdψ0
    simp only [forwardDarbouxOp_apply, laplaceBackward_b, sub_add_cancel, ← opX_apply]; linarith
  have hf1 : L.laplaceBackward.forwardDarbouxOp (L.backwardDarbouxOp ψ) (n + 1) x =
      L.eval ψ (n + 1) x - L.kTilde (n + 1) x * ψ (n + 1) x := by
    have hfac := L.eval_eq_opX_backwardDarbouxOp_add_kTilde ψ (n + 1) x
      (by simpa [add_assoc] using hdψ2) hda1 hdψ1
    simp only [forwardDarbouxOp_apply, laplaceBackward_b, add_sub_cancel_right, ← opX_apply]
    linarith
  simp only [opT_apply, hf0, hf1, laplaceBackward_a, backwardDarbouxOp_apply]; field_simp; ring
end
/-- The forward Darboux operator maps solutions of $\mathcal{L}\psi = 0$ to solutions of
$\hat{\mathcal{L}}\varphi = 0$. -/
theorem IsSolution.forwardDarbouxOp {L : SemiDiscreteHyperbolicOp} {ψ : ℤ → ℝ → ℝ}
    (hψ : L.IsSolution ψ) (hh : ∀ (n : ℤ) (x : ℝ), L.hTilde n x ≠ 0)
    (hda : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.a n) x)
    (hdh : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.hTilde n) x)
    (hdψ : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (ψ n) x)
    (hdD : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.forwardDarbouxOp ψ n) x) :
    L.laplaceForward.IsSolution (L.forwardDarbouxOp ψ) := fun n x ↦ by
  have hLeq : L.eval ψ n = fun _ ↦ 0 := funext (hψ n)
  have hdL : DifferentiableAt ℝ (L.eval ψ n) x := by rw [hLeq]; exact differentiableAt_const 0
  rw [L.laplaceForward_intertwine ψ n x (hh n x) (hdD (n + 1) x) (hda n x) (hdD n x) hdL
    (hdh n x) (hdψ n x), opX_apply, hLeq, deriv_const, mul_zero, add_zero]
/-- The backward Darboux operator maps solutions of $\mathcal{L}\psi = 0$ to solutions of
$\check{\mathcal{L}}\varphi = 0$. -/
theorem IsSolution.backwardDarbouxOp {L : SemiDiscreteHyperbolicOp} {ψ : ℤ → ℝ → ℝ}
    (hψ : L.IsSolution ψ) (hk : ∀ (n : ℤ) (x : ℝ), L.kTilde n x ≠ 0)
    (hda : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.a n) x)
    (hdψ : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (ψ n) x) :
    L.laplaceBackward.IsSolution (L.backwardDarbouxOp ψ) := fun n x ↦ by
  rw [L.laplaceBackward_intertwine ψ n x (hk n x) (hdψ n x) (hdψ (n + 1) x) (hdψ (n + 2) x)
    (hda n x) (hda (n + 1) x), opT_apply, hψ (n + 1) x, hψ n x, mul_zero, add_zero]
section
variable (L : SemiDiscreteHyperbolicOp)
private theorem gaugeTransform_laplaceForward_b (ω : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hω0 : ω n x ≠ 0) (hω1 : ω (n + 1) x ≠ 0) (hh : L.hTilde n x ≠ 0)
    (hω_all0 : ∀ x', ω n x' ≠ 0) (hω_all1 : ∀ x', ω (n + 1) x' ≠ 0)
    (hdω0 : DifferentiableAt ℝ (ω n) x) (hdω1 : DifferentiableAt ℝ (ω (n + 1)) x)
    (hdh : DifferentiableAt ℝ (L.hTilde n) x) :
    (L.gaugeTransform ω).laplaceForward.b n x = (L.laplaceForward.gaugeTransform ω).b n x := by
  have hfn : (L.gaugeTransform ω).hTilde n = fun x' ↦ (ω n x' / ω (n + 1) x') * L.hTilde n x' :=
    funext fun x' ↦ L.gaugeTransform_hTilde ω n x' (hω_all0 x') (hω_all1 x')
  have hd : deriv ((L.gaugeTransform ω).hTilde n) x =
      ((deriv (ω n) x * ω (n + 1) x - ω n x * deriv (ω (n + 1)) x) / (ω (n + 1) x) ^ 2) *
        L.hTilde n x + (ω n x / ω (n + 1) x) * deriv (L.hTilde n) x := by
    rw [hfn]; exact ((hdω0.hasDerivAt.div hdω1.hasDerivAt hω1).mul hdh.hasDerivAt).deriv
  rw [laplaceForward_b, gaugeTransform_b, hd, hfn]
  simp only [gaugeTransform_b, laplaceForward_b, sub_add_cancel]; field_simp; ring
/-- Forward Laplace transformation commutes with gauge transformation with the same weight
$\omega$. -/
theorem gaugeTransform_laplaceForward (ω : ℤ → ℝ → ℝ) (hω : ∀ (n : ℤ) (x : ℝ), ω n x ≠ 0)
    (hh : ∀ (n : ℤ) (x : ℝ), L.hTilde n x ≠ 0) (hdω : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (ω n) x)
    (hda : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.a n) x)
    (hdh : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.hTilde n) x) :
    (L.gaugeTransform ω).laplaceForward = L.laplaceForward.gaugeTransform ω := by
  ext n x
  · simp only [laplaceForward_a, gaugeTransform_a]
  · exact L.gaugeTransform_laplaceForward_b ω n x (hω n x) (hω (n + 1) x) (hh n x)
      (hω n) (hω (n + 1)) (hdω n x) (hdω (n + 1) x) (hdh n x)
  · have hb := L.gaugeTransform_laplaceForward_b ω n x (hω n x) (hω (n + 1) x) (hh n x)
      (hω n) (hω (n + 1)) (hdω n x) (hdω (n + 1) x) (hdh n x)
    rw [laplaceForward_c, ← laplaceForward_b, hb, gaugeTransform_c, laplaceForward_c,
      laplaceForward_a, ← laplaceForward_b,
      L.deriv_gaugeTransform_a ω n x (hω (n + 1) x) (hda n x) (hdω n x) (hdω (n + 1) x),
      L.gaugeTransform_hTilde ω n x (hω n x) (hω (n + 1) x)]
    simp only [gaugeTransform_a, gaugeTransform_b]
    have := hω n x; have := hω (n + 1) x; field_simp; ring
/-- Backward Laplace transformation commutes with gauge transformation with the shifted weight
$(n, x) \mapsto \omega_{n+1}(x)$. -/
theorem gaugeTransform_laplaceBackward (ω : ℤ → ℝ → ℝ) (hω : ∀ (n : ℤ) (x : ℝ), ω n x ≠ 0)
    (hdω : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (ω n) x)
    (hda : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.a n) x) :
    (L.gaugeTransform ω).laplaceBackward =
      L.laplaceBackward.gaugeTransform (fun n x ↦ ω (n + 1) x) := by
  have hkt : ∀ m x, (L.gaugeTransform ω).kTilde m x = ω m x / ω (m + 1) x * L.kTilde m x :=
    fun m x ↦ L.gaugeTransform_kTilde ω m x (hω (m + 1) x) (hda m x) (hdω m x) (hdω (m + 1) x)
  ext n x
  · simp only [laplaceBackward_a, gaugeTransform_a]
    rw [hkt (n + 1) x, hkt n x, show (n + 1 + 1 : ℤ) = n + 2 by ring]
    by_cases hkn : L.kTilde n x = 0
    · simp only [hkn, mul_zero, div_zero, zero_mul, zero_div]
    · have := hω n x; have := hω (n + 1) x; have := hω (n + 2) x; field_simp
  · simp only [laplaceBackward_b, gaugeTransform_b, add_assoc]
  · simp only [laplaceBackward_c, gaugeTransform_c, laplaceBackward_a]
    rw [hkt (n + 1) x, hkt n x, show (n + 1 + 1 : ℤ) = n + 2 by ring]
    simp only [gaugeTransform_a, gaugeTransform_b]
    by_cases hkn : L.kTilde n x = 0
    · simp only [hkn, mul_zero, div_zero, zero_mul, add_zero]
      have := hω (n + 1) x; have := hω (n + 2) x; field_simp
    · have := hω n x; have := hω (n + 1) x; have := hω (n + 2) x; field_simp; ring
private theorem deriv_inv_apply {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) (hf0 : f x ≠ 0) :
    deriv (fun x' ↦ (f x')⁻¹) x = -deriv f x / (f x) ^ 2 := by
  have h : (fun x' ↦ (f x')⁻¹) = f⁻¹ := rfl
  rw [h, (hf.hasDerivAt.inv hf0).deriv, div_eq_mul_inv]
/-- Composition $\mathcal{L} \mapsto \hat{\mathcal{L}} \mapsto (\hat{\mathcal{L}})_{-1}$ is the
gauge transformation of $\mathcal{L}$ by $\omega_n(x) = \tilde h_n(x)^{-1}$. -/
theorem laplaceBackward_laplaceForward (hh : ∀ (n : ℤ) (x : ℝ), L.hTilde n x ≠ 0)
    (hdh : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.hTilde n) x) :
    L.laplaceForward.laplaceBackward = L.gaugeTransform (fun n x ↦ (L.hTilde n x)⁻¹) := by
  ext n x
  · simp only [laplaceBackward_a, laplaceForward_a, L.laplaceForward_kTilde, gaugeTransform_a]
    have := hh n x; have := hh (n + 1) x; field_simp
  · simp only [laplaceBackward_b, laplaceForward_b, gaugeTransform_b, add_sub_cancel_right]
    rw [deriv_inv_apply (hdh (n + 1) x) (hh (n + 1) x)]; have := hh (n + 1) x; field_simp; ring
  · simp only [laplaceBackward_c, laplaceForward_a, laplaceForward_b, L.laplaceForward_kTilde,
      gaugeTransform_c, deriv_inv_apply (hdh n x) (hh n x)]
    have hc : L.c n x = L.hTilde n x + L.a n x * L.b (n - 1) x := by
      simp only [hTilde_apply]; ring
    rw [hc]; have := hh n x; have := hh (n + 1) x; field_simp; ring
/-- Composition $\mathcal{L} \mapsto \check{\mathcal{L}} \mapsto (\check{\mathcal{L}})_1$ is
the gauge transformation of $\mathcal{L}$ by $\omega_n(x) = \tilde k_n(x)^{-1}$. -/
theorem laplaceForward_laplaceBackward (hk : ∀ (n : ℤ) (x : ℝ), L.kTilde n x ≠ 0)
    (hda : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.a n) x)
    (hdk : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.kTilde n) x) :
    L.laplaceBackward.laplaceForward = L.gaugeTransform (fun n x ↦ (L.kTilde n x)⁻¹) := by
  have hh_eq : ∀ n : ℤ, L.laplaceBackward.hTilde n = L.kTilde (n + 1) :=
    fun n ↦ funext fun x' ↦ L.laplaceBackward_hTilde n x'
  ext n x
  · simp only [laplaceForward_a, laplaceBackward_a, gaugeTransform_a]
    have := hk n x; have := hk (n + 1) x; field_simp
  · simp only [laplaceForward_b, laplaceBackward_b, gaugeTransform_b, sub_add_cancel]
    rw [hh_eq n, deriv_inv_apply (hdk (n + 1) x) (hk (n + 1) x)]
    have := hk (n + 1) x; field_simp; ring
  · have hda_back : deriv (L.laplaceBackward.a n) x =
        deriv (L.a n) x * (L.kTilde (n + 1) x / L.kTilde n x) +
          L.a n x * ((deriv (L.kTilde (n + 1)) x * L.kTilde n x -
            L.kTilde (n + 1) x * deriv (L.kTilde n) x) / (L.kTilde n x) ^ 2) :=
      ((hda n x).hasDerivAt.mul
        ((hdk (n + 1) x).hasDerivAt.div (hdk n x).hasDerivAt (hk n x))).deriv
    simp only [laplaceForward_c, laplaceBackward_a, laplaceBackward_b, L.laplaceBackward_hTilde,
      gaugeTransform_c, sub_add_cancel, hh_eq n, hda_back, deriv_inv_apply (hdk n x) (hk n x)]
    have hc : L.c n x = L.kTilde n x + deriv (L.a n) x + L.a n x * L.b n x := by
      simp only [kTilde_apply]; ring
    rw [hc]; have := hk n x; have := hk (n + 1) x; field_simp; ring
/-- Second Toda relation for a single forward Laplace step:
$h_{1,n+1} = h_{0,n+1} + h_{0,n} - k_{0,n} + (\ln(h_{0,n}/h_{0,n+1}))'_x$. -/
theorem laplaceForward_hInv (n : ℤ) (x : ℝ) (ha0 : L.a n x ≠ 0) (ha1 : L.a (n + 1) x ≠ 0)
    (hh0 : L.hInv n x ≠ 0) (hh1 : L.hInv (n + 1) x ≠ 0) (hda0 : DifferentiableAt ℝ (L.a n) x)
    (hda1 : DifferentiableAt ℝ (L.a (n + 1)) x) (hdh0 : DifferentiableAt ℝ (L.hInv n) x)
    (hdh1 : DifferentiableAt ℝ (L.hInv (n + 1)) x) :
    L.laplaceForward.hInv (n + 1) x = L.hInv (n + 1) x + L.hInv n x - L.kInv n x +
      deriv (fun x' ↦ Real.log (L.hInv n x' / L.hInv (n + 1) x')) x := by
  have hdhT (m : ℤ) (hm : L.a m x ≠ 0) (hda : DifferentiableAt ℝ (L.a m) x)
      (hdh : DifferentiableAt ℝ (L.hInv m) x) :
      deriv (L.hTilde m) x = deriv (L.a m) x * L.hInv m x + L.a m x * deriv (L.hInv m) x := by
    have hev : L.hTilde m =ᶠ[nhds x] fun x' ↦ L.a m x' * L.hInv m x' :=
      (hda.continuousAt.eventually_ne hm).mono fun x' hx' ↦ L.hTilde_eq_mul_hInv hx'
    rw [hev.deriv_eq]; exact (hda.hasDerivAt.mul hdh.hasDerivAt).deriv
  have hlog : deriv (fun x' ↦ Real.log (L.hInv n x' / L.hInv (n + 1) x')) x =
      ((deriv (L.hInv n) x * L.hInv (n + 1) x - L.hInv n x * deriv (L.hInv (n + 1)) x) /
        (L.hInv (n + 1) x) ^ 2) / (L.hInv n x / L.hInv (n + 1) x) :=
    ((hdh0.hasDerivAt.div hdh1.hasDerivAt hh1).log (div_ne_zero hh0 hh1)).deriv
  have hk_eq : L.kInv n x =
      L.hInv n x - (L.b n x - L.b (n - 1) x + deriv (L.a n) x / L.a n x) := by
    linarith [L.hInv_sub_kInv n x]
  rw [hInv_apply, laplaceForward_c, laplaceForward_a, laplaceForward_b, add_sub_cancel_right,
    hlog, hdhT n ha0 hda0 hdh0, hdhT (n + 1) ha1 hda1 hdh1, L.hTilde_eq_mul_hInv ha0,
    L.hTilde_eq_mul_hInv ha1, hk_eq]; field_simp; ring

/-! ### 4. Inverse Semi-Discrete Darboux Operators -/

/-- Inverse forward Darboux operator $-(a_n h_n)^{-1}(T_n + a_n)$. -/
noncomputable def forwardDarbouxInvOp (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  -(L.a n x * L.hInv n x)⁻¹ * L.backwardDarbouxOp φ n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.forwardDarbouxInvOp`. -/
@[simp, grind =] theorem forwardDarbouxInvOp_apply (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.forwardDarbouxInvOp φ n x = -(L.a n x * L.hInv n x)⁻¹ * L.backwardDarbouxOp φ n x := by rfl
/-- Inverse backward Darboux operator $-(a_n k_n)^{-1}(\partial_x + b_n)$. -/
noncomputable def backwardDarbouxInvOp (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) : ℝ :=
  -(L.a n x * L.kInv n x)⁻¹ * L.opX φ n x
/-- Definitional unfolding of `SemiDiscreteHyperbolicOp.backwardDarbouxInvOp`. -/
@[simp, grind =] theorem backwardDarbouxInvOp_apply (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ) :
    L.backwardDarbouxInvOp φ n x = -(L.a n x * L.kInv n x)⁻¹ * L.opX φ n x := by rfl
/-- Left-inverse property of `forwardDarbouxInvOp` on solutions of $\mathcal{L}\psi = 0$. -/
theorem forwardDarbouxInvOp_forwardDarbouxOp (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hsol : L.eval ψ n x = 0) (hah : L.a n x * L.hInv n x ≠ 0) :
    L.forwardDarbouxInvOp (L.forwardDarbouxOp ψ) n x = ψ n x := by
  have hfac := L.eval_eq_opT_forwardDarbouxOp_add_hInv ψ n x (left_ne_zero_of_mul hah)
  rw [hsol] at hfac
  have hop : L.backwardDarbouxOp (L.forwardDarbouxOp ψ) n x = -(L.a n x * L.hInv n x) * ψ n x := by
    simp only [backwardDarbouxOp_apply, ← opT_apply]; linarith
  rw [forwardDarbouxInvOp_apply, hop, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hah, one_mul]
/-- Right-inverse property of `forwardDarbouxInvOp` on solutions of
$\hat{\mathcal{L}}\varphi = 0$. -/
theorem forwardDarbouxOp_forwardDarbouxInvOp (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hah : L.a n x * L.hInv n x ≠ 0) (hda : DifferentiableAt ℝ (L.a n) x)
    (hdh : DifferentiableAt ℝ (L.hTilde n) x) (hdφ1 : DifferentiableAt ℝ (φ (n + 1)) x)
    (hdφ0 : DifferentiableAt ℝ (φ n) x) (hsol1 : L.laplaceForward.eval φ n x = 0) :
    L.forwardDarbouxOp (L.forwardDarbouxInvOp φ) n x = φ n x := by
  have ha0 := left_ne_zero_of_mul hah
  have hhT0 : L.hTilde n x ≠ 0 := by rwa [L.hTilde_eq_mul_hInv ha0]
  have hev : L.forwardDarbouxInvOp φ n =ᶠ[nhds x]
      fun x' ↦ -(L.backwardDarbouxOp φ n x' / L.hTilde n x') :=
    (hda.continuousAt.eventually_ne ha0).mono fun x' hx' ↦ by
      simp only [forwardDarbouxInvOp_apply, ← L.hTilde_eq_mul_hInv hx']; ring
  have hd_inv : deriv (L.forwardDarbouxInvOp φ n) x =
      -((deriv (L.backwardDarbouxOp φ n) x * L.hTilde n x -
        L.backwardDarbouxOp φ n x * deriv (L.hTilde n) x) / (L.hTilde n x) ^ 2) := by
    rw [hev.deriv_eq]
    exact ((hdφ1.add (hda.mul hdφ0)).hasDerivAt.div hdh.hasDerivAt hhT0).neg.deriv
  have hda1 : DifferentiableAt ℝ (L.laplaceForward.a n) x := by
    change DifferentiableAt ℝ (fun x' ↦ L.laplaceForward.a n x') x
    simpa [laplaceForward_a] using hda
  have hfac1 := L.laplaceForward.eval_eq_opX_backwardDarbouxOp_add_kTilde φ n x hdφ1 hda1 hdφ0
  have hbeq : L.laplaceForward.backwardDarbouxOp φ = L.backwardDarbouxOp φ :=
    funext₂ fun _ _ ↦ by simp only [backwardDarbouxOp_apply, laplaceForward_a]
  rw [hsol1, L.laplaceForward_kTilde, hbeq] at hfac1
  simp only [opX_apply, laplaceForward_b] at hfac1
  have hder : deriv (L.backwardDarbouxOp φ n) x = -L.hTilde n x * φ n x -
      (L.b (n - 1) x - deriv (L.hTilde n) x / L.hTilde n x) * L.backwardDarbouxOp φ n x := by
    linarith
  rw [forwardDarbouxOp_apply, hd_inv, forwardDarbouxInvOp_apply, hder, ← L.hTilde_eq_mul_hInv ha0]
  field_simp; ring
/-- Solution preservation for `forwardDarbouxInvOp`: maps solutions of
$\hat{\mathcal{L}}\varphi = 0$ to solutions of $\mathcal{L}\psi = 0$. -/
theorem eval_forwardDarbouxInvOp_eq_zero (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hah0 : L.a n x * L.hInv n x ≠ 0) (hah1 : L.a (n + 1) x * L.hInv (n + 1) x ≠ 0)
    (hda0 : DifferentiableAt ℝ (L.a n) x) (hda1 : DifferentiableAt ℝ (L.a (n + 1)) x)
    (hdh0 : DifferentiableAt ℝ (L.hTilde n) x) (hdh1 : DifferentiableAt ℝ (L.hTilde (n + 1)) x)
    (hdφ0 : DifferentiableAt ℝ (φ n) x) (hdφ1 : DifferentiableAt ℝ (φ (n + 1)) x)
    (hdφ2 : DifferentiableAt ℝ (φ (n + 2)) x)
    (hsol0 : L.laplaceForward.eval φ n x = 0) (hsol1 : L.laplaceForward.eval φ (n + 1) x = 0) :
    L.eval (L.forwardDarbouxInvOp φ) n x = 0 := by
  have ha0 := left_ne_zero_of_mul hah0; have hh0 := right_ne_zero_of_mul hah0
  have hf0 := L.forwardDarbouxOp_forwardDarbouxInvOp φ n x hah0 hda0 hdh0 hdφ1 hdφ0 hsol0
  have hf1 := L.forwardDarbouxOp_forwardDarbouxInvOp φ (n + 1) x hah1 hda1 hdh1
    (by simpa [add_assoc] using hdφ2) hdφ1 hsol1
  rw [L.eval_eq_opT_forwardDarbouxOp_add_hInv _ n x ha0, opT_apply, hf0, hf1,
    forwardDarbouxInvOp_apply, backwardDarbouxOp_apply]; field_simp; ring
end
/-- Global solution preservation for `forwardDarbouxInvOp`. -/
theorem IsSolution.forwardDarbouxInvOp {L : SemiDiscreteHyperbolicOp} {φ : ℤ → ℝ → ℝ}
    (hφ : L.laplaceForward.IsSolution φ) (hah : ∀ (n : ℤ) (x : ℝ), L.a n x * L.hInv n x ≠ 0)
    (hda : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.a n) x)
    (hdh : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.hTilde n) x)
    (hdφ : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (φ n) x) :
    L.IsSolution (L.forwardDarbouxInvOp φ) := fun n x ↦
  L.eval_forwardDarbouxInvOp_eq_zero φ n x (hah n x) (hah (n + 1) x) (hda n x) (hda (n + 1) x)
    (hdh n x) (hdh (n + 1) x) (hdφ n x) (hdφ (n + 1) x) (hdφ (n + 2) x) (hφ n x) (hφ (n + 1) x)
section
variable (L : SemiDiscreteHyperbolicOp)
/-- Left-inverse property of `backwardDarbouxInvOp` on solutions of $\mathcal{L}\psi = 0$. -/
theorem backwardDarbouxInvOp_backwardDarbouxOp (ψ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hsol : L.eval ψ n x = 0) (hak : L.a n x * L.kInv n x ≠ 0)
    (hψ1 : DifferentiableAt ℝ (ψ (n + 1)) x) (hda : DifferentiableAt ℝ (L.a n) x)
    (hψ0 : DifferentiableAt ℝ (ψ n) x) :
    L.backwardDarbouxInvOp (L.backwardDarbouxOp ψ) n x = ψ n x := by
  have hfac := L.eval_eq_opX_backwardDarbouxOp_add_kInv ψ n x (left_ne_zero_of_mul hak) hψ1 hda hψ0
  rw [hsol] at hfac
  have hop : L.opX (L.backwardDarbouxOp ψ) n x = -(L.a n x * L.kInv n x) * ψ n x := by linarith
  rw [backwardDarbouxInvOp_apply, hop, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hak, one_mul]
/-- Right-inverse property of `backwardDarbouxInvOp` on solutions of
$\check{\mathcal{L}}\varphi = 0$. -/
theorem backwardDarbouxOp_backwardDarbouxInvOp (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hak0 : L.a n x * L.kInv n x ≠ 0) (hak1 : L.a (n + 1) x * L.kInv (n + 1) x ≠ 0)
    (hsol1 : L.laplaceBackward.eval φ n x = 0) :
    L.backwardDarbouxOp (L.backwardDarbouxInvOp φ) n x = φ n x := by
  have hkT0 := L.kTilde_eq_mul_kInv (left_ne_zero_of_mul hak0)
  have hkT1 := L.kTilde_eq_mul_kInv (left_ne_zero_of_mul hak1)
  have hkT1_ne : L.kTilde (n + 1) x ≠ 0 := hkT1 ▸ hak1
  rw [backwardDarbouxOp_apply, backwardDarbouxInvOp_apply, backwardDarbouxInvOp_apply,
    ← hkT0, ← hkT1]
  have hev := hsol1
  simp only [eval_apply, laplaceBackward_a, laplaceBackward_b, laplaceBackward_c] at hev
  apply mul_left_cancel₀ hkT1_ne
  have hcalc : L.kTilde (n + 1) x * (-(L.kTilde (n + 1) x)⁻¹ * L.opX φ (n + 1) x +
      L.a n x * (-(L.kTilde n x)⁻¹ * L.opX φ n x)) = L.kTilde (n + 1) x * φ n x -
      (deriv (φ (n + 1)) x + L.a n x * (L.kTilde (n + 1) x / L.kTilde n x) * deriv (φ n) x +
        L.b (n + 1) x * φ (n + 1) x +
        (L.kTilde (n + 1) x + L.a n x * (L.kTilde (n + 1) x / L.kTilde n x) * L.b n x) *
          φ n x) := by
    have := hkT0 ▸ hak0; simp only [opX_apply]; field_simp; ring
  rw [hcalc, hev, sub_zero]
/-- Solution preservation for `backwardDarbouxInvOp`: maps solutions of
$\check{\mathcal{L}}\varphi = 0$ to solutions of $\mathcal{L}\psi = 0$. -/
theorem eval_backwardDarbouxInvOp_eq_zero (φ : ℤ → ℝ → ℝ) (n : ℤ) (x : ℝ)
    (hak0 : ∀ x', L.a n x' * L.kInv n x' ≠ 0) (hak1 : ∀ x', L.a (n + 1) x' * L.kInv (n + 1) x' ≠ 0)
    (hsol1 : ∀ x', L.laplaceBackward.eval φ n x' = 0)
    (hd1 : DifferentiableAt ℝ (L.backwardDarbouxInvOp φ (n + 1)) x)
    (hda : DifferentiableAt ℝ (L.a n) x) (hd0 : DifferentiableAt ℝ (L.backwardDarbouxInvOp φ n) x) :
    L.eval (L.backwardDarbouxInvOp φ) n x = 0 := by
  have ha0 := left_ne_zero_of_mul (hak0 x); have hk0 := right_ne_zero_of_mul (hak0 x)
  rw [L.eval_eq_opX_backwardDarbouxOp_add_kInv _ n x ha0 hd1 hda hd0]
  have hfun : L.backwardDarbouxOp (L.backwardDarbouxInvOp φ) n = φ n :=
    funext fun x' ↦ L.backwardDarbouxOp_backwardDarbouxInvOp φ n x' (hak0 x') (hak1 x') (hsol1 x')
  have hox : L.opX (L.backwardDarbouxOp (L.backwardDarbouxInvOp φ)) n x = L.opX φ n x := by
    rw [opX_apply, opX_apply, hfun]
  rw [hox, backwardDarbouxInvOp_apply]; field_simp; ring
end
/-- Global solution preservation for `backwardDarbouxInvOp`. -/
theorem IsSolution.backwardDarbouxInvOp {L : SemiDiscreteHyperbolicOp} {φ : ℤ → ℝ → ℝ}
    (hφ : L.laplaceBackward.IsSolution φ) (hak : ∀ (n : ℤ) (x : ℝ), L.a n x * L.kInv n x ≠ 0)
    (hda : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.a n) x)
    (hdinv : ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ (L.backwardDarbouxInvOp φ n) x) :
    L.IsSolution (L.backwardDarbouxInvOp φ) := fun n x ↦
  L.eval_backwardDarbouxInvOp_eq_zero φ n x (hak n) (hak (n + 1)) (hφ n)
    (hdinv (n + 1) x) (hda n x) (hdinv n x)

/-! ### 5. Semi-Discrete Laplace Series, Toda Lattice Series Form, and Cascade Operators -/

section
variable (L₀ : SemiDiscreteHyperbolicOp)
/-- Positive direction of the semi-discrete Laplace series $\mathcal{L}_0, \mathcal{L}_1, \dots$. -/
noncomputable def laplaceSeriesPos : ℕ → SemiDiscreteHyperbolicOp
  | 0 => L₀
  | j + 1 => (laplaceSeriesPos j).laplaceForward
/-- Base term of `laplaceSeriesPos`. -/
@[simp, grind =] theorem laplaceSeriesPos_zero : L₀.laplaceSeriesPos 0 = L₀ := by rfl
/-- Step equation of `laplaceSeriesPos`. -/
@[simp, grind =] theorem laplaceSeriesPos_succ (j : ℕ) :
    L₀.laplaceSeriesPos (j + 1) = (L₀.laplaceSeriesPos j).laplaceForward := by rfl
private theorem laplaceSeriesPos_add (a b : ℕ) :
    (L₀.laplaceSeriesPos a).laplaceSeriesPos b = L₀.laplaceSeriesPos (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [laplaceSeriesPos_succ, ih, ← Nat.add_assoc, laplaceSeriesPos_succ]
/-- All operators in `laplaceSeriesPos` preserve the coefficient $a_n$. -/
theorem laplaceSeriesPos_a (j : ℕ) (n : ℤ) (x : ℝ) : (L₀.laplaceSeriesPos j).a n x = L₀.a n x := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [laplaceSeriesPos_succ, laplaceForward_a, ih]
end
/-- Non-degeneracy of `L₀` propagates to every operator in `laplaceSeriesPos`. -/
theorem laplaceSeriesPos_isNonDegenerate {L₀ : SemiDiscreteHyperbolicOp} (hL : L₀.IsNonDegenerate)
    (j : ℕ) : (L₀.laplaceSeriesPos j).IsNonDegenerate := fun n x ↦ by
  rw [L₀.laplaceSeriesPos_a j n x]; exact hL n x
section
variable (L₀ : SemiDiscreteHyperbolicOp)
/-- Negative direction of the semi-discrete Laplace series
$\mathcal{L}_0, \mathcal{L}_{-1}, \dots$. -/
noncomputable def laplaceSeriesNeg : ℕ → SemiDiscreteHyperbolicOp
  | 0 => L₀
  | j + 1 => (laplaceSeriesNeg j).laplaceBackward
/-- Base term of `laplaceSeriesNeg`. -/
@[simp, grind =] theorem laplaceSeriesNeg_zero : L₀.laplaceSeriesNeg 0 = L₀ := by rfl
/-- Step equation of `laplaceSeriesNeg`. -/
@[simp, grind =] theorem laplaceSeriesNeg_succ (j : ℕ) :
    L₀.laplaceSeriesNeg (j + 1) = (L₀.laplaceSeriesNeg j).laplaceBackward := by rfl
private theorem laplaceSeriesNeg_add (a b : ℕ) :
    (L₀.laplaceSeriesNeg a).laplaceSeriesNeg b = L₀.laplaceSeriesNeg (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [laplaceSeriesNeg_succ, ih, ← Nat.add_assoc, laplaceSeriesNeg_succ]
/-- Second equation of the semi-discrete 2D Toda lattice:
$(\ln(h_{j+1,n}/h_{j+1,n+1}))'_x = h_{j+2,n+1} - h_{j+1,n+1} - h_{j+1,n} + h_{j,n}$. -/
theorem semiDiscreteToda_second_eq (j : ℕ) (n : ℤ) (x : ℝ)
    (ha0 : (L₀.laplaceSeriesPos (j + 1)).a n x ≠ 0)
    (ha1 : (L₀.laplaceSeriesPos (j + 1)).a (n + 1) x ≠ 0)
    (hh0 : (L₀.laplaceSeriesPos (j + 1)).hInv n x ≠ 0)
    (hh1 : (L₀.laplaceSeriesPos (j + 1)).hInv (n + 1) x ≠ 0)
    (hda0 : DifferentiableAt ℝ ((L₀.laplaceSeriesPos (j + 1)).a n) x)
    (hda1 : DifferentiableAt ℝ ((L₀.laplaceSeriesPos (j + 1)).a (n + 1)) x)
    (hdh0 : DifferentiableAt ℝ ((L₀.laplaceSeriesPos (j + 1)).hInv n) x)
    (hdh1 : DifferentiableAt ℝ ((L₀.laplaceSeriesPos (j + 1)).hInv (n + 1)) x) :
    deriv (fun x' ↦ Real.log ((L₀.laplaceSeriesPos (j + 1)).hInv n x' /
        (L₀.laplaceSeriesPos (j + 1)).hInv (n + 1) x')) x =
      (L₀.laplaceSeriesPos (j + 2)).hInv (n + 1) x - (L₀.laplaceSeriesPos (j + 1)).hInv (n + 1) x -
        (L₀.laplaceSeriesPos (j + 1)).hInv n x + (L₀.laplaceSeriesPos j).hInv n x := by
  have hk : (L₀.laplaceSeriesPos (j + 1)).kInv n x = (L₀.laplaceSeriesPos j).hInv n x :=
    (L₀.laplaceSeriesPos j).laplaceForward_kInv (by simpa using ha0)
  have ht := (L₀.laplaceSeriesPos (j + 1)).laplaceForward_hInv n x
    ha0 ha1 hh0 hh1 hda0 hda1 hdh0 hdh1
  rw [← laplaceSeriesPos_succ, hk] at ht; linarith
end
end SemiDiscreteHyperbolicOp

section
variable (L₀ : SemiDiscreteHyperbolicOp)
/-- Forward semi-discrete Darboux cascade $\mathcal{D}_{r-1} \circ \dots \circ \mathcal{D}_0$. -/
noncomputable def semiDiscreteCascadePos : ℕ → (ℤ → ℝ → ℝ) → (ℤ → ℝ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => (L₀.laplaceSeriesPos j).forwardDarbouxOp (semiDiscreteCascadePos j ψ)
/-- Base step of `semiDiscreteCascadePos`. -/
@[simp, grind =] theorem semiDiscreteCascadePos_zero (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadePos L₀ 0 ψ = ψ := by rfl
/-- Inductive step of `semiDiscreteCascadePos`. -/
@[simp, grind =] theorem semiDiscreteCascadePos_succ (j : ℕ) (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadePos L₀ (j + 1) ψ =
      (L₀.laplaceSeriesPos j).forwardDarbouxOp (semiDiscreteCascadePos L₀ j ψ) := by rfl
/-- Inverse forward semi-discrete Darboux cascade
$\mathcal{D}_0^{-1} \circ \dots \circ \mathcal{D}_{r-1}^{-1}$. -/
noncomputable def semiDiscreteCascadeInvPos : ℕ → (ℤ → ℝ → ℝ) → (ℤ → ℝ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => semiDiscreteCascadeInvPos j ((L₀.laplaceSeriesPos j).forwardDarbouxInvOp ψ)
/-- Base step of `semiDiscreteCascadeInvPos`. -/
@[simp, grind =] theorem semiDiscreteCascadeInvPos_zero (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadeInvPos L₀ 0 ψ = ψ := by rfl
/-- Inductive step of `semiDiscreteCascadeInvPos`. -/
@[simp, grind =] theorem semiDiscreteCascadeInvPos_succ (j : ℕ) (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadeInvPos L₀ (j + 1) ψ =
      semiDiscreteCascadeInvPos L₀ j ((L₀.laplaceSeriesPos j).forwardDarbouxInvOp ψ) := by rfl
/-- Backward semi-discrete Darboux cascade
$\mathcal{D}'_{-s+1} \circ \dots \circ \mathcal{D}'_0$. -/
noncomputable def semiDiscreteCascadeNeg : ℕ → (ℤ → ℝ → ℝ) → (ℤ → ℝ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => (L₀.laplaceSeriesNeg j).backwardDarbouxOp (semiDiscreteCascadeNeg j ψ)
/-- Base step of `semiDiscreteCascadeNeg`. -/
@[simp, grind =] theorem semiDiscreteCascadeNeg_zero (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadeNeg L₀ 0 ψ = ψ := by rfl
/-- Inductive step of `semiDiscreteCascadeNeg`. -/
@[simp, grind =] theorem semiDiscreteCascadeNeg_succ (j : ℕ) (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadeNeg L₀ (j + 1) ψ =
      (L₀.laplaceSeriesNeg j).backwardDarbouxOp (semiDiscreteCascadeNeg L₀ j ψ) := by rfl
/-- Inverse backward semi-discrete Darboux cascade
$(\mathcal{D}'_0)^{-1} \circ \dots \circ (\mathcal{D}'_{-s+1})^{-1}$. -/
noncomputable def semiDiscreteCascadeInvNeg : ℕ → (ℤ → ℝ → ℝ) → (ℤ → ℝ → ℝ)
  | 0, ψ => ψ
  | j + 1, ψ => semiDiscreteCascadeInvNeg j ((L₀.laplaceSeriesNeg j).backwardDarbouxInvOp ψ)
/-- Base step of `semiDiscreteCascadeInvNeg`. -/
@[simp, grind =] theorem semiDiscreteCascadeInvNeg_zero (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadeInvNeg L₀ 0 ψ = ψ := by rfl
/-- Inductive step of `semiDiscreteCascadeInvNeg`. -/
@[simp, grind =] theorem semiDiscreteCascadeInvNeg_succ (j : ℕ) (ψ : ℤ → ℝ → ℝ) :
    semiDiscreteCascadeInvNeg L₀ (j + 1) ψ =
      semiDiscreteCascadeInvNeg L₀ j ((L₀.laplaceSeriesNeg j).backwardDarbouxInvOp ψ) := by rfl
end

private theorem semiDiscreteCascadeInvPos_hd {L₀ : SemiDiscreteHyperbolicOp} {k : ℕ}
    {ψ_r : ℤ → ℝ → ℝ} (hdψ : ∀ j < k + 1, ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ
      (semiDiscreteCascadeInvPos (L₀.laplaceSeriesPos (j + 1)) (k + 1 - (j + 1)) ψ_r n) x) :
    ∀ j < k, ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ
      (semiDiscreteCascadeInvPos (L₀.laplaceSeriesPos (j + 1)) (k - (j + 1))
        ((L₀.laplaceSeriesPos k).forwardDarbouxInvOp ψ_r) n) x := fun i hi n x ↦ by
  have heq : semiDiscreteCascadeInvPos (L₀.laplaceSeriesPos (i + 1)) (k - (i + 1))
      ((L₀.laplaceSeriesPos k).forwardDarbouxInvOp ψ_r) =
      semiDiscreteCascadeInvPos (L₀.laplaceSeriesPos (i + 1)) (k + 1 - (i + 1)) ψ_r := by
    rw [show k + 1 - (i + 1) = (k - (i + 1)) + 1 by omega, semiDiscreteCascadeInvPos_succ,
      L₀.laplaceSeriesPos_add, show i + 1 + (k - (i + 1)) = k by omega]
  rw [heq]; exact hdψ i (Nat.lt_succ_of_lt hi) n x

private theorem semiDiscreteCascadeInvNeg_hd {L₀ : SemiDiscreteHyperbolicOp} {k : ℕ}
    {ψ_s : ℤ → ℝ → ℝ} (hdinv : ∀ j < k + 1, ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ
      (semiDiscreteCascadeInvNeg (L₀.laplaceSeriesNeg j) (k + 1 - j) ψ_s n) x) :
    ∀ j < k, ∀ (n : ℤ) (x : ℝ), DifferentiableAt ℝ
      (semiDiscreteCascadeInvNeg (L₀.laplaceSeriesNeg j) (k - j)
        ((L₀.laplaceSeriesNeg k).backwardDarbouxInvOp ψ_s) n) x := fun i hi n x ↦ by
  have heq : semiDiscreteCascadeInvNeg (L₀.laplaceSeriesNeg i) (k - i)
      ((L₀.laplaceSeriesNeg k).backwardDarbouxInvOp ψ_s) =
      semiDiscreteCascadeInvNeg (L₀.laplaceSeriesNeg i) (k + 1 - i) ψ_s := by
    rw [show k + 1 - i = (k - i) + 1 by omega, semiDiscreteCascadeInvNeg_succ,
      L₀.laplaceSeriesNeg_add, show i + (k - i) = k by omega]
  rw [heq]; exact hdinv i (Nat.lt_succ_of_lt hi) n x

/-- Solution-mapping theorem for `semiDiscreteCascadePos`: maps $\ker\mathcal{L}_0$ into
$\ker\mathcal{L}_r$. -/
theorem SemiDiscreteHyperbolicOp.IsSolution.semiDiscreteCascadePos
    {L₀ : SemiDiscreteHyperbolicOp} {r : ℕ} {ψ : ℤ → ℝ → ℝ} (hψ : L₀.IsSolution ψ)
    (hh : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).a n x * (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hda : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).a n) x)
    (hdh : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).hTilde n) x)
    (hdψ : ∀ j < r, ∀ n x, DifferentiableAt ℝ (semiDiscreteCascadePos L₀ j ψ n) x)
    (hdD : ∀ j < r, ∀ n x, DifferentiableAt ℝ (semiDiscreteCascadePos L₀ (j + 1) ψ n) x) :
    (L₀.laplaceSeriesPos r).IsSolution (semiDiscreteCascadePos L₀ r ψ) := by
  induction r with
  | zero => exact hψ
  | succ j ih =>
    refine (ih (fun i hi ↦ hh i (by omega)) (fun i hi ↦ hda i (by omega))
      (fun i hi ↦ hdh i (by omega)) (fun i hi ↦ hdψ i (by omega))
      (fun i hi ↦ hdD i (by omega))).forwardDarbouxOp (fun n x ↦ ?_) (hda j (by omega))
      (hdh j (by omega)) (hdψ j (by omega)) (hdD j (by omega))
    exact (L₀.laplaceSeriesPos j).hTilde_eq_mul_hInv
      (left_ne_zero_of_mul (hh j (by omega) n x)) ▸ hh j (by omega) n x
/-- Left-inverse theorem: `semiDiscreteCascadeInvPos L₀ r (semiDiscreteCascadePos L₀ r ψ) = ψ`
on $\ker\mathcal{L}_0$. -/
theorem semiDiscreteCascadeInvPos_semiDiscreteCascadePos
    {L₀ : SemiDiscreteHyperbolicOp} {r : ℕ} {ψ : ℤ → ℝ → ℝ} (hψ : L₀.IsSolution ψ)
    (hh : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).a n x * (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hda : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).a n) x)
    (hdh : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).hTilde n) x)
    (hdψ : ∀ j < r, ∀ n x, DifferentiableAt ℝ (semiDiscreteCascadePos L₀ j ψ n) x)
    (hdD : ∀ j < r, ∀ n x, DifferentiableAt ℝ (semiDiscreteCascadePos L₀ (j + 1) ψ n) x) :
    semiDiscreteCascadeInvPos L₀ r (semiDiscreteCascadePos L₀ r ψ) = ψ := by
  induction r with
  | zero => rfl
  | succ j ih =>
    rw [semiDiscreteCascadeInvPos_succ, semiDiscreteCascadePos_succ]
    have hsol := hψ.semiDiscreteCascadePos (fun i hi ↦ hh i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hda i (by omega)) (fun i hi ↦ hdh i (by omega))
      (fun i hi ↦ hdψ i (by omega)) (fun i hi ↦ hdD i (by omega))
    have hinv : (L₀.laplaceSeriesPos j).forwardDarbouxInvOp
        ((L₀.laplaceSeriesPos j).forwardDarbouxOp (semiDiscreteCascadePos L₀ j ψ)) =
        semiDiscreteCascadePos L₀ j ψ :=
      funext₂ fun n x ↦ (L₀.laplaceSeriesPos j).forwardDarbouxInvOp_forwardDarbouxOp _
        n x (hsol n x) (hh j (by omega) n x)
    rw [hinv]; exact ih (fun i hi ↦ hh i (by omega)) (fun i hi ↦ hda i (by omega))
      (fun i hi ↦ hdh i (by omega)) (fun i hi ↦ hdψ i (by omega)) (fun i hi ↦ hdD i (by omega))
/-- Solution-mapping theorem for `semiDiscreteCascadeInvPos`: maps $\ker\mathcal{L}_r$ into
$\ker\mathcal{L}_0$. -/
theorem SemiDiscreteHyperbolicOp.IsSolution.semiDiscreteCascadeInvPos
    {L₀ : SemiDiscreteHyperbolicOp} {r : ℕ} {ψ_r : ℤ → ℝ → ℝ}
    (hψ : (L₀.laplaceSeriesPos r).IsSolution ψ_r)
    (hh : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).a n x * (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hda : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).a n) x)
    (hdh : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).hTilde n) x)
    (hdψ : ∀ j < r, ∀ n x, DifferentiableAt ℝ
      (semiDiscreteCascadeInvPos (L₀.laplaceSeriesPos (j + 1)) (r - (j + 1)) ψ_r n) x) :
    L₀.IsSolution (semiDiscreteCascadeInvPos L₀ r ψ_r) := by
  induction r generalizing ψ_r with
  | zero => exact hψ
  | succ k ih =>
    have hd_r : ∀ n x, DifferentiableAt ℝ (ψ_r n) x := fun n x ↦ by
      simpa using hdψ k (by omega) n x
    have hsol_k := SemiDiscreteHyperbolicOp.IsSolution.forwardDarbouxInvOp hψ
      (hh k (by omega)) (hda k (by omega)) (hdh k (by omega)) hd_r
    exact ih hsol_k (fun i hi ↦ hh i (by omega)) (fun i hi ↦ hda i (by omega))
      (fun i hi ↦ hdh i (by omega)) (semiDiscreteCascadeInvPos_hd hdψ)
/-- Right-inverse theorem: `semiDiscreteCascadePos L₀ r (semiDiscreteCascadeInvPos L₀ r ψ_r) = ψ_r`
on $\ker\mathcal{L}_r$. -/
theorem semiDiscreteCascadePos_semiDiscreteCascadeInvPos
    {L₀ : SemiDiscreteHyperbolicOp} {r : ℕ} {ψ_r : ℤ → ℝ → ℝ}
    (hψ : (L₀.laplaceSeriesPos r).IsSolution ψ_r)
    (hh : ∀ j < r, ∀ n x, (L₀.laplaceSeriesPos j).a n x * (L₀.laplaceSeriesPos j).hInv n x ≠ 0)
    (hda : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).a n) x)
    (hdh : ∀ j < r, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesPos j).hTilde n) x)
    (hdψ : ∀ j < r, ∀ n x, DifferentiableAt ℝ
      (semiDiscreteCascadeInvPos (L₀.laplaceSeriesPos (j + 1)) (r - (j + 1)) ψ_r n) x) :
    semiDiscreteCascadePos L₀ r (semiDiscreteCascadeInvPos L₀ r ψ_r) = ψ_r := by
  induction r generalizing ψ_r with
  | zero => rfl
  | succ k ih =>
    have hd_r : ∀ n x, DifferentiableAt ℝ (ψ_r n) x := fun n x ↦ by
      simpa using hdψ k (by omega) n x
    have hsol_k := SemiDiscreteHyperbolicOp.IsSolution.forwardDarbouxInvOp hψ
      (hh k (by omega)) (hda k (by omega)) (hdh k (by omega)) hd_r
    rw [semiDiscreteCascadeInvPos_succ, semiDiscreteCascadePos_succ,
      ih hsol_k (fun i hi ↦ hh i (by omega)) (fun i hi ↦ hda i (by omega))
        (fun i hi ↦ hdh i (by omega)) (semiDiscreteCascadeInvPos_hd hdψ)]
    ext n x; exact (L₀.laplaceSeriesPos k).forwardDarbouxOp_forwardDarbouxInvOp ψ_r n x
      (hh k (by omega) n x) (hda k (by omega) n x) (hdh k (by omega) n x)
      (hd_r (n + 1) x) (hd_r n x) (hψ n x)
private theorem differentiableAt_semiDiscreteCascadeNeg
    {L₀ : SemiDiscreteHyperbolicOp} {j : ℕ} {ψ : ℤ → ℝ → ℝ}
    (hda : ∀ i < j, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesNeg i).a n) x)
    (hdψ : ∀ n x, DifferentiableAt ℝ (ψ n) x) (n : ℤ) (x : ℝ) :
    DifferentiableAt ℝ (semiDiscreteCascadeNeg L₀ j ψ n) x := by
  induction j generalizing n with
  | zero => exact hdψ n x
  | succ i ih =>
    exact (ih (fun l hl ↦ hda l (by omega)) (n + 1)).add
      ((hda i (by omega) n x).mul (ih (fun l hl ↦ hda l (by omega)) n))
/-- Solution-mapping theorem for `semiDiscreteCascadeNeg`: maps $\ker\mathcal{L}_0$ into
$\ker\mathcal{L}_{-s}$. -/
theorem SemiDiscreteHyperbolicOp.IsSolution.semiDiscreteCascadeNeg
    {L₀ : SemiDiscreteHyperbolicOp} {s : ℕ} {ψ : ℤ → ℝ → ℝ} (hψ : L₀.IsSolution ψ)
    (hk : ∀ j < s, ∀ n x, (L₀.laplaceSeriesNeg j).a n x * (L₀.laplaceSeriesNeg j).kInv n x ≠ 0)
    (hda : ∀ j < s, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesNeg j).a n) x)
    (hdψ : ∀ n x, DifferentiableAt ℝ (ψ n) x) :
    (L₀.laplaceSeriesNeg s).IsSolution (semiDiscreteCascadeNeg L₀ s ψ) := by
  induction s with
  | zero => exact hψ
  | succ j ih =>
    refine (ih (fun i hi ↦ hk i (by omega)) (fun i hi ↦ hda i (by omega))).backwardDarbouxOp
      (fun n x ↦ ?_) (hda j (by omega))
      (differentiableAt_semiDiscreteCascadeNeg (fun i hi ↦ hda i (by omega)) hdψ)
    exact (L₀.laplaceSeriesNeg j).kTilde_eq_mul_kInv
      (left_ne_zero_of_mul (hk j (by omega) n x)) ▸ hk j (by omega) n x
/-- Left-inverse theorem: `semiDiscreteCascadeInvNeg L₀ s (semiDiscreteCascadeNeg L₀ s ψ) = ψ`
on $\ker\mathcal{L}_0$. -/
theorem semiDiscreteCascadeInvNeg_semiDiscreteCascadeNeg
    {L₀ : SemiDiscreteHyperbolicOp} {s : ℕ} {ψ : ℤ → ℝ → ℝ} (hψ : L₀.IsSolution ψ)
    (hk : ∀ j < s, ∀ n x, (L₀.laplaceSeriesNeg j).a n x * (L₀.laplaceSeriesNeg j).kInv n x ≠ 0)
    (hda : ∀ j < s, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesNeg j).a n) x)
    (hdψ : ∀ n x, DifferentiableAt ℝ (ψ n) x) :
    semiDiscreteCascadeInvNeg L₀ s (semiDiscreteCascadeNeg L₀ s ψ) = ψ := by
  induction s with
  | zero => rfl
  | succ j ih =>
    rw [semiDiscreteCascadeInvNeg_succ, semiDiscreteCascadeNeg_succ]
    have hsol := hψ.semiDiscreteCascadeNeg (fun i hi ↦ hk i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hda i (by omega)) hdψ
    have hd_j := differentiableAt_semiDiscreteCascadeNeg (fun i hi ↦ hda i (Nat.lt_succ_of_lt hi))
      hdψ
    have hinv : (L₀.laplaceSeriesNeg j).backwardDarbouxInvOp
        ((L₀.laplaceSeriesNeg j).backwardDarbouxOp (semiDiscreteCascadeNeg L₀ j ψ)) =
        semiDiscreteCascadeNeg L₀ j ψ :=
      funext₂ fun n x ↦ (L₀.laplaceSeriesNeg j).backwardDarbouxInvOp_backwardDarbouxOp
        _ n x (hsol n x) (hk j (by omega) n x) (hd_j (n + 1) x) (hda j (by omega) n x) (hd_j n x)
    rw [hinv]; exact ih (fun i hi ↦ hk i (by omega)) (fun i hi ↦ hda i (by omega))
/-- Solution-mapping theorem for `semiDiscreteCascadeInvNeg`: maps $\ker\mathcal{L}_{-s}$ into
$\ker\mathcal{L}_0$. -/
theorem SemiDiscreteHyperbolicOp.IsSolution.semiDiscreteCascadeInvNeg
    {L₀ : SemiDiscreteHyperbolicOp} {s : ℕ} {ψ_s : ℤ → ℝ → ℝ}
    (hψ : (L₀.laplaceSeriesNeg s).IsSolution ψ_s)
    (hk : ∀ j < s, ∀ n x, (L₀.laplaceSeriesNeg j).a n x * (L₀.laplaceSeriesNeg j).kInv n x ≠ 0)
    (hda : ∀ j < s, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesNeg j).a n) x)
    (hdinv : ∀ j < s, ∀ n x, DifferentiableAt ℝ
      (semiDiscreteCascadeInvNeg (L₀.laplaceSeriesNeg j) (s - j) ψ_s n) x) :
    L₀.IsSolution (semiDiscreteCascadeInvNeg L₀ s ψ_s) := by
  induction s generalizing ψ_s with
  | zero => exact hψ
  | succ k ih =>
    have hd_k : ∀ n x,
        DifferentiableAt ℝ ((L₀.laplaceSeriesNeg k).backwardDarbouxInvOp ψ_s n) x := fun n x ↦ by
      simpa [show k + 1 - k = 1 by omega] using hdinv k (by omega) n x
    have hsol_k := SemiDiscreteHyperbolicOp.IsSolution.backwardDarbouxInvOp hψ
      (hk k (by omega)) (hda k (by omega)) hd_k
    exact ih hsol_k (fun i hi ↦ hk i (by omega)) (fun i hi ↦ hda i (by omega))
      (semiDiscreteCascadeInvNeg_hd hdinv)
/-- Right-inverse theorem:
`semiDiscreteCascadeNeg L₀ s (semiDiscreteCascadeInvNeg L₀ s ψ_s) = ψ_s` on
$\ker\mathcal{L}_{-s}$. -/
theorem semiDiscreteCascadeNeg_semiDiscreteCascadeInvNeg
    {L₀ : SemiDiscreteHyperbolicOp} {s : ℕ} {ψ_s : ℤ → ℝ → ℝ}
    (hψ : (L₀.laplaceSeriesNeg s).IsSolution ψ_s)
    (hk : ∀ j < s, ∀ n x, (L₀.laplaceSeriesNeg j).a n x * (L₀.laplaceSeriesNeg j).kInv n x ≠ 0)
    (hda : ∀ j < s, ∀ n x, DifferentiableAt ℝ ((L₀.laplaceSeriesNeg j).a n) x)
    (hdinv : ∀ j < s, ∀ n x, DifferentiableAt ℝ
      (semiDiscreteCascadeInvNeg (L₀.laplaceSeriesNeg j) (s - j) ψ_s n) x) :
    semiDiscreteCascadeNeg L₀ s (semiDiscreteCascadeInvNeg L₀ s ψ_s) = ψ_s := by
  induction s generalizing ψ_s with
  | zero => rfl
  | succ k ih =>
    have hd_k : ∀ n x,
        DifferentiableAt ℝ ((L₀.laplaceSeriesNeg k).backwardDarbouxInvOp ψ_s n) x := fun n x ↦ by
      simpa [show k + 1 - k = 1 by omega] using hdinv k (by omega) n x
    have hsol_k := SemiDiscreteHyperbolicOp.IsSolution.backwardDarbouxInvOp hψ
      (hk k (by omega)) (hda k (by omega)) hd_k
    rw [semiDiscreteCascadeInvNeg_succ, semiDiscreteCascadeNeg_succ,
      ih hsol_k (fun i hi ↦ hk i (by omega)) (fun i hi ↦ hda i (by omega))
        (semiDiscreteCascadeInvNeg_hd hdinv)]
    ext n x; exact (L₀.laplaceSeriesNeg k).backwardDarbouxOp_backwardDarbouxInvOp ψ_s n x
      (hk k (by omega) n x) (hk k (by omega) (n + 1) x) (hψ n x)

end Papers.arxiv_2506_18603
