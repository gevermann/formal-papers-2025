module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import PaperLib.Dynamics.Semigroup.Koopman

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Mori--Zwanzig Projection Formalism and Orthogonal Dynamics for Reduced-Order ODE Systems

Formalization of Section 3 of Qadeer, Stinis, and Wan,
*"Stabilizing PDE--ML coupled systems"* (`arXiv:2506.19274`, dated `2025-10-23`):
1. **Liouville operator and Zwanzig projections**: `liouvilleOp` on
   $(\mathrm{Fin}\,n \to \mathbb{R}) \times (\mathrm{Fin}\,m \to \mathbb{R})$ with linearity,
   Leibniz rule, partial expansion `liouvilleOp_eq_sum_partial`, resolved specialization
   `liouvilleOp_comp_fst`, and projection APIs for `zwanzigCheck`, `zwanzigP`, `zwanzigQ`,
   `resCoord`, `markovField`, and `orthoField`.
2. **Smooth ODE flows and Koopman commutativity**: `IsSmoothODEFlow`, `IsSmoothODEFlow.isSemiflow`,
   `IsSmoothODEFlow.hasDerivAt_koopmanOp`, `IsSmoothODEFlow.fderiv_flow_apply_eq`, and
   `IsSmoothODEFlow.liouvilleOp_koopmanOp_comm` ($e^{t\mathcal{L}}\mathcal{L} =
   \mathcal{L} e^{t\mathcal{L}}$).
3. **Orthogonal dynamics PDE and Mori--Zwanzig identities**: `IsOrthogonalDynamicsSol`,
   `dyson_identity`, `mori_zwanzig_operator_identity`, `mori_zwanzig_identity`,
   `IsOrthogonalDynamicsSol.eq_zero_on_resolved`, `projected_mori_zwanzig_identity`, and
   `zwanzigP_liouvilleOp_orthogonal_eq`.
4. **Two-dimensional nonlinear benchmark**: `nlExampleField` and closed-form `\eqref{NLExf}`
   identities.
5. **Orthogonal dynamics PDE vs. finite-dimensional ODE `\eqref{ODEqns}`**: Agreement on
   $x = (\widehat{x}, 0)$ and for continuous linear vector fields
   `linear_orthoField_flow_isOrthogonalDynamicsSol`, plus nonlinear counterexamples on
   `nlExampleField` and `bilinearCounterexampleField`.

## Main declarations

- `liouvilleOp`, `liouvilleOp_eq_sum_partial`,
  `liouvilleOp_comp_fst`, `zwanzigCheck`,
  `zwanzigP`, `zwanzigQ`, `resCoord`,
  `markovField`, `orthoField`.
- `IsSmoothODEFlow`, `IsSmoothODEFlow.isSemiflow`,
  `IsSmoothODEFlow.hasDerivAt_koopmanOp`,
  `IsSmoothODEFlow.fderiv_flow_apply_eq`,
  `IsSmoothODEFlow.liouvilleOp_koopmanOp_comm`.
- `IsOrthogonalDynamicsSol`, `dyson_identity`,
  `mori_zwanzig_operator_identity`, `mori_zwanzig_identity`,
  `IsOrthogonalDynamicsSol.eq_zero_on_resolved`,
  `projected_mori_zwanzig_identity`,
  `zwanzigP_liouvilleOp_orthogonal_eq`.
- `nlExampleField`, `nlExample_initial_noise`,
  `nlExample_liouvilleOp_initial_noise`,
  `nlExample_koopmanOp_liouvilleOp_initial_noise`.
- `linear_orthoField_flow_isOrthogonalDynamicsSol`,
  `nlExample_generator_discrepancy_ne`,
  `bilinearCounterexampleField`,
  `bilinear_mori_zwanzig_fails_for_orthoFlow`.

## Source correspondence

- `\label{SecMemoryLap}`, `\label{ODEsys}` (lines 199--208): `liouvilleOp`,
  `liouvilleOp_eq_sum_partial`, `liouvilleOp_comp_fst`, `zwanzigCheck`, `zwanzigP`, `zwanzigQ`,
  `resCoord`, `markovField`, `orthoField`, `IsSmoothODEFlow`.
- `\label{MZId}` (line 211) and commutativity remark (line 291):
  `IsSmoothODEFlow.hasDerivAt_koopmanOp`, `IsSmoothODEFlow.liouvilleOp_koopmanOp_comm`,
  `mori_zwanzig_operator_identity`.
- `\label{ODEqns}`, `\label{MZform1}` (lines 215--223): `IsOrthogonalDynamicsSol`,
  `mori_zwanzig_identity`, `linear_orthoField_flow_isOrthogonalDynamicsSol`,
  `nlExample_generator_discrepancy_ne`, `bilinear_mori_zwanzig_fails_for_orthoFlow`.
- `\label{MZform2}` (lines 225--232): `orthoField_zero_right`,
  `hasDerivAt_const_resolved_orthoField`, `IsOrthogonalDynamicsSol.eq_zero_on_resolved`,
  `projected_mori_zwanzig_identity`.
- `\label{DysonId}`, `\label{PLeta}` (lines 259--273): `dyson_identity`,
  `liouvilleOp_orthogonal_eq`, `zwanzigP_liouvilleOp_orthogonal_eq`.
- `\label{NLexample}`, `\label{NLExf}` (lines 306--316): `nlExampleField`,
  `nlExample_initial_noise`, `nlExample_liouvilleOp_initial_noise`,
  `nlExample_koopmanOp_liouvilleOp_initial_noise`.

## Formalization Notes

- **Statement discrepancy in `\eqref{ODEqns}` and `\eqref{MZform1}` (`arXiv:2506.19274`,
  dated `2025-10-23`, Section 3, lines 214--223)**: Defining $\boldsymbol{\eta}(t; x)$ by the
  finite-dimensional ODE $\eta'_l(t) = \overline{R}_l(\boldsymbol{\eta})$, $\boldsymbol{\eta}(0) =
  x$, evolves observables under $\sum_j \overline{R}_j(x) \partial_{x_j}$, whereas $Q \mathcal{L}$
  applies $\mathcal{L}$ before projecting via $Q = I - P$. The identification
  $e^{s Q \mathcal{L}} Q \mathcal{L} x_k = \overline{R}_k(\boldsymbol{\eta}(s; x))$ holds on
  $x = (\widehat{x}, 0)$
  (`hasDerivAt_const_resolved_orthoField`, `orthoField_const_resolved_eq_zero`) and globally for
  continuous linear vector fields (`linear_orthoField_flow_isOrthogonalDynamicsSol`), so
  `\eqref{MZform2}` and `\eqref{DysonId}`--`\eqref{PLeta}` hold verbatim for solutions of
  `IsOrthogonalDynamicsSol`. For nonlinear vector fields they diverge: on `nlExampleField`
  (`\eqref{NLexample}`), their $t = 0$ derivatives at $x = (1, 1)$ differ by $-8$
  (`nlExample_generator_discrepancy_eq`, `nlExample_generator_discrepancy_ne`), and on
  `bilinearCounterexampleField`, substituting `bilinearOrthoFlow` into `\eqref{MZform1}` at
  $t = 1$, $x = (1, 1)$ yields $e^2 + e \ne 2 e^2$ (`bilinear_mori_zwanzig_fails_for_orthoFlow`),
  while `bilinearOrthogonalSol` satisfies `\eqref{MZform1}` identically (`mori_zwanzig_identity`).
-/

public section

namespace Papers.arxiv_2506_19274

/-! ### 1. Liouville operator, Zwanzig projections, and resolved coordinates -/

section LiouvilleOperator
variable {n m : ℕ} (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))

/-- The Liouville differential operator $(\mathcal{L} g)(x) = Dg(x)(R(x))$. -/
noncomputable def liouvilleOp (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ := fderiv ℝ g x (R x)
lemma liouvilleOp_def (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    liouvilleOp R g = fun x ↦ fderiv ℝ g x (R x) := by rfl
@[simp, grind =] lemma liouvilleOp_apply (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : liouvilleOp R g x = fderiv ℝ g x (R x) := by rfl
/-- Constant observables lie in the kernel of the Liouville operator. -/
theorem liouvilleOp_const (c : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    liouvilleOp R (fun _ ↦ c) x = 0 := by simp [liouvilleOp_apply]

/-- Additivity of the Liouville operator on observables differentiable at $x$. -/
theorem liouvilleOp_add {f g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    liouvilleOp R (fun y ↦ f y + g y) x = liouvilleOp R f x + liouvilleOp R g x := by
  rw [liouvilleOp_apply, liouvilleOp_apply, liouvilleOp_apply]
  change fderiv ℝ (f + g) x (R x) = _; rw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]; rfl

/-- Subtraction rule for the Liouville operator on observables differentiable at $x$. -/
theorem liouvilleOp_sub {f g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    liouvilleOp R (fun y ↦ f y - g y) x = liouvilleOp R f x - liouvilleOp R g x := by
  rw [liouvilleOp_apply, liouvilleOp_apply, liouvilleOp_apply]
  change fderiv ℝ (f - g) x (R x) = _; rw [(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv]; rfl

/-- Scalar homogeneity of the Liouville operator on an observable differentiable at $x$. -/
theorem liouvilleOp_const_mul (c : ℝ) {g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hg : DifferentiableAt ℝ g x) :
    liouvilleOp R (fun y ↦ c * g y) x = c * liouvilleOp R g x := by
  rw [liouvilleOp_apply, liouvilleOp_apply, (hg.hasFDerivAt.const_mul c).fderiv]; rfl

/-- Leibniz product rule for the Liouville operator on observables differentiable at $x$. -/
theorem liouvilleOp_mul {f g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin m → ℝ)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    liouvilleOp R (fun y ↦ f y * g y) x = g x * liouvilleOp R f x + f x * liouvilleOp R g x := by
  rw [liouvilleOp_apply, liouvilleOp_apply, liouvilleOp_apply]
  change fderiv ℝ (f * g) x (R x) = _; rw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  change f x * fderiv ℝ g x (R x) + g x * fderiv ℝ f x (R x) = _; ring

private lemma vec_eq_sum_single {k : ℕ} (v : Fin k → ℝ) :
    v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate partial-derivative expansion
$(\mathcal{L} g)(x) = \sum_i \widehat{R}_i(x)\,\partial_{\widehat{x}_i} g(x) +
\sum_j \widetilde{R}_j(x)\,\partial_{\widetilde{x}_j} g(x)$ for $g$ differentiable at $x$. -/
theorem liouvilleOp_eq_sum_partial {g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    {x : (Fin n → ℝ) × (Fin m → ℝ)} (hg : DifferentiableAt ℝ g x) :
    liouvilleOp R g x =
      (∑ i : Fin n, (R x).1 i * deriv (fun s ↦ g (Function.update x.1 i s, x.2)) (x.1 i)) +
        ∑ j : Fin m, (R x).2 j * deriv (fun s ↦ g (x.1, Function.update x.2 j s)) (x.2 j) := by
  have hfst : ∀ i : Fin n, deriv (fun s ↦ g (Function.update x.1 i s, x.2)) (x.1 i) =
      fderiv ℝ g x (Pi.single i 1, 0) := fun i ↦ by
    have hg' : HasFDerivAt g (fderiv ℝ g x) (Function.update x.1 i (x.1 i), x.2) := by
      rw [Function.update_eq_self]; exact hg.hasFDerivAt
    exact (hg'.comp_hasDerivAt (x.1 i)
      (HasDerivAt.prodMk (hasDerivAt_update x.1 i (x.1 i)) (hasDerivAt_const (x.1 i) x.2))).deriv
  have hsnd : ∀ j : Fin m, deriv (fun s ↦ g (x.1, Function.update x.2 j s)) (x.2 j) =
      fderiv ℝ g x (0, Pi.single j 1) := fun j ↦ by
    have hg' : HasFDerivAt g (fderiv ℝ g x) (x.1, Function.update x.2 j (x.2 j)) := by
      rw [Function.update_eq_self]; exact hg.hasFDerivAt
    exact (hg'.comp_hasDerivAt (x.2 j)
      (HasDerivAt.prodMk (hasDerivAt_const (x.2 j) x.1) (hasDerivAt_update x.2 j (x.2 j)))).deriv
  let inlCLM := ContinuousLinearMap.inl ℝ (Fin n → ℝ) (Fin m → ℝ)
  let inrCLM := ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)
  have hRdecomp : R x = inlCLM (∑ i : Fin n, (R x).1 i • Pi.single i (1 : ℝ)) +
      inrCLM (∑ j : Fin m, (R x).2 j • Pi.single j (1 : ℝ)) := by
    rw [← vec_eq_sum_single (R x).1, ← vec_eq_sum_single (R x).2]; ext <;> simp [inlCLM, inrCLM]
  conv_lhs => rw [liouvilleOp_apply, hRdecomp, map_add, map_sum, map_sum, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, inlCLM, inrCLM, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, hfst, hsnd]

/-- Liouville action on an observable $x \mapsto h(\widehat{x})$ of resolved coordinates only. -/
theorem liouvilleOp_comp_fst {h : (Fin n → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin m → ℝ)}
    (hh : DifferentiableAt ℝ h x.1) :
    liouvilleOp R (fun y ↦ h y.1) x =
      ∑ i : Fin n, (R x).1 i * deriv (fun s ↦ h (Function.update x.1 i s)) (x.1 i) := by
  have hdiff : DifferentiableAt ℝ (fun y : (Fin n → ℝ) × (Fin m → ℝ) ↦ h y.1) x :=
    hh.comp x differentiableAt_fst
  rw [liouvilleOp_eq_sum_partial R hdiff]; simp [deriv_const]
end LiouvilleOperator

section ZwanzigProjections
variable {n m : ℕ}

/-- Reduced-space evaluation $\widecheck{g}(\widehat{x}) = g(\widehat{x}, 0)$. -/
def zwanzigCheck (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (xhat : Fin n → ℝ) : ℝ := g (xhat, 0)
lemma zwanzigCheck_def (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigCheck g = fun xhat ↦ g (xhat, 0) := by rfl
@[simp, grind =] lemma zwanzigCheck_apply (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (xhat : Fin n → ℝ) :
    zwanzigCheck g xhat = g (xhat, 0) := by rfl

/-- Zwanzig zero-unresolved projection $(P g)(\widehat{x}, \widetilde{x}) = g(\widehat{x}, 0)$. -/
def zwanzigP (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ := g (x.1, 0)
lemma zwanzigP_def (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigP g = fun x ↦ g (x.1, 0) := by rfl
@[simp, grind =] lemma zwanzigP_apply (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : zwanzigP g x = g (x.1, 0) := by rfl
lemma zwanzigP_eq_zwanzigCheck_fst (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : zwanzigP g x = zwanzigCheck g x.1 := by rfl

/-- Complementary Zwanzig projection $(Q g)(x) = g(x) - g(\widehat{x}, 0)$. -/
def zwanzigQ (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ :=
  g x - g (x.1, 0)
lemma zwanzigQ_def (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigQ g = fun x ↦ g x - g (x.1, 0) := by rfl
@[simp, grind =] lemma zwanzigQ_apply (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : zwanzigQ g x = g x - g (x.1, 0) := by rfl
lemma zwanzigQ_eq_sub_zwanzigP (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : zwanzigQ g x = g x - zwanzigP g x := by rfl

/-- Idempotence $P^2 = P$ of the Zwanzig projection. -/
theorem zwanzigP_idem (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigP (zwanzigP g) = zwanzigP g := by ext x; simp
/-- Idempotence $Q^2 = Q$ of the complementary Zwanzig projection. -/
theorem zwanzigQ_idem (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigQ (zwanzigQ g) = zwanzigQ g := by ext x; simp
/-- Partition of unity $P g + Q g = g$. -/
theorem zwanzigP_add_zwanzigQ (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigP g + zwanzigQ g = g := by ext x; simp
/-- Annihilation $P \circ Q = 0$ of complementary Zwanzig projections. -/
theorem zwanzigP_comp_zwanzigQ (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigP (zwanzigQ g) = 0 := by ext x; simp
/-- Annihilation $Q \circ P = 0$ of complementary Zwanzig projections. -/
theorem zwanzigQ_comp_zwanzigP (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    zwanzigQ (zwanzigP g) = 0 := by ext x; simp
/-- Every $Q$-projected observable vanishes on the resolved slice $(\widehat{x}, 0)$. -/
theorem zwanzigQ_zero_right (g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (xhat : Fin n → ℝ) :
    zwanzigQ g (xhat, 0) = 0 := by simp

/-- The $k$-th resolved coordinate observable $x \mapsto \widehat{x}_k$. -/
def resCoord (k : Fin n) (x : (Fin n → ℝ) × (Fin m → ℝ)) : ℝ := x.1 k
lemma resCoord_def (k : Fin n) : resCoord (m := m) k = fun x ↦ x.1 k := by rfl
@[simp, grind =] lemma resCoord_apply (k : Fin n) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    resCoord k x = x.1 k := by rfl
/-- Each resolved coordinate observable `resCoord k` is differentiable everywhere. -/
theorem differentiable_resCoord (k : Fin n) : Differentiable ℝ (resCoord (n := n) (m := m) k) :=
  ((ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))).differentiable

variable (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))

/-- Markovian resolved vector field $\widecheck{R}(\widehat{x}) = \widehat{R}(\widehat{x}, 0)$. -/
def markovField (xhat : Fin n → ℝ) : Fin n → ℝ := (R (xhat, 0)).1
lemma markovField_def : markovField R = fun xhat ↦ (R (xhat, 0)).1 := by rfl
@[simp, grind =] lemma markovField_apply (xhat : Fin n → ℝ) (k : Fin n) :
    markovField R xhat k = (R (xhat, 0)).1 k := by rfl

/-- Orthogonal vector field $\overline{R}(x) = R(x) - R(\widehat{x}, 0)$. -/
def orthoField (x : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) := R x - R (x.1, 0)
lemma orthoField_def : orthoField R = fun x ↦ R x - R (x.1, 0) := by rfl
@[simp, grind =] lemma orthoField_apply (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    orthoField R x = R x - R (x.1, 0) := by rfl
/-- The orthogonal vector field vanishes on $(\widehat{x}, 0)$. -/
theorem orthoField_zero_right (xhat : Fin n → ℝ) : orthoField R (xhat, 0) = 0 := by simp

/-- Applying `liouvilleOp R` to `resCoord k` recovers `(R x).1 k`. -/
theorem liouvilleOp_resCoord (k : Fin n) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    liouvilleOp R (resCoord k) x = (R x).1 k := by
  let projCLM : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ))
  rw [liouvilleOp_apply, show fderiv ℝ (resCoord (n := n) (m := m) k) x = projCLM from
    projCLM.hasFDerivAt.fderiv]; rfl

/-- Applying $P \mathcal{L}$ to `resCoord k` yields `markovField R x.1 k`. -/
theorem zwanzigP_liouvilleOp_resCoord (k : Fin n) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    zwanzigP (liouvilleOp R (resCoord k)) x = markovField R x.1 k := by
  rw [zwanzigP_apply, liouvilleOp_resCoord, markovField_apply]

/-- Applying $Q \mathcal{L}$ to `resCoord k` yields `(orthoField R x).1 k`. -/
theorem zwanzigQ_liouvilleOp_resCoord (k : Fin n) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    zwanzigQ (liouvilleOp R (resCoord k)) x = (orthoField R x).1 k := by
  rw [zwanzigQ_apply, liouvilleOp_resCoord, liouvilleOp_resCoord, orthoField_apply]; rfl
end ZwanzigProjections

/-! ### 2. Smooth ODE flows, Koopman evolution, and Liouville--Koopman commutativity -/

section SmoothFlows
variable {n m : ℕ}

/-- Global $C^1$ flow $\Phi$ of $\phi'(t) = R(\phi(t))$, $\phi(0) = x$, satisfying the group law
$\Phi_{s + t}(x) = \Phi_s(\Phi_t(x))$ for all $s, t \in \mathbb{R}$. -/
def IsSmoothODEFlow (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
    ContDiff ℝ 1 (Function.uncurry Φ) ∧ ∀ t x, HasDerivAt (fun τ ↦ Φ τ x) (R (Φ t x)) t
lemma isSmoothODEFlow_def (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)) :
    IsSmoothODEFlow R Φ = ((∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ContDiff ℝ 1 (Function.uncurry Φ) ∧
      ∀ t x, HasDerivAt (fun τ ↦ Φ τ x) (R (Φ t x)) t) := by rfl
@[simp, grind =] lemma isSmoothODEFlow_iff
    {R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)} :
    IsSmoothODEFlow R Φ ↔ (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ContDiff ℝ 1 (Function.uncurry Φ) ∧
      ∀ t x, HasDerivAt (fun τ ↦ Φ τ x) (R (Φ t x)) t := by rfl

variable {R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
  {Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}

lemma IsSmoothODEFlow.map_zero (hΦ : IsSmoothODEFlow R Φ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    Φ 0 x = x := hΦ.1 x
lemma IsSmoothODEFlow.map_add (hΦ : IsSmoothODEFlow R Φ) (s t : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : Φ (s + t) x = Φ s (Φ t x) := hΦ.2.1 s t x
lemma IsSmoothODEFlow.contDiff (hΦ : IsSmoothODEFlow R Φ) :
    ContDiff ℝ 1 (Function.uncurry Φ) := hΦ.2.2.1
lemma IsSmoothODEFlow.hasDerivAt (hΦ : IsSmoothODEFlow R Φ) (t : ℝ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : HasDerivAt (fun τ ↦ Φ τ x) (R (Φ t x)) t := hΦ.2.2.2 t x

/-- Every smooth ODE flow restricts to a nonnegative-time semiflow. -/
theorem IsSmoothODEFlow.isSemiflow (hΦ : IsSmoothODEFlow R Φ) : Dynamics.Semigroup.IsSemiflow Φ :=
  Dynamics.Semigroup.isSemiflow_iff.mpr ⟨hΦ.map_zero, fun _ _ _ _ x ↦ hΦ.map_add _ _ x⟩
/-- Each time-$t$ map $\Phi_t$ of a smooth ODE flow is differentiable on the full state space. -/
theorem IsSmoothODEFlow.differentiable_flow (hΦ : IsSmoothODEFlow R Φ) (t : ℝ) :
    Differentiable ℝ (Φ t) :=
  (hΦ.contDiff.differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)

lemma IsSmoothODEFlow.eq_fderiv_uncurry_zero (hΦ : IsSmoothODEFlow R Φ)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : R x = fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0) := by
  have hd₁ : HasDerivAt (fun τ ↦ Φ τ x) (R x) 0 := by
    have h0 := hΦ.hasDerivAt 0 x; rwa [hΦ.map_zero x] at h0
  have hd₂ := ((hΦ.contDiff.differentiable one_ne_zero) (0, x)).hasFDerivAt.comp_hasDerivAt 0
    (HasDerivAt.prodMk (hasDerivAt_id' (0 : ℝ)) (hasDerivAt_const (0 : ℝ) x))
  exact hd₁.unique hd₂

/-- The generator vector field $R$ of a $C^1$ ODE flow is continuous. -/
theorem IsSmoothODEFlow.continuous_field (hΦ : IsSmoothODEFlow R Φ) : Continuous R := by
  rw [funext hΦ.eq_fderiv_uncurry_zero]
  exact ((hΦ.contDiff.continuous_fderiv one_ne_zero).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const

/-- If `Function.uncurry Φ` is $C^2$, its generator vector field $R$ is $C^1$. -/
theorem IsSmoothODEFlow.contDiff_one_field (hΦ : IsSmoothODEFlow R Φ)
    (hΦ₂ : ContDiff ℝ 2 (Function.uncurry Φ)) : ContDiff ℝ 1 R := by
  rw [funext hΦ.eq_fderiv_uncurry_zero]
  exact (((contDiff_succ_iff_fderiv (n := 1)).mp hΦ₂).2.2.comp
    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

/-- **Forward Liouville evolution** $\frac{d}{dt}(e^{t\mathcal{L}} g)(x) =
(e^{t\mathcal{L}}\mathcal{L} g)(x)$ for differentiable $g$. -/
theorem IsSmoothODEFlow.hasDerivAt_koopmanOp (hΦ : IsSmoothODEFlow R Φ)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hg : Differentiable ℝ g)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    HasDerivAt (fun τ ↦ Dynamics.Semigroup.koopmanOp Φ τ g x)
      (Dynamics.Semigroup.koopmanOp Φ t (liouvilleOp R g) x) t :=
  (hg (Φ t x)).hasFDerivAt.comp_hasDerivAt t (hΦ.hasDerivAt t x)

/-- Infinitesimal generator bridge: `liouvilleOp R g` is the `HasKoopmanGenerator` image of $g$. -/
theorem IsSmoothODEFlow.hasKoopmanGenerator (hΦ : IsSmoothODEFlow R Φ)
    {g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hg : Differentiable ℝ g) :
    Dynamics.Semigroup.HasKoopmanGenerator Φ g (liouvilleOp R g) := by
  rw [Dynamics.Semigroup.hasKoopmanGenerator_iff]; intro x
  have hd := (hΦ.hasDerivAt_koopmanOp hg 0 x).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
  rwa [Dynamics.Semigroup.koopmanOp_apply, hΦ.map_zero x] at hd

/-- **Variational pushforward** $D(\Phi_t)(x)(R(x)) = R(\Phi_t(x))$. -/
theorem IsSmoothODEFlow.fderiv_flow_apply_eq (hΦ : IsSmoothODEFlow R Φ)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) : fderiv ℝ (Φ t) x (R x) = R (Φ t x) := by
  have hd₀ : HasDerivAt (fun ε ↦ Φ ε x) (R x) 0 := by
    have h0 := hΦ.hasDerivAt 0 x; rwa [hΦ.map_zero x] at h0
  have hbase_lhs : HasFDerivAt (Φ t) (fderiv ℝ (Φ t) x) (Φ 0 x) := by
    rw [hΦ.map_zero x]; exact (hΦ.differentiable_flow t x).hasFDerivAt
  have hbase_rhs : HasDerivAt (fun τ ↦ Φ τ x) (R (Φ t x)) (t + 0) := by
    rw [add_zero]; exact hΦ.hasDerivAt t x
  have hcomp := HasDerivAt.scomp (0 : ℝ) hbase_rhs ((hasDerivAt_id' (0 : ℝ)).const_add t)
  rw [one_smul] at hcomp
  exact (hbase_lhs.comp_hasDerivAt 0 hd₀).unique
    (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ (hΦ.map_add t ε x).symm))

/-- **Liouville--Koopman commutativity** ($\mathcal{L} e^{t\mathcal{L}} =
e^{t\mathcal{L}} \mathcal{L}$) for observables differentiable at $\Phi_t(x)$. -/
theorem IsSmoothODEFlow.liouvilleOp_koopmanOp_comm (hΦ : IsSmoothODEFlow R Φ)
    (t : ℝ) {g : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {x : (Fin n → ℝ) × (Fin m → ℝ)}
    (hg : DifferentiableAt ℝ g (Φ t x)) :
    liouvilleOp R (Dynamics.Semigroup.koopmanOp Φ t g) x =
      Dynamics.Semigroup.koopmanOp Φ t (liouvilleOp R g) x := by
  rw [liouvilleOp_apply, show Dynamics.Semigroup.koopmanOp Φ t g = g ∘ Φ t from
    funext fun y ↦ Dynamics.Semigroup.koopmanOp_apply Φ t g y,
    fderiv_comp x hg (hΦ.differentiable_flow t x), ContinuousLinearMap.comp_apply,
    hΦ.fderiv_flow_apply_eq t x, Dynamics.Semigroup.koopmanOp_apply, liouvilleOp_apply]
end SmoothFlows

/-! ### 3. Orthogonal dynamics PDE, Dyson's identity, and Mori--Zwanzig equations -/

section OrthogonalAndMoriZwanzig
variable {n m : ℕ}

/-- Classical $C^1$ solution $A(t, x)$ of $\partial_t A(t, x) = (Q \mathcal{L} A(t, \cdot))(x)$
with $A(0, x) = A_0(x)$. -/
def IsOrthogonalDynamicsSol (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (A : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (A₀ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry A) ∧ (∀ x, A 0 x = A₀ x) ∧
    ∀ t x, HasDerivAt (fun τ ↦ A τ x) (zwanzigQ (liouvilleOp R (A t)) x) t
lemma isOrthogonalDynamicsSol_def (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (A : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ) (A₀ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ) :
    IsOrthogonalDynamicsSol R A A₀ = (ContDiff ℝ 1 (Function.uncurry A) ∧ (∀ x, A 0 x = A₀ x) ∧
      ∀ t x, HasDerivAt (fun τ ↦ A τ x) (zwanzigQ (liouvilleOp R (A t)) x) t) := by rfl
@[simp, grind =] lemma isOrthogonalDynamicsSol_iff
    {R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {A : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {A₀ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ} :
    IsOrthogonalDynamicsSol R A A₀ ↔ ContDiff ℝ 1 (Function.uncurry A) ∧ (∀ x, A 0 x = A₀ x) ∧
      ∀ t x, HasDerivAt (fun τ ↦ A τ x) (zwanzigQ (liouvilleOp R (A t)) x) t := by rfl

variable {R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
  {Φ : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
  {A : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} {A₀ : (Fin n → ℝ) × (Fin m → ℝ) → ℝ}

lemma IsOrthogonalDynamicsSol.contDiff (hA : IsOrthogonalDynamicsSol R A A₀) :
    ContDiff ℝ 1 (Function.uncurry A) := hA.1
lemma IsOrthogonalDynamicsSol.init (hA : IsOrthogonalDynamicsSol R A A₀)
    (x : (Fin n → ℝ) × (Fin m → ℝ)) : A 0 x = A₀ x := hA.2.1 x
lemma IsOrthogonalDynamicsSol.hasDerivAt (hA : IsOrthogonalDynamicsSol R A A₀)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    HasDerivAt (fun τ ↦ A τ x) (zwanzigQ (liouvilleOp R (A t)) x) t := hA.2.2 t x
/-- Each time-$t$ slice $x \mapsto A(t, x)$ of an orthogonal dynamics solution is differentiable. -/
theorem IsOrthogonalDynamicsSol.differentiable_slice (hA : IsOrthogonalDynamicsSol R A A₀)
    (t : ℝ) : Differentiable ℝ (A t) :=
  (hA.contDiff.differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
/-- Initial data $A_0$ of a $C^1$ orthogonal dynamics solution is differentiable. -/
theorem IsOrthogonalDynamicsSol.differentiable_init (hA : IsOrthogonalDynamicsSol R A A₀) :
    Differentiable ℝ A₀ := by
  rw [funext fun x ↦ (hA.init x).symm]; exact hA.differentiable_slice 0

private lemma fderiv_uncurry_orthogonal_fst (hA : IsOrthogonalDynamicsSol R A A₀)
    (s : ℝ) (y : (Fin n → ℝ) × (Fin m → ℝ)) :
    fderiv ℝ (Function.uncurry A) (s, y) (1, 0) = zwanzigQ (liouvilleOp R (A s)) y := by
  have hd₁ := ((hA.contDiff.differentiable one_ne_zero) (s, y)).hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s y))
  exact hd₁.unique (hA.hasDerivAt s y)

private lemma fderiv_slice_eq_uncurry_inr (hA : IsOrthogonalDynamicsSol R A A₀)
    (s : ℝ) (y v : (Fin n → ℝ) × (Fin m → ℝ)) :
    fderiv ℝ (A s) y v = fderiv ℝ (Function.uncurry A) (s, y) (0, v) := by
  have hf := ((hA.contDiff.differentiable one_ne_zero) (s, y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right s y)
  change fderiv ℝ (Function.uncurry A ∘ fun z ↦ (s, z)) y v = _; rw [hf.fderiv]; rfl

/-- **Dyson's identity** (`\eqref{DysonId}`):
$A(t, x) = (e^{t\mathcal{L}} A_0)(x) - \int_0^t (e^{(t-s)\mathcal{L}} P\mathcal{L} A_s)(x)\,ds$. -/
theorem dyson_identity (hΦ : IsSmoothODEFlow R Φ) (hA : IsOrthogonalDynamicsSol R A A₀)
    (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    A t x = Dynamics.Semigroup.koopmanOp Φ t A₀ x -
      ∫ s in (0 : ℝ)..t,
        Dynamics.Semigroup.koopmanOp Φ (t - s) (zwanzigP (liouvilleOp R (A s))) x := by
  let g : ℝ → ℝ := fun s ↦
    Dynamics.Semigroup.koopmanOp Φ (t - s) (zwanzigP (liouvilleOp R (A s))) x
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ ↦ A τ (Φ (t - τ) x)) (-g s) s := fun s ↦ by
    let y := Φ (t - s) x
    have hsub : HasDerivAt (fun τ : ℝ ↦ t - τ) (-1) s := by
      have h := (hasDerivAt_const s t).sub (hasDerivAt_id' s); rwa [zero_sub] at h
    have hflow : HasDerivAt (fun τ : ℝ ↦ Φ (t - τ) x) (-R y) s := by
      have hc := HasDerivAt.scomp s (hΦ.hasDerivAt (t - s) x) hsub; rwa [neg_one_smul] at hc
    have hcomp := ((hA.contDiff.differentiable one_ne_zero) (s, y)).hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id' s) hflow)
    have hval : fderiv ℝ (Function.uncurry A) (s, y) (1, -R y) = -g s := by
      rw [show ((1 : ℝ), -R y) = (1, 0) - (0, R y) by ext <;> simp, map_sub,
        fderiv_uncurry_orthogonal_fst hA s y, ← fderiv_slice_eq_uncurry_inr hA s y (R y)]
      simp only [g, y, Dynamics.Semigroup.koopmanOp_apply, zwanzigQ_apply, zwanzigP_apply,
        liouvilleOp_apply]; ring
    rwa [hval] at hcomp
  have hg_cont : Continuous g := by
    rw [show g = fun s ↦ fderiv ℝ (Function.uncurry A) (s, ((Φ (t - s) x).1, 0))
        (0, R ((Φ (t - s) x).1, 0)) by
      ext s; simp only [g, Dynamics.Semigroup.koopmanOp_apply, zwanzigP_apply, liouvilleOp_apply,
        fderiv_slice_eq_uncurry_inr hA]]
    have hφ_cont : Continuous (fun s : ℝ ↦ ((Φ (t - s) x).1, (0 : Fin m → ℝ))) :=
      (((hΦ.contDiff.continuous.comp ((continuous_const.sub continuous_id).prodMk
        continuous_const)).fst).prodMk continuous_const)
    exact ((hA.contDiff.continuous_fderiv one_ne_zero).comp
      (continuous_id.prodMk hφ_cont)).clm_apply
        (continuous_const.prodMk (hΦ.continuous_field.comp hφ_cont))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hg_cont.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, sub_zero, hA.init (Φ t x), sub_self, hΦ.map_zero x,
    ← Dynamics.Semigroup.koopmanOp_apply Φ t A₀ x] at hint
  linarith

/-- **Operator Mori--Zwanzig identity** (`\eqref{MZId}`). -/
theorem mori_zwanzig_operator_identity {k : Fin n}
    {A_k : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hΦ : IsSmoothODEFlow R Φ)
    (hA : IsOrthogonalDynamicsSol R A_k (zwanzigQ (liouvilleOp R (resCoord k))))
    (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    deriv (fun τ ↦ (Φ τ x).1 k) t =
      Dynamics.Semigroup.koopmanOp Φ t (zwanzigP (liouvilleOp R (resCoord k))) x +
        (∫ s in (0 : ℝ)..t,
          Dynamics.Semigroup.koopmanOp Φ (t - s) (zwanzigP (liouvilleOp R (A_k s))) x) +
        A_k t x := by
  have hd : deriv (fun τ ↦ (Φ τ x).1 k) t =
      Dynamics.Semigroup.koopmanOp Φ t (liouvilleOp R (resCoord k)) x :=
    (hΦ.hasDerivAt_koopmanOp (differentiable_resCoord k) t x).deriv
  have hdyson := dyson_identity hΦ hA t x
  have hsplit : Dynamics.Semigroup.koopmanOp Φ t (liouvilleOp R (resCoord k)) x =
      Dynamics.Semigroup.koopmanOp Φ t (zwanzigP (liouvilleOp R (resCoord k))) x +
        Dynamics.Semigroup.koopmanOp Φ t (zwanzigQ (liouvilleOp R (resCoord k))) x := by
    simp [Dynamics.Semigroup.koopmanOp_apply]
  linarith

/-- **Mori--Zwanzig identity** (`\eqref{MZform1}` with orthogonal dynamics PDE solution $A_k$). -/
theorem mori_zwanzig_identity {k : Fin n}
    {A_k : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hΦ : IsSmoothODEFlow R Φ)
    (hA : IsOrthogonalDynamicsSol R A_k (zwanzigQ (liouvilleOp R (resCoord k))))
    (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    deriv (fun τ ↦ (Φ τ x).1 k) t =
      markovField R (Φ t x).1 k +
        (∫ s in (0 : ℝ)..t,
          Dynamics.Semigroup.koopmanOp Φ (t - s) (zwanzigP (liouvilleOp R (A_k s))) x) +
        A_k t x := by
  rw [mori_zwanzig_operator_identity hΦ hA t x, Dynamics.Semigroup.koopmanOp_apply,
    zwanzigP_liouvilleOp_resCoord]

/-- **Resolved-slice vanishing** of orthogonal dynamics solutions when $A_0(\widehat{x}, 0) = 0$. -/
theorem IsOrthogonalDynamicsSol.eq_zero_on_resolved (hA : IsOrthogonalDynamicsSol R A A₀)
    (hA₀ : ∀ xhat : Fin n → ℝ, A₀ (xhat, 0) = 0) (t : ℝ) (xhat : Fin n → ℝ) :
    A t (xhat, 0) = 0 := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun s ↦ A s (xhat, 0)) 0 τ := fun τ ↦ by
    have hτ := hA.hasDerivAt τ (xhat, 0); rwa [zwanzigQ_zero_right] at hτ
  rw [is_const_of_deriv_eq_zero (fun τ ↦ (hd τ).differentiableAt) (fun τ ↦ (hd τ).deriv) t 0,
    hA.init (xhat, 0), hA₀ xhat]

/-- Orthogonal noise for `resCoord k` vanishes identically on $(\widehat{x}, 0)$. -/
theorem orthogonal_resCoord_eq_zero_on_resolved {k : Fin n}
    {A_k : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ}
    (hA : IsOrthogonalDynamicsSol R A_k (zwanzigQ (liouvilleOp R (resCoord k))))
    (t : ℝ) (xhat : Fin n → ℝ) : A_k t (xhat, 0) = 0 :=
  hA.eq_zero_on_resolved (zwanzigQ_zero_right _) t xhat

/-- **Projected Mori--Zwanzig equation** (`\eqref{MZform2}`) on $x = (\widehat{x}, 0)$. -/
theorem projected_mori_zwanzig_identity {k : Fin n}
    {A_k : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → ℝ} (hΦ : IsSmoothODEFlow R Φ)
    (hA : IsOrthogonalDynamicsSol R A_k (zwanzigQ (liouvilleOp R (resCoord k))))
    (t : ℝ) (xhat : Fin n → ℝ) :
    deriv (fun τ ↦ (Φ τ (xhat, 0)).1 k) t =
      markovField R (Φ t (xhat, 0)).1 k +
        ∫ s in (0 : ℝ)..t,
          zwanzigP (Dynamics.Semigroup.koopmanOp Φ (t - s)
            (zwanzigP (liouvilleOp R (A_k s)))) (xhat, 0) := by
  rw [mori_zwanzig_identity hΦ hA t (xhat, 0), orthogonal_resCoord_eq_zero_on_resolved hA t xhat,
    add_zero]; rfl

/-- Under $C^2$ regularity of $\Phi$ and $A$, `liouvilleOp R` commutes past the Dyson integral. -/
theorem liouvilleOp_orthogonal_eq (hΦ : IsSmoothODEFlow R Φ)
    (hA : IsOrthogonalDynamicsSol R A A₀) (hΦ₂ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hA₂ : ContDiff ℝ 2 (Function.uncurry A)) (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    liouvilleOp R (A t) x =
      liouvilleOp R (Dynamics.Semigroup.koopmanOp Φ t A₀) x -
        ∫ s in (0 : ℝ)..t,
          liouvilleOp R (Dynamics.Semigroup.koopmanOp Φ (t - s)
            (zwanzigP (liouvilleOp R (A s)))) x := by
  let f : (Fin n → ℝ) × (Fin m → ℝ) → ℝ → ℝ := fun z s ↦
    Dynamics.Semigroup.koopmanOp Φ (t - s) (zwanzigP (liouvilleOp R (A s))) z
  have hf_contDiff : ContDiff ℝ 1 f.uncurry := by
    rw [show f.uncurry = fun p : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ ↦
        fderiv ℝ (Function.uncurry A) (p.2, ((Φ (t - p.2) p.1).1, 0))
          (0, R ((Φ (t - p.2) p.1).1, 0)) by
      ext ⟨z, s⟩; simp only [Function.uncurry, f, Dynamics.Semigroup.koopmanOp_apply,
        zwanzigP_apply, liouvilleOp_apply, fderiv_slice_eq_uncurry_inr hA]]
    have hφ₁ : ContDiff ℝ 1 (fun p : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ ↦
        ((Φ (t - p.2) p.1).1, (0 : Fin m → ℝ))) :=
      ((hΦ.contDiff.comp ((contDiff_const.sub contDiff_snd).prodMk contDiff_fst)).fst).prodMk
        contDiff_const
    exact ((((contDiff_succ_iff_fderiv (n := 1)).mp hA₂).2.2.comp
      (contDiff_snd.prodMk hφ₁)).clm_apply
        (contDiff_const.prodMk ((hΦ.contDiff_one_field hΦ₂).comp hφ₁)))
  have hfderiv_int : HasFDerivAt (fun z ↦ ∫ s in (0 : ℝ)..t, f z s)
      (∫ s in (0 : ℝ)..t, fderiv ℝ (fun z ↦ f z s) x) x :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem hf_contDiff.contDiffOn
  have hkoop_diff : DifferentiableAt ℝ (Dynamics.Semigroup.koopmanOp Φ t A₀) x := by
    rw [show Dynamics.Semigroup.koopmanOp Φ t A₀ = A₀ ∘ Φ t from
      funext fun z ↦ Dynamics.Semigroup.koopmanOp_apply Φ t A₀ z]
    exact (hA.differentiable_init (Φ t x)).comp x (hΦ.differentiable_flow t x)
  rw [funext fun z ↦ dyson_identity hΦ hA t z,
    liouvilleOp_sub R hkoop_diff hfderiv_int.differentiableAt]
  congr 1; rw [liouvilleOp_apply, hfderiv_int.fderiv]
  let inlX := ContinuousLinearMap.inl ℝ ((Fin n → ℝ) × (Fin m → ℝ)) ℝ
  have hslice_fderiv_cont : Continuous (fun s : ℝ ↦ fderiv ℝ (fun z ↦ f z s) x) := by
    rw [show (fun s : ℝ ↦ fderiv ℝ (fun z ↦ f z s) x) =
        fun s ↦ (fderiv ℝ f.uncurry (x, s)).comp inlX from
      funext fun s ↦ ContinuousLinearMap.ext fun v ↦ by
        have hfd := ((hf_contDiff.differentiable one_ne_zero) (x, s)).hasFDerivAt.comp x
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) x s)
        change fderiv ℝ (f.uncurry ∘ fun z ↦ (z, s)) x v = _; rw [hfd.fderiv]]
    exact (inlX.precomp ℝ).continuous.comp
      ((hf_contDiff.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  have eval_comm := (ContinuousLinearMap.apply ℝ ℝ (R x)).intervalIntegral_comp_comm
    (hslice_fderiv_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
  simp only [ContinuousLinearMap.apply_apply] at eval_comm
  simp only [liouvilleOp_apply]; exact eval_comm.symm

/-- **Projected operator identity `\eqref{PLeta}`** under $C^2$ regularity of $\Phi$ and $A$. -/
theorem zwanzigP_liouvilleOp_orthogonal_eq (hΦ : IsSmoothODEFlow R Φ)
    (hA : IsOrthogonalDynamicsSol R A A₀) (hΦ₂ : ContDiff ℝ 2 (Function.uncurry Φ))
    (hA₂ : ContDiff ℝ 2 (Function.uncurry A)) (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    zwanzigP (liouvilleOp R (A t)) x =
      zwanzigP (liouvilleOp R (Dynamics.Semigroup.koopmanOp Φ t A₀)) x -
        zwanzigP (fun y ↦ ∫ s in (0 : ℝ)..t,
          liouvilleOp R (Dynamics.Semigroup.koopmanOp Φ (t - s)
            (zwanzigP (liouvilleOp R (A s)))) y) x := by
  simp only [zwanzigP_apply]; exact liouvilleOp_orthogonal_eq hΦ hA hΦ₂ hA₂ t (x.1, 0)
end OrthogonalAndMoriZwanzig

/-! ### 4. Two-dimensional nonlinear benchmark (`\eqref{NLexample}`--`\eqref{NLExf}`) -/

section NonlinearBenchmark

private lemma differentiable_snd_zero :
    Differentiable ℝ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ y.2 0) :=
  ((ContinuousLinearMap.proj (0 : Fin 1)).comp
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).differentiable

private lemma liouvilleOp_snd_zero (R : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : liouvilleOp R (fun y ↦ y.2 0) x = (R x).2 0 := by
  let clm := (ContinuousLinearMap.proj (0 : Fin 1)).comp
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  rw [liouvilleOp_apply, show fderiv ℝ (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ y.2 0) x = clm from
    clm.hasFDerivAt.fderiv]; rfl

private lemma liouvilleOp_eight_mul_coords
    (R : (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ))
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    liouvilleOp R (fun y ↦ 8 * y.1 0 * y.2 0) x =
      8 * x.2 0 * (R x).1 0 + 8 * x.1 0 * (R x).2 0 := by
  have hfst : DifferentiableAt ℝ (resCoord (n := 1) (m := 1) 0) x := differentiable_resCoord 0 x
  rw [show (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ 8 * y.1 0 * y.2 0) =
    fun y ↦ (8 * resCoord 0 y) * y.2 0 from rfl,
    liouvilleOp_mul R (hfst.const_mul 8) (differentiable_snd_zero x),
    liouvilleOp_const_mul R 8 hfst, liouvilleOp_resCoord, liouvilleOp_snd_zero, resCoord_apply]
  ring

/-- Vector field $R(x_1, x_2) = (-x_1^2 + 8 x_1 x_2,\, \cos(x_1 + x_2))$ of `\eqref{NLexample}`. -/
noncomputable def nlExampleField (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ ↦ -(x.1 0) ^ 2 + 8 * x.1 0 * x.2 0, fun _ ↦ Real.cos (x.1 0 + x.2 0))
lemma nlExampleField_def : nlExampleField = fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
    (fun _ ↦ -(x.1 0) ^ 2 + 8 * x.1 0 * x.2 0, fun _ ↦ Real.cos (x.1 0 + x.2 0)) := by rfl
@[simp, grind =] lemma nlExampleField_fst_apply (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    (nlExampleField x).1 i = -(x.1 0) ^ 2 + 8 * x.1 0 * x.2 0 := by rfl
@[simp, grind =] lemma nlExampleField_snd_apply (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (j : Fin 1) :
    (nlExampleField x).2 j = Real.cos (x.1 0 + x.2 0) := by rfl

/-- Markovian drift $\widecheck{R}_1(x_1) = -x_1^2$ of `nlExampleField`. -/
theorem markovField_nlExampleField (xhat : Fin 1 → ℝ) :
    markovField nlExampleField xhat 0 = -(xhat 0) ^ 2 := by simp
/-- Initial orthogonal noise $A_1(0; x_1, x_2) = 8 x_1 x_2$ (`\eqref{NLExf}`, first line). -/
theorem nlExample_initial_noise (x₁ x₂ : ℝ) :
    zwanzigQ (liouvilleOp nlExampleField (resCoord 0)) (fun _ ↦ x₁, fun _ ↦ x₂) = 8 * x₁ * x₂ := by
  rw [zwanzigQ_liouvilleOp_resCoord]; simp

private lemma zwanzigQ_liouvilleOp_nlExample_eq :
    zwanzigQ (liouvilleOp nlExampleField (resCoord 0)) = fun y ↦ 8 * y.1 0 * y.2 0 := by
  ext y; rw [zwanzigQ_liouvilleOp_resCoord]; simp

/-- Exact Liouville action $\mathcal{L} A_1(0; x_1, x_2) =
8 x_1 (-x_1 x_2 + 8 x_2^2 + \cos(x_1 + x_2))$ (`\eqref{NLExf}`, second line). -/
theorem nlExample_liouvilleOp_initial_noise (x₁ x₂ : ℝ) :
    liouvilleOp nlExampleField (zwanzigQ (liouvilleOp nlExampleField (resCoord 0)))
        (fun _ ↦ x₁, fun _ ↦ x₂) =
      8 * x₁ * (-x₁ * x₂ + 8 * x₂ ^ 2 + Real.cos (x₁ + x₂)) := by
  rw [zwanzigQ_liouvilleOp_nlExample_eq, liouvilleOp_eight_mul_coords]
  simp only [nlExampleField_fst_apply, nlExampleField_snd_apply]; ring

/-- Koopman evolution $(e^{t\mathcal{L}} \mathcal{L} A_1(0))(x_1, x_2) =
8 \phi_1 (-\phi_1 \phi_2 + 8 \phi_2^2 + \cos(\phi_1 + \phi_2))$ (`\eqref{NLExf}`, third line). -/
theorem nlExample_koopmanOp_liouvilleOp_initial_noise
    (Φ : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) × (Fin 1 → ℝ)) (t x₁ x₂ : ℝ) :
    let φ := Φ t (fun _ ↦ x₁, fun _ ↦ x₂)
    Dynamics.Semigroup.koopmanOp Φ t
        (liouvilleOp nlExampleField (zwanzigQ (liouvilleOp nlExampleField (resCoord 0))))
        (fun _ ↦ x₁, fun _ ↦ x₂) =
      8 * φ.1 0 * (-φ.1 0 * φ.2 0 + 8 * (φ.2 0) ^ 2 + Real.cos (φ.1 0 + φ.2 0)) := by
  intro φ
  have hφ : φ = (fun _ ↦ φ.1 0, fun _ ↦ φ.2 0) := by ext i <;> rw [Subsingleton.elim i 0]
  rw [Dynamics.Semigroup.koopmanOp_apply]
  change liouvilleOp nlExampleField _ φ = _; conv_lhs => rw [hφ]
  exact nlExample_liouvilleOp_initial_noise (φ.1 0) (φ.2 0)
end NonlinearBenchmark

/-! ### 5. Orthogonal dynamics PDE vs. finite-dimensional ODE `\eqref{ODEqns}` -/

section OrthogonalErratumAnalysis

/-- **Positive regime (a):** On $x = (\widehat{x}, 0)$, $\eta(t) = (\widehat{x}, 0)$ solves
$\eta'(t) = \overline{R}(\eta(t))$. -/
theorem hasDerivAt_const_resolved_orthoField {n m : ℕ}
    (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)) (xhat : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (xhat, (0 : Fin m → ℝ)))
      (orthoField R ((fun _ : ℝ ↦ (xhat, (0 : Fin m → ℝ))) t)) t := by
  rw [orthoField_zero_right]; exact hasDerivAt_const t (xhat, (0 : Fin m → ℝ))

/-- Along $\eta(t) = (\widehat{x}, 0)$, $\overline{R}_k(\eta(t)) = 0$ identically. -/
theorem orthoField_const_resolved_eq_zero {n m : ℕ}
    (R : (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ))
    (xhat : Fin n → ℝ) (t : ℝ) (k : Fin n) :
    (orthoField R ((fun _ : ℝ ↦ (xhat, (0 : Fin m → ℝ))) t)).1 k = 0 := by
  rw [orthoField_zero_right]; rfl

private def linearOrthoCLM {n m : ℕ}
    (L : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ)) :
    (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ) :=
  L.comp ((ContinuousLinearMap.inr ℝ (Fin n → ℝ) (Fin m → ℝ)).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)))

private lemma orthoField_clm_eq {n m : ℕ}
    (L : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ)) :
    orthoField (⇑L) = ⇑(linearOrthoCLM L) := by
  ext x i <;>
  · rw [orthoField_apply, ← map_sub L, show x - (x.1, (0 : Fin m → ℝ)) = (0, x.2) by ext <;> simp]
    rfl

private lemma linear_smooth_flow_eq_exp {n m : ℕ}
    (M : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ))
    {η : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    (hη : IsSmoothODEFlow (⇑M) η) (t : ℝ) (x : (Fin n → ℝ) × (Fin m → ℝ)) :
    η t x = NormedSpace.exp (t • M) x := by
  have hnonneg : ∀ {s : ℝ}, 0 ≤ s → ∀ y, η s y = NormedSpace.exp (s • M) y := fun {s} hs y ↦ by
    have hcont : ContinuousOn (fun τ ↦ η τ y) (Set.Ici 0) :=
      (hη.contDiff.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt (A := M)
      (z := fun τ ↦ η τ y) hcont (fun τ _ ↦ (hη.hasDerivAt τ y).hasDerivWithinAt) hs
    rwa [hη.map_zero y] at heq
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg ht x
  · have hinv : NormedSpace.exp ((-t) • M) (η t x) = x := by
      rw [← hnonneg (by linarith) (η t x), ← hη.map_add (-t) t x, neg_add_cancel, hη.map_zero x]
    have hzero_exp : NormedSpace.exp ((0 : ℝ) • M) (η t x) = η t x := by
      rw [zero_smul, NormedSpace.exp_zero]; rfl
    calc η t x = NormedSpace.exp ((t + -t) • M) (η t x) := by rw [add_neg_cancel, hzero_exp]
      _ = NormedSpace.exp (t • M) (NormedSpace.exp ((-t) • M) (η t x)) :=
        ContinuousLinearMap.exp_add_smul_apply M t (-t) (η t x)
      _ = NormedSpace.exp (t • M) x := by rw [hinv]

/-- **Positive regime (b): Continuous linear vector fields.** For any continuous linear vector
field $L$ and smooth ODE flow $\eta$ of `orthoField L`, $A_k(t, x) = \overline{L}_k(\eta(t, x))$
satisfies `IsOrthogonalDynamicsSol L A_k (fun x ↦ (orthoField L x).1 k)`. -/
theorem linear_orthoField_flow_isOrthogonalDynamicsSol {n m : ℕ}
    (L : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) × (Fin m → ℝ))
    {η : ℝ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    (hη : IsSmoothODEFlow (orthoField (⇑L)) η) (k : Fin n) :
    IsOrthogonalDynamicsSol (⇑L) (fun t x ↦ (orthoField (⇑L) (η t x)).1 k)
      (fun x ↦ (orthoField (⇑L) x).1 k) := by
  let M := linearOrthoCLM L
  have hηM : IsSmoothODEFlow (⇑M) η := by rwa [← orthoField_clm_eq L]
  let B : (Fin n → ℝ) × (Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj k).comp
      ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)).comp M)
  have hA_pt : ∀ t x, (orthoField (⇑L) (η t x)).1 k = B (η t x) := fun t x ↦ by
    rw [congrFun (orthoField_clm_eq L) (η t x)]; rfl
  rw [isOrthogonalDynamicsSol_iff]
  refine ⟨?_, fun x ↦ by rw [hη.map_zero x], fun t x ↦ ?_⟩
  · rw [show Function.uncurry (fun t x ↦ (orthoField (⇑L) (η t x)).1 k) = B ∘ Function.uncurry η
      from funext fun ⟨t, x⟩ ↦ hA_pt t x]
    exact B.contDiff.comp hη.contDiff
  · have hexp_slice : (fun y ↦ (orthoField (⇑L) (η t y)).1 k) =
        ⇑(B.comp (NormedSpace.exp (t • M))) := by
      ext y; rw [hA_pt t y, linear_smooth_flow_eq_exp M hηM t y]; rfl
    have hcomm : NormedSpace.exp (t • M) (M x) = M (η t x) := by
      rw [← hηM.fderiv_flow_apply_eq t x, funext (linear_smooth_flow_eq_exp M hηM t),
        (NormedSpace.exp (t • M)).fderiv]
    have hrhs : zwanzigQ (liouvilleOp (⇑L) (fun y ↦ (orthoField (⇑L) (η t y)).1 k)) x =
        B (M (η t x)) := by
      rw [hexp_slice, zwanzigQ_apply, liouvilleOp_apply, liouvilleOp_apply,
        (B.comp (NormedSpace.exp (t • M))).fderiv, (B.comp (NormedSpace.exp (t • M))).fderiv,
        ← map_sub, ← orthoField_apply (⇑L) x, orthoField_clm_eq L,
        ContinuousLinearMap.comp_apply, hcomm]
    rw [hrhs, show (fun τ ↦ (orthoField (⇑L) (η τ x)).1 k) = fun τ ↦ B (η τ x) from
      funext fun τ ↦ hA_pt τ x]
    exact B.hasFDerivAt.comp_hasDerivAt t (hηM.hasDerivAt t x)

/-- **Nonlinear counterexample 1 (exact generator discrepancy).** On `nlExampleField` at
$x = (1, 1)$, $(Q \mathcal{L} Q \mathcal{L} x_1)(1, 1)$ and
$(\mathcal{L}_{\overline{R}} \overline{R}_1)(1, 1)$ differ by $-8$. -/
theorem nlExample_generator_discrepancy_eq :
    let x : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)
    zwanzigQ (liouvilleOp nlExampleField (zwanzigQ (liouvilleOp nlExampleField (resCoord 0)))) x -
      liouvilleOp (orthoField nlExampleField) (fun y ↦ (orthoField nlExampleField y).1 0) x =
      -8 := by
  intro x
  have hlhs : zwanzigQ (liouvilleOp nlExampleField
      (zwanzigQ (liouvilleOp nlExampleField (resCoord 0)))) x =
      56 + 8 * Real.cos 2 - 8 * Real.cos 1 := by
    rw [zwanzigQ_apply, show (x.1, (0 : Fin 1 → ℝ)) = (fun _ ↦ (1 : ℝ), fun _ ↦ (0 : ℝ)) by
      ext i <;> simp [x], show x = (fun _ ↦ (1 : ℝ), fun _ ↦ (1 : ℝ)) from rfl,
      nlExample_liouvilleOp_initial_noise 1 1, nlExample_liouvilleOp_initial_noise 1 0]
    norm_num; ring
  have hrhs : liouvilleOp (orthoField nlExampleField)
      (fun y ↦ (orthoField nlExampleField y).1 0) x = 64 + 8 * Real.cos 2 - 8 * Real.cos 1 := by
    rw [show (fun y : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (orthoField nlExampleField y).1 0) =
      zwanzigQ (liouvilleOp nlExampleField (resCoord 0)) from
        funext fun y ↦ (zwanzigQ_liouvilleOp_resCoord nlExampleField 0 y).symm,
      zwanzigQ_liouvilleOp_nlExample_eq, liouvilleOp_eight_mul_coords]
    simp only [x, orthoField_apply, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      nlExampleField_fst_apply, nlExampleField_snd_apply, Pi.zero_apply]
    norm_num; ring
  rw [hlhs, hrhs]; ring

/-- **Nonlinear counterexample 1 (generator disequality).** On `\eqref{NLexample}` at $x = (1, 1)$,
$(Q \mathcal{L} Q \mathcal{L} x_1)(1, 1) \ne (\mathcal{L}_{\overline{R}} \overline{R}_1)(1, 1)$. -/
theorem nlExample_generator_discrepancy_ne :
    let x : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)
    zwanzigQ (liouvilleOp nlExampleField (zwanzigQ (liouvilleOp nlExampleField (resCoord 0)))) x ≠
      liouvilleOp (orthoField nlExampleField) (fun y ↦ (orthoField nlExampleField y).1 0) x := by
  intro x h; have hdiff := nlExample_generator_discrepancy_eq; dsimp only at hdiff; linarith

/-- Smooth two-dimensional bilinear vector field $R(x_1, x_2) = (x_1 (1 + x_2), 0)$. -/
def bilinearCounterexampleField (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ ↦ x.1 0 * (1 + x.2 0), 0)
lemma bilinearCounterexampleField_def : bilinearCounterexampleField =
    fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (fun _ ↦ x.1 0 * (1 + x.2 0), 0) := by rfl
@[simp, grind =] lemma bilinearCounterexampleField_fst_apply
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    (bilinearCounterexampleField x).1 i = x.1 0 * (1 + x.2 0) := by rfl
@[simp, grind =] lemma bilinearCounterexampleField_snd_apply
    (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (j : Fin 1) : (bilinearCounterexampleField x).2 j = 0 := by rfl

/-- Exact global smooth flow $\Phi_t(x_1, x_2) = (x_1 e^{(1 + x_2) t}, x_2)$ of
`bilinearCounterexampleField`. -/
noncomputable def bilinearFlow (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ x.1 0 * Real.exp ((1 + x.2 0) * t), x.2)
lemma bilinearFlow_def (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    bilinearFlow t x = (fun _ ↦ x.1 0 * Real.exp ((1 + x.2 0) * t), x.2) := by rfl
@[simp, grind =] lemma bilinearFlow_fst_apply (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    (bilinearFlow t x).1 i = x.1 0 * Real.exp ((1 + x.2 0) * t) := by rfl
@[simp, grind =] lemma bilinearFlow_snd (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (bilinearFlow t x).2 = x.2 := by rfl
/-- Exact global smooth flow $\eta_t(x_1, x_2) = (x_1 e^{x_2 t}, x_2)$ of `\eqref{ODEqns}`. -/
noncomputable def bilinearOrthoFlow (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ x.1 0 * Real.exp (x.2 0 * t), x.2)
lemma bilinearOrthoFlow_def (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    bilinearOrthoFlow t x = (fun _ ↦ x.1 0 * Real.exp (x.2 0 * t), x.2) := by rfl
@[simp, grind =] lemma bilinearOrthoFlow_fst_apply
    (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    (bilinearOrthoFlow t x).1 i = x.1 0 * Real.exp (x.2 0 * t) := by rfl
@[simp, grind =] lemma bilinearOrthoFlow_snd (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    (bilinearOrthoFlow t x).2 = x.2 := by rfl
/-- Solution $A_1(t, x_1, x_2) = x_1 x_2 e^{(1+x_2)t}$ of $\partial_t A_1 = Q\mathcal{L} A_1$. -/
noncomputable def bilinearOrthogonalSol (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) : ℝ :=
  x.1 0 * x.2 0 * Real.exp ((1 + x.2 0) * t)
lemma bilinearOrthogonalSol_def (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    bilinearOrthogonalSol t x = x.1 0 * x.2 0 * Real.exp ((1 + x.2 0) * t) := by rfl
@[simp, grind =] lemma bilinearOrthogonalSol_apply (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    bilinearOrthogonalSol t x = x.1 0 * x.2 0 * Real.exp ((1 + x.2 0) * t) := by rfl

private lemma contDiff_uncurry_fst_zero :
    ContDiff ℝ 1 (fun p : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ↦ p.2.1 0) :=
  ((ContinuousLinearMap.proj (0 : Fin 1)).comp
    (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.comp contDiff_snd
private lemma contDiff_uncurry_snd_zero :
    ContDiff ℝ 1 (fun p : ℝ × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ↦ p.2.2 0) :=
  ((ContinuousLinearMap.proj (0 : Fin 1)).comp
    (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))).contDiff.comp contDiff_snd

private lemma shearExpFlow_isSmoothODEFlow {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c) :
    IsSmoothODEFlow (fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (fun _ ↦ x.1 0 * c (x.2 0), 0))
      (fun t x ↦ (fun _ ↦ x.1 0 * Real.exp (c (x.2 0) * t), x.2)) := by
  rw [isSmoothODEFlow_iff]; refine ⟨fun x ↦ ?_, fun s t x ↦ ?_, ?_, fun t x ↦ ?_⟩
  · ext i; · rw [Subsingleton.elim i 0]; simp
    · rfl
  · ext i; · dsimp only; rw [mul_add, Real.exp_add]; ring
    · rfl
  · exact (contDiff_pi.mpr fun _ ↦ contDiff_uncurry_fst_zero.mul
      (Real.contDiff_exp.comp ((hc.comp contDiff_uncurry_snd_zero).mul contDiff_fst))).prodMk
        contDiff_snd.snd
  · have hlin : HasDerivAt (fun τ : ℝ ↦ c (x.2 0) * τ) (c (x.2 0)) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (c (x.2 0))
    have hd₁ : HasDerivAt (fun τ : ℝ ↦ x.1 0 * Real.exp (c (x.2 0) * τ))
        (x.1 0 * Real.exp (c (x.2 0) * t) * c (x.2 0)) t := by
      simpa only [mul_assoc] using (hlin.exp).const_mul (x.1 0)
    exact HasDerivAt.prodMk (hasDerivAt_pi.mpr fun _ ↦ hd₁) (hasDerivAt_const t x.2)

/-- `bilinearFlow` is a global smooth ODE flow of `bilinearCounterexampleField`. -/
theorem bilinearFlow_isSmoothODEFlow : IsSmoothODEFlow bilinearCounterexampleField bilinearFlow :=
  shearExpFlow_isSmoothODEFlow (contDiff_const.add contDiff_id)
/-- `bilinearOrthoFlow` is a global smooth ODE flow of `orthoField bilinearCounterexampleField`. -/
theorem bilinearOrthoFlow_isSmoothODEFlow :
    IsSmoothODEFlow (orthoField bilinearCounterexampleField) bilinearOrthoFlow := by
  rw [show orthoField bilinearCounterexampleField =
    fun x : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (fun _ ↦ x.1 0 * x.2 0, 0) by ext x i <;> simp; ring]
  exact shearExpFlow_isSmoothODEFlow contDiff_id

private lemma liouvilleOp_bilinear_mul_snd {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (y : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    liouvilleOp bilinearCounterexampleField (fun z ↦ z.1 0 * φ (z.2 0)) y =
      φ (y.2 0) * (y.1 0 * (1 + y.2 0)) := by
  have h₂ : DifferentiableAt ℝ (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ φ (z.2 0)) y :=
    (hφ (y.2 0)).comp y (differentiable_snd_zero y)
  have h₂_zero : liouvilleOp bilinearCounterexampleField (fun z ↦ φ (z.2 0)) y = 0 := by
    rw [liouvilleOp_eq_sum_partial bilinearCounterexampleField h₂, Fin.sum_univ_one,
      Fin.sum_univ_one]; simp [deriv_const]
  rw [show (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ z.1 0 * φ (z.2 0)) =
    fun z ↦ resCoord 0 z * φ (z.2 0) from rfl,
    liouvilleOp_mul bilinearCounterexampleField (differentiable_resCoord 0 y) h₂,
    liouvilleOp_resCoord, h₂_zero, mul_zero, add_zero, bilinearCounterexampleField_fst_apply]

/-- `bilinearOrthogonalSol` solves the orthogonal dynamics PDE with initial data
$Q \mathcal{L} x_1$ for `bilinearCounterexampleField`. -/
theorem bilinearOrthogonalSol_isOrthogonalDynamicsSol :
    IsOrthogonalDynamicsSol bilinearCounterexampleField bilinearOrthogonalSol
      (zwanzigQ (liouvilleOp bilinearCounterexampleField (resCoord 0))) := by
  have hcontDiff : ContDiff ℝ 1 (Function.uncurry bilinearOrthogonalSol) :=
    (contDiff_uncurry_fst_zero.mul contDiff_uncurry_snd_zero).mul
      (Real.contDiff_exp.comp ((contDiff_const.add contDiff_uncurry_snd_zero).mul contDiff_fst))
  rw [isOrthogonalDynamicsSol_iff]
  refine ⟨hcontDiff, fun x ↦ ?_, fun t x ↦ ?_⟩
  · rw [bilinearOrthogonalSol_apply, zwanzigQ_liouvilleOp_resCoord]; simp; ring
  · have hφ : Differentiable ℝ (fun u : ℝ ↦ u * Real.exp ((1 + u) * t)) :=
      differentiable_id.mul (((differentiable_const 1).add differentiable_id).mul_const t).exp
    have hEq : bilinearOrthogonalSol t = fun z ↦ z.1 0 * (z.2 0 * Real.exp ((1 + z.2 0) * t)) := by
      ext z; simp [bilinearOrthogonalSol_apply, mul_assoc]
    have hQ : zwanzigQ (liouvilleOp bilinearCounterexampleField (bilinearOrthogonalSol t)) x =
        x.1 0 * x.2 0 * (Real.exp ((1 + x.2 0) * t) * (1 + x.2 0)) := by
      rw [hEq, zwanzigQ_apply, liouvilleOp_bilinear_mul_snd hφ x,
        liouvilleOp_bilinear_mul_snd hφ (x.1, 0)]
      simp only [Pi.zero_apply, zero_mul, sub_zero]; ring
    rw [hQ]
    have hlin : HasDerivAt (fun τ : ℝ ↦ (1 + x.2 0) * τ) (1 + x.2 0) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (1 + x.2 0)
    simpa only [bilinearOrthogonalSol_apply, mul_assoc] using
      (hlin.exp).const_mul (x.1 0 * x.2 0)

/-- The PDE solution `bilinearOrthogonalSol` satisfies `\eqref{MZform1}` identically for all
$t \in \mathbb{R}$ and $x$. -/
theorem bilinear_mori_zwanzig_holds_for_orthogonalSol
    (t : ℝ) (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    deriv (fun τ ↦ (bilinearFlow τ x).1 0) t =
      markovField bilinearCounterexampleField (bilinearFlow t x).1 0 +
        (∫ s in (0 : ℝ)..t, Dynamics.Semigroup.koopmanOp bilinearFlow (t - s)
          (zwanzigP (liouvilleOp bilinearCounterexampleField (bilinearOrthogonalSol s))) x) +
        bilinearOrthogonalSol t x :=
  mori_zwanzig_identity bilinearFlow_isSmoothODEFlow
    bilinearOrthogonalSol_isOrthogonalDynamicsSol t x

/-- **Nonlinear counterexample 2 (`\eqref{MZform1}` fails for `\eqref{ODEqns}`).** On
`bilinearCounterexampleField` at $t = 1$ and $x = (1, 1)$, $\phi'_1(1; 1, 1) = 2 e^2$ satisfies
`mori_zwanzig_identity` with `bilinearOrthogonalSol`, whereas substituting `bilinearOrthoFlow`
into `\eqref{MZform1}` yields $e^2 + e \ne 2 e^2$. -/
theorem bilinear_mori_zwanzig_fails_for_orthoFlow :
    let x₁₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ ↦ 1, fun _ ↦ 1)
    let B₁ : ℝ → (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
      fun s y ↦ (orthoField bilinearCounterexampleField (bilinearOrthoFlow s y)).1 0
    deriv (fun τ ↦ (bilinearFlow τ x₁₁).1 0) 1 ≠
      markovField bilinearCounterexampleField (bilinearFlow 1 x₁₁).1 0 +
        (∫ s in (0 : ℝ)..1,
          Dynamics.Semigroup.koopmanOp bilinearFlow (1 - s)
            (zwanzigP (liouvilleOp bilinearCounterexampleField (B₁ s))) x₁₁) +
        B₁ 1 x₁₁ := by
  intro x₁₁ B₁
  have hlhs : deriv (fun τ ↦ (bilinearFlow τ x₁₁).1 0) 1 = 2 * Real.exp 2 := by
    have hd := (bilinearFlow_isSmoothODEFlow.hasDerivAt_koopmanOp
      (differentiable_resCoord 0) 1 x₁₁).deriv
    simp only [Dynamics.Semigroup.koopmanOp_apply, resCoord_apply] at hd
    rw [hd, liouvilleOp_resCoord]
    simp only [x₁₁, bilinearCounterexampleField_fst_apply, bilinearFlow_fst_apply,
      bilinearFlow_snd]; norm_num; ring
  have hP_zero : ∀ s : ℝ,
      zwanzigP (liouvilleOp bilinearCounterexampleField (B₁ s)) = 0 := fun s ↦ by
    ext z
    have hB_eq : B₁ s = fun y ↦ y.1 0 * (y.2 0 * Real.exp (y.2 0 * s)) := by
      ext y; simp only [B₁, orthoField_apply, Prod.fst_sub, Pi.sub_apply,
        bilinearCounterexampleField_fst_apply, bilinearOrthoFlow_fst_apply,
        bilinearOrthoFlow_snd, Pi.zero_apply]; ring
    have hφ : Differentiable ℝ (fun u : ℝ ↦ u * Real.exp (u * s)) :=
      differentiable_id.mul (differentiable_id.mul_const s).exp
    rw [zwanzigP_apply, hB_eq, liouvilleOp_bilinear_mul_snd hφ (z.1, 0)]; simp
  have hrhs : markovField bilinearCounterexampleField (bilinearFlow 1 x₁₁).1 0 +
      (∫ s in (0 : ℝ)..1,
        Dynamics.Semigroup.koopmanOp bilinearFlow (1 - s)
          (zwanzigP (liouvilleOp bilinearCounterexampleField (B₁ s))) x₁₁) +
      B₁ 1 x₁₁ = Real.exp 2 + Real.exp 1 := by
    rw [show (∫ s in (0 : ℝ)..1, Dynamics.Semigroup.koopmanOp bilinearFlow (1 - s)
      (zwanzigP (liouvilleOp bilinearCounterexampleField (B₁ s))) x₁₁) = 0 by simp [hP_zero],
      add_zero]
    simp only [x₁₁, B₁, markovField_apply, orthoField_apply, Prod.fst_sub, Pi.sub_apply,
      bilinearCounterexampleField_fst_apply, bilinearFlow_fst_apply,
      bilinearOrthoFlow_fst_apply, bilinearOrthoFlow_snd, Pi.zero_apply]; norm_num; ring
  rw [hlhs, hrhs]
  have hexp_lt : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr one_lt_two
  linarith

end OrthogonalErratumAnalysis
end Papers.arxiv_2506_19274
end
