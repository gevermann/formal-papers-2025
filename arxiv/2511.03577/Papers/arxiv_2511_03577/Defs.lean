module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Antoine Girard, Thiago
   Alves Lima, "Exploiting Over-Approximation Errors as Preview Information for Nonlinear
   Control", arXiv:2511.03577, https://arxiv.org/abs/2511.03577. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Mul

/-!
# Over-Approximations, Informed Policies, and Concretization Definitions

Core definitions and algebraic characterizations for constrained nonlinear discrete-time systems
approximated by simpler models with input-dependent error preview.

## Main declarations

* `Papers.«arxiv-2511.03577».errorFn`: Approximation error $e(x, u) = f(x, u) - \hat{f}(x, u)$.
* `Papers.«arxiv-2511.03577».IsOverApproxErrorSet`: Over-approximation inclusion
  $e(x, u) \in \mathcal{E}$ for all $(x, u) \in \mathcal{X} \times \mathcal{U}$.
* `Papers.«arxiv-2511.03577».overApproxDynamics`: Over-approximated dynamics
  $F(x, u, \bar{e}) = \hat{f}(x, u) + \bar{e}$.
* `Papers.«arxiv-2511.03577».IsInformedPolicy`: Admissibility $\pi(x, \bar{e}) \in \mathcal{U}$
  for all $(x, \bar{e}) \in \mathcal{X} \times \mathcal{E}$.
* `Papers.«arxiv-2511.03577».IsConcretizationSolution`: The concretization problem
  $u \in \mathcal{U}$ with $u = \pi(x, f(x, u) - \hat{f}(x, u))$.
* `Papers.«arxiv-2511.03577».concretizationMap`: Fixed-point operator
  $\mathcal{F}_x(u) = \pi(x, f(x, u) - \hat{f}(x, u))$.
* `Papers.«arxiv-2511.03577».errorFixedPointMap`: Dual error-space fixed-point operator
  $\mathcal{G}_x(\bar{e}) = f(x, \pi(x, \bar{e})) - \hat{f}(x, \pi(x, \bar{e}))$.
* `Papers.«arxiv-2511.03577».HasSharedInputDependency`: Shared input dependency
  $f(x, u) = f_{\mathrm{x}}(x) + f_{\mathrm{xu}}(x, u)$ and
  $\hat{f}(x, u) = \hat{f}_{\mathrm{x}}(x) + f_{\mathrm{xu}}(x, u)$.
* `Papers.«arxiv-2511.03577».IsInputAffineDynamics`: Input-affine dynamics
  $f(x, u) = f_{\mathrm{x}}(x) + f_{\mathrm{u}}(x) u$.
* `Papers.«arxiv-2511.03577».IsErrorAffinePolicy`: Error-affine policy
  $\pi(x, e) = \pi_{\mathrm{x}}(x) + \pi_{\mathrm{e}}(x) e$.
* `Papers.«arxiv-2511.03577».affineConcretizationEq`: Linearized concretization equation for
  input-affine systems and error-affine policies.

## Source correspondence

* Equations `(1)`–`(4)` (`\label{eq:nonlinearSystem}`, `\label{eq:error}`,
  `\label{eq:errorInclusion}`), Section II (`main.tex:92-113`).
* Problem 1 (`\label{prob:concretization}`), Equation `(6)` (`\label{eq:FPoperator}`),
  Equation `(7)` (`\label{eq:constantB}`), Equations `(9)`–`(11)` (`\label{eq:affine}`,
  `\label{eq:concretization:affine}`), Section III (`main.tex:126-251`).
-/

public section

namespace Papers.arxiv_2511_03577

open Function Matrix

section OverApproximation

variable {nx nu : ℕ}

/-- The approximation error $e(x, u) = f(x, u) - \hat{f}(x, u)$ between the true dynamics $f$
and the approximate model $\hat{f}$. -/
@[expose] def errorFn (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin nx → ℝ :=
  f x u - fhat x u

theorem errorFn_def (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) :
    errorFn f fhat = fun x u ↦ f x u - fhat x u :=
  rfl

@[simp]
theorem errorFn_apply (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    errorFn f fhat x u = f x u - fhat x u :=
  rfl

/-- A set $\mathcal{E} \subseteq \mathbb{R}^{n_x}$ over-approximates the model error on
$\mathcal{X} \times \mathcal{U}$ when $f(x, u) - \hat{f}(x, u) \in \mathcal{E}$ for every
$(x, u) \in \mathcal{X} \times \mathcal{U}$. -/
def IsOverApproxErrorSet (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) (E : Set (Fin nx → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ u ∈ U, errorFn f fhat x u ∈ E

@[simp]
theorem isOverApproxErrorSet_iff {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)} :
    IsOverApproxErrorSet f fhat X U E ↔ ∀ x ∈ X, ∀ u ∈ U, f x u - fhat x u ∈ E :=
  Iff.rfl

/-- The over-approximated dynamics $F(x, u, \bar{e}) = \hat{f}(x, u) + \bar{e}$ parameterized by
an error disturbance $\bar{e} \in \mathcal{E}$. -/
@[expose] def overApproxDynamics (fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (ebar : Fin nx → ℝ) : Fin nx → ℝ :=
  fhat x u + ebar

theorem overApproxDynamics_def (fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)) :
    overApproxDynamics fhat = fun x u ebar ↦ fhat x u + ebar :=
  rfl

@[simp]
theorem overApproxDynamics_apply (fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (ebar : Fin nx → ℝ) :
    overApproxDynamics fhat x u ebar = fhat x u + ebar :=
  rfl

/-- Every over-approximating error set $\mathcal{E}$ yields the differential inclusion
$f(x, u) \in \{ F(x, u, \bar{e}) \mid \bar{e} \in \mathcal{E} \}$ for all
$(x, u) \in \mathcal{X} \times \mathcal{U}$. -/
theorem mem_overApprox_range {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) {x : Fin nx → ℝ} (hx : x ∈ X)
    {u : Fin nu → ℝ} (hu : u ∈ U) :
    f x u ∈ { y | ∃ ebar ∈ E, overApproxDynamics fhat x u ebar = y } := by
  refine ⟨errorFn f fhat x u, hE x hx u hu, ?_⟩
  simp

end OverApproximation

section InformedPolicy

variable {nx nu : ℕ}

/-- An informed policy $\pi : \mathcal{X} \times \mathcal{E} \to \mathcal{U}$ maps admissible
state-error pairs $(x, \bar{e}) \in \mathcal{X} \times \mathcal{E}$ into the input constraint
set $\mathcal{U}$. -/
def IsInformedPolicy (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ))
    (X : Set (Fin nx → ℝ)) (E : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ ebar ∈ E, π x ebar ∈ U

@[simp]
theorem isInformedPolicy_iff {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {E : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} :
    IsInformedPolicy π X E U ↔ ∀ x ∈ X, ∀ ebar ∈ E, π x ebar ∈ U :=
  Iff.rfl

/-- Problem 1 (Concretization): given state $x \in \mathcal{X}$, an input $u$ concretizes an
informed policy $\pi$ when $u \in \mathcal{U}$ and $u = \pi(x, f(x, u) - \hat{f}(x, u))$. -/
def IsConcretizationSolution (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ))
    (U : Set (Fin nu → ℝ)) (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Prop :=
  u ∈ U ∧ u = π x (errorFn f fhat x u)

@[simp]
theorem isConcretizationSolution_iff {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {U : Set (Fin nu → ℝ)} {x : Fin nx → ℝ} {u : Fin nu → ℝ} :
    IsConcretizationSolution f fhat π U x u ↔ u ∈ U ∧ u = π x (f x u - fhat x u) :=
  Iff.rfl

/-- Any uninformed policy $\pi_0 : \mathcal{X} \to \mathcal{U}$, viewed as an informed policy
$(x, \bar{e}) \mapsto \pi_0(x)$ independent of the error, trivially admits the explicit
concretization solution $u = \pi_0(x)$. -/
theorem uninformed_isConcretizationSolution (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    {π₀ : (Fin nx → ℝ) → (Fin nu → ℝ)} {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
    (hπ₀ : ∀ x ∈ X, π₀ x ∈ U) {x : Fin nx → ℝ} (hx : x ∈ X) :
    IsConcretizationSolution f fhat (fun x _ ↦ π₀ x) U x (π₀ x) :=
  ⟨hπ₀ x hx, rfl⟩

/-- The input-space fixed-point operator $\mathcal{F}_x(u) = \pi(x, f(x, u) - \hat{f}(x, u))$
associated with state $x$. -/
@[expose] def concretizationMap (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ))
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Fin nu → ℝ :=
  π x (errorFn f fhat x u)

theorem concretizationMap_def (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)) (x : Fin nx → ℝ) :
    concretizationMap f fhat π x = fun u ↦ π x (f x u - fhat x u) :=
  rfl

@[simp]
theorem concretizationMap_apply (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ))
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) :
    concretizationMap f fhat π x u = π x (f x u - fhat x u) :=
  rfl

/-- An input $u \in \mathcal{U}$ solves Problem 1 if and only if $u$ is a fixed point of
$\mathcal{F}_x$. -/
theorem isConcretizationSolution_iff_isFixedPt
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {U : Set (Fin nu → ℝ)} {x : Fin nx → ℝ} {u : Fin nu → ℝ} :
    IsConcretizationSolution f fhat π U x u ↔
      u ∈ U ∧ IsFixedPt (concretizationMap f fhat π x) u := by
  simp [IsFixedPt, eq_comm]

/-- When $\mathcal{E}$ is an over-approximating error set and $\pi$ is an informed policy,
$\mathcal{F}_x$ maps $\mathcal{U}$ into $\mathcal{U}$ for every $x \in \mathcal{X}$. -/
theorem mapsTo_concretizationMap {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    Set.MapsTo (concretizationMap f fhat π x) U U := fun u hu ↦
  hπ x hx _ (hE x hx u hu)

/-- The dual error-space fixed-point operator
$\mathcal{G}_x(\bar{e}) = f(x, \pi(x, \bar{e})) - \hat{f}(x, \pi(x, \bar{e}))$ on $\mathcal{E}$. -/
@[expose] def errorFixedPointMap (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ))
    (x : Fin nx → ℝ) (ebar : Fin nx → ℝ) : Fin nx → ℝ :=
  errorFn f fhat x (π x ebar)

theorem errorFixedPointMap_def (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)) (x : Fin nx → ℝ) :
    errorFixedPointMap f fhat π x = fun ebar ↦ f x (π x ebar) - fhat x (π x ebar) :=
  rfl

@[simp]
theorem errorFixedPointMap_apply (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ))
    (x : Fin nx → ℝ) (ebar : Fin nx → ℝ) :
    errorFixedPointMap f fhat π x ebar = f x (π x ebar) - fhat x (π x ebar) :=
  rfl

/-- When $\mathcal{E}$ is an over-approximating error set and $\pi$ is an informed policy,
$\mathcal{G}_x$ maps $\mathcal{E}$ into $\mathcal{E}$ for every $x \in \mathcal{X}$. -/
theorem mapsTo_errorFixedPointMap {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    {x : Fin nx → ℝ} (hx : x ∈ X) :
    Set.MapsTo (errorFixedPointMap f fhat π x) E E := fun ebar he ↦
  hE x hx _ (hπ x hx ebar he)

/-- Every fixed point $\bar{e} \in \mathcal{E}$ of $\mathcal{G}_x$ produces a concretization
solution $u = \pi(x, \bar{e}) \in \mathcal{U}$. -/
theorem isConcretizationSolution_of_errorFixedPt
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hπ : IsInformedPolicy π X E U) {x : Fin nx → ℝ} (hx : x ∈ X)
    {ebar : Fin nx → ℝ} (he : ebar ∈ E)
    (hfix : IsFixedPt (errorFixedPointMap f fhat π x) ebar) :
    IsConcretizationSolution f fhat π U x (π x ebar) := by
  refine ⟨hπ x hx ebar he, ?_⟩
  have hfe : f x (π x ebar) - fhat x (π x ebar) = ebar := hfix
  simp [hfe]

end InformedPolicy

section SpecialStructures

variable {nx nu : ℕ}

/-- Shared input dependency: $f(x, u) = f_{\mathrm{x}}(x) + f_{\mathrm{xu}}(x, u)$ and
$\hat{f}(x, u) = \hat{f}_{\mathrm{x}}(x) + f_{\mathrm{xu}}(x, u)$ on
$\mathcal{X} \times \mathcal{U}$. -/
def HasSharedInputDependency (f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ))
    (fxu : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ u ∈ U, f x u = fx x + fxu x u ∧ fhat x u = fhax x + fxu x u

@[simp]
theorem hasSharedInputDependency_iff {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fxu : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} :
    HasSharedInputDependency f fhat fx fhax fxu X U ↔
      ∀ x ∈ X, ∀ u ∈ U, f x u = fx x + fxu x u ∧ fhat x u = fhax x + fxu x u :=
  Iff.rfl

/-- Input-affine dynamics: $f(x, u) = f_{\mathrm{x}}(x) + f_{\mathrm{u}}(x) u$ on
$\mathcal{X} \times \mathcal{U}$. -/
def IsInputAffineDynamics (f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (fx : (Fin nx → ℝ) → (Fin nx → ℝ))
    (fu : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ)
    (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ u ∈ U, f x u = fx x + fu x *ᵥ u

@[simp]
theorem isInputAffineDynamics_iff {f : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {fx : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} :
    IsInputAffineDynamics f fx fu X U ↔ ∀ x ∈ X, ∀ u ∈ U, f x u = fx x + fu x *ᵥ u :=
  Iff.rfl

/-- Error-affine informed policy: $\pi(x, e) = \pi_{\mathrm{x}}(x) + \pi_{\mathrm{e}}(x) e$ on
$\mathcal{X} \times \mathcal{E}$. -/
def IsErrorAffinePolicy (π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ))
    (πx : (Fin nx → ℝ) → (Fin nu → ℝ))
    (πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ)
    (X : Set (Fin nx → ℝ)) (E : Set (Fin nx → ℝ)) : Prop :=
  ∀ x ∈ X, ∀ e ∈ E, π x e = πx x + πe x *ᵥ e

@[simp]
theorem isErrorAffinePolicy_iff {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {X : Set (Fin nx → ℝ)} {E : Set (Fin nx → ℝ)} :
    IsErrorAffinePolicy π πx πe X E ↔ ∀ x ∈ X, ∀ e ∈ E, π x e = πx x + πe x *ᵥ e :=
  Iff.rfl

/-- Affine concretization constraint `(11)`: $u \in \mathcal{U}$ and
$u = \pi_{\mathrm{x}}(x) + \pi_{\mathrm{e}}(x) (f_{\mathrm{x}}(x) - \hat{f}_{\mathrm{x}}(x) +
(f_{\mathrm{u}}(x) - \hat{f}_{\mathrm{u}}(x)) u)$. -/
def affineConcretizationEq (fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ))
    (fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ)
    (πx : (Fin nx → ℝ) → (Fin nu → ℝ))
    (πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ)
    (U : Set (Fin nu → ℝ)) (x : Fin nx → ℝ) (u : Fin nu → ℝ) : Prop :=
  u ∈ U ∧ u = πx x + πe x *ᵥ (fx x - fhax x + (fu x - fhau x) *ᵥ u)

@[simp]
theorem affineConcretizationEq_iff {fx fhax : (Fin nx → ℝ) → (Fin nx → ℝ)}
    {fu fhau : (Fin nx → ℝ) → Matrix (Fin nx) (Fin nu) ℝ}
    {πx : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {πe : (Fin nx → ℝ) → Matrix (Fin nu) (Fin nx) ℝ}
    {U : Set (Fin nu → ℝ)} {x : Fin nx → ℝ} {u : Fin nu → ℝ} :
    affineConcretizationEq fx fhax fu fhau πx πe U x u ↔
      u ∈ U ∧ u = πx x + πe x *ᵥ (fx x - fhax x + (fu x - fhau x) *ᵥ u) :=
  Iff.rfl

end SpecialStructures

end Papers.arxiv_2511_03577
