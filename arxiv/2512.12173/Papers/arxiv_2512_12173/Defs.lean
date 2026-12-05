module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Linear
   Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation", arXiv:2512.12173
   (v1), https://arxiv.org/abs/2512.12173v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Fifth-Order KdV-Type Equation, Travelling-Wave Reduction, and PT-Symmetry

Core definitions and reductions from Section 1 of Avinash Khare and Avadh Saxena,
"Linear Superposition of Quadratic Functions in a Fifth Order KdV-Type Equation"
(`arXiv:2512.12173v1`).

## Main declarations

- `Papers.arxiv_2512_12173.fifthOrderKdVOperator`: left-hand side of the fifth-order
  KdV-type PDE $u_t + \alpha u^2 u_x + \beta u_{xxx} + \gamma u_{xxxxx}$ (Eq. (1)).
- `Papers.arxiv_2512_12173.IsFifthOrderKdVSol`: classical $C^5$ solution predicate for
  the fifth-order KdV-type PDE (Eq. (1)).
- `Papers.arxiv_2512_12173.travellingWaveVar`,
  `Papers.arxiv_2512_12173.travellingWaveProfile`: moving-frame variable $y = \eta(x - vt)$
  and travelling-wave profile $u(x, t) = U(\eta(x - vt))$ (Eq. (2)).
- `Papers.arxiv_2512_12173.travellingWaveODEOperator`,
  `Papers.arxiv_2512_12173.IsTravellingWaveODESol`: travelling-wave ODE
  $-v U_y + \alpha U^2 U_y + \beta \eta^2 U_{yyy} + \gamma \eta^4 U_{yyyyy} = 0$ (Eq. (3)).
- `Papers.arxiv_2512_12173.isFifthOrderKdVSol_travellingWaveProfile`: reduction from the
  travelling-wave ODE (Eq. (3)) to the fifth-order KdV-type PDE (Eq. (1)).
- `Papers.arxiv_2512_12173.ptConjugate`, `Papers.arxiv_2512_12173.IsPTInvariant`:
  parity-time reversal operator $(\mathcal{PT} U)(y) = \overline{U(-y)}$ and eigenvalue
  $\pm 1$ invariance.

## Source correspondence

- `quadsup3.tex`, Section 1, Eqs.–.

## Formalization Notes

- In Eq. (`quadsup3.tex:98`), the fifth-derivative term is printed as
  $+\gamma u_{yyyyy}$ without the scaling factor $\eta^4$ arising from $y = \eta(x - vt)$.
  `travellingWaveODEOperator` uses the PDE-consistent coefficient $\gamma \eta^4$.
-/

public section

namespace Papers.arxiv_2512_12173

/-- Left-hand side of the fifth-order KdV-type partial differential equation
$u_t + \alpha u(x,t)^2 u_x + \beta u_{xxx} + \gamma u_{xxxxx}$ at $(x, t) \in \mathbb{R}^2$. -/
@[expose] noncomputable def fifthOrderKdVOperator (α β γ : ℂ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  deriv (fun s ↦ u x s) t +
    α * u x t ^ 2 * iteratedDeriv 1 (fun z ↦ u z t) x +
    β * iteratedDeriv 3 (fun z ↦ u z t) x +
    γ * iteratedDeriv 5 (fun z ↦ u z t) x

lemma fifthOrderKdVOperator_def (α β γ : ℂ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    fifthOrderKdVOperator α β γ u x t =
      deriv (fun s ↦ u x s) t +
        α * u x t ^ 2 * iteratedDeriv 1 (fun z ↦ u z t) x +
        β * iteratedDeriv 3 (fun z ↦ u z t) x +
        γ * iteratedDeriv 5 (fun z ↦ u z t) x :=
  rfl

/-- Classical solution predicate for the fifth-order KdV-type equation
$u_t + \alpha u^2 u_x + \beta u_{xxx} + \gamma u_{xxxxx} = 0$ on $\mathbb{R} \times \mathbb{R}$,
requiring $C^5$ spatial regularity, time differentiability, and pointwise vanishing of the
differential operator. -/
@[expose] def IsFifthOrderKdVSol (α β γ : ℂ) (u : ℝ → ℝ → ℂ) : Prop :=
  (∀ t, ContDiff ℝ 5 (fun x ↦ u x t)) ∧
    (∀ x, Differentiable ℝ (fun t ↦ u x t)) ∧
    ∀ x t, fifthOrderKdVOperator α β γ u x t = 0

lemma isFifthOrderKdVSol_iff (α β γ : ℂ) (u : ℝ → ℝ → ℂ) :
    IsFifthOrderKdVSol α β γ u ↔
      (∀ t, ContDiff ℝ 5 (fun x ↦ u x t)) ∧
        (∀ x, Differentiable ℝ (fun t ↦ u x t)) ∧
        ∀ x t, fifthOrderKdVOperator α β γ u x t = 0 :=
  Iff.rfl

/-- Travelling-wave coordinate $y = \eta (x - v t)$. -/
@[expose] def travellingWaveVar (η v x t : ℝ) : ℝ :=
  η * (x - v * t)

@[simp]
lemma travellingWaveVar_apply (η v x t : ℝ) :
    travellingWaveVar η v x t = η * (x - v * t) :=
  rfl

/-- Travelling-wave ansatz $u(x, t) = U(\eta(x - v t))$. -/
@[expose] def travellingWaveProfile (U : ℝ → ℂ) (η v x t : ℝ) : ℂ :=
  U (travellingWaveVar η v x t)

@[simp]
lemma travellingWaveProfile_apply (U : ℝ → ℂ) (η v x t : ℝ) :
    travellingWaveProfile U η v x t = U (η * (x - v * t)) :=
  rfl

/-- Left-hand side of the fifth-order KdV travelling-wave ODE
$-v U_y + \alpha U(y)^2 U_y + \beta \eta^2 U_{yyy} + \gamma \eta^4 U_{yyyyy}$ at $y \in \mathbb{R}$.
-/
@[expose] noncomputable def travellingWaveODEOperator
    (α β γ : ℂ) (η v : ℝ) (U : ℝ → ℂ) (y : ℝ) : ℂ :=
  -(v : ℂ) * iteratedDeriv 1 U y +
    α * U y ^ 2 * iteratedDeriv 1 U y +
    β * ((η : ℂ) ^ 2) * iteratedDeriv 3 U y +
    γ * ((η : ℂ) ^ 4) * iteratedDeriv 5 U y

lemma travellingWaveODEOperator_def (α β γ : ℂ) (η v : ℝ) (U : ℝ → ℂ) (y : ℝ) :
    travellingWaveODEOperator α β γ η v U y =
      -(v : ℂ) * iteratedDeriv 1 U y +
        α * U y ^ 2 * iteratedDeriv 1 U y +
        β * ((η : ℂ) ^ 2) * iteratedDeriv 3 U y +
        γ * ((η : ℂ) ^ 4) * iteratedDeriv 5 U y :=
  rfl

/-- Classical $C^5$ solution predicate for the travelling-wave ODE
$-v U_y + \alpha U(y)^2 U_y + \beta \eta^2 U_{yyy} + \gamma \eta^4 U_{yyyyy} = 0$. -/
@[expose] def IsTravellingWaveODESol (α β γ : ℂ) (η v : ℝ) (U : ℝ → ℂ) : Prop :=
  ContDiff ℝ 5 U ∧ ∀ y, travellingWaveODEOperator α β γ η v U y = 0

lemma isTravellingWaveODESol_iff (α β γ : ℂ) (η v : ℝ) (U : ℝ → ℂ) :
    IsTravellingWaveODESol α β γ η v U ↔
      ContDiff ℝ 5 U ∧ ∀ y, travellingWaveODEOperator α β γ η v U y = 0 :=
  Iff.rfl

private lemma contDiff_travellingWave_space {U : ℝ → ℂ} (hU : ContDiff ℝ 5 U) (η v t : ℝ) :
    ContDiff ℝ 5 (fun x ↦ travellingWaveProfile U η v x t) := by
  have haff : ContDiff ℝ 5 (fun x : ℝ ↦ η * (x - v * t)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact hU.comp haff

private lemma hasDerivAt_travellingWave_time {U : ℝ → ℂ} (hU : ContDiff ℝ 5 U) (η v x t : ℝ) :
    HasDerivAt (fun s ↦ travellingWaveProfile U η v x s)
      ((-(η * v) : ℝ) • deriv U (η * (x - v * t))) t := by
  have hU1 : DifferentiableAt ℝ U (η * (x - v * t)) :=
    (hU.differentiable (by decide)).differentiableAt
  have hlin : HasDerivAt (fun s : ℝ ↦ η * (x - v * s)) (-(η * v)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + (-v) * s) (-v) t := by
      simpa using ((hasDerivAt_id t).const_mul (-v)).const_add x
    have h2 : (fun s : ℝ ↦ η * (x - v * s)) = fun s : ℝ ↦ η * (x + (-v) * s) := by
      ext s; ring
    rw [h2]
    convert h1.const_mul η using 1
    ring
  exact HasDerivAt.scomp t hU1.hasDerivAt hlin

private lemma differentiable_iteratedDeriv_succ {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1 : ℕ) f) :
    Differentiable ℝ (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hf.differentiable (by decide)
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hf' : ContDiff ℝ ((n + 1 : ℕ) + 1) f := by
      push_cast at hf ⊢
      exact hf
    have hdf : ContDiff ℝ (n + 1 : ℕ) (deriv f) := (contDiff_succ_iff_deriv.mp hf').2.2
    exact ih hdf

private lemma iteratedDeriv_comp_const_mul_complex {f : ℝ → ℂ} {n : ℕ}
    (hf : ContDiff ℝ n f) (c x : ℝ) :
    iteratedDeriv n (fun z ↦ f (c * z)) x = ((c : ℂ) ^ n) * iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfn : iteratedDeriv n (fun z ↦ f (c * z)) =
        fun z ↦ ((c : ℂ) ^ n) * iteratedDeriv n f (c * z) :=
      funext (ih (hf.of_le (by exact_mod_cast Nat.le_succ n)))
    rw [hfn]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n f) (c * x) :=
      (differentiable_iteratedDeriv_succ hf) (c * x)
    have hlin : HasDerivAt (fun z : ℝ ↦ c * z) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hscomp : HasDerivAt (iteratedDeriv n f ∘ fun z : ℝ ↦ c * z)
        (c • deriv (iteratedDeriv n f) (c * x)) x :=
      HasDerivAt.scomp x hdiff.hasDerivAt hlin
    have hmul : HasDerivAt (fun z ↦ ((c : ℂ) ^ n) * iteratedDeriv n f (c * z))
        (((c : ℂ) ^ n) * (c • deriv (iteratedDeriv n f) (c * x))) x :=
      hscomp.const_mul ((c : ℂ) ^ n)
    rw [hmul.deriv]
    simp only [Complex.real_smul, pow_succ']
    ring

private lemma iteratedDeriv_travellingWave_space {U : ℝ → ℂ} (hU : ContDiff ℝ 5 U)
    {n : ℕ} (hn : n ≤ 5) (η v x t : ℝ) :
    iteratedDeriv n (fun z ↦ travellingWaveProfile U η v z t) x =
      ((η : ℂ) ^ n) * iteratedDeriv n U (η * (x - v * t)) := by
  have hU' : ContDiff ℝ n U := hU.of_le (mod_cast hn)
  have hshift :
      (fun z ↦ travellingWaveProfile U η v z t) =
        fun z ↦ (fun w ↦ U (w + (-(η * v * t)))) (η * z) := by
    ext z
    simp only [travellingWaveProfile_apply]
    congr 1
    ring
  rw [hshift]
  have hcomp : ContDiff ℝ n (fun w ↦ U (w + (-(η * v * t)))) :=
    hU'.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_comp_const_mul_complex hcomp η x, iteratedDeriv_comp_add_const]
  dsimp only
  have hring : η * x + -(η * v * t) = η * (x - v * t) := by ring
  rw [hring]

/-- Exact identity relating the fifth-order KdV PDE operator on $u(x, t) = U(\eta(x - vt))$
to the travelling-wave ODE operator scaled by $\eta$. -/
theorem fifthOrderKdVOperator_travellingWaveProfile {U : ℝ → ℂ} (hU : ContDiff ℝ 5 U)
    (α β γ : ℂ) (η v x t : ℝ) :
    fifthOrderKdVOperator α β γ (travellingWaveProfile U η v) x t =
      (η : ℂ) * travellingWaveODEOperator α β γ η v U (travellingWaveVar η v x t) := by
  rw [fifthOrderKdVOperator_def, travellingWaveODEOperator_def]
  have ht : deriv (fun s ↦ travellingWaveProfile U η v x s) t =
      (-(η * v) : ℝ) • deriv U (η * (x - v * t)) :=
    (hasDerivAt_travellingWave_time hU η v x t).deriv
  have hx1 := iteratedDeriv_travellingWave_space hU (by decide : 1 ≤ 5) η v x t
  have hx3 := iteratedDeriv_travellingWave_space hU (by decide : 3 ≤ 5) η v x t
  have hx5 := iteratedDeriv_travellingWave_space hU (by decide : 5 ≤ 5) η v x t
  rw [ht, hx1, hx3, hx5]
  have h1 : deriv U (η * (x - v * t)) = iteratedDeriv 1 U (η * (x - v * t)) := by
    rw [iteratedDeriv_one]
  rw [h1]
  simp only [travellingWaveProfile_apply, travellingWaveVar_apply, Complex.real_smul,
    Complex.ofReal_neg, Complex.ofReal_mul]
  ring

/-- Any $C^5$ solution $U$ of the travelling-wave ODE (Eq. (3)) yields a classical solution
$u(x, t) = U(\eta(x - vt))$ of the fifth-order KdV-type PDE (Eq. (1)). -/
theorem isFifthOrderKdVSol_travellingWaveProfile {α β γ : ℂ} {η v : ℝ} {U : ℝ → ℂ}
    (hODE : IsTravellingWaveODESol α β γ η v U) :
    IsFifthOrderKdVSol α β γ (travellingWaveProfile U η v) := by
  rcases hODE with ⟨hU, hEq⟩
  refine ⟨fun t ↦ contDiff_travellingWave_space hU η v t, ?_, ?_⟩
  · intro x t
    exact (hasDerivAt_travellingWave_time hU η v x t).differentiableAt
  · intro x t
    rw [fifthOrderKdVOperator_travellingWaveProfile hU α β γ η v x t,
      hEq (travellingWaveVar η v x t), mul_zero]

/-- Conversely, for $\eta \neq 0$, a $C^5$ travelling-wave profile $u(x, t) = U(\eta(x - vt))$
solving the fifth-order KdV-type PDE (Eq. (1)) satisfies the travelling-wave ODE (Eq. (3)). -/
theorem isTravellingWaveODESol_of_isFifthOrderKdVSol {α β γ : ℂ} {η v : ℝ} (hη : η ≠ 0)
    {U : ℝ → ℂ} (hU : ContDiff ℝ 5 U)
    (hPDE : IsFifthOrderKdVSol α β γ (travellingWaveProfile U η v)) :
    IsTravellingWaveODESol α β γ η v U := by
  refine ⟨hU, fun y ↦ ?_⟩
  have h0 := hPDE.2.2 (y / η) 0
  rw [fifthOrderKdVOperator_travellingWaveProfile hU α β γ η v (y / η) 0] at h0
  have hy : travellingWaveVar η v (y / η) 0 = y := by
    simp only [travellingWaveVar_apply, mul_zero, sub_zero]
    exact mul_div_cancel₀ y hη
  rw [hy] at h0
  have hηC : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  exact (mul_eq_zero.mp h0).resolve_left hηC

/-- Parity-time reversal (PT) conjugation $(\mathcal{PT} U)(y) = \overline{U(-y)}$ on
complex-valued wave profiles. -/
@[expose] def ptConjugate (U : ℝ → ℂ) (y : ℝ) : ℂ :=
  star (U (-y))

@[simp]
lemma ptConjugate_apply (U : ℝ → ℂ) (y : ℝ) :
    ptConjugate U y = star (U (-y)) :=
  rfl

/-- Predicate stating that $U : \mathbb{R} \to \mathbb{C}$ is PT-invariant with PT-eigenvalue
$\varepsilon \in \mathbb{C}$, i.e., $\overline{U(-y)} = \varepsilon U(y)$ for all
$y \in \mathbb{R}$. -/
@[expose] def IsPTInvariant (ε : ℂ) (U : ℝ → ℂ) : Prop :=
  ∀ y, ptConjugate U y = ε * U y

lemma isPTInvariant_iff (ε : ℂ) (U : ℝ → ℂ) :
    IsPTInvariant ε U ↔ ∀ y, ptConjugate U y = ε * U y :=
  Iff.rfl

/-- A real-valued even function has PT-eigenvalue $+1$. -/
theorem isPTInvariant_one_of_real_even {f : ℝ → ℝ} (heven : ∀ y, f (-y) = f y) :
    IsPTInvariant 1 (fun y ↦ (f y : ℂ)) := by
  intro y
  simp [heven y]

/-- A real-valued odd function has PT-eigenvalue $-1$. -/
theorem isPTInvariant_neg_one_of_real_odd {f : ℝ → ℝ} (hodd : ∀ y, f (-y) = -f y) :
    IsPTInvariant (-1) (fun y ↦ (f y : ℂ)) := by
  intro y
  simp [hodd y]

/-- A complex wave profile $U(y) = f(y) + i g(y)$ with $f$ real even and $g$ real odd is
PT-invariant with PT-eigenvalue $+1$. -/
theorem isPTInvariant_one_of_even_odd {f g : ℝ → ℝ}
    (heven : ∀ y, f (-y) = f y) (hodd : ∀ y, g (-y) = -g y) :
    IsPTInvariant 1 (fun y ↦ (f y : ℂ) + Complex.I * (g y : ℂ)) := by
  intro y
  simp only [ptConjugate_apply, map_add, map_mul, map_neg, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I, heven y, hodd y, Complex.ofReal_neg, one_mul]
  ring

/-- A complex wave profile $U(y) = f(y) + i g(y)$ with $f$ real odd and $g$ real even is
PT-invariant with PT-eigenvalue $-1$. -/
theorem isPTInvariant_neg_one_of_odd_even {f g : ℝ → ℝ}
    (hodd : ∀ y, f (-y) = -f y) (heven : ∀ y, g (-y) = g y) :
    IsPTInvariant (-1) (fun y ↦ (f y : ℂ) + Complex.I * (g y : ℂ)) := by
  intro y
  simp only [ptConjugate_apply, map_add, map_mul, map_neg, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, hodd y, heven y, Complex.ofReal_neg, neg_one_mul]
  ring

end Papers.arxiv_2512_12173
