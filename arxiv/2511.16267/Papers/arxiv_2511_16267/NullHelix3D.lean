module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, "On the invariant trajectories
   of lightlike paths near central potential singularities in semi-Riemannian manifolds of index
   2", arXiv:2511.16267, https://arxiv.org/abs/2511.16267. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16267.ScreenBundle
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Null Helices in 3D Semi-Riemannian Manifolds of Index 2

Formalization of Section 3 (first part: null Frenet equations and Theorem 3.1) of Fatma Almaz's
manuscript *Some discussions on null helices in 3D semi-Riemannian manifold* (`arXiv:2511.16267`).

For a smooth null curve $\gamma$ with velocity $\zeta = d\gamma/dt$ in a $3$-dimensional
semi-Riemannian manifold $(M^3_2, g)$ of index $2$, the null Frenet frame $\{\zeta, N, W\}$
consists of two null vectors $\zeta, N$ with $g(\zeta, N) = 1$ and a unit timelike screen vector
$W$ ($g(W, W) = -1$, $g(\zeta, W) = g(N, W) = 0$) satisfying the null Frenet equations (Eq. 3.1):
$$\nabla_\zeta \zeta = h\zeta + k_1 W, \qquad
  \nabla_\zeta N = -hN + k_2 W, \qquad
  \nabla_\zeta W = k_2 \zeta + k_1 N.$$

We provide both global (`ℝ`) and local (open subset `s : Set ℝ`) predicates, smoothness and
coordinate-differentiability results for iterated Levi-Civita covariant derivatives along smooth
curves, and both directions of **Theorem 3.1**:
1. **Forward direction** (`theorem_3_1_forward`, `alongCurve_three_zeta_of_nullFrenet3D`,
   `inner_formulas_of_nullFrenet3D`, `alongCurve_three_zeta_eq_inner_of_nullFrenet3D`): when the
   curvature functions $h, k_1, k_2$ are constant, $\zeta$ satisfies the third-order linear
   covariant differential equation $\nabla_\zeta \nabla_\zeta \nabla_\zeta \zeta =
   (h^2 + 2k_1 k_2)\nabla_\zeta \zeta$ (Eq. 3.2), the metric inner products equal
   $g(\nabla_\zeta \zeta, \nabla_\zeta \zeta) = -k_1^2 < 0$,
   $g(\nabla_\zeta N, \nabla_\zeta N) = -k_2^2 < 0$,
   $g(\nabla_\zeta W, \nabla_\zeta W) = 2k_1 k_2$, and
   $g(\nabla_\zeta \zeta, \nabla_\zeta N) = -h^2 - k_1 k_2$, and Eq. (3.3) holds.
2. **Converse direction** (`exists_nullFrenetFrame3D_of_third_covDeriv_eq`, Eqs. 3.4–3.19): any
   non-geodesic smooth null curve $\gamma$ in $M^3_2$ satisfying
   $\nabla_\zeta \nabla_\zeta \nabla_\zeta \zeta = c\nabla_\zeta \zeta$ for a constant
   $c \in \mathbb{R}$ with $g(\nabla_\zeta \zeta, \nabla_\zeta \zeta) \ne 0$ has constant negative
   acceleration norm $g(\nabla_\zeta \zeta, \nabla_\zeta \zeta) = -K_1^2 < 0$ and is a null helix
   (`IsNullHelix3D`) with constant curvatures $H, K_1, K_2$ satisfying $H^2 + 2K_1 K_2 = c$.

## Main declarations

* `Papers.arxiv_2511_16267.IsNullFrenetFrame3D`,
  `Papers.arxiv_2511_16267.IsNullFrenetFrame3DOn`,
  `Papers.arxiv_2511_16267.HasNullFrenetEquations3D`,
  `Papers.arxiv_2511_16267.HasNullFrenetEquations3DOn`,
  `Papers.arxiv_2511_16267.IsNullCurveOn`, `Papers.arxiv_2511_16267.IsNullHelix3D`,
  `Papers.arxiv_2511_16267.IsNullHelix3DOn`.
* `Papers.arxiv_2511_16267.contMDiffOn_totalSpaceMk_curveVelocity`,
  `Papers.arxiv_2511_16267.contMDiff_totalSpaceMk_curveVelocity`,
  `Papers.arxiv_2511_16267.contMDiffOn_totalSpaceMk_alongCurve`,
  `Papers.arxiv_2511_16267.contMDiff_totalSpaceMk_alongCurve`,
  `Papers.arxiv_2511_16267.differentiableAt_sectionCoord_of_contMDiffOn`,
  `Papers.arxiv_2511_16267.differentiableAt_sectionCoord_alongCurve_curveVelocity`,
  `Papers.arxiv_2511_16267.differentiableAt_sectionCoord_alongCurve_two_curveVelocity`.
* `Papers.arxiv_2511_16267.alongCurve_two_zeta_of_nullFrenet3DOn`,
  `Papers.arxiv_2511_16267.alongCurve_three_zeta_of_nullFrenet3DOn`,
  `Papers.arxiv_2511_16267.alongCurve_two_zeta_of_nullFrenet3D`,
  `Papers.arxiv_2511_16267.alongCurve_three_zeta_of_nullFrenet3D` (Theorem 3.1, Eq. 3.2),
  `Papers.arxiv_2511_16267.inner_formulas_of_nullFrenet3D`,
  `Papers.arxiv_2511_16267.alongCurve_three_zeta_eq_inner_of_nullFrenet3D` (Theorem 3.1, Eq. 3.3),
  `Papers.arxiv_2511_16267.theorem_3_1_forward`.
* `Papers.arxiv_2511_16267.inner_alongCurve_two_zeta_alongCurve_zeta_eq_zero` (Eq. 3.4),
  `Papers.arxiv_2511_16267.inner_alongCurve_two_zeta_alongCurve_zeta_eq_zero_leviCivita`,
  `Papers.arxiv_2511_16267.inner_alongCurve_zeta_neg_of_index_two`,
  `Papers.arxiv_2511_16267.exists_nullFrenetFrame3D_of_third_covDeriv_eq`
  (Theorem 3.1 converse, Eqs. 3.5–3.19).

## Source correspondence

* `Special_Curves_in_Lightlike_Cone_5-Space.tex`
  (`arXiv:2511.16267`):
  - Section 2 (line 150) & Section 3, Eq. (3.1) (lines 361–382): `IsNullCurveOn`,
    `IsNullFrenetFrame3D`, `IsNullFrenetFrame3DOn`, `HasNullFrenetEquations3D`,
    `HasNullFrenetEquations3DOn`, `IsNullHelix3D`, `IsNullHelix3DOn`.
  - Section 3, Theorem 3.1, Eqs. (3.2)–(3.3) (lines 387–416):
    `theorem_3_1_forward`, `alongCurve_three_zeta_of_nullFrenet3D`,
    `inner_formulas_of_nullFrenet3D`, `alongCurve_three_zeta_eq_inner_of_nullFrenet3D`.
  - Section 3, Theorem 3.1 proof, Eqs. (3.4)–(3.19) (lines 418–549):
    `inner_alongCurve_two_zeta_alongCurve_zeta_eq_zero`,
    `inner_alongCurve_zeta_neg_of_index_two`,
    `exists_nullFrenetFrame3D_of_third_covDeriv_eq`.

## Formalization notes

In `Special_Curves_in_Lightlike_Cone_5-Space.tex`
(`arXiv:2511.16267`):

* `theorem_3_1_forward` requires `k₁ ≠ 0` and `k₂ ≠ 0` (omitted in `.tex:387-416`, strictly
  needed for `g(∇_ζ ζ, ∇_ζ ζ) < 0` and `g(∇_ζ N, ∇_ζ N) < 0`, while
  `alongCurve_three_zeta_of_nullFrenet3D`, `alongCurve_three_zeta_eq_inner_of_nullFrenet3D`, and
  `inner_formulas_of_nullFrenet3D` hold unconditionally on `k₁, k₂`), and generalizes `.tex:390`
  by omitting `h ≠ 0`.
* `exists_nullFrenetFrame3D_of_third_covDeriv_eq` adds
  `hne0 : g (γ 0) (∇_ζ ζ 0) (∇_ζ ζ 0) ≠ 0`, which is introduced mid-proof at `.tex:442` though
  omitted in the converse statement at `.tex:413-415`.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Manifold QuadraticForm Set TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2511_16267

section Definitions3D

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A pair of tangent vector fields `(N, W)` along a curve `γ : ℝ → M` forms a *3D null Frenet
frame* `{ζ, N, W}` (with `ζ t = curveVelocity I γ t`) at parameter `t` with respect to `g` if
`ζ t` and `N t` are null vectors with `g(ζ, N) = 1`, `W t` is a unit timelike screen vector
(`g(W, W) = -1`), and `W t` is `g`-orthogonal to both `ζ t` and `N t`. -/
def IsNullFrenetFrame3DAt (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (t : ℝ) : Prop :=
  let ζ := curveVelocity I γ t
  g (γ t) ζ ζ = 0 ∧ g (γ t) (N t) (N t) = 0 ∧ g (γ t) ζ (N t) = 1 ∧
    g (γ t) (W t) (W t) = -1 ∧ g (γ t) ζ (W t) = 0 ∧ g (γ t) (N t) (W t) = 0

/-- Definitional unfolding of `IsNullFrenetFrame3DAt`. -/
theorem isNullFrenetFrame3DAt_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    IsNullFrenetFrame3DAt g γ N W t =
      let ζ := curveVelocity I γ t
      (g (γ t) ζ ζ = 0 ∧ g (γ t) (N t) (N t) = 0 ∧ g (γ t) ζ (N t) = 1 ∧
        g (γ t) (W t) (W t) = -1 ∧ g (γ t) ζ (W t) = 0 ∧ g (γ t) (N t) (W t) = 0) := rfl

/-- Equivalence unfolding `IsNullFrenetFrame3DAt`. -/
@[simp, grind =]
theorem isNullFrenetFrame3DAt_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    IsNullFrenetFrame3DAt g γ N W t ↔
      let ζ := curveVelocity I γ t
      g (γ t) ζ ζ = 0 ∧ g (γ t) (N t) (N t) = 0 ∧ g (γ t) ζ (N t) = 1 ∧
        g (γ t) (W t) (W t) = -1 ∧ g (γ t) ζ (W t) = 0 ∧ g (γ t) (N t) (W t) = 0 := Iff.rfl

/-- A smooth regular null curve `γ : ℝ → M` on a parameter set `s : Set ℝ` in `(M, g)`: `γ` is
`C^∞` on `s` and its velocity `ζ = dγ/dt` is nonzero and null at every `t ∈ s`. -/
def IsNullCurveOn (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s ∧
    ∀ t ∈ s, curveVelocity I γ t ≠ 0 ∧ g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 0

/-- Definitional unfolding of `IsNullCurveOn`. -/
theorem isNullCurveOn_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) :
    IsNullCurveOn g γ s =
      (ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s ∧
        ∀ t ∈ s, curveVelocity I γ t ≠ 0 ∧
          g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 0) := rfl

/-- Equivalence unfolding `IsNullCurveOn`. -/
@[simp, grind =]
theorem isNullCurveOn_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) :
    IsNullCurveOn g γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s ∧
        ∀ t ∈ s, curveVelocity I γ t ≠ 0 ∧
          g (γ t) (curveVelocity I γ t) (curveVelocity I γ t) = 0 := Iff.rfl

/-- A pair `(N, W)` along `γ : ℝ → M` is a *3D null Frenet frame* along `γ` if
`IsNullFrenetFrame3DAt g γ N W t` holds for every `t : ℝ`. -/
def IsNullFrenetFrame3D (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) : Prop :=
  ∀ t : ℝ, IsNullFrenetFrame3DAt g γ N W t

/-- Definitional unfolding of `IsNullFrenetFrame3D`. -/
theorem isNullFrenetFrame3D_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) :
    IsNullFrenetFrame3D g γ N W = ∀ t : ℝ, IsNullFrenetFrame3DAt g γ N W t := rfl

/-- Equivalence unfolding `IsNullFrenetFrame3D`. -/
@[simp, grind =]
theorem isNullFrenetFrame3D_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) :
    IsNullFrenetFrame3D g γ N W ↔ ∀ t : ℝ, IsNullFrenetFrame3DAt g γ N W t := Iff.rfl

/-- A pair `(N, W)` along `γ : ℝ → M` is a *3D null Frenet frame on `s`* if
`IsNullFrenetFrame3DAt g γ N W t` holds for every `t ∈ s`. -/
def IsNullFrenetFrame3DOn (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, IsNullFrenetFrame3DAt g γ N W t

/-- Definitional unfolding of `IsNullFrenetFrame3DOn`. -/
theorem isNullFrenetFrame3DOn_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) :
    IsNullFrenetFrame3DOn g γ N W s = ∀ t ∈ s, IsNullFrenetFrame3DAt g γ N W t := rfl

/-- Equivalence unfolding `IsNullFrenetFrame3DOn`. -/
@[simp, grind =]
theorem isNullFrenetFrame3DOn_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (s : Set ℝ) :
    IsNullFrenetFrame3DOn g γ N W s ↔ ∀ t ∈ s, IsNullFrenetFrame3DAt g γ N W t := Iff.rfl

variable [FiniteDimensional ℝ E]

/-- **Equation (3.1)**: A frame `{ζ, N, W}` along `γ : ℝ → M` satisfies the *3D null Frenet
equations* with respect to a covariant derivative `cov` and curvature functions `h, k₁, k₂ : ℝ → ℝ`
if `∇_ζ ζ = h ζ + k₁ W`, `∇_ζ N = -h N + k₂ W`, and `∇_ζ W = k₂ ζ + k₁ N` for all `t : ℝ`. -/
def HasNullFrenetEquations3D (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (h k₁ k₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    let ζ := curveVelocity I γ
    alongCurve cov γ ζ t = h t • ζ t + k₁ t • W t ∧
    alongCurve cov γ N t = (-h t) • N t + k₂ t • W t ∧
    alongCurve cov γ W t = k₂ t • ζ t + k₁ t • N t

/-- Definitional unfolding of `HasNullFrenetEquations3D`. -/
theorem hasNullFrenetEquations3D_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (h k₁ k₂ : ℝ → ℝ) :
    HasNullFrenetEquations3D cov γ N W h k₁ k₂ =
      (∀ t : ℝ,
        let ζ := curveVelocity I γ
        alongCurve cov γ ζ t = h t • ζ t + k₁ t • W t ∧
        alongCurve cov γ N t = (-h t) • N t + k₂ t • W t ∧
        alongCurve cov γ W t = k₂ t • ζ t + k₁ t • N t) := rfl

/-- Equivalence unfolding `HasNullFrenetEquations3D`. -/
@[simp, grind =]
theorem hasNullFrenetEquations3D_iff
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (h k₁ k₂ : ℝ → ℝ) :
    HasNullFrenetEquations3D cov γ N W h k₁ k₂ ↔
      ∀ t : ℝ,
        let ζ := curveVelocity I γ
        alongCurve cov γ ζ t = h t • ζ t + k₁ t • W t ∧
        alongCurve cov γ N t = (-h t) • N t + k₂ t • W t ∧
        alongCurve cov γ W t = k₂ t • ζ t + k₁ t • N t := Iff.rfl

/-- Local version of `HasNullFrenetEquations3D` on a parameter set `s : Set ℝ`. -/
def HasNullFrenetEquations3DOn (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (h k₁ k₂ : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    let ζ := curveVelocity I γ
    alongCurve cov γ ζ t = h t • ζ t + k₁ t • W t ∧
    alongCurve cov γ N t = (-h t) • N t + k₂ t • W t ∧
    alongCurve cov γ W t = k₂ t • ζ t + k₁ t • N t

/-- Definitional unfolding of `HasNullFrenetEquations3DOn`. -/
theorem hasNullFrenetEquations3DOn_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (h k₁ k₂ : ℝ → ℝ) (s : Set ℝ) :
    HasNullFrenetEquations3DOn cov γ N W h k₁ k₂ s =
      (∀ t ∈ s,
        let ζ := curveVelocity I γ
        alongCurve cov γ ζ t = h t • ζ t + k₁ t • W t ∧
        alongCurve cov γ N t = (-h t) • N t + k₂ t • W t ∧
        alongCurve cov γ W t = k₂ t • ζ t + k₁ t • N t) := rfl

/-- Equivalence unfolding `HasNullFrenetEquations3DOn`. -/
@[simp, grind =]
theorem hasNullFrenetEquations3DOn_iff
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (γ : ℝ → M) (N W : ∀ t, TangentSpace I (γ t)) (h k₁ k₂ : ℝ → ℝ) (s : Set ℝ) :
    HasNullFrenetEquations3DOn cov γ N W h k₁ k₂ s ↔
      ∀ t ∈ s,
        let ζ := curveVelocity I γ
        alongCurve cov γ ζ t = h t • ζ t + k₁ t • W t ∧
        alongCurve cov γ N t = (-h t) • N t + k₂ t • W t ∧
        alongCurve cov γ W t = k₂ t • ζ t + k₁ t • N t := Iff.rfl

/-- A regular null curve `γ : ℝ → M` is a *null helix* in `(M, g)` with constant curvatures
`(h, k₁, k₂ : ℝ)` if it admits a smooth 3D null Frenet frame `(N, W)` satisfying the 3D null
Frenet equations (3.1) with constant curvature functions `h, k₁, k₂`. -/
def IsNullHelix3D (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (h k₁ k₂ : ℝ) : Prop :=
  IsNullCurve g γ ∧
    ∃ N W : ∀ t, TangentSpace I (γ t),
      (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t) ∧
      (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) ∧
      IsNullFrenetFrame3D g γ N W ∧
      HasNullFrenetEquations3D g.leviCivitaConnection γ N W
        (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂)

/-- Definitional unfolding of `IsNullHelix3D`. -/
theorem isNullHelix3D_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (h k₁ k₂ : ℝ) :
    IsNullHelix3D g γ h k₁ k₂ =
      (IsNullCurve g γ ∧
        ∃ N W : ∀ t, TangentSpace I (γ t),
          (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t) ∧
          (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) ∧
          IsNullFrenetFrame3D g γ N W ∧
          HasNullFrenetEquations3D g.leviCivitaConnection γ N W
            (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂)) := rfl

/-- Equivalence unfolding `IsNullHelix3D`. -/
@[simp, grind =]
theorem isNullHelix3D_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (h k₁ k₂ : ℝ) :
    IsNullHelix3D g γ h k₁ k₂ ↔
      IsNullCurve g γ ∧
        ∃ N W : ∀ t, TangentSpace I (γ t),
          (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t) ∧
          (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) ∧
          IsNullFrenetFrame3D g γ N W ∧
          HasNullFrenetEquations3D g.leviCivitaConnection γ N W
            (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) := Iff.rfl

/-- Local version of `IsNullHelix3D` on a parameter set `s : Set ℝ` with `C^∞` frame lifts. -/
def IsNullHelix3DOn (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) (h k₁ k₂ : ℝ) : Prop :=
  IsNullCurveOn g γ s ∧
    ∃ N W : ∀ t, TangentSpace I (γ t),
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (N r)) s ∧
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s ∧
      IsNullFrenetFrame3DOn g γ N W s ∧
      HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
        (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) s

/-- Definitional unfolding of `IsNullHelix3DOn`. -/
theorem isNullHelix3DOn_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) (h k₁ k₂ : ℝ) :
    IsNullHelix3DOn g γ s h k₁ k₂ =
      (IsNullCurveOn g γ s ∧
        ∃ N W : ∀ t, TangentSpace I (γ t),
          ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (N r)) s ∧
          ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s ∧
          IsNullFrenetFrame3DOn g γ N W s ∧
          HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
            (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) s) := rfl

/-- Equivalence unfolding `IsNullHelix3DOn`. -/
@[simp, grind =]
theorem isNullHelix3DOn_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) (h k₁ k₂ : ℝ) :
    IsNullHelix3DOn g γ s h k₁ k₂ ↔
      IsNullCurveOn g γ s ∧
        ∃ N W : ∀ t, TangentSpace I (γ t),
          ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (N r)) s ∧
          ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (W r)) s ∧
          IsNullFrenetFrame3DOn g γ N W s ∧
          HasNullFrenetEquations3DOn g.leviCivitaConnection γ N W
            (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) s := Iff.rfl

end Definitions3D

/-! ### 1. Smoothness of Velocities and Iterated Covariant Derivatives Along Smooth Curves -/

section SmoothnessAlongCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coordinate differentiability of `curveVelocity I γ` for a `C^∞` curve `γ : ℝ → M`. -/
theorem differentiableAt_sectionCoord_curveVelocity
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t := by
  have h1 := differentiableWithinAt_sectionCoord_curveVelocityWithin γ uniqueDiffOn_univ
    ((hγ.of_le (by norm_num)).contMDiffOn) (mem_univ t)
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
  rw [differentiableWithinAt_univ, curveVelocityWithin_univ] at h1
  exact h1

/-- Smoothness of the velocity lift `r ↦ (γ r, curveVelocity I γ r)` on an open set `s`. -/
theorem contMDiffOn_totalSpaceMk_curveVelocity
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) s := by
  have hadd : (∞ : ℕ∞ω) + 1 = ∞ := by simp
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa only [hadd] using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro t ht
  have hx : γ t ∈ (trivializationAt E (TangentSpace I) (γ t)).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hγ' : ContMDiffOn 𝓘(ℝ, ℝ) I ((∞ : ℕ∞ω) + 1) γ s := by simpa only [hadd] using hγ
  have hcoord : ContDiffWithinAt ℝ ∞
      (sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t)) s t :=
    contDiffWithinAt_sectionCoord_curveVelocityWithin γ hs.uniqueDiffOn hγ' ht hx
  have heq : sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t) =ᶠ[nhdsWithin t s]
      sectionCoord ℝ (F := E) γ (curveVelocityWithin I γ s) (γ t) := by
    filter_upwards [nhdsWithin_le_nhds (hs.mem_nhds ht)] with r hr
    rw [sectionCoord_apply, sectionCoord_apply,
      curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr)]
  exact (contDiffWithinAt_sectionCoord_iff γ (curveVelocity I γ) (hγ t ht) hx).1
    (hcoord.congr_of_eventuallyEq_of_mem heq ht)

/-- Global smoothness of the velocity lift `r ↦ (γ r, curveVelocity I γ r)`. -/
theorem contMDiff_totalSpaceMk_curveVelocity
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) :=
  contMDiffOn_univ.mp (contMDiffOn_totalSpaceMk_curveVelocity isOpen_univ hγ.contMDiffOn)

/-- Coordinate differentiability of a `C^∞` tangent-bundle lift along `γ` on an open set `s`. -/
theorem differentiableAt_sectionCoord_of_contMDiffOn
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by norm_num)
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact differentiableAt_sectionCoord γ V
    (((hV t ht).contMDiffAt (hs.mem_nhds ht)).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))

/-- Coordinate differentiability of a globally `C^∞` tangent-bundle lift along `γ`. -/
theorem differentiableAt_sectionCoord_of_contMDiff
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (V r))) (t : ℝ) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ V (γ t)) t :=
  differentiableAt_sectionCoord_of_contMDiffOn isOpen_univ (mem_univ t) hV.contMDiffOn

/-- Coordinate differentiability of `curveVelocity I γ` on an open set `s`. -/
theorem differentiableAt_sectionCoord_curveVelocityOn
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) :
    DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t :=
  differentiableAt_sectionCoord_of_contMDiffOn hs ht
    (contMDiffOn_totalSpaceMk_curveVelocity hs hγ)

variable [FiniteDimensional ℝ E]

/-- Smoothness of the Levi-Civita covariant derivative along `γ` on an open set `s`. -/
theorem contMDiffOn_totalSpaceMk_alongCurve
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)} {s : Set ℝ} (hs : IsOpen s)
    (hV : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurve g.leviCivitaConnection γ V r)) s := by
  have hadd : (∞ : ℕ∞ω) + 1 = ∞ := by simp
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by norm_num)
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa only [hadd] using ‹IsManifold I ∞ M›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I := by
    simpa only [hadd] using ‹ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I›
  have : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have hcov : ∀ x : M, ContMDiffCovariantDerivativeOn E ∞ g.leviCivitaConnection.toFun
      (trivializationAt E (TangentSpace I) x).baseSet := fun x ↦
    ⟨fun hY ↦ g.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn le_rfl
      (trivializationAt E (TangentSpace I) x).open_baseSet hY⟩
  have hV' : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ((∞ : ℕ∞ω) + 1)
      (fun r ↦ TotalSpace.mk' E (γ r) (V r)) s := by simpa only [hadd] using hV
  have hw := contMDiffOn_alongCurveWithin g.leviCivitaConnection γ V hcov hs.uniqueDiffOn hV'
  refine hw.congr fun r hr ↦ ?_
  rw [alongCurveWithin_of_mem_nhds g.leviCivitaConnection γ V (hs.mem_nhds hr)]

/-- Global smoothness of the Levi-Civita covariant derivative along `γ`. -/
theorem contMDiff_totalSpaceMk_alongCurve
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {V : ∀ t, TangentSpace I (γ t)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (V r))) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun r ↦ TotalSpace.mk' E (γ r) (alongCurve g.leviCivitaConnection γ V r)) :=
  contMDiffOn_univ.mp (contMDiffOn_totalSpaceMk_alongCurve g isOpen_univ hV.contMDiffOn)

/-- Coordinate differentiability of `∇_ζ ζ` on an open set `s`. -/
theorem differentiableAt_sectionCoord_alongCurve_curveVelocityOn
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ
        (alongCurve g.leviCivitaConnection γ (curveVelocity I γ)) (γ t)) t :=
  differentiableAt_sectionCoord_of_contMDiffOn hs ht
    (contMDiffOn_totalSpaceMk_alongCurve g hs (contMDiffOn_totalSpaceMk_curveVelocity hs hγ))

/-- Coordinate differentiability of `∇_ζ ζ` along a globally `C^∞` curve `γ`. -/
theorem differentiableAt_sectionCoord_alongCurve_curveVelocity
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ
        (alongCurve g.leviCivitaConnection γ (curveVelocity I γ)) (γ t)) t :=
  differentiableAt_sectionCoord_alongCurve_curveVelocityOn g isOpen_univ (mem_univ t) hγ.contMDiffOn

/-- Coordinate differentiability of `∇_ζ ∇_ζ ζ` on an open set `s`. -/
theorem differentiableAt_sectionCoord_alongCurve_two_curveVelocityOn
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hs : IsOpen s) (ht : t ∈ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ
        (alongCurve g.leviCivitaConnection γ
          (alongCurve g.leviCivitaConnection γ (curveVelocity I γ))) (γ t)) t :=
  differentiableAt_sectionCoord_of_contMDiffOn hs ht
    (contMDiffOn_totalSpaceMk_alongCurve g hs
      (contMDiffOn_totalSpaceMk_alongCurve g hs (contMDiffOn_totalSpaceMk_curveVelocity hs hγ)))

/-- Coordinate differentiability of `∇_ζ ∇_ζ ζ` along a globally `C^∞` curve `γ`. -/
theorem differentiableAt_sectionCoord_alongCurve_two_curveVelocity
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (t : ℝ) :
    DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ
        (alongCurve g.leviCivitaConnection γ
          (alongCurve g.leviCivitaConnection γ (curveVelocity I γ))) (γ t)) t :=
  differentiableAt_sectionCoord_alongCurve_two_curveVelocityOn g isOpen_univ (mem_univ t)
    hγ.contMDiffOn

end SmoothnessAlongCurve

/-! ### 2. Theorem 3.1 (Forward Direction): Higher Covariant Derivatives and Metric Pairings -/

section ForwardTheorem31

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local second covariant derivative `∇_ζ ∇_ζ ζ` on an open set `s` along a null Frenet frame
with constant curvatures `h, k₁, k₂`. -/
theorem alongCurve_two_zeta_of_nullFrenet3DOn
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {N W : ∀ t, TangentSpace I (γ t)} {h k₁ k₂ : ℝ} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hζ_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t)
    (hW_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hfrenet : HasNullFrenetEquations3DOn cov γ N W (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) s) :
    alongCurve cov γ (alongCurve cov γ (curveVelocity I γ)) t =
      (h ^ 2 + k₁ * k₂) • curveVelocity I γ t + (h * k₁) • W t + (k₁ ^ 2) • N t := by
  let ζ := curveVelocity I γ
  have heq1 : ∀ᶠ r in nhds t, alongCurve cov γ ζ r = h • ζ r + k₁ • W r :=
    Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦ (hfrenet r hr).1
  rw [alongCurve_congr cov γ (alongCurve cov γ ζ) heq1]
  have hsc1 : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ h • ζ r) (γ t)) t := by
    rw [sectionCoord_fun_smul]; exact (differentiableAt_const h).smul hζ_coord
  have hsc2 : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ k₁ • W r) (γ t)) t := by
    rw [sectionCoord_fun_smul]; exact (differentiableAt_const k₁).smul hW_coord
  rw [alongCurve_add cov γ (fun r ↦ h • ζ r) (fun r ↦ k₁ • W r) hsc1 hsc2,
    alongCurve_const_smul, alongCurve_const_smul]
  obtain ⟨hFζ, _, hFW⟩ := hfrenet t ht
  rw [hFζ, hFW]
  simp only [smul_add, smul_smul]
  have hc1 : h * h = h ^ 2 := by ring
  have hc2 : k₁ * k₁ = k₁ ^ 2 := by ring
  rw [hc1, hc2]
  module

/-- Second covariant derivative `∇_ζ ∇_ζ ζ` along a null Frenet frame with constant curvatures
`h, k₁, k₂`: `∇_ζ² ζ = (h² + k₁ k₂) ζ + (h k₁) W + k₁² N`. -/
theorem alongCurve_two_zeta_of_nullFrenet3D
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {N W : ∀ t, TangentSpace I (γ t)} {h k₁ k₂ : ℝ}
    (hζ_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t)
    (hW_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hfrenet : HasNullFrenetEquations3D cov γ N W (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂))
    (t : ℝ) :
    alongCurve cov γ (alongCurve cov γ (curveVelocity I γ)) t =
      (h ^ 2 + k₁ * k₂) • curveVelocity I γ t + (h * k₁) • W t + (k₁ ^ 2) • N t :=
  alongCurve_two_zeta_of_nullFrenet3DOn isOpen_univ (mem_univ t) (hζ_coord t) (hW_coord t)
    fun r _ ↦ hfrenet r

/-- Local third covariant derivative `∇_ζ ∇_ζ ∇_ζ ζ = (h² + 2 k₁ k₂) ∇_ζ ζ` on an open set `s`. -/
theorem alongCurve_three_zeta_of_nullFrenet3DOn
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {N W : ∀ t, TangentSpace I (γ t)} {h k₁ k₂ : ℝ} {s : Set ℝ} {t : ℝ}
    (hs : IsOpen s) (ht : t ∈ s)
    (hζ_coord : ∀ r ∈ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ r)) r)
    (hN_coord : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t)
    (hW_coord : ∀ r ∈ s, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ r)) r)
    (hfrenet : HasNullFrenetEquations3DOn cov γ N W (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) s) :
    alongCurve cov γ (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ))) t =
      (h ^ 2 + 2 * k₁ * k₂) • alongCurve cov γ (curveVelocity I γ) t := by
  let ζ := curveVelocity I γ
  let a : ℝ := h ^ 2 + k₁ * k₂
  let b : ℝ := h * k₁
  let c : ℝ := k₁ ^ 2
  have heq2 : ∀ᶠ r in nhds t,
      alongCurve cov γ (alongCurve cov γ ζ) r = (a • ζ r + b • W r) + c • N r :=
    Filter.eventually_of_mem (hs.mem_nhds ht) fun r hr ↦
      alongCurve_two_zeta_of_nullFrenet3DOn hs hr (hζ_coord r hr) (hW_coord r hr) hfrenet
  rw [alongCurve_congr cov γ (alongCurve cov γ (alongCurve cov γ ζ)) heq2]
  have hsc_a : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ a • ζ r) (γ t)) t := by
    rw [sectionCoord_fun_smul]; exact (differentiableAt_const a).smul (hζ_coord t ht)
  have hsc_b : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ b • W r) (γ t)) t := by
    rw [sectionCoord_fun_smul]; exact (differentiableAt_const b).smul (hW_coord t ht)
  have hsc_c : DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ c • N r) (γ t)) t := by
    rw [sectionCoord_fun_smul]; exact (differentiableAt_const c).smul hN_coord
  have hsc_ab :
      DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (fun r ↦ a • ζ r + b • W r) (γ t)) t := by
    rw [sectionCoord_fun_add]; exact hsc_a.add hsc_b
  rw [alongCurve_add cov γ (fun r ↦ a • ζ r + b • W r) (fun r ↦ c • N r) hsc_ab hsc_c,
    alongCurve_add cov γ (fun r ↦ a • ζ r) (fun r ↦ b • W r) hsc_a hsc_b,
    alongCurve_const_smul, alongCurve_const_smul, alongCurve_const_smul]
  obtain ⟨hFζ, hFN, hFW⟩ := hfrenet t ht
  rw [hFζ, hFN, hFW]
  simp only [a, b, c, smul_add, smul_smul]
  have hc_ζ : (h ^ 2 + k₁ * k₂) * h + h * k₁ * k₂ = (h ^ 2 + 2 * k₁ * k₂) * h := by ring
  have hc_W : (h ^ 2 + k₁ * k₂) * k₁ + k₁ ^ 2 * k₂ = (h ^ 2 + 2 * k₁ * k₂) * k₁ := by ring
  have hc_N : (h * k₁ * k₁ + k₁ ^ 2 * (-h)) • N t = 0 := by
    have h0 : h * k₁ * k₁ + k₁ ^ 2 * (-h) = 0 := by ring
    rw [h0, zero_smul]
  rw [← hc_ζ, ← hc_W]
  calc
    ((h ^ 2 + k₁ * k₂) * h) • curveVelocity I γ t + ((h ^ 2 + k₁ * k₂) * k₁) • W t +
        ((h * k₁ * k₂) • curveVelocity I γ t + (h * k₁ * k₁) • N t) +
      ((k₁ ^ 2 * -h) • N t + (k₁ ^ 2 * k₂) • W t)
        = ((h ^ 2 + k₁ * k₂) * h + h * k₁ * k₂) • curveVelocity I γ t +
            ((h ^ 2 + k₁ * k₂) * k₁ + k₁ ^ 2 * k₂) • W t +
            (h * k₁ * k₁ + k₁ ^ 2 * (-h)) • N t := by module
    _ = ((h ^ 2 + k₁ * k₂) * h + h * k₁ * k₂) • curveVelocity I γ t +
          ((h ^ 2 + k₁ * k₂) * k₁ + k₁ ^ 2 * k₂) • W t := by
        rw [hc_N, add_zero]

/-- **Theorem 3.1, Equation (3.2)**: Along a null curve `γ` with constant curvatures `h, k₁, k₂`,
`∇_ζ ∇_ζ ∇_ζ ζ = (h² + 2 k₁ k₂) ∇_ζ ζ`. -/
theorem alongCurve_three_zeta_of_nullFrenet3D
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {N W : ∀ t, TangentSpace I (γ t)} {h k₁ k₂ : ℝ}
    (hζ_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t)
    (hN_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t)
    (hW_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hfrenet : HasNullFrenetEquations3D cov γ N W (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂))
    (t : ℝ) :
    alongCurve cov γ (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ))) t =
      (h ^ 2 + 2 * k₁ * k₂) • alongCurve cov γ (curveVelocity I γ) t :=
  alongCurve_three_zeta_of_nullFrenet3DOn isOpen_univ (mem_univ t) (fun r _ ↦ hζ_coord r)
    (hN_coord t) (fun r _ ↦ hW_coord r) (fun r _ ↦ hfrenet r)

/-- **Theorem 3.1 (inner-product formulas)**: For any 3D null Frenet frame `{ζ, N, W}` satisfying
Eq. (3.1), `g(∇_ζ ζ, ∇_ζ ζ) = -k₁²`, `g(∇_ζ N, ∇_ζ N) = -k₂²`, `g(∇_ζ W, ∇_ζ W) = 2 k₁ k₂`,
`g(∇_ζ ζ, ∇_ζ N) = -h² - k₁ k₂`, and `g(ζ, N) = 1`. -/
theorem inner_formulas_of_nullFrenet3D
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {N W : ∀ t, TangentSpace I (γ t)} {h k₁ k₂ : ℝ → ℝ}
    (hframe : IsNullFrenetFrame3D g γ N W)
    (hfrenet : HasNullFrenetEquations3D cov γ N W h k₁ k₂)
    (t : ℝ) :
    let ζ := curveVelocity I γ
    g (γ t) (alongCurve cov γ ζ t) (alongCurve cov γ ζ t) = -(k₁ t ^ 2) ∧
    g (γ t) (alongCurve cov γ N t) (alongCurve cov γ N t) = -(k₂ t ^ 2) ∧
    g (γ t) (alongCurve cov γ W t) (alongCurve cov γ W t) = 2 * k₁ t * k₂ t ∧
    g (γ t) (alongCurve cov γ ζ t) (alongCurve cov γ N t) = -(h t ^ 2) - k₁ t * k₂ t ∧
    g (γ t) (ζ t) (N t) = 1 := by
  obtain ⟨hζζ, hNN, hζN, hWW, hζW, hNW⟩ := hframe t
  obtain ⟨hFζ, hFN, hFW⟩ := hfrenet t
  have hNζ : g (γ t) (N t) (curveVelocity I γ t) = 1 := (g.apply_comm (γ t) _ _).trans hζN
  have hWζ : g (γ t) (W t) (curveVelocity I γ t) = 0 := (g.apply_comm (γ t) _ _).trans hζW
  have hWN : g (γ t) (W t) (N t) = 0 := (g.apply_comm (γ t) _ _).trans hNW
  refine ⟨?_, ?_, ?_, ?_, hζN⟩
  · rw [hFζ]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hζζ, hζW, hWζ, hWW]
    ring
  · rw [hFN]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hNN, hNW, hWN, hWW]
    ring
  · rw [hFW]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hζζ, hζN, hNζ, hNN]
    ring
  · rw [hFζ, hFN]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hζN, hζW, hWN, hWW]
    ring

/-- **Theorem 3.1, Equation (3.3)**: For a null helix in `M^3_2`,
`∇_ζ ∇_ζ ∇_ζ ζ = (-g(∇_ζ ζ, ∇_ζ N) + (1 / 2) g(∇_ζ W, ∇_ζ W)) ∇_ζ ζ`. -/
theorem alongCurve_three_zeta_eq_inner_of_nullFrenet3D
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {γ : ℝ → M} {N W : ∀ t, TangentSpace I (γ t)} {h k₁ k₂ : ℝ}
    (hζ_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ (curveVelocity I γ) (γ t)) t)
    (hN_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t)
    (hW_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t)
    (hframe : IsNullFrenetFrame3D g γ N W)
    (hfrenet : HasNullFrenetEquations3D cov γ N W (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂))
    (t : ℝ) :
    let ζ := curveVelocity I γ
    alongCurve cov γ (alongCurve cov γ (alongCurve cov γ ζ)) t =
      (-g (γ t) (alongCurve cov γ ζ t) (alongCurve cov γ N t) +
        (1 / 2 : ℝ) * g (γ t) (alongCurve cov γ W t) (alongCurve cov γ W t)) •
        alongCurve cov γ ζ t := by
  intro ζ
  have h3 := alongCurve_three_zeta_of_nullFrenet3D hζ_coord hN_coord hW_coord hfrenet t
  obtain ⟨_, _, hWW, hζN, _⟩ := inner_formulas_of_nullFrenet3D hframe hfrenet t
  rw [h3, hζN, hWW]
  congr 1
  ring

/-- Unified forward direction for a null helix with nonzero constant curvatures `k₁, k₂`:
combining the third-order covariant differential equation, its inner-product form, all metric
pairings of covariant derivatives, and strict negativity of `g(∇_ζ ζ, ∇_ζ ζ)` and
`g(∇_ζ N, ∇_ζ N)`. -/
theorem theorem_3_1_forward
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} {h k₁ k₂ : ℝ}
    (hγ : IsNullHelix3D g γ h k₁ k₂) (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    ∃ N W : ∀ t, TangentSpace I (γ t),
      IsNullFrenetFrame3D g γ N W ∧
      HasNullFrenetEquations3D g.leviCivitaConnection γ N W
        (fun _ ↦ h) (fun _ ↦ k₁) (fun _ ↦ k₂) ∧
      ∀ t : ℝ,
        let cov := g.leviCivitaConnection
        let ζ := curveVelocity I γ
        alongCurve cov γ (alongCurve cov γ (alongCurve cov γ ζ)) t =
          (h ^ 2 + 2 * k₁ * k₂) • alongCurve cov γ ζ t ∧
        alongCurve cov γ (alongCurve cov γ (alongCurve cov γ ζ)) t =
          (-g (γ t) (alongCurve cov γ ζ t) (alongCurve cov γ N t) +
            (1 / 2 : ℝ) * g (γ t) (alongCurve cov γ W t) (alongCurve cov γ W t)) •
            alongCurve cov γ ζ t ∧
        g (γ t) (alongCurve cov γ ζ t) (alongCurve cov γ ζ t) = -(k₁ ^ 2) ∧
        g (γ t) (alongCurve cov γ ζ t) (alongCurve cov γ ζ t) < 0 ∧
        g (γ t) (alongCurve cov γ N t) (alongCurve cov γ N t) = -(k₂ ^ 2) ∧
        g (γ t) (alongCurve cov γ N t) (alongCurve cov γ N t) < 0 ∧
        g (γ t) (alongCurve cov γ W t) (alongCurve cov γ W t) = 2 * k₁ * k₂ ∧
        g (γ t) (alongCurve cov γ ζ t) (alongCurve cov γ N t) = -(h ^ 2) - k₁ * k₂ ∧
        g (γ t) (ζ t) (N t) = 1 := by
  obtain ⟨hnull, N, W, hN_coord, hW_coord, hframe, hfrenet⟩ := hγ
  have hζ_coord := Papers.arxiv_2511_16267.differentiableAt_sectionCoord_curveVelocity hnull.1
  refine ⟨N, W, hframe, hfrenet, fun t ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := inner_formulas_of_nullFrenet3D hframe hfrenet t
  exact ⟨alongCurve_three_zeta_of_nullFrenet3D hζ_coord hN_coord hW_coord hfrenet t,
    alongCurve_three_zeta_eq_inner_of_nullFrenet3D hζ_coord hN_coord hW_coord hframe hfrenet t,
    h1, by rw [h1]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hk₁),
    h2, by rw [h2]; exact neg_lt_zero.mpr (sq_pos_of_ne_zero hk₂),
    h3, h4, h5⟩

end ForwardTheorem31

/-! ### 3. Theorem 3.1 (Converse Direction): Constructing the Null Frenet Frame from Eq. (3.2) -/

section ConverseTheorem31

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Orthogonality of velocity and covariant acceleration along a null curve: `g(ζ, ∇_ζ ζ) = 0`. -/
theorem inner_curveVelocity_alongCurve_curveVelocity_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcompat : g.IsMetricCompatible cov) {γ : ℝ → M} (hγ : IsNullCurve g γ) (t : ℝ) :
    g (γ t) (curveVelocity I γ t) (alongCurve cov γ (curveVelocity I γ) t) = 0 := by
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ.1.mdifferentiable (by simp)) t
  have hζd := Papers.arxiv_2511_16267.differentiableAt_sectionCoord_curveVelocity hγ.1 t
  have hd := hcompat.deriv_apply_alongCurve hγd hζd hζd
  have hconst : (fun r ↦ g (γ r) (curveVelocity I γ r) (curveVelocity I γ r)) = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ (hγ.2 r).2
  rw [hconst, deriv_const] at hd
  have hcomm := g.apply_comm (γ t) (alongCurve cov γ (curveVelocity I γ) t) (curveVelocity I γ t)
  linarith

/-- Second-order orthogonality identity along a null curve:
`g(∇_ζ ζ, ∇_ζ ζ) + g(ζ, ∇_ζ² ζ) = 0`. -/
theorem inner_alongCurve_zeta_add_inner_zeta_two_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcompat : g.IsMetricCompatible cov) {γ : ℝ → M} (hγ : IsNullCurve g γ)
    (hζ₂_coord : ∀ t, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (alongCurve cov γ (curveVelocity I γ)) (γ t)) t)
    (t : ℝ) :
    g (γ t) (alongCurve cov γ (curveVelocity I γ) t) (alongCurve cov γ (curveVelocity I γ) t) +
      g (γ t) (curveVelocity I γ t)
        (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ)) t) = 0 := by
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ.1.mdifferentiable (by simp)) t
  have hζd := Papers.arxiv_2511_16267.differentiableAt_sectionCoord_curveVelocity hγ.1 t
  have hd := hcompat.deriv_apply_alongCurve hγd hζd (hζ₂_coord t)
  have hconst : (fun r ↦ g (γ r) (curveVelocity I γ r)
      (alongCurve cov γ (curveVelocity I γ) r)) = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ inner_curveVelocity_alongCurve_curveVelocity_eq_zero hcompat hγ r
  rw [hconst, deriv_const] at hd
  exact hd.symm

/-- **Theorem 3.1 proof, Equation (3.4)**: If a smooth null curve `γ` satisfies
`∇_ζ ∇_ζ ∇_ζ ζ = c ∇_ζ ζ`, then `g(∇_ζ ∇_ζ ζ, ∇_ζ ζ) = 0`. -/
theorem inner_alongCurve_two_zeta_alongCurve_zeta_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcompat : g.IsMetricCompatible cov) {γ : ℝ → M} (hγ : IsNullCurve g γ)
    (hζ₂_coord : ∀ t, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (alongCurve cov γ (curveVelocity I γ)) (γ t)) t)
    (hζ₃_coord : ∀ t, DifferentiableAt ℝ
      (sectionCoord ℝ (F := E) γ (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ))) (γ t)) t)
    {c : ℝ}
    (heq3 : ∀ t : ℝ,
      alongCurve cov γ (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ))) t =
        c • alongCurve cov γ (curveVelocity I γ) t)
    (t : ℝ) :
    g (γ t) (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ)) t)
      (alongCurve cov γ (curveVelocity I γ) t) = 0 := by
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := (hγ.1.mdifferentiable (by simp)) t
  have hζd := Papers.arxiv_2511_16267.differentiableAt_sectionCoord_curveVelocity hγ.1 t
  have hd1 := hcompat.hasDerivAt_apply_alongCurve hγd (hζ₂_coord t) (hζ₂_coord t)
  have hd2 := hcompat.hasDerivAt_apply_alongCurve hγd hζd (hζ₃_coord t)
  have hsum : (fun r ↦ g (γ r) (alongCurve cov γ (curveVelocity I γ) r)
      (alongCurve cov γ (curveVelocity I γ) r) +
      g (γ r) (curveVelocity I γ r)
        (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ)) r)) = fun _ ↦ (0 : ℝ) :=
    funext fun r ↦ inner_alongCurve_zeta_add_inner_zeta_two_eq_zero hcompat hγ hζ₂_coord r
  have hd12 := hd1.add hd2
  rw [Pi.add_def, hsum] at hd12
  have h0 := (hasDerivAt_const t (0 : ℝ)).unique hd12
  rw [heq3 t, map_smul, smul_eq_mul,
    inner_curveVelocity_alongCurve_curveVelocity_eq_zero hcompat hγ t, mul_zero, add_zero] at h0
  have hcomm := g.apply_comm (γ t)
    (alongCurve cov γ (curveVelocity I γ) t)
    (alongCurve cov γ (alongCurve cov γ (curveVelocity I γ)) t)
  linarith

/-- Orthogonality `g(∇_ζ ∇_ζ ζ, ∇_ζ ζ) = 0` for the Levi-Civita connection of a smooth
nondegenerate metric along a smooth null curve satisfying `∇_ζ³ ζ = c ∇_ζ ζ`. -/
theorem inner_alongCurve_two_zeta_alongCurve_zeta_eq_zero_leviCivita
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} (hγ : IsNullCurve g γ) {c : ℝ}
    (heq3 : ∀ t : ℝ,
      alongCurve g.leviCivitaConnection γ
        (alongCurve g.leviCivitaConnection γ
          (alongCurve g.leviCivitaConnection γ (curveVelocity I γ))) t =
        c • alongCurve g.leviCivitaConnection γ (curveVelocity I γ) t)
    (t : ℝ) :
    g (γ t)
      (alongCurve g.leviCivitaConnection γ
        (alongCurve g.leviCivitaConnection γ (curveVelocity I γ)) t)
      (alongCurve g.leviCivitaConnection γ (curveVelocity I γ) t) = 0 :=
  inner_alongCurve_two_zeta_alongCurve_zeta_eq_zero
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hγ
    (differentiableAt_sectionCoord_alongCurve_curveVelocity g hγ.1)
    (differentiableAt_sectionCoord_alongCurve_two_curveVelocity g hγ.1) heq3 t

/-- In a `3`-dimensional semi-Riemannian manifold `(M, g)` of index `2`, every vector `v ∈ ζᗮ`
orthogonal to a nonzero null vector `ζ` satisfies `g(v, v) ≤ 0`, with strict inequality
`g(v, v) < 0` whenever `g(v, v) ≠ 0`. -/
theorem inner_alongCurve_zeta_neg_of_index_two
    (hdim : Module.finrank ℝ E = 3)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hindex : ∀ x : M, (g.signature x).2 = 2)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcompat : g.IsMetricCompatible cov) {γ : ℝ → M} (hγ : IsNullCurve g γ)
    {t : ℝ} (hne : g (γ t) (alongCurve cov γ (curveVelocity I γ) t)
      (alongCurve cov γ (curveVelocity I γ) t) ≠ 0) :
    g (γ t) (alongCurve cov γ (curveVelocity I γ) t)
      (alongCurve cov γ (curveVelocity I γ) t) < 0 := by
  let x := γ t
  let B := (g x).toBilinForm
  let ζ := curveVelocity I γ t
  let v := alongCurve cov γ (curveVelocity I γ) t
  have hζ_ne : ζ ≠ 0 := (hγ.2 t).1
  have hζ_null : B ζ ζ = 0 := (hγ.2 t).2
  have hv_perp : v ∈ nullPerp B ζ := by
    rw [mem_nullPerp_iff]
    exact (g.apply_comm x v ζ).trans
      (inner_curveVelocity_alongCurve_curveVelocity_eq_zero hcompat hγ t)
  have hB_symm : B.IsSymm := g.symm x
  have hB_nd : B.Nondegenerate := g.nondegenerate x
  have hv_nspan : v ∉ Submodule.span ℝ {ζ} := by
    rintro hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact hne (by change B v v = 0; rw [← hc]; simp [hζ_null])
  let S : Submodule ℝ (TangentSpace I x) := Submodule.span ℝ {v}
  have hv_ne : v ≠ 0 := fun h ↦ hne (by simp [v, h])
  have hinf0 : Submodule.span ℝ {ζ} ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hw1, hw2⟩
    rcases Submodule.mem_span_singleton.mp (show w ∈ Submodule.span ℝ {v} from hw2) with ⟨c, rfl⟩
    by_cases hc : c = 0
    · simp [hc]
    · exfalso; apply hv_nspan
      have hsmul := (Submodule.span ℝ {ζ}).smul_mem c⁻¹ hw1
      rwa [inv_smul_smul₀ hc] at hsmul
  have hS : B.IsScreenSubspace (nullPerp B ζ) S := by
    refine (isScreenSubspace_nullPerp_iff hB_symm hB_nd hζ_ne hζ_null S).mpr
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_perp), hinf0, ?_⟩
    have hle : Submodule.span ℝ {ζ} ⊔ S ≤ nullPerp B ζ :=
      sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hζ_null))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_perp))
    have hd := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {ζ}) S
    rw [hinf0, finrank_bot, add_zero, finrank_span_singleton hζ_ne,
      finrank_span_singleton hv_ne] at hd
    have hnp := finrank_nullPerp_add_one hB_nd hζ_ne
    have hdim_tx : Module.finrank ℝ (TangentSpace I x) = 3 := hdim
    rw [hdim_tx] at hnp
    have hsup_eq : Module.finrank ℝ ↥(Submodule.span ℝ {ζ} ⊔ S) =
        Module.finrank ℝ ↥(nullPerp B ζ) := by omega
    exact Submodule.eq_of_le_of_finrank_eq hle hsup_eq
  have hS_neg := hS.sigNeg_toQuadraticMap
  have hsig_x : sigNeg B.toQuadraticMap = 2 := by simpa [B, g.signature_snd x] using hindex x
  rw [hsig_x] at hS_neg
  have hS_pos : sigPos (B.restrict S).toQuadraticMap = 0 := by
    have hS_nd := hS.nondegenerate_restrict_screen
    have hS_symm : (B.restrict S).IsSymm := ⟨fun a b ↦ hB_symm.eq a.1 b.1⟩
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate (B.restrict S).toQuadraticMap
      (hS_nd.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hS_symm))
    rw [finrank_span_singleton hv_ne] at hsum
    omega
  have hle : g x v v ≤ 0 :=
    (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).mpr hS_pos
      ⟨v, Submodule.mem_span_singleton_self v⟩
  exact lt_of_le_of_ne hle hne

/-- **Theorem 3.1 (Converse direction, Eqs. 3.5–3.19)**: Let `(M, g)` be a `3`-dimensional
semi-Riemannian manifold of index `2` and `γ : ℝ → M` a smooth null curve whose velocity `ζ`
satisfies `∇_ζ ∇_ζ ∇_ζ ζ = c ∇_ζ ζ` for a constant `c : ℝ` and `g(∇_ζ ζ, ∇_ζ ζ) ≠ 0` at `t = 0`.
Then `g(∇_ζ ζ, ∇_ζ ζ) = -K₁² < 0` for a constant `K₁ > 0`, and for every constant `H : ℝ`
(in particular `H ≠ 0`), `γ` is a null helix (`IsNullHelix3D`) admitting a differentiable 3D null
Frenet frame `{ζ, N, W}` with constant curvatures `(H, K₁, K₂)` where `H² + 2 K₁ K₂ = c`. -/
theorem exists_nullFrenetFrame3D_of_third_covDeriv_eq
    (hdim : Module.finrank ℝ E = 3)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hindex : ∀ x : M, (g.signature x).2 = 2)
    {γ : ℝ → M} (hγ : IsNullCurve g γ)
    {c : ℝ}
    (heq3 : ∀ t : ℝ,
      alongCurve g.leviCivitaConnection γ
        (alongCurve g.leviCivitaConnection γ
          (alongCurve g.leviCivitaConnection γ (curveVelocity I γ))) t =
        c • alongCurve g.leviCivitaConnection γ (curveVelocity I γ) t)
    (hne0 : g (γ 0) (alongCurve g.leviCivitaConnection γ (curveVelocity I γ) 0)
      (alongCurve g.leviCivitaConnection γ (curveVelocity I γ) 0) ≠ 0)
    (H_const : ℝ) :
    ∃ (K₁ K₂ : ℝ) (N W : ∀ t, TangentSpace I (γ t)),
      0 < K₁ ∧
      H_const ^ 2 + 2 * K₁ * K₂ = c ∧
      (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t) ∧
      (∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t) ∧
      IsNullFrenetFrame3D g γ N W ∧
      HasNullFrenetEquations3D g.leviCivitaConnection γ N W
        (fun _ ↦ H_const) (fun _ ↦ K₁) (fun _ ↦ K₂) ∧
      IsNullHelix3D g γ H_const K₁ K₂ := by
  let cov := g.leviCivitaConnection
  have hcompat : g.IsMetricCompatible cov :=
    g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let ζ := curveVelocity I γ
  let ζ₁ := alongCurve cov γ ζ
  let ζ₂ := alongCurve cov γ ζ₁
  have hζ_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ ζ (γ t)) t :=
    Papers.arxiv_2511_16267.differentiableAt_sectionCoord_curveVelocity hγ.1
  have hζ₁_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ ζ₁ (γ t)) t :=
    differentiableAt_sectionCoord_alongCurve_curveVelocity g hγ.1
  have hζ₂_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ ζ₂ (γ t)) t :=
    differentiableAt_sectionCoord_alongCurve_two_curveVelocity g hγ.1
  have h34 : ∀ t : ℝ, g (γ t) (ζ₂ t) (ζ₁ t) = 0 :=
    inner_alongCurve_two_zeta_alongCurve_zeta_eq_zero hcompat hγ hζ₁_coord hζ₂_coord heq3
  have hζ₁_const : ∀ t : ℝ, g (γ t) (ζ₁ t) (ζ₁ t) = g (γ 0) (ζ₁ 0) (ζ₁ 0) := by
    have hderiv : ∀ r : ℝ, HasDerivAt (fun s ↦ g (γ s) (ζ₁ s) (ζ₁ s)) 0 r := fun r ↦ by
      have hd := hcompat.hasDerivAt_apply_alongCurve
        ((hγ.1.mdifferentiable (by simp)) r) (hζ₁_coord r) (hζ₁_coord r)
      have hcomm := g.apply_comm (γ r) (ζ₁ r) (ζ₂ r)
      have h0 : g (γ r) (ζ₂ r) (ζ₁ r) + g (γ r) (ζ₁ r) (ζ₂ r) = 0 := by linarith [h34 r]
      rwa [h0] at hd
    intro t
    exact is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
      (fun r ↦ (hderiv r).deriv) t 0
  have hneg0 : g (γ 0) (ζ₁ 0) (ζ₁ 0) < 0 :=
    inner_alongCurve_zeta_neg_of_index_two hdim hindex hcompat hγ hne0
  let K₁ : ℝ := Real.sqrt (-(g (γ 0) (ζ₁ 0) (ζ₁ 0)))
  have hK₁_pos : 0 < K₁ := Real.sqrt_pos.mpr (by linarith)
  have hK₁_ne : K₁ ≠ 0 := hK₁_pos.ne'
  have hK₁_sq : K₁ ^ 2 = -(g (γ 0) (ζ₁ 0) (ζ₁ 0)) := Real.sq_sqrt (by linarith)
  have hζ₁_sq : ∀ t : ℝ, g (γ t) (ζ₁ t) (ζ₁ t) = -(K₁ ^ 2) := fun t ↦ by
    rw [hζ₁_const t]; linarith
  have hζ_ζ₂ : ∀ t : ℝ, g (γ t) (ζ t) (ζ₂ t) = K₁ ^ 2 := fun t ↦ by
    have h := inner_alongCurve_zeta_add_inner_zeta_two_eq_zero hcompat hγ hζ₁_coord t
    rw [hζ₁_sq t] at h; linarith
  have hζ₂_sq : ∀ t : ℝ, g (γ t) (ζ₂ t) (ζ₂ t) = c * K₁ ^ 2 := fun t ↦ by
    have hd := hcompat.deriv_apply_alongCurve
      ((hγ.1.mdifferentiable (by simp)) t) (hζ₂_coord t) (hζ₁_coord t)
    have hconst : (fun r ↦ g (γ r) (ζ₂ r) (ζ₁ r)) = fun _ ↦ (0 : ℝ) := funext h34
    rw [hconst, deriv_const] at hd
    change 0 = g (γ t) (alongCurve g.leviCivitaConnection γ
      (alongCurve g.leviCivitaConnection γ
        (alongCurve g.leviCivitaConnection γ (curveVelocity I γ))) t) (ζ₁ t) +
      g (γ t) (ζ₂ t) (ζ₂ t) at hd
    rw [heq3 t, map_smul, smul_apply, smul_eq_mul, hζ₁_sq t] at hd
    linarith
  let K₂ : ℝ := (c - H_const ^ 2) / (2 * K₁)
  have hK₂_rel : H_const ^ 2 + 2 * K₁ * K₂ = c := by
    simp only [K₂]; field_simp [hK₁_ne]; ring
  let W : ∀ t, TangentSpace I (γ t) := fun t ↦ K₁⁻¹ • (ζ₁ t - H_const • ζ t)
  let N : ∀ t, TangentSpace I (γ t) := fun t ↦
    (K₁ ^ 2)⁻¹ • (ζ₂ t - (H_const ^ 2 + K₁ * K₂) • ζ t - (H_const * K₁) • W t)
  have hW_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ W (γ t)) t := fun t ↦ by
    have heq : sectionCoord ℝ (F := E) γ W (γ t) =
        fun r ↦ K₁⁻¹ • (sectionCoord ℝ (F := E) γ ζ₁ (γ t) r -
          H_const • sectionCoord ℝ (F := E) γ ζ (γ t) r) := by
      ext r
      simp only [W, sectionCoord_fun_smul, sectionCoord_fun_sub, Pi.smul_apply', Pi.sub_apply]
    rw [heq]
    exact ((hζ₁_coord t).sub ((hζ_coord t).const_smul H_const)).const_smul K₁⁻¹
  have hN_coord : ∀ t, DifferentiableAt ℝ (sectionCoord ℝ (F := E) γ N (γ t)) t := fun t ↦ by
    have heq : sectionCoord ℝ (F := E) γ N (γ t) =
        fun r ↦ (K₁ ^ 2)⁻¹ • (sectionCoord ℝ (F := E) γ ζ₂ (γ t) r -
          (H_const ^ 2 + K₁ * K₂) • sectionCoord ℝ (F := E) γ ζ (γ t) r -
          (H_const * K₁) • sectionCoord ℝ (F := E) γ W (γ t) r) := by
      ext r
      simp only [N, sectionCoord_fun_smul, sectionCoord_fun_sub, Pi.smul_apply', Pi.sub_apply]
    rw [heq]
    exact (((hζ₂_coord t).sub ((hζ_coord t).const_smul _)).sub
      ((hW_coord t).const_smul _)).const_smul _
  have hframe : IsNullFrenetFrame3D g γ N W := fun t ↦ by
    have hζζ : g (γ t) (ζ t) (ζ t) = 0 := (hγ.2 t).2
    have hζζ₁ : g (γ t) (ζ t) (ζ₁ t) = 0 :=
      inner_curveVelocity_alongCurve_curveVelocity_eq_zero hcompat hγ t
    have hζ₁ζ : g (γ t) (ζ₁ t) (ζ t) = 0 := (g.apply_comm (γ t) _ _).trans hζζ₁
    have hζ₂ζ : g (γ t) (ζ₂ t) (ζ t) = K₁ ^ 2 := (g.apply_comm (γ t) _ _).trans (hζ_ζ₂ t)
    have hWW : g (γ t) (W t) (W t) = -1 := by
      simp only [W, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        hζ₁_sq t, hζ₁ζ, hζζ₁, hζζ]
      field_simp [hK₁_ne]; ring
    have hζW : g (γ t) (ζ t) (W t) = 0 := by
      simp only [W, map_sub, map_smul, smul_eq_mul, hζζ₁, hζζ]; ring
    have hWζ : g (γ t) (W t) (ζ t) = 0 := (g.apply_comm (γ t) _ _).trans hζW
    have hζ₂W : g (γ t) (ζ₂ t) (W t) = -(H_const * K₁) := by
      simp only [W, map_sub, map_smul, smul_eq_mul, h34 t, hζ₂ζ]
      field_simp [hK₁_ne]; ring
    have hWζ₂ : g (γ t) (W t) (ζ₂ t) = -(H_const * K₁) := (g.apply_comm (γ t) _ _).trans hζ₂W
    have hζN : g (γ t) (ζ t) (N t) = 1 := by
      simp only [N, map_sub, map_smul, smul_eq_mul, hζ_ζ₂ t, hζζ, hζW]
      field_simp [hK₁_ne]; ring
    have hWN : g (γ t) (W t) (N t) = 0 := by
      simp only [N, map_sub, map_smul, smul_eq_mul, hWζ₂, hWζ, hWW]
      field_simp [hK₁_ne]; ring
    have hNW : g (γ t) (N t) (W t) = 0 := (g.apply_comm (γ t) _ _).trans hWN
    have hNN : g (γ t) (N t) (N t) = 0 := by
      simp only [N, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
        hζ₂_sq t, hζ₂ζ, hζ₂W, hζ_ζ₂ t, hζζ, hζW, hWζ₂, hWζ, hWW]
      rw [← hK₂_rel]; field_simp [hK₁_ne]; ring
    exact ⟨hζζ, hNN, hζN, hWW, hζW, hNW⟩
  have hfrenet : HasNullFrenetEquations3D g.leviCivitaConnection γ N W
      (fun _ ↦ H_const) (fun _ ↦ K₁) (fun _ ↦ K₂) := fun t ↦ by
    have hFζ : alongCurve cov γ ζ t = H_const • ζ t + K₁ • W t := by
      change ζ₁ t = H_const • ζ t + K₁ • (K₁⁻¹ • (ζ₁ t - H_const • ζ t))
      rw [smul_smul, mul_inv_cancel₀ hK₁_ne, one_smul]; abel
    have hK₁_sq_ne : K₁ ^ 2 ≠ 0 := pow_ne_zero 2 hK₁_ne
    have hN_spec : (K₁ ^ 2) • N t =
        ζ₂ t - (H_const ^ 2 + K₁ * K₂) • ζ t - (H_const * K₁) • W t := by
      simp only [N, smul_smul, mul_inv_cancel₀ hK₁_sq_ne, one_smul]
    have hFW : alongCurve cov γ W t = K₂ • ζ t + K₁ • N t := by
      have hsc2 : DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) γ (fun r ↦ H_const • ζ r) (γ t)) t := by
        rw [sectionCoord_fun_smul]; exact (differentiableAt_const H_const).smul (hζ_coord t)
      apply smul_right_injective (TangentSpace I (γ t)) hK₁_sq_ne
      dsimp only
      change (K₁ ^ 2) • alongCurve cov γ (fun r ↦ K₁⁻¹ • (ζ₁ r - H_const • ζ r)) t = _
      rw [alongCurve_const_smul, alongCurve_sub cov γ ζ₁ (fun r ↦ H_const • ζ r) (hζ₁_coord t) hsc2,
        alongCurve_const_smul]
      change (K₁ ^ 2) • (K₁⁻¹ • (ζ₂ t - H_const • alongCurve cov γ ζ t)) = _
      rw [hFζ, smul_smul, show K₁ ^ 2 * K₁⁻¹ = K₁ by field_simp [hK₁_ne]]
      have hrhs : (K₁ ^ 2) • (K₂ • ζ t + K₁ • N t) =
          (K₁ ^ 2 * K₂) • ζ t + K₁ • ((K₁ ^ 2) • N t) := by
        rw [smul_add, smul_smul, smul_comm (K₁ ^ 2) K₁ (N t)]
      rw [hrhs, hN_spec]
      simp only [smul_sub, smul_add, smul_smul]
      have hH2 : H_const * H_const = H_const ^ 2 := by ring
      have hsc_ζ : -(K₁ * H_const ^ 2) = K₁ ^ 2 * K₂ - K₁ * (H_const ^ 2 + K₁ * K₂) := by ring
      rw [hH2]
      calc
        K₁ • ζ₂ t - ((K₁ * H_const ^ 2) • ζ t + (K₁ * (H_const * K₁)) • W t)
            = K₁ • ζ₂ t + (-(K₁ * H_const ^ 2)) • ζ t - (K₁ * (H_const * K₁)) • W t := by module
        _ = K₁ • ζ₂ t + (K₁ ^ 2 * K₂ - K₁ * (H_const ^ 2 + K₁ * K₂)) • ζ t -
              (K₁ * (H_const * K₁)) • W t := by rw [hsc_ζ]
        _ = (K₁ ^ 2 * K₂) • ζ t +
              (K₁ • ζ₂ t - (K₁ * (H_const ^ 2 + K₁ * K₂)) • ζ t -
                (K₁ * (H_const * K₁)) • W t) := by module
    have hFN : alongCurve cov γ N t = (-H_const) • N t + K₂ • W t := by
      have hsc_b : DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) γ (fun r ↦ (H_const ^ 2 + K₁ * K₂) • ζ r) (γ t)) t := by
        rw [sectionCoord_fun_smul]; exact (differentiableAt_const _).smul (hζ_coord t)
      have hsc_c : DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) γ (fun r ↦ (H_const * K₁) • W r) (γ t)) t := by
        rw [sectionCoord_fun_smul]; exact (differentiableAt_const _).smul (hW_coord t)
      have hsc_ab : DifferentiableAt ℝ
          (sectionCoord ℝ (F := E) γ (fun r ↦ ζ₂ r - (H_const ^ 2 + K₁ * K₂) • ζ r) (γ t)) t := by
        rw [sectionCoord_fun_sub]; exact (hζ₂_coord t).sub hsc_b
      apply smul_right_injective (TangentSpace I (γ t)) hK₁_sq_ne
      dsimp only
      change (K₁ ^ 2) • alongCurve cov γ (fun r ↦
        (K₁ ^ 2)⁻¹ • (ζ₂ r - (H_const ^ 2 + K₁ * K₂) • ζ r - (H_const * K₁) • W r)) t = _
      rw [alongCurve_const_smul,
        alongCurve_sub cov γ (fun r ↦ ζ₂ r - (H_const ^ 2 + K₁ * K₂) • ζ r)
          (fun r ↦ (H_const * K₁) • W r) hsc_ab hsc_c,
        alongCurve_sub cov γ ζ₂ (fun r ↦ (H_const ^ 2 + K₁ * K₂) • ζ r) (hζ₂_coord t) hsc_b,
        alongCurve_const_smul, alongCurve_const_smul, smul_smul, mul_inv_cancel₀ hK₁_sq_ne,
        one_smul]
      change alongCurve g.leviCivitaConnection γ
        (alongCurve g.leviCivitaConnection γ
          (alongCurve g.leviCivitaConnection γ (curveVelocity I γ))) t -
        (H_const ^ 2 + K₁ * K₂) • alongCurve cov γ ζ t -
        (H_const * K₁) • alongCurve cov γ W t = _
      rw [heq3 t, hFζ, hFW, ← hK₂_rel]
      have htermN : (H_const * K₁) • (K₂ • ζ t + K₁ • N t) =
          (H_const * K₁ * K₂) • ζ t + H_const • ((K₁ ^ 2) • N t) := by
        simp only [smul_add, smul_smul, show H_const * K₁ * K₁ = H_const * K₁ ^ 2 by ring]
      have hrhs : (K₁ ^ 2) • ((-H_const) • N t + K₂ • W t) =
          (-H_const) • ((K₁ ^ 2) • N t) + (K₁ ^ 2 * K₂) • W t := by
        rw [smul_add, smul_comm (K₁ ^ 2) (-H_const) (N t), smul_smul (K₁ ^ 2) K₂ (W t)]
      rw [htermN, hrhs, hN_spec]
      simp only [smul_sub, smul_add, smul_smul]
      have hsc_ζ : (H_const ^ 2 + 2 * K₁ * K₂) * H_const - (H_const ^ 2 + K₁ * K₂) * H_const -
          H_const * K₁ * K₂ - H_const * (-(H_const ^ 2 + K₁ * K₂)) =
          (-H_const) * (-(H_const ^ 2 + K₁ * K₂)) := by ring
      have hsc_W : (H_const ^ 2 + 2 * K₁ * K₂) * K₁ - (H_const ^ 2 + K₁ * K₂) * K₁ -
          H_const * (-(H_const * K₁)) =
          (-H_const) * (-(H_const * K₁)) + K₁ ^ 2 * K₂ := by ring
      calc
        ((H_const ^ 2 + 2 * K₁ * K₂) * H_const) • ζ t +
            ((H_const ^ 2 + 2 * K₁ * K₂) * K₁) • W t -
          (((H_const ^ 2 + K₁ * K₂) * H_const) • ζ t +
            ((H_const ^ 2 + K₁ * K₂) * K₁) • W t) -
          ((H_const * K₁ * K₂) • ζ t +
            (H_const • ζ₂ t - (H_const * (H_const ^ 2 + K₁ * K₂)) • ζ t -
              (H_const * (H_const * K₁)) • W t))
            = (-H_const) • ζ₂ t +
              ((H_const ^ 2 + 2 * K₁ * K₂) * H_const - (H_const ^ 2 + K₁ * K₂) * H_const -
                H_const * K₁ * K₂ - H_const * (-(H_const ^ 2 + K₁ * K₂))) • ζ t +
              ((H_const ^ 2 + 2 * K₁ * K₂) * K₁ - (H_const ^ 2 + K₁ * K₂) * K₁ -
                H_const * (-(H_const * K₁))) • W t := by module
        _ = (-H_const) • ζ₂ t - ((-H_const) * (H_const ^ 2 + K₁ * K₂)) • ζ t -
              ((-H_const) * (H_const * K₁)) • W t + (K₁ ^ 2 * K₂) • W t := by
            rw [hsc_ζ, hsc_W]; module
    exact ⟨hFζ, hFN, hFW⟩
  exact ⟨K₁, K₂, N, W, hK₁_pos, hK₂_rel, hN_coord, hW_coord, hframe, hfrenet,
    ⟨hγ, N, W, hN_coord, hW_coord, hframe, hfrenet⟩⟩

end ConverseTheorem31

end Papers.arxiv_2511_16267
