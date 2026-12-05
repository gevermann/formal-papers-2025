module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan-Hung Kuan, Jr-Shin Li, "EBIF: Exact
   Bilinearization Iterative Form for Control-Affine Nonlinear Systems", arXiv:2512.17036v1,
   https://arxiv.org/abs/2512.17036v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.SmoothEmbedding

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Core Definitions for Exact Bilinearization Iterative Form (EBIF)

This module establishes the foundational definitions and basic theorems of the Exact
Bilinearization Iterative Form (EBIF) framework for control-affine nonlinear systems on
$\mathbb{R}^n$, following Section II, Section III.B, and the Appendix of Kuan and Li
(`arXiv:2512.17036`).

## Main declarations

- `SmoothFun`: the real algebra $C^\infty(\mathbb{R}^n, \mathbb{R})$ of smooth scalar functions.
- `ControlAffineSystem`: a smooth control-affine nonlinear system
  $\dot{x} = f(x) + \sum_{i=1}^m u_i g_i(x)$ on $\mathbb{R}^n$.
- `BilinearSystem` and `InhomogeneousBilinearSystem`: finite-dimensional homogeneous and
  inhomogeneous bilinear control systems on $\mathbb{R}^r$, together with the augmentation
  construction (`InhomogeneousBilinearSystem.augment`).
- `IsExactBilinearizationPair` and `IsExactBilinearizable`: exact bilinearization via a smooth
  embedding $\Psi : \mathbb{R}^n \hookrightarrow \mathbb{R}^r$ (`def:exactbilinearizable`).
- `IsPsiRelated`: $\Psi$-relatedness of vector fields and
  `isPsiRelated_of_isExactBilinearizationPair` (`prop:psirelated`).
- `pushforward_coord_eq`: coordinate formula for the pushforward $\Psi_* f$ (`lemma:coord`).
- `lieDerivLinearMap`, `lieDerivSubmodule`, and `IsLieInvariant`: Lie derivation over
  submodules of smooth functions and Lie invariance (`def:LtauGamma`, `def:invariant`,
  `lemma:Kstationaryproof`).

## Source correspondence

- Equation `eq:Sigma`, `eq:Sigma_b`: `ControlAffineSystem`, `BilinearSystem`.
- Definition `def:exactbilinearizable`: `IsExactBilinearizationPair`, `IsExactBilinearizable`.
- Remark `eq:bilinearsystem`: `InhomogeneousBilinearSystem.augment`,
  `InhomogeneousBilinearSystem.isTrajectoryOn_augment`.
- Definition (`\Psi`-related vector fields): `IsPsiRelated`.
- Proposition `prop:psirelated`: `isPsiRelated_of_isExactBilinearizationPair`,
  `isExactBilinearizationPair_iff_isPsiRelated`.
- Definition `def:LtauGamma`, `eq:Lie_derivation`: `lieDerivLinearMap`, `lieDerivSubmodule`,
  `lieDerivSubmodule_span`.
- Definition `def:invariant`: `IsLieInvariant`, `IsFamilyLieInvariant`.
- Appendix Lemma `lemma:coord`: `pushforward_coord_eq`, `lieDeriv_comp_eq_sum`.
- Appendix Lemma `lemma:Kstationaryproof`: `lieDeriv_mem_lieDerivSubmodule`,
  `lieDeriv_mem_of_isLieInvariant`.
-/

@[expose] public section

namespace Papers.arxiv_2512_17036

open scoped Manifold ContDiff Matrix
open Set Filter

/-- The algebra $C^\infty(\mathbb{R}^n, \mathbb{R})$ of real-valued smooth functions on
$\mathbb{R}^n$, modeled on the canonical Mathlib `ContMDiffMap` carrier. -/
abbrev SmoothFun (n : ℕ) : Type :=
  C^∞⟮𝓘(ℝ, Fin n → ℝ), Fin n → ℝ; 𝓘(ℝ, ℝ), ℝ⟯

/-- Construct an element of `SmoothFun n` from a `ContDiff ℝ ∞` function. -/
def SmoothFun.ofContDiff {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) : SmoothFun n :=
  ⟨f, hf.contMDiff⟩

@[simp]
theorem SmoothFun.ofContDiff_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Fin n → ℝ) :
    SmoothFun.ofContDiff f hf x = f x :=
  rfl

/-- Every `SmoothFun n` is `ContDiff ℝ ∞` as a map between normed spaces. -/
theorem SmoothFun.contDiff {n : ℕ} (f : SmoothFun n) :
    ContDiff ℝ ∞ (f : (Fin n → ℝ) → ℝ) :=
  contMDiff_iff_contDiff.mp f.contMDiff

/-- Every `SmoothFun n` is differentiable everywhere. -/
theorem SmoothFun.differentiable {n : ℕ} (f : SmoothFun n) :
    Differentiable ℝ (f : (Fin n → ℝ) → ℝ) :=
  f.contDiff.differentiable (by simp)

/-- The $i$-th standard coordinate function $x \mapsto x_i$ as an element of `SmoothFun n`. -/
def coordSmoothFun (n : ℕ) (i : Fin n) : SmoothFun n :=
  SmoothFun.ofContDiff (fun x : Fin n → ℝ ↦ x i) (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i)

@[simp]
theorem coordSmoothFun_apply {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    coordSmoothFun n i x = x i :=
  rfl

/-- A smooth control-affine nonlinear system
$\dot{x}(t) = f(x(t)) + \sum_{i=1}^m u_i(t) g_i(x(t))$ on $\mathbb{R}^n$. -/
@[ext]
structure ControlAffineSystem (n m : ℕ) where
  /-- Smooth drift vector field $f \in \mathfrak{X}(\mathbb{R}^n)$. -/
  drift : (Fin n → ℝ) → (Fin n → ℝ)
  /-- Smooth control vector fields $g_1, \dots, g_m \in \mathfrak{X}(\mathbb{R}^n)$. -/
  controls : Fin m → (Fin n → ℝ) → (Fin n → ℝ)
  /-- Smoothness of the drift vector field. -/
  contDiff_drift : ContDiff ℝ ∞ drift
  /-- Smoothness of each control vector field. -/
  contDiff_controls : ∀ i, ContDiff ℝ ∞ (controls i)

namespace ControlAffineSystem

/-- The control-affine right-hand side $x \mapsto f(x) + \sum_{i=1}^m u_i g_i(x)$,
delegating directly to the canonical `ODE.controlAffineField`. -/
noncomputable def rhs {n m : ℕ} (sys : ControlAffineSystem n m) (u : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  ODE.controlAffineField sys.drift sys.controls u x

theorem rhs_def {n m : ℕ} (sys : ControlAffineSystem n m) (u : Fin m → ℝ)
    (x : Fin n → ℝ) :
    sys.rhs u x = sys.drift x + ∑ i : Fin m, u i • sys.controls i x :=
  ODE.controlAffineField_apply sys.drift sys.controls u x

@[simp]
theorem rhs_apply {n m : ℕ} (sys : ControlAffineSystem n m) (u : Fin m → ℝ)
    (x : Fin n → ℝ) :
    sys.rhs u x = sys.drift x + ∑ i : Fin m, u i • sys.controls i x :=
  sys.rhs_def u x

/-- For any fixed constant control input $u \in \mathbb{R}^m$, the vector field
$x \mapsto f(x) + \sum_i u_i g_i(x)$ is smooth. -/
theorem contDiff_rhs {n m : ℕ} (sys : ControlAffineSystem n m) (u : Fin m → ℝ) :
    ContDiff ℝ ∞ (sys.rhs u) := by
  have hfun : sys.rhs u = fun x ↦ sys.drift x + ∑ i : Fin m, u i • sys.controls i x := by
    funext x
    exact sys.rhs_def u x
  rw [hfun]
  have hsum : ContDiff ℝ ∞ (fun x ↦ ∑ i : Fin m, u i • sys.controls i x) :=
    ContDiff.sum fun i _ ↦ (sys.contDiff_controls i).const_smul (u i)
  exact sys.contDiff_drift.add hsum

/-- A curve $x : \mathbb{R} \to \mathbb{R}^n$ is a trajectory of $\Sigma$ driven by control
$u : \mathbb{R} \to \mathbb{R}^m$ on a time set $s \subseteq \mathbb{R}$ if
$\dot{x}(t) = f(x(t)) + \sum_{i=1}^m u_i(t) g_i(x(t))$ holds within $s$ for all $t \in s$. -/
def IsTrajectoryOn {n m : ℕ} (sys : ControlAffineSystem n m)
    (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (sys.rhs (u t) (x t)) s t

theorem isTrajectoryOn_def {n m : ℕ} (sys : ControlAffineSystem n m)
    (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (s : Set ℝ) :
    sys.IsTrajectoryOn u x s = ∀ t ∈ s, HasDerivWithinAt x (sys.rhs (u t) (x t)) s t :=
  rfl

/-- The combined indexed family $\mathcal{T} = \{f, g_1, \dots, g_m\}$ of smooth vector fields
governing the dynamics of $\Sigma$, indexed by `Option (Fin m)` (`none` for drift,
`some i` for the $i$-th control field). -/
def vectorFields {n m : ℕ} (sys : ControlAffineSystem n m) :
    Option (Fin m) → (Fin n → ℝ) → (Fin n → ℝ)
  | none => sys.drift
  | some i => sys.controls i

@[simp]
theorem vectorFields_none {n m : ℕ} (sys : ControlAffineSystem n m) :
    sys.vectorFields none = sys.drift :=
  rfl

@[simp]
theorem vectorFields_some {n m : ℕ} (sys : ControlAffineSystem n m) (i : Fin m) :
    sys.vectorFields (some i) = sys.controls i :=
  rfl

/-- Every vector field in the system family $\mathcal{T} = \{f, g_1, \dots, g_m\}$ is smooth. -/
theorem contDiff_vectorFields {n m : ℕ} (sys : ControlAffineSystem n m)
    (i : Option (Fin m)) : ContDiff ℝ ∞ (sys.vectorFields i) := by
  cases i with
  | none => exact sys.contDiff_drift
  | some j => exact sys.contDiff_controls j

end ControlAffineSystem

/-- A finite-dimensional homogeneous bilinear system
$\dot{z}(t) = A z(t) + \sum_{i=1}^m u_i(t) B_i z(t)$ on $\mathbb{R}^r$. -/
@[ext]
structure BilinearSystem (r m : ℕ) where
  /-- Constant drift matrix $A \in \mathbb{R}^{r \times r}$. -/
  A : Matrix (Fin r) (Fin r) ℝ
  /-- Constant control matrices $B_1, \dots, B_m \in \mathbb{R}^{r \times r}$. -/
  B : Fin m → Matrix (Fin r) (Fin r) ℝ

namespace BilinearSystem

/-- The linear drift vector field $\bar{f}(z) = A z$ of a bilinear system. -/
def drift {r m : ℕ} (bsys : BilinearSystem r m) (z : Fin r → ℝ) : Fin r → ℝ :=
  bsys.A.mulVec z

/-- The $i$-th linear control vector field $\bar{g}_i(z) = B_i z$ of a bilinear system. -/
def controls {r m : ℕ} (bsys : BilinearSystem r m) (i : Fin m)
    (z : Fin r → ℝ) : Fin r → ℝ :=
  (bsys.B i).mulVec z

@[simp]
theorem drift_apply {r m : ℕ} (bsys : BilinearSystem r m) (z : Fin r → ℝ) :
    bsys.drift z = bsys.A.mulVec z :=
  rfl

@[simp]
theorem controls_apply {r m : ℕ} (bsys : BilinearSystem r m) (i : Fin m)
    (z : Fin r → ℝ) :
    bsys.controls i z = (bsys.B i).mulVec z :=
  rfl

/-- View a finite-dimensional bilinear system as a smooth `ControlAffineSystem`. -/
def toControlAffine {r m : ℕ} (bsys : BilinearSystem r m) : ControlAffineSystem r m where
  drift := bsys.drift
  controls := bsys.controls
  contDiff_drift := (Matrix.mulVecLin bsys.A).toContinuousLinearMap.contDiff
  contDiff_controls := fun i ↦ (Matrix.mulVecLin (bsys.B i)).toContinuousLinearMap.contDiff

@[simp]
theorem toControlAffine_drift {r m : ℕ} (bsys : BilinearSystem r m) :
    bsys.toControlAffine.drift = bsys.drift :=
  rfl

@[simp]
theorem toControlAffine_controls {r m : ℕ} (bsys : BilinearSystem r m) (i : Fin m) :
    bsys.toControlAffine.controls i = bsys.controls i :=
  rfl

end BilinearSystem

/-- An inhomogeneous bilinear system
$\dot{z}(t) = (B_0 z(t) + D_0) + \sum_{i=1}^m u_i(t) (B_i z(t) + D_i)$ on $\mathbb{R}^r$
(Remark `eq:bilinearsystem`). -/
@[ext]
structure InhomogeneousBilinearSystem (r m : ℕ) where
  /-- Constant drift matrix $B_0 \in \mathbb{R}^{r \times r}$. -/
  B₀ : Matrix (Fin r) (Fin r) ℝ
  /-- Constant drift offset $D_0 \in \mathbb{R}^r$. -/
  D₀ : Fin r → ℝ
  /-- Constant control matrices $B_1, \dots, B_m \in \mathbb{R}^{r \times r}$. -/
  B : Fin m → Matrix (Fin r) (Fin r) ℝ
  /-- Constant control offsets $D_1, \dots, D_m \in \mathbb{R}^r$. -/
  D : Fin m → Fin r → ℝ

namespace InhomogeneousBilinearSystem

/-- View an inhomogeneous bilinear system as a smooth `ControlAffineSystem`. -/
def toControlAffine {r m : ℕ} (ibsys : InhomogeneousBilinearSystem r m) :
    ControlAffineSystem r m where
  drift := fun z ↦ ibsys.B₀.mulVec z + ibsys.D₀
  controls := fun i z ↦ (ibsys.B i).mulVec z + ibsys.D i
  contDiff_drift :=
    ((Matrix.mulVecLin ibsys.B₀).toContinuousLinearMap.contDiff).add contDiff_const
  contDiff_controls := fun i ↦
    ((Matrix.mulVecLin (ibsys.B i)).toContinuousLinearMap.contDiff).add contDiff_const

/-- Block-matrix augmentation of $(M, d) \in \mathbb{R}^{r \times r} \times \mathbb{R}^r$ to
$\begin{pmatrix} M & d \\ 0 & 0 \end{pmatrix} \in \mathbb{R}^{(r+1) \times (r+1)}$. -/
def augmentMatrix {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (d : Fin r → ℝ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases 0 (fun i' ↦ Fin.lastCases (d i') (fun j' ↦ M i' j') j) i

/-- State augmentation $z \mapsto (z, 1) \in \mathbb{R}^{r+1}$. -/
def augmentState {r : ℕ} (z : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.snoc z (1 : ℝ)

/-- Homogeneous bilinear augmentation $\bar{z} = (z', 1)'$ of an inhomogeneous bilinear system
(Remark `eq:bilinearsystem`). -/
def augment {r m : ℕ} (ibsys : InhomogeneousBilinearSystem r m) :
    BilinearSystem (r + 1) m where
  A := augmentMatrix ibsys.B₀ ibsys.D₀
  B := fun i ↦ augmentMatrix (ibsys.B i) (ibsys.D i)

theorem augmentMatrix_mulVec_augmentState {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (d z : Fin r → ℝ) :
    (augmentMatrix M d).mulVec (augmentState z) = Fin.snoc (M.mulVec z + d) 0 := by
  ext i
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp [augmentMatrix, augmentState, Matrix.mulVec, dotProduct]
  · simp [augmentMatrix, augmentState, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last]

/-- Every trajectory $z(t)$ of an inhomogeneous bilinear system augments to a trajectory
$\bar{z}(t) = (z(t), 1)$ of the homogeneous bilinear system `augment` (Remark
`eq:bilinearsystem`). -/
theorem isTrajectoryOn_augment {r m : ℕ} (ibsys : InhomogeneousBilinearSystem r m)
    {u : ℝ → Fin m → ℝ} {z : ℝ → Fin r → ℝ} {s : Set ℝ}
    (hz : ibsys.toControlAffine.IsTrajectoryOn u z s) :
    ibsys.augment.toControlAffine.IsTrajectoryOn u (fun t ↦ augmentState (z t)) s := by
  let L : (Fin r → ℝ) →ₗ[ℝ] (Fin (r + 1) → ℝ) :=
    { toFun := fun v ↦ Fin.snoc v (0 : ℝ)
      map_add' := fun v w ↦ by
        ext i
        refine Fin.lastCases (by simp) (fun i' ↦ by simp) i
      map_smul' := fun c v ↦ by
        ext i
        refine Fin.lastCases (by simp) (fun i' ↦ by simp) i }
  let Lc : (Fin r → ℝ) →L[ℝ] (Fin (r + 1) → ℝ) := L.toContinuousLinearMap
  have haug_eq : (fun τ ↦ augmentState (z τ)) = fun τ ↦ Lc (z τ) + Fin.snoc (0 : Fin r → ℝ) 1 := by
    funext τ
    ext i
    refine Fin.lastCases (by simp [Lc, L, augmentState]) (fun i' ↦ by simp [Lc, L, augmentState]) i
  intro t ht
  rw [haug_eq]
  have h1 : HasDerivWithinAt (fun τ ↦ Lc (z τ)) (Lc (ibsys.toControlAffine.rhs (u t) (z t))) s t :=
    Lc.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  have h2 := h1.add (hasDerivWithinAt_const t s (Fin.snoc (0 : Fin r → ℝ) (1 : ℝ)))
  rw [add_zero] at h2
  have hrhs :
      Lc (ibsys.toControlAffine.rhs (u t) (z t)) =
        ibsys.augment.toControlAffine.rhs (u t) (Lc (z t) + Fin.snoc (0 : Fin r → ℝ) 1) := by
    have hst : Lc (z t) + Fin.snoc (0 : Fin r → ℝ) 1 = augmentState (z t) :=
      (congrFun haug_eq t).symm
    rw [hst]
    ext i
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [Lc, L, ControlAffineSystem.rhs_apply, BilinearSystem.drift_apply,
        BilinearSystem.controls_apply, augment, augmentMatrix_mulVec_augmentState,
        Finset.sum_apply]
    · simp [Lc, L, ControlAffineSystem.rhs_apply, BilinearSystem.drift_apply,
        BilinearSystem.controls_apply, augment, augmentMatrix_mulVec_augmentState,
        toControlAffine, Finset.sum_apply, mul_add]
  rwa [hrhs] at h2

end InhomogeneousBilinearSystem

/-- A pair $(\Sigma, \Sigma_b)$ is an *exact bilinearization pair* under $\Psi : \mathbb{R}^n \to
\mathbb{R}^r$ if $\Psi$ is a smooth embedding (`Manifold.IsSmoothEmbedding`) and every trajectory
$x(t)$ of $\Sigma$ driven by a control $u(t)$ maps under $\Psi$ to a trajectory $z(t) = \Psi(x(t))$
of $\Sigma_b$ driven by the same control $u(t)$ (Definition `def:exactbilinearizable`). -/
def IsExactBilinearizationPair {n r m : ℕ} (sys : ControlAffineSystem n m)
    (bsys : BilinearSystem r m) (Ψ : (Fin n → ℝ) → (Fin r → ℝ)) : Prop :=
  Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞ Ψ ∧
    ∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (s : Set ℝ),
      sys.IsTrajectoryOn u x s → bsys.toControlAffine.IsTrajectoryOn u (Ψ ∘ x) s

theorem isExactBilinearizationPair_def {n r m : ℕ} (sys : ControlAffineSystem n m)
    (bsys : BilinearSystem r m) (Ψ : (Fin n → ℝ) → (Fin r → ℝ)) :
    IsExactBilinearizationPair sys bsys Ψ =
      (Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞ Ψ ∧
        ∀ (u : ℝ → Fin m → ℝ) (x : ℝ → Fin n → ℝ) (s : Set ℝ),
          sys.IsTrajectoryOn u x s → bsys.toControlAffine.IsTrajectoryOn u (Ψ ∘ x) s) :=
  rfl

/-- A control-affine nonlinear system $\Sigma$ on $\mathbb{R}^n$ is *exactly bilinearizable* if
there exist $r > n$, a finite-dimensional bilinear system $\Sigma_b$ on $\mathbb{R}^r$, and a
smooth embedding $\Psi : \mathbb{R}^n \hookrightarrow \mathbb{R}^r$ forming an exact
bilinearization pair (Definition `def:exactbilinearizable`). -/
def IsExactBilinearizable {n m : ℕ} (sys : ControlAffineSystem n m) : Prop :=
  ∃ (r : ℕ) (_ : n < r) (bsys : BilinearSystem r m) (Ψ : (Fin n → ℝ) → (Fin r → ℝ)),
    IsExactBilinearizationPair sys bsys Ψ

theorem isExactBilinearizable_def {n m : ℕ} (sys : ControlAffineSystem n m) :
    IsExactBilinearizable sys =
      ∃ (r : ℕ) (_ : n < r) (bsys : BilinearSystem r m) (Ψ : (Fin n → ℝ) → (Fin r → ℝ)),
        IsExactBilinearizationPair sys bsys Ψ :=
  rfl

/-- Two vector fields $\tau_1$ on $\mathbb{R}^n$ and $\tau_2$ on $\mathbb{R}^r$ are
*$\Psi$-related* if $D\Psi(x) \cdot \tau_1(x) = \tau_2(\Psi(x))$ for all $x \in \mathbb{R}^n$
(Section II, Definition of $\Psi$-related vector fields). -/
def IsPsiRelated {n r : ℕ} (Ψ : (Fin n → ℝ) → (Fin r → ℝ))
    (τ₁ : (Fin n → ℝ) → (Fin n → ℝ)) (τ₂ : (Fin r → ℝ) → (Fin r → ℝ)) : Prop :=
  ∀ x : Fin n → ℝ, fderiv ℝ Ψ x (τ₁ x) = τ₂ (Ψ x)

theorem isPsiRelated_def {n r : ℕ} (Ψ : (Fin n → ℝ) → (Fin r → ℝ))
    (τ₁ : (Fin n → ℝ) → (Fin n → ℝ)) (τ₂ : (Fin r → ℝ) → (Fin r → ℝ)) :
    IsPsiRelated Ψ τ₁ τ₂ = ∀ x : Fin n → ℝ, fderiv ℝ Ψ x (τ₁ x) = τ₂ (Ψ x) :=
  rfl

/-- Local existence of an ODE trajectory for a smooth autonomous vector field on $\mathbb{R}^n$
starting from any $x_0 \in \mathbb{R}^n$, via Picard–Lindelöf. -/
private theorem exists_local_trajectory_autonomous {n : ℕ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ ∞ F)
    (x₀ : Fin n → ℝ) :
    ∃ (δ : ℝ) (_ : 0 < δ) (x : ℝ → Fin n → ℝ),
      x 0 = x₀ ∧ ∀ t ∈ Icc (0 : ℝ) δ, HasDerivWithinAt x (F (x t)) (Icc 0 δ) t := by
  have hF1 : ContDiffAt ℝ 1 F x₀ := (hF.contDiffAt).of_le (by simp)
  obtain ⟨K, s, hs_nhds, hLip⟩ := hF1.exists_lipschitzOnWith
  obtain ⟨a, ha_pos, ha_sub⟩ := Metric.mem_nhds_iff.mp hs_nhds
  have hcb_sub : Metric.closedBall x₀ (a / 2) ⊆ s :=
    (Metric.closedBall_subset_ball (half_lt_self ha_pos)).trans ha_sub
  have hLip_cb : LipschitzOnWith K F (Metric.closedBall x₀ (a / 2)) :=
    hLip.mono hcb_sub
  have hcomp : IsCompact (Metric.closedBall x₀ (a / 2)) :=
    isCompact_closedBall x₀ (a / 2)
  have hcont : ContinuousOn (fun x ↦ ‖F x‖) (Metric.closedBall x₀ (a / 2)) :=
    hF.continuous.norm.continuousOn
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  let L : NNReal := ⟨max M 0, le_max_right M 0⟩
  have hL_bound : ∀ x ∈ Metric.closedBall x₀ (a / 2), ‖F x‖ ≤ (L : ℝ) := by
    intro x hx
    have h1 : ‖‖F x‖‖ ≤ M := hM x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M 0)
  let δ : ℝ := (a / 2) / ((L : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos (half_pos ha_pos) (by positivity)
  have hmul : (L : ℝ) * max (δ - 0) (0 - 0) ≤ (a / 2) - 0 := by
    simp only [sub_zero, max_eq_left hδ_pos.le]
    have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    calc
      (L : ℝ) * δ = (L : ℝ) * ((a / 2) / ((L : ℝ) + 1)) := rfl
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * (a / 2) := by ring
      _ ≤ 1 * (a / 2) := by
        gcongr
        exact (div_le_one hL1).mpr (by linarith)
      _ = a / 2 := one_mul _
  have hPL :
      IsPicardLindelof (fun _ x ↦ F x) (⟨0, left_mem_Icc.mpr hδ_pos.le⟩ : Icc 0 δ)
        x₀ ⟨a / 2, (half_pos ha_pos).le⟩ 0 L K :=
    { lipschitzOnWith := fun _ _ ↦ hLip_cb
      continuousOn := fun _ _ ↦ continuousOn_const
      norm_le := fun _ _ x hx ↦ hL_bound x hx
      mul_max_le := by
        change (L : ℝ) * max (δ - 0) (0 - 0) ≤ (a / 2) - 0
        exact hmul }
  obtain ⟨x, hx0, hderiv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨δ, hδ_pos, x, hx0, hderiv⟩

/-- **Proposition 1 (`prop:psirelated`)**: If $(\Sigma, \Sigma_b)$ is an exact bilinearization pair
under the smooth embedding $\Psi$, then the drift fields $(f, \bar{f})$ and each pair of control
fields $(g_i, \bar{g}_i)$ are $\Psi$-related. -/
theorem isPsiRelated_of_isExactBilinearizationPair {n r m : ℕ}
    {sys : ControlAffineSystem n m} {bsys : BilinearSystem r m}
    {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hpair : IsExactBilinearizationPair sys bsys Ψ) :
    IsPsiRelated Ψ sys.drift bsys.drift ∧
      ∀ i : Fin m, IsPsiRelated Ψ (sys.controls i) (bsys.controls i) := by
  have hΨ_diff : Differentiable ℝ Ψ :=
    (contMDiff_iff_contDiff.mp hpair.1.contMDiff).differentiable (by simp)
  have hpoint : ∀ (u₀ : Fin m → ℝ) (x₀ : Fin n → ℝ),
      fderiv ℝ Ψ x₀ (sys.rhs u₀ x₀) = bsys.toControlAffine.rhs u₀ (Ψ x₀) := by
    intro u₀ x₀
    obtain ⟨δ, hδ, x, hx0, hderiv⟩ :=
      exists_local_trajectory_autonomous (sys.contDiff_rhs u₀) x₀
    have htraj : sys.IsTrajectoryOn (fun _ ↦ u₀) x (Icc 0 δ) := hderiv
    have hztraj : bsys.toControlAffine.IsTrajectoryOn (fun _ ↦ u₀) (Ψ ∘ x) (Icc 0 δ) :=
      hpair.2 (fun _ ↦ u₀) x (Icc 0 δ) htraj
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) δ := left_mem_Icc.mpr hδ.le
    have h1 : HasDerivWithinAt (Ψ ∘ x) (bsys.toControlAffine.rhs u₀ (Ψ x₀)) (Icc 0 δ) 0 := by
      simpa [Function.comp_apply, hx0] using hztraj 0 h0
    have h2 : HasDerivWithinAt (Ψ ∘ x) (fderiv ℝ Ψ x₀ (sys.rhs u₀ x₀)) (Icc 0 δ) 0 := by
      have hx0' : HasDerivWithinAt x (sys.rhs u₀ x₀) (Icc 0 δ) 0 := by
        simpa [hx0] using hderiv 0 h0
      have hcomp := (hΨ_diff (x 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hx0'
      rwa [hx0] at hcomp
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) δ) 0 :=
      uniqueDiffOn_Icc hδ 0 h0
    exact (h2.derivWithin hu).symm.trans (h1.derivWithin hu)
  have hdrift : IsPsiRelated Ψ sys.drift bsys.drift := by
    intro x₀
    simpa [ControlAffineSystem.rhs_apply] using hpoint 0 x₀
  refine ⟨hdrift, fun i x₀ ↦ ?_⟩
  have he := hpoint (Pi.single i (1 : ℝ)) x₀
  simp only [ControlAffineSystem.rhs_apply, BilinearSystem.toControlAffine_drift,
    BilinearSystem.toControlAffine_controls, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_add] at he
  have hd := hdrift x₀
  have hsub := congrArg (fun v ↦ v - bsys.drift (Ψ x₀)) he
  simpa [hd] using hsub

/-- Characterization of `IsExactBilinearizationPair` via $\Psi$-relatedness: a smooth embedding
$\Psi$ forms an exact bilinearization pair $(\Sigma, \Sigma_b)$ if and only if the drift and
control vector fields of $\Sigma$ and $\Sigma_b$ are $\Psi$-related. -/
theorem isExactBilinearizationPair_iff_isPsiRelated {n r m : ℕ}
    {sys : ControlAffineSystem n m} {bsys : BilinearSystem r m}
    {Ψ : (Fin n → ℝ) → (Fin r → ℝ)} :
    IsExactBilinearizationPair sys bsys Ψ ↔
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin r → ℝ) ∞ Ψ ∧
        IsPsiRelated Ψ sys.drift bsys.drift ∧
        ∀ i : Fin m, IsPsiRelated Ψ (sys.controls i) (bsys.controls i) := by
  constructor
  · intro hpair
    exact ⟨hpair.1, isPsiRelated_of_isExactBilinearizationPair hpair⟩
  · rintro ⟨hEmb, hdrift, hctrl⟩
    refine ⟨hEmb, fun u x s hx t ht ↦ ?_⟩
    have hΨ_diff : Differentiable ℝ Ψ :=
      (contMDiff_iff_contDiff.mp hEmb.contMDiff).differentiable (by simp)
    have hcomp : HasDerivWithinAt (Ψ ∘ x) (fderiv ℝ Ψ (x t) (sys.rhs (u t) (x t))) s t :=
      (hΨ_diff (x t)).hasFDerivAt.comp_hasDerivWithinAt t (hx t ht)
    have hrhs :
        fderiv ℝ Ψ (x t) (sys.rhs (u t) (x t)) =
          bsys.toControlAffine.rhs (u t) (Ψ (x t)) := by
      simp only [ControlAffineSystem.rhs_apply, BilinearSystem.toControlAffine_drift,
        BilinearSystem.toControlAffine_controls, map_add, map_sum, map_smul]
      rw [hdrift (x t)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hctrl i (x t)]
    rwa [hrhs] at hcomp

/-- **Appendix Lemma `lemma:coord` (vector component form)**: The $j$-th component of the
pushforward $(\Psi_* f)(x) = D\Psi(x) f(x)$ equals both the Lie derivative
$\mathcal{L}_f \Psi_j(x)$ and the coordinate sum
$\sum_{l=1}^n f_l(x) \frac{\partial \Psi_j}{\partial x_l}(x)$. -/
theorem pushforward_coord_eq {n r : ℕ} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    (hΨ : Differentiable ℝ Ψ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (j : Fin r) :
    fderiv ℝ Ψ x (f x) j =
      Dynamics.lieDeriv f (fun y ↦ Ψ y j) x ∧
      fderiv ℝ Ψ x (f x) j =
        ∑ l : Fin n, f x l * fderiv ℝ (fun y ↦ Ψ y j) x (Pi.single l 1) := by
  have hproj : HasFDerivAt (fun y ↦ Ψ y j)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).comp
        (fderiv ℝ Ψ x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) j).hasFDerivAt.comp x
      (hΨ x).hasFDerivAt
  have hcomp_eq : fderiv ℝ Ψ x (f x) j = Dynamics.lieDeriv f (fun y ↦ Ψ y j) x := by
    rw [Dynamics.lieDeriv_def, hproj.fderiv]
    rfl
  refine ⟨hcomp_eq, ?_⟩
  rw [hcomp_eq, Dynamics.lieDeriv_def]
  have hdecomp : f x = ∑ l : Fin n, f x l • Pi.single (M := fun _ : Fin n ↦ ℝ) l (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- **Appendix Lemma `lemma:coord` (derivation action form)**: For any smooth map
$\Psi : \mathbb{R}^n \to \mathbb{R}^r$, vector field $f$ on $\mathbb{R}^n$, and smooth scalar
function $h : \mathbb{R}^r \to \mathbb{R}$,
$(\Psi_* f)(h) = \mathcal{L}_f(h \circ \Psi) =
\sum_{j=1}^r \sum_{l=1}^n f_l \frac{\partial \Psi_j}{\partial x_l} \frac{\partial h}{\partial z_j}$.
-/
theorem lieDeriv_comp_eq_sum {n r : ℕ} {Ψ : (Fin n → ℝ) → (Fin r → ℝ)}
    {h : (Fin r → ℝ) → ℝ} (hΨ : Differentiable ℝ Ψ) (hh : Differentiable ℝ h)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Dynamics.lieDeriv f (h ∘ Ψ) x =
      ∑ j : Fin r, ∑ l : Fin n,
        f x l * fderiv ℝ (fun y ↦ Ψ y j) x (Pi.single l 1) *
          fderiv ℝ h (Ψ x) (Pi.single j 1) := by
  have hchain : fderiv ℝ (h ∘ Ψ) x = (fderiv ℝ h (Ψ x)).comp (fderiv ℝ Ψ x) :=
    ((hh (Ψ x)).hasFDerivAt.comp x (hΨ x).hasFDerivAt).fderiv
  rw [Dynamics.lieDeriv_def, hchain, ContinuousLinearMap.comp_apply]
  have hdecomp :
      fderiv ℝ Ψ x (f x) =
        ∑ j : Fin r, fderiv ℝ Ψ x (f x) j • Pi.single (M := fun _ : Fin r ↦ ℝ) j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(pushforward_coord_eq hΨ f x j).2, Finset.sum_mul]

/-- The Lie derivative $\mathcal{L}_\tau : C^\infty(\mathbb{R}^n) \to C^\infty(\mathbb{R}^n)$
along a smooth vector field $\tau \in \mathfrak{X}(\mathbb{R}^n)$ as an $\mathbb{R}$-linear
endomorphism of `SmoothFun n` (Definition `def:LtauGamma`). -/
noncomputable def lieDerivLinearMap {n : ℕ} {τ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hτ : ContDiff ℝ ∞ τ) : SmoothFun n →ₗ[ℝ] SmoothFun n where
  toFun γ :=
    SmoothFun.ofContDiff (Dynamics.lieDeriv τ γ) <| by
      rw [← contDiffOn_univ]
      exact Dynamics.contDiffOn_lieDeriv isOpen_univ hτ.contDiffOn γ.contDiff.contDiffOn (by simp)
  map_add' γ₁ γ₂ := by
    ext x
    exact Dynamics.lieDeriv_add (γ₁.differentiable x) (γ₂.differentiable x)
  map_smul' c γ := by
    ext x
    exact Dynamics.lieDeriv_const_smul τ c γ x

@[simp]
theorem lieDerivLinearMap_apply {n : ℕ} {τ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hτ : ContDiff ℝ ∞ τ) (γ : SmoothFun n) (x : Fin n → ℝ) :
    lieDerivLinearMap hτ γ x = Dynamics.lieDeriv τ γ x :=
  rfl

/-- **Definition `def:LtauGamma` (`eq:Lie_derivation`)**: The Lie derivation
$\mathcal{L}_\tau \Gamma$ of an $\mathbb{A}$-submodule $\Gamma \subseteq C^\infty(\mathbb{R}^n)$
along a smooth vector field $\tau \in \mathfrak{X}(\mathbb{R}^n)$, defined over any commutative
ring $\mathbb{A}$ acting by constant scalars via `[SMul A ℝ] [IsScalarTower A ℝ (SmoothFun n)]`. -/
noncomputable def lieDerivSubmodule {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    (Γ : Submodule A (SmoothFun n)) : Submodule A (SmoothFun n) :=
  Γ.map ((lieDerivLinearMap hτ).restrictScalars A)

theorem lieDerivSubmodule_def {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    (Γ : Submodule A (SmoothFun n)) :
    lieDerivSubmodule hτ Γ = Γ.map ((lieDerivLinearMap hτ).restrictScalars A) :=
  rfl

/-- Equation `eq:Lie_derivation`: For a finitely generated submodule
$\Gamma = \langle \gamma_1, \dots, \gamma_d \rangle_{\mathbb{A}}$, its Lie derivation is
$\mathcal{L}_\tau \Gamma = \langle \mathcal{L}_\tau \gamma_1, \dots, \mathcal{L}_\tau \gamma_d
\rangle_{\mathbb{A}}$. -/
theorem lieDerivSubmodule_span {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    (s : Set (SmoothFun n)) :
    lieDerivSubmodule hτ (Submodule.span A s) =
      Submodule.span A (lieDerivLinearMap hτ '' s) := by
  simpa [lieDerivSubmodule_def] using
    Submodule.map_span ((lieDerivLinearMap hτ).restrictScalars A) s

/-- Monotonicity of `lieDerivSubmodule` in the submodule argument. -/
theorem lieDerivSubmodule_mono {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    {Γ₁ Γ₂ : Submodule A (SmoothFun n)} (h : Γ₁ ≤ Γ₂) :
    lieDerivSubmodule hτ Γ₁ ≤ lieDerivSubmodule hτ Γ₂ :=
  Submodule.map_mono h

/-- `lieDerivSubmodule` preserves finite generation. -/
theorem lieDerivSubmodule_fg {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    {Γ : Submodule A (SmoothFun n)} (hΓ : Γ.FG) :
    (lieDerivSubmodule hτ Γ).FG :=
  hΓ.map ((lieDerivLinearMap hτ).restrictScalars A)

/-- **Definition `def:invariant` (single vector field)**: A submodule
$\Gamma \subseteq C^\infty(\mathbb{R}^n)$ is *$\tau$-invariant* if
$\mathcal{L}_\tau \Gamma \subseteq \Gamma$. -/
def IsLieInvariant {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    (Γ : Submodule A (SmoothFun n)) : Prop :=
  lieDerivSubmodule hτ Γ ≤ Γ

theorem isLieInvariant_def {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    (Γ : Submodule A (SmoothFun n)) :
    IsLieInvariant hτ Γ = (lieDerivSubmodule hτ Γ ≤ Γ) :=
  rfl

/-- **Definition `def:invariant` (family of vector fields)**: A submodule
$\Gamma \subseteq C^\infty(\mathbb{R}^n)$ is *$\mathcal{T}$-invariant* if it is
$\tau_i$-invariant for every $\tau_i \in \mathcal{T}$. -/
def IsFamilyLieInvariant {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {ι : Type*} {T : ι → (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : ∀ i, ContDiff ℝ ∞ (T i)) (Γ : Submodule A (SmoothFun n)) : Prop :=
  ∀ i, IsLieInvariant (hT i) Γ

theorem isFamilyLieInvariant_def {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {ι : Type*} {T : ι → (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : ∀ i, ContDiff ℝ ∞ (T i)) (Γ : Submodule A (SmoothFun n)) :
    IsFamilyLieInvariant hT Γ = ∀ i, IsLieInvariant (hT i) Γ :=
  rfl

/-- **Appendix Lemma `lemma:Kstationaryproof` (Part 1)**: For any $h \in \Gamma$,
$\mathcal{L}_\tau h \in \mathcal{L}_\tau \Gamma$. -/
theorem lieDeriv_mem_lieDerivSubmodule {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    {Γ : Submodule A (SmoothFun n)} {h : SmoothFun n} (hh : h ∈ Γ) :
    lieDerivLinearMap hτ h ∈ lieDerivSubmodule hτ Γ :=
  Submodule.mem_map_of_mem hh

/-- **Appendix Lemma `lemma:Kstationaryproof` (Part 2)**: If $\Gamma$ is $\tau$-invariant and
$h \in \Gamma$, then $\mathcal{L}_\tau h \in \Gamma$. -/
theorem lieDeriv_mem_of_isLieInvariant {n : ℕ} {A : Type*} [CommRing A]
    [SMul A ℝ] [Module A (SmoothFun n)] [IsScalarTower A ℝ (SmoothFun n)]
    {τ : (Fin n → ℝ) → (Fin n → ℝ)} (hτ : ContDiff ℝ ∞ τ)
    {Γ : Submodule A (SmoothFun n)} (hinv : IsLieInvariant hτ Γ)
    {h : SmoothFun n} (hh : h ∈ Γ) :
    lieDerivLinearMap hτ h ∈ Γ :=
  hinv (lieDeriv_mem_lieDerivSubmodule hτ hh)

end Papers.arxiv_2512_17036
