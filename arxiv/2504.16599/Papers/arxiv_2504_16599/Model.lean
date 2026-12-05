module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sayeed Anwar, Gourab Kumar Sar, Timoteo
   Carletti, Dibakar Ghosh, "A Two-Dimensional Swarmalator Model with Higher-Order
   Interactions", arXiv:2504.16599, https://arxiv.org/abs/2504.16599, DOI:
   https://doi.org/10.1137/24m1707912. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 2D Higher-Order Swarmalator Model, Symmetries, and Rainbow Order Parameters

Formalization of the 2D higher-order swarmalator model (Sections 1–3.1 and Appendix B of
Anwar–Sar–Carletti–Ghosh, `arXiv:2504.16599`): governing trigonometric vector field, smoothness and
directional Jacobian formulas, torus quotient descent, uniform translation and $\pi$-cluster
symmetries, zero-mean interaction laws, rainbow order parameters $W_m^\pm, Z_m^\pm, S_m^\pm,
T_m^\pm$ built on `Dynamics.kuramotoMeanField` and `Dynamics.kuramotoOrderParam`, exact
order-parameter formulation equivalence, mean speed $V$, and collective state taxonomy.

## Main declarations

- `Papers.arxiv_2504_16599.velX`, `velY`, `velTheta`, `vectorField`, `IsSolution`,
  `IsEquilibrium`, `contDiff_vectorField`, `differentiable_vectorField`,
  `fderiv_vectorField_apply`.
- `Papers.arxiv_2504_16599.torusVelX`, `torusVelY`, `torusVelTheta`, `torusVectorField`.
- `Papers.arxiv_2504_16599.velX_add_const`, `velTheta_pi_cluster_shift`, `sum_velX`, `sum_velY`,
  `sum_velTheta_k2_zero`, `exists_sum_velTheta_ne_zero`.
- `Papers.arxiv_2504_16599.rainbowWPlus`..`rainbowTMinus`, `velX_eq_rainbowOrderParam`,
  `velY_eq_rainbowOrderParam`, `velTheta_eq_rainbowOrderParam`.
- `Papers.arxiv_2504_16599.meanSpeed`, `IsFullSyncOrderParams`..`IsMixedTypeIIIOrderParams`.

## Source correspondence

- Section 2, `\label{model}`: `velX`, `velY`, `velTheta`, `vectorField`, `IsSolution`,
  `IsEquilibrium`.
- Section 2, `\label{model-op}`:
  `rainbowWPlus`..`rainbowTMinus`, `velX_eq_rainbowOrderParam`..`velTheta_eq_rainbowOrderParam`.
- Section 3.1, Eq. (3) and state descriptions: `meanSpeed`, `IsFullSyncOrderParams`..
  `IsThickPhaseWaveOrderParams`.
- Appendix B: `IsMixedTypeIOrderParams`..`IsMixedTypeIIIOrderParams`.

## Formalization Notes

- Section 2 prints `(S_1^+, S_1^-, T_1^+, T_1^+)` instead of `(S_1^+, S_1^-, T_1^+, T_1^-)` and
  proposes `S_m^+ := max(S_m^+, S_m^-)`, `T_m^+ := max(T_m^+, T_m^-)`; we keep raw signed `W_m^±,
  Z_m^±` for `\label{model-op}` and express phase-wave / mixed predicates symmetrically.
- Appendix `\label{ni_states}` omits `S_1 ≠ S_2` in Mixed Types I and II (cf. Section 4); we
  include `S_1 ≠ S_2` so all seven collective order-parameter regimes are mutually exclusive.
-/

@[expose] public section

namespace Papers.arxiv_2504_16599

open Dynamics

/-! ### 1. Governing Trigonometric Vector Field, Solutions, and Equilibria -/

section VectorField

/-- The $x$-velocity $\dot{x}_i = u_i + (J / N) \sum_j \sin(x_j - x_i) \cos(\theta_j - \theta_i)$.
-/
noncomputable def velX {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  u i + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i)

/-- The $y$-velocity $\dot{y}_i = v_i + (J / N) \sum_j \sin(y_j - y_i) \cos(\theta_j - \theta_i)$.
-/
noncomputable def velY {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  v i + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (y j - y i) * Real.cos (θ j - θ i)

/-- The phase velocity $\dot{\theta}_i$ with natural frequency $\omega_i$, pairwise coupling
$K_1$, and triadic coupling $K_2$. -/
noncomputable def velTheta {N : ℕ} (K₁ K₂ : ℝ) (ω x y θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + (K₁ / (N : ℝ)) *
      ∑ j : Fin N, Real.sin (θ j - θ i) * (Real.cos (x j - x i) + Real.cos (y j - y i)) +
    (K₂ / ((N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i) *
      (Real.cos (2 * x j - x k - x i) + Real.cos (2 * y j - y k - y i))

theorem velX_def {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) (i : Fin N) : velX J u x θ i =
    u i + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := rfl
theorem velY_def {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) (i : Fin N) : velY J v y θ i =
    v i + (J / (N : ℝ)) * ∑ j : Fin N, Real.sin (y j - y i) * Real.cos (θ j - θ i) := rfl
theorem velTheta_def {N : ℕ} (K₁ K₂ : ℝ) (ω x y θ : Fin N → ℝ) (i : Fin N) :
    velTheta K₁ K₂ ω x y θ i = ω i + (K₁ / (N : ℝ)) *
        ∑ j : Fin N, Real.sin (θ j - θ i) * (Real.cos (x j - x i) + Real.cos (y j - y i)) +
      (K₂ / ((N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N, Real.sin (2 * θ j - θ k - θ i) *
        (Real.cos (2 * x j - x k - x i) + Real.cos (2 * y j - y k - y i)) := rfl
theorem velY_eq_velX {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) : velY J v y θ = velX J v y θ := rfl

@[simp, grind =] theorem velX_zero_coupling {N : ℕ} (u x θ : Fin N → ℝ) (i : Fin N) :
    velX 0 u x θ i = u i := by simp [velX_def]
@[simp, grind =] theorem velY_zero_coupling {N : ℕ} (v y θ : Fin N → ℝ) (i : Fin N) :
    velY 0 v y θ i = v i := by simp [velY_def]
@[grind =] theorem velTheta_zero_coupling {N : ℕ} (ω x y θ : Fin N → ℝ) (i : Fin N) :
    velTheta 0 0 ω x y θ i = ω i := by simp [velTheta_def]
@[simp, grind =] theorem velTheta_k2_zero {N : ℕ} (K₁ : ℝ) (ω x y θ : Fin N → ℝ) (i : Fin N) :
    velTheta K₁ 0 ω x y θ i = ω i + (K₁ / (N : ℝ)) *
      ∑ j : Fin N, Real.sin (θ j - θ i) * (Real.cos (x j - x i) + Real.cos (y j - y i)) := by
  simp [velTheta_def]
theorem velX_const {N : ℕ} (J : ℝ) (u : Fin N → ℝ) (c₁ c₃ : ℝ) (i : Fin N) :
    velX J u (fun _ ↦ c₁) (fun _ ↦ c₃) i = u i := by simp [velX_def]
theorem velY_const {N : ℕ} (J : ℝ) (v : Fin N → ℝ) (c₂ c₃ : ℝ) (i : Fin N) :
    velY J v (fun _ ↦ c₂) (fun _ ↦ c₃) i = v i := by simp [velY_def]
theorem velTheta_const {N : ℕ} (K₁ K₂ : ℝ) (ω : Fin N → ℝ) (c₁ c₂ c₃ : ℝ) (i : Fin N) :
    velTheta K₁ K₂ ω (fun _ ↦ c₁) (fun _ ↦ c₂) (fun _ ↦ c₃) i = ω i := by
  simp [velTheta_def, show 2 * c₃ - c₃ - c₃ = 0 by ring]

/-- Combined state-space vector field $(x, y, \theta) \mapsto (\dot{x}, \dot{y}, \dot{\theta})$. -/
noncomputable def vectorField {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  (velX J u z.1 z.2.2, velY J v z.2.1 z.2.2, velTheta K₁ K₂ ω z.1 z.2.1 z.2.2)

theorem vectorField_def {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) : vectorField J K₁ K₂ u v ω z =
    (velX J u z.1 z.2.2, velY J v z.2.1 z.2.2, velTheta K₁ K₂ ω z.1 z.2.1 z.2.2) := rfl
@[simp, grind =] theorem vectorField_fst {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    (vectorField J K₁ K₂ u v ω z).1 = velX J u z.1 z.2.2 := rfl
@[simp, grind =] theorem vectorField_snd_fst {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    (vectorField J K₁ K₂ u v ω z).2.1 = velY J v z.2.1 z.2.2 := rfl
@[simp, grind =] theorem vectorField_snd_snd {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    (vectorField J K₁ K₂ u v ω z).2.2 = velTheta K₁ K₂ ω z.1 z.2.1 z.2.2 := rfl

/-- Trajectory solution predicate for the 2D higher-order swarmalator ODE system. -/
def IsSolution {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) (x y θ : ℝ → Fin N → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt x (velX J u (x t) (θ t)) t ∧ HasDerivAt y (velY J v (y t) (θ t)) t ∧
    HasDerivAt θ (velTheta K₁ K₂ ω (x t) (y t) (θ t)) t

theorem isSolution_iff {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) (x y θ : ℝ → Fin N → ℝ) :
    IsSolution J K₁ K₂ u v ω x y θ ↔ ∀ t : ℝ, HasDerivAt x (velX J u (x t) (θ t)) t ∧
      HasDerivAt y (velY J v (y t) (θ t)) t ∧
      HasDerivAt θ (velTheta K₁ K₂ ω (x t) (y t) (θ t)) t := Iff.rfl
theorem isSolution_iff_hasDerivAt_vectorField {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (x y θ : ℝ → Fin N → ℝ) : IsSolution J K₁ K₂ u v ω x y θ ↔ ∀ t : ℝ,
      HasDerivAt (fun s ↦ (x s, y s, θ s))
        (vectorField J K₁ K₂ u v ω (x t, y t, θ t)) t :=
  ⟨fun h t ↦ (h t).1.prodMk ((h t).2.1.prodMk (h t).2.2),
   fun h t ↦ ⟨(h t).fst, (h t).snd.fst, (h t).snd.snd⟩⟩
theorem isSolution_iff_pi {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (x y θ : ℝ → Fin N → ℝ) : IsSolution J K₁ K₂ u v ω x y θ ↔ ∀ t : ℝ, ∀ i : Fin N,
      HasDerivAt (fun s ↦ x s i) (velX J u (x t) (θ t) i) t ∧
        HasDerivAt (fun s ↦ y s i) (velY J v (y t) (θ t) i) t ∧
        HasDerivAt (fun s ↦ θ s i) (velTheta K₁ K₂ ω (x t) (y t) (θ t) i) t := by
  simp only [isSolution_iff, hasDerivAt_pi, forall_and]

/-- Equilibrium (fixed point) predicate `velX = 0 ∧ velY = 0 ∧ velTheta = 0`. -/
def IsEquilibrium {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) (x y θ : Fin N → ℝ) : Prop :=
  velX J u x θ = 0 ∧ velY J v y θ = 0 ∧ velTheta K₁ K₂ ω x y θ = 0

theorem isEquilibrium_iff {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) (x y θ : Fin N → ℝ) :
    IsEquilibrium J K₁ K₂ u v ω x y θ ↔
      velX J u x θ = 0 ∧ velY J v y θ = 0 ∧ velTheta K₁ K₂ ω x y θ = 0 := Iff.rfl
theorem isEquilibrium_iff_vectorField_eq_zero {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (x y θ : Fin N → ℝ) :
    IsEquilibrium J K₁ K₂ u v ω x y θ ↔ vectorField J K₁ K₂ u v ω (x, y, θ) = 0 := by
  simp [isEquilibrium_iff, vectorField_def, Prod.ext_iff]
theorem isEquilibrium_iff_forall {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) (x y θ : Fin N → ℝ) :
    IsEquilibrium J K₁ K₂ u v ω x y θ ↔
      ∀ i : Fin N, velX J u x θ i = 0 ∧ velY J v y θ i = 0 ∧ velTheta K₁ K₂ ω x y θ i = 0 := by
  simp only [isEquilibrium_iff, funext_iff, Pi.zero_apply, forall_and]

/-- Every equilibrium configuration yields a constant trajectory solution. -/
theorem IsEquilibrium.isSolution_const {N : ℕ} {J K₁ K₂ : ℝ} {u v ω x y θ : Fin N → ℝ}
    (h : IsEquilibrium J K₁ K₂ u v ω x y θ) :
    IsSolution J K₁ K₂ u v ω (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ θ) := fun t ↦ by
  rcases h with ⟨hx, hy, hθ⟩; refine ⟨?_, ?_, ?_⟩ <;> simp [hx, hy, hθ, hasDerivAt_const]
theorem isSolution_const_iff_isEquilibrium {N : ℕ} (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ) :
    IsSolution J K₁ K₂ u v ω (fun _ ↦ x) (fun _ ↦ y) (fun _ ↦ θ) ↔
      IsEquilibrium J K₁ K₂ u v ω x y θ :=
  ⟨fun h ↦ let ⟨hx, hy, hθ⟩ := h 0; ⟨(hasDerivAt_const 0 x).unique hx |>.symm,
    (hasDerivAt_const 0 y).unique hy |>.symm, (hasDerivAt_const 0 θ).unique hθ |>.symm⟩,
   IsEquilibrium.isSolution_const⟩

private lemma contDiff_coord_sub {N : ℕ} {n : WithTop ℕ∞}
    (proj : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → Fin N → ℝ)
    (hproj : ContDiff ℝ n proj) (j i : Fin N) : ContDiff ℝ n (fun z ↦ proj z j - proj z i) :=
  (contDiff_pi.mp hproj j).sub (contDiff_pi.mp hproj i)

private lemma contDiff_coord_triadic {N : ℕ} {n : WithTop ℕ∞}
    (proj : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) → Fin N → ℝ)
    (hproj : ContDiff ℝ n proj) (j k i : Fin N) :
    ContDiff ℝ n (fun z ↦ 2 * proj z j - proj z k - proj z i) :=
  ((contDiff_const.mul (contDiff_pi.mp hproj j)).sub (contDiff_pi.mp hproj k)).sub
    (contDiff_pi.mp hproj i)

/-- $C^n$-smoothness of the $x$-velocity component for every
$n : \mathrm{WithTop}\,\mathbb{N}^\infty$. -/
theorem contDiff_velX {N : ℕ} {n : WithTop ℕ∞} (J : ℝ) (u : Fin N → ℝ) :
    ContDiff ℝ n (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ velX J u z.1 z.2.2) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_const.add (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))
  exact (Real.contDiff_sin.comp (contDiff_coord_sub Prod.fst contDiff_fst j i)).mul
    (Real.contDiff_cos.comp (contDiff_coord_sub (Prod.snd ∘ Prod.snd) contDiff_snd.snd j i))

/-- $C^n$-smoothness of the $y$-velocity component for every
$n : \mathrm{WithTop}\,\mathbb{N}^\infty$. -/
theorem contDiff_velY {N : ℕ} {n : WithTop ℕ∞} (J : ℝ) (v : Fin N → ℝ) :
    ContDiff ℝ n (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ velY J v z.2.1 z.2.2) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_const.add (contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_))
  exact (Real.contDiff_sin.comp (contDiff_coord_sub (Prod.fst ∘ Prod.snd) contDiff_snd.fst j i)).mul
    (Real.contDiff_cos.comp (contDiff_coord_sub (Prod.snd ∘ Prod.snd) contDiff_snd.snd j i))

/-- $C^n$-smoothness of the phase velocity component for every
$n : \mathrm{WithTop}\,\mathbb{N}^\infty$. -/
theorem contDiff_velTheta {N : ℕ} {n : WithTop ℕ∞} (K₁ K₂ : ℝ) (ω : Fin N → ℝ) :
    ContDiff ℝ n
      (fun z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ velTheta K₁ K₂ ω z.1 z.2.1 z.2.2) := by
  refine contDiff_pi.mpr fun i ↦ (contDiff_const.add (contDiff_const.mul (ContDiff.sum fun j _ ↦
    (Real.contDiff_sin.comp (contDiff_coord_sub (Prod.snd ∘ Prod.snd) contDiff_snd.snd j i)).mul
      ((Real.contDiff_cos.comp (contDiff_coord_sub Prod.fst contDiff_fst j i)).add
        (Real.contDiff_cos.comp
          (contDiff_coord_sub (Prod.fst ∘ Prod.snd) contDiff_snd.fst j i)))))).add
    (contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun k _ ↦
      (Real.contDiff_sin.comp
        (contDiff_coord_triadic (Prod.snd ∘ Prod.snd) contDiff_snd.snd j k i)).mul
        ((Real.contDiff_cos.comp (contDiff_coord_triadic Prod.fst contDiff_fst j k i)).add
          (Real.contDiff_cos.comp
            (contDiff_coord_triadic (Prod.fst ∘ Prod.snd) contDiff_snd.fst j k i)))))

/-- $C^n$-smoothness of the combined vector field `vectorField`. -/
theorem contDiff_vectorField {N : ℕ} {n : WithTop ℕ∞} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) :
    ContDiff ℝ n (vectorField J K₁ K₂ u v ω) :=
  (contDiff_velX J u).prodMk ((contDiff_velY J v).prodMk (contDiff_velTheta K₁ K₂ ω))
/-- Global Fréchet differentiability of `vectorField`. -/
theorem differentiable_vectorField {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) :
    Differentiable ℝ (vectorField J K₁ K₂ u v ω) :=
  (contDiff_vectorField (n := 1) J K₁ K₂ u v ω).differentiable one_ne_zero
/-- Continuity of `vectorField`. -/
theorem continuous_vectorField {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ) :
    Continuous (vectorField J K₁ K₂ u v ω) :=
  (differentiable_vectorField J K₁ K₂ u v ω).continuous

private noncomputable def pxProj (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] Fin N → ℝ :=
  ContinuousLinearMap.fst _ _ _
private noncomputable def pyProj (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] Fin N → ℝ :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)
private noncomputable def pθProj (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] Fin N → ℝ :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
private def diffProj {N : ℕ} (j i : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i
private def triadicProj {N : ℕ} (j k i : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ :=
  (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i

private lemma hasFDerivAt_coord_sub {N : ℕ}
    (P : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (j i : Fin N) :
    HasFDerivAt (fun w ↦ P w j - P w i) ((diffProj j i).comp P) z :=
  ((diffProj j i).comp P).hasFDerivAt

private lemma hasFDerivAt_coord_triadic {N : ℕ}
    (P : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] Fin N → ℝ)
    (z : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (j k i : Fin N) :
    HasFDerivAt (fun w ↦ 2 * P w j - P w k - P w i) ((triadicProj j k i).comp P) z := by
  have h : (fun w ↦ 2 * P w j - P w k - P w i) = ((triadicProj j k i).comp P) := by
    ext w; simp [triadicProj, two_smul, two_mul]
  rw [h]; exact ContinuousLinearMap.hasFDerivAt _

/-- Directional Fréchet derivative of `velX` in direction `dz = (dx, dy, dθ)`. -/
theorem fderiv_velX_apply {N : ℕ} (J : ℝ) (u : Fin N → ℝ)
    (z dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (fderiv ℝ (fun w ↦ velX J u w.1 w.2.2) z dz) i = (J / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (z.1 j - z.1 i) * Real.cos (z.2.2 j - z.2.2 i) * (dz.1 j - dz.1 i) -
       Real.sin (z.1 j - z.1 i) * Real.sin (z.2.2 j - z.2.2 i) * (dz.2.2 j - dz.2.2 i)) := by
  have hd : DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velX J u w.1 w.2.2) z := (contDiff_velX (n := 1) J u).differentiable one_ne_zero z
  rw [fderiv_pi (fun k ↦ (hasFDerivAt_pi'.mp hd.hasFDerivAt k).differentiableAt)]
  have hcoord : HasFDerivAt (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velX J u w.1 w.2.2 i) ((J / (N : ℝ)) • ∑ j : Fin N, (Real.sin (z.1 j - z.1 i) •
        ((-Real.sin (z.2.2 j - z.2.2 i)) • ((diffProj j i).comp (pθProj N))) +
        Real.cos (z.2.2 j - z.2.2 i) •
          (Real.cos (z.1 j - z.1 i) • ((diffProj j i).comp (pxProj N))))) z :=
    HasFDerivAt.const_add (u i) (HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_coord_sub (pxProj N) z j i).sin.fun_mul
        (hasFDerivAt_coord_sub (pθProj N) z j i).cos) (J / N))
  rw [ContinuousLinearMap.pi_apply, hcoord.fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, diffProj, sub_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, pxProj, pθProj, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Directional Fréchet derivative of `velY` in direction `dz = (dx, dy, dθ)`. -/
theorem fderiv_velY_apply {N : ℕ} (J : ℝ) (v : Fin N → ℝ)
    (z dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (fderiv ℝ (fun w ↦ velY J v w.2.1 w.2.2) z dz) i = (J / (N : ℝ)) * ∑ j : Fin N,
      (Real.cos (z.2.1 j - z.2.1 i) * Real.cos (z.2.2 j - z.2.2 i) * (dz.2.1 j - dz.2.1 i) -
       Real.sin (z.2.1 j - z.2.1 i) * Real.sin (z.2.2 j - z.2.2 i) * (dz.2.2 j - dz.2.2 i)) := by
  let S : ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ]
      ((Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) := (pyProj N).prod ((pxProj N).prod (pθProj N))
  have hd : DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velX J v w.1 w.2.2) (S z) := (contDiff_velX (n := 1) J v).differentiable one_ne_zero (S z)
  rw [show (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦ velY J v w.2.1 w.2.2) =
      (fun w ↦ velX J v w.1 w.2.2) ∘ S from rfl, fderiv_comp z hd S.differentiableAt,
    ContinuousLinearMap.comp_apply, S.fderiv, fderiv_velX_apply]
  rfl

/-- Directional Fréchet derivative of `velTheta` in direction `dz = (dx, dy, dθ)`. -/
theorem fderiv_velTheta_apply {N : ℕ} (K₁ K₂ : ℝ) (ω : Fin N → ℝ)
    (z dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) (i : Fin N) :
    (fderiv ℝ (fun w ↦ velTheta K₁ K₂ ω w.1 w.2.1 w.2.2) z dz) i =
      (K₁ / (N : ℝ)) * ∑ j : Fin N, (Real.cos (z.2.2 j - z.2.2 i) *
          (Real.cos (z.1 j - z.1 i) + Real.cos (z.2.1 j - z.2.1 i)) * (dz.2.2 j - dz.2.2 i) -
        Real.sin (z.2.2 j - z.2.2 i) * (Real.sin (z.1 j - z.1 i) * (dz.1 j - dz.1 i) +
          Real.sin (z.2.1 j - z.2.1 i) * (dz.2.1 j - dz.2.1 i))) +
      (K₂ / ((N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N,
        (Real.cos (2 * z.2.2 j - z.2.2 k - z.2.2 i) * (Real.cos (2 * z.1 j - z.1 k - z.1 i) +
            Real.cos (2 * z.2.1 j - z.2.1 k - z.2.1 i)) * (2 * dz.2.2 j - dz.2.2 k - dz.2.2 i) -
         Real.sin (2 * z.2.2 j - z.2.2 k - z.2.2 i) *
            (Real.sin (2 * z.1 j - z.1 k - z.1 i) * (2 * dz.1 j - dz.1 k - dz.1 i) +
             Real.sin (2 * z.2.1 j - z.2.1 k - z.2.1 i) *
               (2 * dz.2.1 j - dz.2.1 k - dz.2.1 i))) := by
  have hd : DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velTheta K₁ K₂ ω w.1 w.2.1 w.2.2) z :=
    (contDiff_velTheta (n := 1) K₁ K₂ ω).differentiable one_ne_zero z
  rw [fderiv_pi (fun k ↦ (hasFDerivAt_pi'.mp hd.hasFDerivAt k).differentiableAt)]
  have h1 : HasFDerivAt (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      ω i + (K₁ / (N : ℝ)) * ∑ j : Fin N, Real.sin (w.2.2 j - w.2.2 i) *
        (Real.cos (w.1 j - w.1 i) + Real.cos (w.2.1 j - w.2.1 i)))
      ((K₁ / (N : ℝ)) • ∑ j : Fin N,
        (Real.sin (z.2.2 j - z.2.2 i) •
           ((-Real.sin (z.1 j - z.1 i)) • ((diffProj j i).comp (pxProj N)) +
            (-Real.sin (z.2.1 j - z.2.1 i)) • ((diffProj j i).comp (pyProj N))) +
         (Real.cos (z.1 j - z.1 i) + Real.cos (z.2.1 j - z.2.1 i)) •
           (Real.cos (z.2.2 j - z.2.2 i) • ((diffProj j i).comp (pθProj N))))) z :=
    HasFDerivAt.const_add (ω i) (HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_coord_sub (pθProj N) z j i).sin.fun_mul
        ((hasFDerivAt_coord_sub (pxProj N) z j i).cos.fun_add
          (hasFDerivAt_coord_sub (pyProj N) z j i).cos)) (K₁ / N))
  have h2 : HasFDerivAt (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      (K₂ / ((N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N,
        Real.sin (2 * w.2.2 j - w.2.2 k - w.2.2 i) *
          (Real.cos (2 * w.1 j - w.1 k - w.1 i) +
            Real.cos (2 * w.2.1 j - w.2.1 k - w.2.1 i)))
      ((K₂ / ((N : ℝ) ^ 2)) • ∑ j : Fin N, ∑ k : Fin N,
        (Real.sin (2 * z.2.2 j - z.2.2 k - z.2.2 i) •
           ((-Real.sin (2 * z.1 j - z.1 k - z.1 i)) • ((triadicProj j k i).comp (pxProj N)) +
            (-Real.sin (2 * z.2.1 j - z.2.1 k - z.2.1 i)) •
              ((triadicProj j k i).comp (pyProj N))) +
         (Real.cos (2 * z.1 j - z.1 k - z.1 i) + Real.cos (2 * z.2.1 j - z.2.1 k - z.2.1 i)) •
           (Real.cos (2 * z.2.2 j - z.2.2 k - z.2.2 i) •
             ((triadicProj j k i).comp (pθProj N))))) z :=
    HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦
      (hasFDerivAt_coord_triadic (pθProj N) z j k i).sin.fun_mul
        ((hasFDerivAt_coord_triadic (pxProj N) z j k i).cos.fun_add
          (hasFDerivAt_coord_triadic (pyProj N) z j k i).cos)) (K₂ / (N : ℝ) ^ 2)
  have hfun : (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velTheta K₁ K₂ ω w.1 w.2.1 w.2.2 i) = fun w ↦
      (ω i + (K₁ / (N : ℝ)) * ∑ j : Fin N, Real.sin (w.2.2 j - w.2.2 i) *
        (Real.cos (w.1 j - w.1 i) + Real.cos (w.2.1 j - w.2.1 i))) +
      ((K₂ / ((N : ℝ) ^ 2)) * ∑ j : Fin N, ∑ k : Fin N,
        Real.sin (2 * w.2.2 j - w.2.2 k - w.2.2 i) *
          (Real.cos (2 * w.1 j - w.1 k - w.1 i) +
            Real.cos (2 * w.2.1 j - w.2.1 k - w.2.1 i))) := rfl
  rw [ContinuousLinearMap.pi_apply, hfun, (h1.fun_add h2).fderiv]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, diffProj, triadicProj, sub_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, pxProj, pyProj, pθProj,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', two_smul, two_mul]
  congr 1 <;> congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Block splitting of the Fréchet derivative of `vectorField`. -/
theorem fderiv_vectorField_apply {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (z dz : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    fderiv ℝ (vectorField J K₁ K₂ u v ω) z dz =
      (fderiv ℝ (fun w ↦ velX J u w.1 w.2.2) z dz,
       fderiv ℝ (fun w ↦ velY J v w.2.1 w.2.2) z dz,
       fderiv ℝ (fun w ↦ velTheta K₁ K₂ ω w.1 w.2.1 w.2.2) z dz) := by
  have hx : DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velX J u w.1 w.2.2) z := (contDiff_velX (n := 1) J u).differentiable one_ne_zero z
  have hy : DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velY J v w.2.1 w.2.2) z := (contDiff_velY (n := 1) J v).differentiable one_ne_zero z
  have hθ : DifferentiableAt ℝ (fun w : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
      velTheta K₁ K₂ ω w.1 w.2.1 w.2.2) z :=
    (contDiff_velTheta (n := 1) K₁ K₂ ω).differentiable one_ne_zero z
  rw [show vectorField J K₁ K₂ u v ω =
      fun w ↦ (velX J u w.1 w.2.2, (velY J v w.2.1 w.2.2, velTheta K₁ K₂ ω w.1 w.2.1 w.2.2))
      from rfl, (hx.hasFDerivAt.prodMk (hy.hasFDerivAt.prodMk hθ.hasFDerivAt)).fderiv]
  rfl

end VectorField

/-! ### 2. Periodicity, Torus Descent, Exact Symmetries, and Conservation Laws -/

section Symmetries

private lemma sin_add_int_mul_pi_mul_cos (α β : ℝ) (m : ℤ) :
    Real.sin (α + (m : ℝ) * Real.pi) * Real.cos (β + (m : ℝ) * Real.pi) =
      Real.sin α * Real.cos β := by
  rw [Real.sin_add_int_mul_pi, Real.cos_add_int_mul_pi]
  have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
  calc (-1 : ℝ) ^ m * Real.sin α * ((-1 : ℝ) ^ m * Real.cos β)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (Real.sin α * Real.cos β) := by ring
    _ = Real.sin α * Real.cos β := by rw [hsq, one_mul]

private lemma sub_add_two_pi_int (a b : ℝ) (m n : ℤ) :
    (a + 2 * Real.pi * (m : ℝ)) - (b + 2 * Real.pi * (n : ℝ)) =
      (a - b) + ((m - n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
private lemma triadic_add_two_pi_int (a b c : ℝ) (m n p : ℤ) :
    2 * (a + 2 * Real.pi * (m : ℝ)) - (b + 2 * Real.pi * (n : ℝ)) -
      (c + 2 * Real.pi * (p : ℝ)) =
      (2 * a - b - c) + ((2 * m - n - p : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
private lemma sub_add_pi_int (a b : ℝ) (m n : ℤ) :
    (a + (m : ℝ) * Real.pi) - (b + (n : ℝ) * Real.pi) =
      (a - b) + ((m - n : ℤ) : ℝ) * Real.pi := by push_cast; ring
private lemma triadic_add_pi_int (a b c : ℝ) (m n p : ℤ) :
    2 * (a + (m : ℝ) * Real.pi) - (b + (n : ℝ) * Real.pi) - (c + (p : ℝ) * Real.pi) =
      (2 * a - b - c) + ((2 * m - n - p : ℤ) : ℝ) * Real.pi := by push_cast; ring

/-- Independent $2\pi$-periodicity of `velX` in each agent's coordinates. -/
theorem velX_add_two_pi_int {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) (m_x m_θ : Fin N → ℤ) :
    velX J u (fun j ↦ x j + 2 * Real.pi * (m_x j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = velX J u x θ := by
  ext i; simp only [velX_def]; congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_add_two_pi_int, sub_add_two_pi_int, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]
/-- Independent $2\pi$-periodicity of `velY` in each agent's coordinates. -/
theorem velY_add_two_pi_int {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) (m_y m_θ : Fin N → ℤ) :
    velY J v (fun j ↦ y j + 2 * Real.pi * (m_y j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = velY J v y θ :=
  velX_add_two_pi_int J v y θ m_y m_θ
/-- Independent $2\pi$-periodicity of `velTheta` in each agent's coordinates. -/
theorem velTheta_add_two_pi_int {N : ℕ} (K₁ K₂ : ℝ) (ω x y θ : Fin N → ℝ)
    (m_x m_y m_θ : Fin N → ℤ) :
    velTheta K₁ K₂ ω (fun j ↦ x j + 2 * Real.pi * (m_x j : ℝ))
      (fun j ↦ y j + 2 * Real.pi * (m_y j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = velTheta K₁ K₂ ω x y θ := by
  ext i; simp only [velTheta_def]; congr 1
  · congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_add_two_pi_int, sub_add_two_pi_int, sub_add_two_pi_int, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [triadic_add_two_pi_int, triadic_add_two_pi_int, triadic_add_two_pi_int,
      Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
/-- Independent $2\pi$-periodicity of `vectorField`. -/
theorem vectorField_add_two_pi_int {N : ℕ} (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ)
    (m_x m_y m_θ : Fin N → ℤ) :
    vectorField J K₁ K₂ u v ω (fun j ↦ x j + 2 * Real.pi * (m_x j : ℝ),
      fun j ↦ y j + 2 * Real.pi * (m_y j : ℝ), fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) =
      vectorField J K₁ K₂ u v ω (x, y, θ) := by
  simp only [vectorField_def, velX_add_two_pi_int, velY_add_two_pi_int, velTheta_add_two_pi_int]

private lemma exists_add_two_pi_int_of_addCircle_eq {N : ℕ} {a b : Fin N → ℝ}
    (h : (fun j ↦ (a j : AddCircle (2 * Real.pi))) =
      (fun j ↦ (b j : AddCircle (2 * Real.pi)))) :
    ∃ m : Fin N → ℤ, a = fun j ↦ b j + 2 * Real.pi * (m j : ℝ) := by
  have hex : ∀ j : Fin N, ∃ m : ℤ, a j = b j + 2 * Real.pi * (m : ℝ) := fun j ↦ by
    have hj : ((a j - b j : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
      rw [AddCircle.coe_sub, congrFun h j, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hj
    rw [zsmul_eq_mul] at hm; exact ⟨m, by linarith⟩
  choose m hm using hex; exact ⟨m, funext hm⟩

/-- `velX` depends only on the `AddCircle (2 * Real.pi)` classes of `x` and `θ`. -/
theorem velX_eq_of_coe_addCircle_eq {N : ℕ} (J : ℝ) (u : Fin N → ℝ) {x x' θ θ' : Fin N → ℝ}
    (hx : (fun j ↦ (x j : AddCircle (2 * Real.pi))) = (fun j ↦ (x' j : AddCircle (2 * Real.pi))))
    (hθ : (fun j ↦ (θ j : AddCircle (2 * Real.pi))) =
      (fun j ↦ (θ' j : AddCircle (2 * Real.pi)))) : velX J u x θ = velX J u x' θ' := by
  obtain ⟨m_x, rfl⟩ := exists_add_two_pi_int_of_addCircle_eq hx
  obtain ⟨m_θ, rfl⟩ := exists_add_two_pi_int_of_addCircle_eq hθ
  exact velX_add_two_pi_int J u x' θ' m_x m_θ
/-- `velY` depends only on the `AddCircle (2 * Real.pi)` classes of `y` and `θ`. -/
theorem velY_eq_of_coe_addCircle_eq {N : ℕ} (J : ℝ) (v : Fin N → ℝ) {y y' θ θ' : Fin N → ℝ}
    (hy : (fun j ↦ (y j : AddCircle (2 * Real.pi))) = (fun j ↦ (y' j : AddCircle (2 * Real.pi))))
    (hθ : (fun j ↦ (θ j : AddCircle (2 * Real.pi))) =
      (fun j ↦ (θ' j : AddCircle (2 * Real.pi)))) : velY J v y θ = velY J v y' θ' :=
  velX_eq_of_coe_addCircle_eq J v hy hθ
/-- `velTheta` depends only on the `AddCircle (2 * Real.pi)` classes of `x`, `y`, and `θ`. -/
theorem velTheta_eq_of_coe_addCircle_eq {N : ℕ} (K₁ K₂ : ℝ) (ω : Fin N → ℝ)
    {x x' y y' θ θ' : Fin N → ℝ}
    (hx : (fun j ↦ (x j : AddCircle (2 * Real.pi))) = (fun j ↦ (x' j : AddCircle (2 * Real.pi))))
    (hy : (fun j ↦ (y j : AddCircle (2 * Real.pi))) = (fun j ↦ (y' j : AddCircle (2 * Real.pi))))
    (hθ : (fun j ↦ (θ j : AddCircle (2 * Real.pi))) =
      (fun j ↦ (θ' j : AddCircle (2 * Real.pi)))) :
    velTheta K₁ K₂ ω x y θ = velTheta K₁ K₂ ω x' y' θ' := by
  obtain ⟨m_x, rfl⟩ := exists_add_two_pi_int_of_addCircle_eq hx
  obtain ⟨m_y, rfl⟩ := exists_add_two_pi_int_of_addCircle_eq hy
  obtain ⟨m_θ, rfl⟩ := exists_add_two_pi_int_of_addCircle_eq hθ
  exact velTheta_add_two_pi_int K₁ K₂ ω x' y' θ' m_x m_y m_θ

/-- Canonical quotient $x$-velocity descended to `Fin N → AddCircle (2 * Real.pi)`. -/
noncomputable def torusVelX {N : ℕ} (J : ℝ) (u : Fin N → ℝ)
    (x θ : Fin N → AddCircle (2 * Real.pi)) (i : Fin N) : ℝ :=
  velX J u (fun j ↦ Quotient.out (x j)) (fun j ↦ Quotient.out (θ j)) i
/-- Canonical quotient $y$-velocity descended to `Fin N → AddCircle (2 * Real.pi)`. -/
noncomputable def torusVelY {N : ℕ} (J : ℝ) (v : Fin N → ℝ)
    (y θ : Fin N → AddCircle (2 * Real.pi)) (i : Fin N) : ℝ :=
  velY J v (fun j ↦ Quotient.out (y j)) (fun j ↦ Quotient.out (θ j)) i
/-- Canonical quotient phase velocity descended to `Fin N → AddCircle (2 * Real.pi)`. -/
noncomputable def torusVelTheta {N : ℕ} (K₁ K₂ : ℝ) (ω : Fin N → ℝ)
    (x y θ : Fin N → AddCircle (2 * Real.pi)) (i : Fin N) : ℝ :=
  velTheta K₁ K₂ ω (fun j ↦ Quotient.out (x j)) (fun j ↦ Quotient.out (y j))
    (fun j ↦ Quotient.out (θ j)) i
/-- Canonical quotient vector field descended to `(Fin N → AddCircle (2 * Real.pi))³`. -/
noncomputable def torusVectorField {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (z : (Fin N → AddCircle (2 * Real.pi)) × (Fin N → AddCircle (2 * Real.pi)) ×
      (Fin N → AddCircle (2 * Real.pi))) : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  (torusVelX J u z.1 z.2.2, torusVelY J v z.2.1 z.2.2, torusVelTheta K₁ K₂ ω z.1 z.2.1 z.2.2)

@[simp] theorem torusVelX_coe {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) :
    torusVelX J u (fun j ↦ (x j : AddCircle (2 * Real.pi)))
      (fun j ↦ (θ j : AddCircle (2 * Real.pi))) = velX J u x θ :=
  velX_eq_of_coe_addCircle_eq J u (funext fun _ ↦ Quotient.out_eq _)
    (funext fun _ ↦ Quotient.out_eq _)
@[simp] theorem torusVelY_coe {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) :
    torusVelY J v (fun j ↦ (y j : AddCircle (2 * Real.pi)))
      (fun j ↦ (θ j : AddCircle (2 * Real.pi))) = velY J v y θ :=
  velY_eq_of_coe_addCircle_eq J v (funext fun _ ↦ Quotient.out_eq _)
    (funext fun _ ↦ Quotient.out_eq _)
@[simp] theorem torusVelTheta_coe {N : ℕ} (K₁ K₂ : ℝ) (ω x y θ : Fin N → ℝ) :
    torusVelTheta K₁ K₂ ω (fun j ↦ (x j : AddCircle (2 * Real.pi)))
      (fun j ↦ (y j : AddCircle (2 * Real.pi)))
      (fun j ↦ (θ j : AddCircle (2 * Real.pi))) = velTheta K₁ K₂ ω x y θ :=
  velTheta_eq_of_coe_addCircle_eq K₁ K₂ ω (funext fun _ ↦ Quotient.out_eq _)
    (funext fun _ ↦ Quotient.out_eq _) (funext fun _ ↦ Quotient.out_eq _)
@[simp] theorem torusVectorField_coe {N : ℕ} (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ) :
    torusVectorField J K₁ K₂ u v ω (fun j ↦ (x j : AddCircle (2 * Real.pi)),
      fun j ↦ (y j : AddCircle (2 * Real.pi)), fun j ↦ (θ j : AddCircle (2 * Real.pi))) =
      vectorField J K₁ K₂ u v ω (x, y, θ) := by
  simp only [torusVectorField, vectorField_def, torusVelX_coe, torusVelY_coe, torusVelTheta_coe]

/-- Uniform translation invariance of `velX`. -/
theorem velX_add_const {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) (c₁ c₃ : ℝ) :
    velX J u (fun j ↦ x j + c₁) (fun j ↦ θ j + c₃) = velX J u x θ := by ext i; simp [velX_def]
/-- Uniform translation invariance of `velY`. -/
theorem velY_add_const {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) (c₂ c₃ : ℝ) :
    velY J v (fun j ↦ y j + c₂) (fun j ↦ θ j + c₃) = velY J v y θ := by ext i; simp [velY_def]
/-- Uniform translation invariance of `velTheta`. -/
theorem velTheta_add_const {N : ℕ} (K₁ K₂ : ℝ) (ω x y θ : Fin N → ℝ) (c₁ c₂ c₃ : ℝ) :
    velTheta K₁ K₂ ω (fun j ↦ x j + c₁) (fun j ↦ y j + c₂) (fun j ↦ θ j + c₃) =
      velTheta K₁ K₂ ω x y θ := by
  ext i; simp only [velTheta_def]; congr 1
  · congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring_nf
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring_nf
/-- Uniform translation invariance of `vectorField`. -/
theorem vectorField_add_const {N : ℕ} (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ) (c₁ c₂ c₃ : ℝ) :
    vectorField J K₁ K₂ u v ω (fun j ↦ x j + c₁, fun j ↦ y j + c₂, fun j ↦ θ j + c₃) =
      vectorField J K₁ K₂ u v ω (x, y, θ) := by
  simp only [vectorField_def, velX_add_const, velY_add_const, velTheta_add_const]
theorem isEquilibrium_add_const_iff {N : ℕ} (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ)
    (c₁ c₂ c₃ : ℝ) : IsEquilibrium J K₁ K₂ u v ω (fun j ↦ x j + c₁)
      (fun j ↦ y j + c₂) (fun j ↦ θ j + c₃) ↔ IsEquilibrium J K₁ K₂ u v ω x y θ := by
  simp [isEquilibrium_iff, velX_add_const, velY_add_const, velTheta_add_const]

private lemma hasDerivAt_add_const_coord_iff {N : ℕ} (f : ℝ → Fin N → ℝ) (v c t : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ f s i + c) v t ↔ HasDerivAt (fun s ↦ f s i) v t := by
  simpa only [add_zero] using (hasDerivAt_add_const_iff c :
    HasDerivAt (fun s ↦ f s i + c) v t ↔ HasDerivAt (fun s ↦ f s i) v t)

theorem isSolution_add_const_iff {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (x y θ : ℝ → Fin N → ℝ) (c₁ c₂ c₃ : ℝ) :
    IsSolution J K₁ K₂ u v ω (fun t j ↦ x t j + c₁) (fun t j ↦ y t j + c₂)
      (fun t j ↦ θ t j + c₃) ↔ IsSolution J K₁ K₂ u v ω x y θ := by
  simp only [isSolution_iff_pi, velX_add_const, velY_add_const, velTheta_add_const,
    hasDerivAt_add_const_coord_iff]

/-- Exact nonlinear $\pi$-cluster equivariance of `velX`. -/
theorem velX_pi_cluster_shift {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) (n : Fin N → ℤ) :
    velX J u (fun j ↦ x j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = velX J u x θ := by
  ext i; simp only [velX_def]; congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_add_pi_int, sub_add_pi_int, sin_add_int_mul_pi_mul_cos]
/-- Exact nonlinear $\pi$-cluster equivariance of `velY`. -/
theorem velY_pi_cluster_shift {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) (n : Fin N → ℤ) :
    velY J v (fun j ↦ y j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = velY J v y θ := velX_pi_cluster_shift J v y θ n
/-- Exact nonlinear $\pi$-cluster equivariance of `velTheta` for both $K_1$ and $K_2$ terms. -/
theorem velTheta_pi_cluster_shift {N : ℕ} (K₁ K₂ : ℝ) (ω x y θ : Fin N → ℝ) (n : Fin N → ℤ) :
    velTheta K₁ K₂ ω (fun j ↦ x j + (n j : ℝ) * Real.pi) (fun j ↦ y j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = velTheta K₁ K₂ ω x y θ := by
  ext i; simp only [velTheta_def]; congr 1
  · congr 1; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_add_pi_int, sub_add_pi_int, sub_add_pi_int, mul_add, mul_add (Real.sin (θ j - θ i)),
      sin_add_int_mul_pi_mul_cos, sin_add_int_mul_pi_mul_cos]
  · congr 1; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [triadic_add_pi_int, triadic_add_pi_int, triadic_add_pi_int, mul_add,
      mul_add (Real.sin (2 * θ j - θ k - θ i)), sin_add_int_mul_pi_mul_cos,
      sin_add_int_mul_pi_mul_cos]
/-- Exact nonlinear $\pi$-cluster equivariance of `vectorField`. -/
theorem vectorField_pi_cluster_shift {N : ℕ} (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ)
    (n : Fin N → ℤ) : vectorField J K₁ K₂ u v ω (fun j ↦ x j + (n j : ℝ) * Real.pi,
      fun j ↦ y j + (n j : ℝ) * Real.pi, fun j ↦ θ j + (n j : ℝ) * Real.pi) =
      vectorField J K₁ K₂ u v ω (x, y, θ) := by
  simp only [vectorField_def, velX_pi_cluster_shift, velY_pi_cluster_shift,
    velTheta_pi_cluster_shift]
theorem isEquilibrium_pi_cluster_shift_iff {N : ℕ} (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ)
    (n : Fin N → ℤ) : IsEquilibrium J K₁ K₂ u v ω (fun j ↦ x j + (n j : ℝ) * Real.pi)
      (fun j ↦ y j + (n j : ℝ) * Real.pi) (fun j ↦ θ j + (n j : ℝ) * Real.pi) ↔
      IsEquilibrium J K₁ K₂ u v ω x y θ := by
  simp [isEquilibrium_iff, velX_pi_cluster_shift, velY_pi_cluster_shift, velTheta_pi_cluster_shift]
theorem isSolution_pi_cluster_shift_iff {N : ℕ} (J K₁ K₂ : ℝ) (u v ω : Fin N → ℝ)
    (x y θ : ℝ → Fin N → ℝ) (n : Fin N → ℤ) :
    IsSolution J K₁ K₂ u v ω (fun t j ↦ x t j + (n j : ℝ) * Real.pi)
      (fun t j ↦ y t j + (n j : ℝ) * Real.pi) (fun t j ↦ θ t j + (n j : ℝ) * Real.pi) ↔
      IsSolution J K₁ K₂ u v ω x y θ := by
  simp only [isSolution_iff_pi, velX_pi_cluster_shift, velY_pi_cluster_shift,
    velTheta_pi_cluster_shift, hasDerivAt_add_const_coord_iff]

private lemma sum_sum_skew_eq_zero {N : ℕ} (F : Fin N → Fin N → ℝ)
    (hskew : ∀ i j, F j i = -F i j) : ∑ i : Fin N, ∑ j : Fin N, F i j = 0 := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, F i j = ∑ i : Fin N, ∑ j : Fin N, F j i :=
    Finset.sum_comm
  have hneg : (∑ i : Fin N, ∑ j : Fin N, F j i) = -∑ i : Fin N, ∑ j : Fin N, F i j := by
    calc (∑ i : Fin N, ∑ j : Fin N, F j i)
        = ∑ i : Fin N, ∑ j : Fin N, -F i j :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hskew i j
      _ = -∑ i : Fin N, ∑ j : Fin N, F i j := by simp only [Finset.sum_neg_distrib]
  linarith

/-- Conservation of total $x$-momentum: $\sum_i \dot{x}_i = \sum_i u_i$ for any coupling $J$. -/
theorem sum_velX {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) :
    ∑ i : Fin N, velX J u x θ i = ∑ i : Fin N, u i := by
  simp only [velX_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero : ∑ i : Fin N, ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) = 0 :=
    sum_sum_skew_eq_zero _ fun i j ↦ by
      rw [← neg_sub (x j) (x i), Real.sin_neg, ← neg_sub (θ j) (θ i), Real.cos_neg]; ring
  rw [hzero, mul_zero, add_zero]
/-- Conservation of total $y$-momentum: $\sum_i \dot{y}_i = \sum_i v_i$ for any coupling $J$. -/
theorem sum_velY {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) :
    ∑ i : Fin N, velY J v y θ i = ∑ i : Fin N, v i := sum_velX J v y θ
/-- Zero-drift conservation $\sum_i \dot{x}_i = 0$ when $u = 0$. -/
theorem sum_velX_zero_drift {N : ℕ} (J : ℝ) (x θ : Fin N → ℝ) :
    ∑ i : Fin N, velX J 0 x θ i = 0 := by simp [sum_velX]
/-- Zero-drift conservation $\sum_i \dot{y}_i = 0$ when $v = 0$. -/
theorem sum_velY_zero_drift {N : ℕ} (J : ℝ) (y θ : Fin N → ℝ) :
    ∑ i : Fin N, velY J 0 y θ i = 0 := by simp [sum_velY]
/-- Pairwise phase-momentum conservation $\sum_i \dot{\theta}_i = \sum_i \omega_i$ when $K_2 = 0$.
-/
theorem sum_velTheta_k2_zero {N : ℕ} (K₁ : ℝ) (ω x y θ : Fin N → ℝ) :
    ∑ i : Fin N, velTheta K₁ 0 ω x y θ i = ∑ i : Fin N, ω i := by
  simp only [velTheta_k2_zero, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero : ∑ i : Fin N, ∑ j : Fin N,
      Real.sin (θ j - θ i) * (Real.cos (x j - x i) + Real.cos (y j - y i)) = 0 :=
    sum_sum_skew_eq_zero _ fun i j ↦ by
      rw [← neg_sub (θ j) (θ i), Real.sin_neg, ← neg_sub (x j) (x i), Real.cos_neg,
        ← neg_sub (y j) (y i), Real.cos_neg]; ring
  rw [hzero, mul_zero, add_zero]
/-- Zero-frequency pairwise phase-momentum conservation $\sum_i \dot{\theta}_i = 0$ when
$K_2 = 0$ and $\omega = 0$. -/
theorem sum_velTheta_k2_zero_zero_freq {N : ℕ} (K₁ : ℝ) (x y θ : Fin N → ℝ) :
    ∑ i : Fin N, velTheta K₁ 0 0 x y θ i = 0 := by rw [sum_velTheta_k2_zero]; simp

/-- Non-conservation & non-equilibrium witness for $K_2 \neq 0$ ($N = 3$, $\theta = (0, 0, \pi/2)$).
-/
theorem exists_sum_velTheta_ne_zero :
    ∃ (θ : Fin 3 → ℝ), ∑ i : Fin 3, velTheta 0 1 0 0 0 θ i ≠ 0 := by
  refine ⟨![0, 0, Real.pi / 2], ?_⟩
  simp only [velTheta_def, Pi.zero_apply, zero_add, zero_div, zero_mul, sub_zero, Real.cos_zero,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num [sub_eq_add_neg, Real.sin_pi_div_two, Real.sin_neg,
    show Real.pi + -(Real.pi / 2) = Real.pi / 2 by ring,
    show -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi by ring,
    show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
/-- Non-equilibrium witness showing `IsEquilibrium` is nontrivial for $K_2 \neq 0$. -/
theorem exists_not_isEquilibrium_witness :
    ∃ (θ : Fin 3 → ℝ), ¬ IsEquilibrium 0 0 1 0 0 0 0 0 θ :=
  let ⟨θ, hne⟩ := exists_sum_velTheta_ne_zero; ⟨θ, fun h ↦ hne (by simp [h.2.2])⟩

end Symmetries

/-! ### 3. Rainbow Order Parameters -/

section RainbowOrderParameters

/-- Complex rainbow order parameter $W_m^+(x, \theta) = N^{-1} \sum_j e^{i m (x_j + \theta_j)}$.
-/
noncomputable def rainbowWPlus (N m : ℕ) (x θ : Fin N → ℝ) : ℂ :=
  kuramotoMeanField N (fun j ↦ (m : ℝ) * (x j + θ j))
/-- Complex rainbow order parameter $W_m^-(x, \theta) = N^{-1} \sum_j e^{i m (x_j - \theta_j)}$.
-/
noncomputable def rainbowWMinus (N m : ℕ) (x θ : Fin N → ℝ) : ℂ :=
  kuramotoMeanField N (fun j ↦ (m : ℝ) * (x j - θ j))
/-- Complex rainbow order parameter $Z_m^+(y, \theta) = N^{-1} \sum_j e^{i m (y_j + \theta_j)}$.
-/
noncomputable def rainbowZPlus (N m : ℕ) (y θ : Fin N → ℝ) : ℂ :=
  kuramotoMeanField N (fun j ↦ (m : ℝ) * (y j + θ j))
/-- Complex rainbow order parameter $Z_m^-(y, \theta) = N^{-1} \sum_j e^{i m (y_j - \theta_j)}$.
-/
noncomputable def rainbowZMinus (N m : ℕ) (y θ : Fin N → ℝ) : ℂ :=
  kuramotoMeanField N (fun j ↦ (m : ℝ) * (y j - θ j))
/-- Scalar rainbow order parameter $S_m^+(x, \theta) = \|W_m^+(x, \theta)\| \in [0, 1]$. -/
noncomputable def rainbowSPlus (N m : ℕ) (x θ : Fin N → ℝ) : ℝ :=
  kuramotoOrderParam N (fun j ↦ (m : ℝ) * (x j + θ j))
/-- Scalar rainbow order parameter $S_m^-(x, \theta) = \|W_m^-(x, \theta)\| \in [0, 1]$. -/
noncomputable def rainbowSMinus (N m : ℕ) (x θ : Fin N → ℝ) : ℝ :=
  kuramotoOrderParam N (fun j ↦ (m : ℝ) * (x j - θ j))
/-- Scalar rainbow order parameter $T_m^+(y, \theta) = \|Z_m^+(y, \theta)\| \in [0, 1]$. -/
noncomputable def rainbowTPlus (N m : ℕ) (y θ : Fin N → ℝ) : ℝ :=
  kuramotoOrderParam N (fun j ↦ (m : ℝ) * (y j + θ j))
/-- Scalar rainbow order parameter $T_m^-(y, \theta) = \|Z_m^-(y, \theta)\| \in [0, 1]$. -/
noncomputable def rainbowTMinus (N m : ℕ) (y θ : Fin N → ℝ) : ℝ :=
  kuramotoOrderParam N (fun j ↦ (m : ℝ) * (y j - θ j))

theorem rainbowWPlus_def (N m : ℕ) (x θ : Fin N → ℝ) :
    rainbowWPlus N m x θ = kuramotoMeanField N (fun j ↦ (m : ℝ) * (x j + θ j)) := rfl
theorem rainbowWMinus_def (N m : ℕ) (x θ : Fin N → ℝ) :
    rainbowWMinus N m x θ = kuramotoMeanField N (fun j ↦ (m : ℝ) * (x j - θ j)) := rfl
theorem rainbowZPlus_def (N m : ℕ) (y θ : Fin N → ℝ) :
    rainbowZPlus N m y θ = kuramotoMeanField N (fun j ↦ (m : ℝ) * (y j + θ j)) := rfl
theorem rainbowZMinus_def (N m : ℕ) (y θ : Fin N → ℝ) :
    rainbowZMinus N m y θ = kuramotoMeanField N (fun j ↦ (m : ℝ) * (y j - θ j)) := rfl
theorem rainbowSPlus_def (N m : ℕ) (x θ : Fin N → ℝ) :
    rainbowSPlus N m x θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * (x j + θ j)) := rfl
theorem rainbowSMinus_def (N m : ℕ) (x θ : Fin N → ℝ) :
    rainbowSMinus N m x θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * (x j - θ j)) := rfl
theorem rainbowTPlus_def (N m : ℕ) (y θ : Fin N → ℝ) :
    rainbowTPlus N m y θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * (y j + θ j)) := rfl
theorem rainbowTMinus_def (N m : ℕ) (y θ : Fin N → ℝ) :
    rainbowTMinus N m y θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * (y j - θ j)) := rfl

@[simp] theorem norm_rainbowWPlus (N m : ℕ) (x θ : Fin N → ℝ) :
    ‖rainbowWPlus N m x θ‖ = rainbowSPlus N m x θ := (kuramotoOrderParam_def _ _).symm
@[simp] theorem norm_rainbowWMinus (N m : ℕ) (x θ : Fin N → ℝ) :
    ‖rainbowWMinus N m x θ‖ = rainbowSMinus N m x θ := (kuramotoOrderParam_def _ _).symm
@[simp] theorem norm_rainbowZPlus (N m : ℕ) (y θ : Fin N → ℝ) :
    ‖rainbowZPlus N m y θ‖ = rainbowTPlus N m y θ := (kuramotoOrderParam_def _ _).symm
@[simp] theorem norm_rainbowZMinus (N m : ℕ) (y θ : Fin N → ℝ) :
    ‖rainbowZMinus N m y θ‖ = rainbowTMinus N m y θ := (kuramotoOrderParam_def _ _).symm

@[simp] theorem rainbowWPlus_zero_agents (m : ℕ) (x θ : Fin 0 → ℝ) :
    rainbowWPlus 0 m x θ = 0 := kuramotoMeanField_zero _
@[simp] theorem rainbowWMinus_zero_agents (m : ℕ) (x θ : Fin 0 → ℝ) :
    rainbowWMinus 0 m x θ = 0 := kuramotoMeanField_zero _
@[simp] theorem rainbowZPlus_zero_agents (m : ℕ) (y θ : Fin 0 → ℝ) :
    rainbowZPlus 0 m y θ = 0 := kuramotoMeanField_zero _
@[simp] theorem rainbowZMinus_zero_agents (m : ℕ) (y θ : Fin 0 → ℝ) :
    rainbowZMinus 0 m y θ = 0 := kuramotoMeanField_zero _
@[simp] theorem rainbowSPlus_zero_agents (m : ℕ) (x θ : Fin 0 → ℝ) :
    rainbowSPlus 0 m x θ = 0 := kuramotoOrderParam_zero _
@[simp] theorem rainbowSMinus_zero_agents (m : ℕ) (x θ : Fin 0 → ℝ) :
    rainbowSMinus 0 m x θ = 0 := kuramotoOrderParam_zero _
@[simp] theorem rainbowTPlus_zero_agents (m : ℕ) (y θ : Fin 0 → ℝ) :
    rainbowTPlus 0 m y θ = 0 := kuramotoOrderParam_zero _
@[simp] theorem rainbowTMinus_zero_agents (m : ℕ) (y θ : Fin 0 → ℝ) :
    rainbowTMinus 0 m y θ = 0 := kuramotoOrderParam_zero _

theorem rainbowSPlus_nonneg (N m : ℕ) (x θ : Fin N → ℝ) :
    0 ≤ rainbowSPlus N m x θ := kuramotoOrderParam_nonneg _ _
theorem rainbowSMinus_nonneg (N m : ℕ) (x θ : Fin N → ℝ) :
    0 ≤ rainbowSMinus N m x θ := kuramotoOrderParam_nonneg _ _
theorem rainbowTPlus_nonneg (N m : ℕ) (y θ : Fin N → ℝ) :
    0 ≤ rainbowTPlus N m y θ := kuramotoOrderParam_nonneg _ _
theorem rainbowTMinus_nonneg (N m : ℕ) (y θ : Fin N → ℝ) :
    0 ≤ rainbowTMinus N m y θ := kuramotoOrderParam_nonneg _ _
theorem rainbowSPlus_le_one (N m : ℕ) (x θ : Fin N → ℝ) :
    rainbowSPlus N m x θ ≤ 1 := kuramotoOrderParam_le_one _ _
theorem rainbowSMinus_le_one (N m : ℕ) (x θ : Fin N → ℝ) :
    rainbowSMinus N m x θ ≤ 1 := kuramotoOrderParam_le_one _ _
theorem rainbowTPlus_le_one (N m : ℕ) (y θ : Fin N → ℝ) :
    rainbowTPlus N m y θ ≤ 1 := kuramotoOrderParam_le_one _ _
theorem rainbowTMinus_le_one (N m : ℕ) (y θ : Fin N → ℝ) :
    rainbowTMinus N m y θ ≤ 1 := kuramotoOrderParam_le_one _ _

private lemma norm_exp_I_mul_ofReal (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Translation equivariance of $W_m^+$. -/
theorem rainbowWPlus_add_const (N m : ℕ) (x θ : Fin N → ℝ) (c₁ c₃ : ℝ) :
    rainbowWPlus N m (fun j ↦ x j + c₁) (fun j ↦ θ j + c₃) =
      Complex.exp (Complex.I * (((m : ℝ) * (c₁ + c₃) : ℝ) : ℂ)) * rainbowWPlus N m x θ := by
  rw [rainbowWPlus_def, show (fun j ↦ (m : ℝ) * ((x j + c₁) + (θ j + c₃))) =
      fun j ↦ (m : ℝ) * (x j + θ j) + (m : ℝ) * (c₁ + c₃) by funext j; ring,
    kuramotoMeanField_add_const, ← rainbowWPlus_def]
/-- Translation equivariance of $W_m^-$. -/
theorem rainbowWMinus_add_const (N m : ℕ) (x θ : Fin N → ℝ) (c₁ c₃ : ℝ) :
    rainbowWMinus N m (fun j ↦ x j + c₁) (fun j ↦ θ j + c₃) =
      Complex.exp (Complex.I * (((m : ℝ) * (c₁ - c₃) : ℝ) : ℂ)) * rainbowWMinus N m x θ := by
  rw [rainbowWMinus_def, show (fun j ↦ (m : ℝ) * ((x j + c₁) - (θ j + c₃))) =
      fun j ↦ (m : ℝ) * (x j - θ j) + (m : ℝ) * (c₁ - c₃) by funext j; ring,
    kuramotoMeanField_add_const, ← rainbowWMinus_def]
/-- Translation equivariance of $Z_m^+$. -/
theorem rainbowZPlus_add_const (N m : ℕ) (y θ : Fin N → ℝ) (c₂ c₃ : ℝ) :
    rainbowZPlus N m (fun j ↦ y j + c₂) (fun j ↦ θ j + c₃) =
      Complex.exp (Complex.I * (((m : ℝ) * (c₂ + c₃) : ℝ) : ℂ)) * rainbowZPlus N m y θ :=
  rainbowWPlus_add_const N m y θ c₂ c₃
/-- Translation equivariance of $Z_m^-$. -/
theorem rainbowZMinus_add_const (N m : ℕ) (y θ : Fin N → ℝ) (c₂ c₃ : ℝ) :
    rainbowZMinus N m (fun j ↦ y j + c₂) (fun j ↦ θ j + c₃) =
      Complex.exp (Complex.I * (((m : ℝ) * (c₂ - c₃) : ℝ) : ℂ)) * rainbowZMinus N m y θ :=
  rainbowWMinus_add_const N m y θ c₂ c₃

@[simp] theorem rainbowSPlus_add_const (N m : ℕ) (x θ : Fin N → ℝ) (c₁ c₃ : ℝ) :
    rainbowSPlus N m (fun j ↦ x j + c₁) (fun j ↦ θ j + c₃) = rainbowSPlus N m x θ := by
  rw [← norm_rainbowWPlus, rainbowWPlus_add_const, norm_mul, norm_exp_I_mul_ofReal, one_mul,
    norm_rainbowWPlus]
@[simp] theorem rainbowSMinus_add_const (N m : ℕ) (x θ : Fin N → ℝ) (c₁ c₃ : ℝ) :
    rainbowSMinus N m (fun j ↦ x j + c₁) (fun j ↦ θ j + c₃) = rainbowSMinus N m x θ := by
  rw [← norm_rainbowWMinus, rainbowWMinus_add_const, norm_mul, norm_exp_I_mul_ofReal, one_mul,
    norm_rainbowWMinus]
@[simp] theorem rainbowTPlus_add_const (N m : ℕ) (y θ : Fin N → ℝ) (c₂ c₃ : ℝ) :
    rainbowTPlus N m (fun j ↦ y j + c₂) (fun j ↦ θ j + c₃) = rainbowTPlus N m y θ :=
  rainbowSPlus_add_const N m y θ c₂ c₃
@[simp] theorem rainbowTMinus_add_const (N m : ℕ) (y θ : Fin N → ℝ) (c₂ c₃ : ℝ) :
    rainbowTMinus N m (fun j ↦ y j + c₂) (fun j ↦ θ j + c₃) = rainbowTMinus N m y θ :=
  rainbowSMinus_add_const N m y θ c₂ c₃

private lemma kuramotoMeanField_add_two_pi_int {N : ℕ} (ϕ : Fin N → ℝ) (k : Fin N → ℤ) :
    kuramotoMeanField N (fun j ↦ ϕ j + (k j : ℝ) * (2 * Real.pi)) = kuramotoMeanField N ϕ := by
  rw [kuramotoMeanField_def, kuramotoMeanField_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (Complex.I * (((k j : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
    push_cast
    rw [show Complex.I * ((k j : ℂ) * (2 * Real.pi)) = (k j : ℤ) * (2 * Real.pi * Complex.I) by
      ring]
    exact Complex.exp_int_mul_two_pi_mul_I (k j)
  rw [h1, mul_one]

theorem rainbowWPlus_add_two_pi_int (N m : ℕ) (x θ : Fin N → ℝ) (m_x m_θ : Fin N → ℤ) :
    rainbowWPlus N m (fun j ↦ x j + 2 * Real.pi * (m_x j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowWPlus N m x θ := by
  rw [rainbowWPlus_def, show (fun j ↦ (m : ℝ) * ((x j + 2 * Real.pi * (m_x j : ℝ)) +
      (θ j + 2 * Real.pi * (m_θ j : ℝ)))) = fun j ↦ (m : ℝ) * (x j + θ j) +
      (((m : ℤ) * (m_x j + m_θ j) : ℤ) : ℝ) * (2 * Real.pi) by funext j; push_cast; ring,
    kuramotoMeanField_add_two_pi_int, ← rainbowWPlus_def]
theorem rainbowWMinus_add_two_pi_int (N m : ℕ) (x θ : Fin N → ℝ) (m_x m_θ : Fin N → ℤ) :
    rainbowWMinus N m (fun j ↦ x j + 2 * Real.pi * (m_x j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowWMinus N m x θ := by
  rw [rainbowWMinus_def, show (fun j ↦ (m : ℝ) * ((x j + 2 * Real.pi * (m_x j : ℝ)) -
      (θ j + 2 * Real.pi * (m_θ j : ℝ)))) = fun j ↦ (m : ℝ) * (x j - θ j) +
      (((m : ℤ) * (m_x j - m_θ j) : ℤ) : ℝ) * (2 * Real.pi) by funext j; push_cast; ring,
    kuramotoMeanField_add_two_pi_int, ← rainbowWMinus_def]
theorem rainbowZPlus_add_two_pi_int (N m : ℕ) (y θ : Fin N → ℝ) (m_y m_θ : Fin N → ℤ) :
    rainbowZPlus N m (fun j ↦ y j + 2 * Real.pi * (m_y j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowZPlus N m y θ :=
  rainbowWPlus_add_two_pi_int N m y θ m_y m_θ
theorem rainbowZMinus_add_two_pi_int (N m : ℕ) (y θ : Fin N → ℝ) (m_y m_θ : Fin N → ℤ) :
    rainbowZMinus N m (fun j ↦ y j + 2 * Real.pi * (m_y j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowZMinus N m y θ :=
  rainbowWMinus_add_two_pi_int N m y θ m_y m_θ
theorem rainbowSPlus_add_two_pi_int (N m : ℕ) (x θ : Fin N → ℝ) (m_x m_θ : Fin N → ℤ) :
    rainbowSPlus N m (fun j ↦ x j + 2 * Real.pi * (m_x j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowSPlus N m x θ := by
  rw [← norm_rainbowWPlus, rainbowWPlus_add_two_pi_int, norm_rainbowWPlus]
theorem rainbowSMinus_add_two_pi_int (N m : ℕ) (x θ : Fin N → ℝ) (m_x m_θ : Fin N → ℤ) :
    rainbowSMinus N m (fun j ↦ x j + 2 * Real.pi * (m_x j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowSMinus N m x θ := by
  rw [← norm_rainbowWMinus, rainbowWMinus_add_two_pi_int, norm_rainbowWMinus]
theorem rainbowTPlus_add_two_pi_int (N m : ℕ) (y θ : Fin N → ℝ) (m_y m_θ : Fin N → ℤ) :
    rainbowTPlus N m (fun j ↦ y j + 2 * Real.pi * (m_y j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowTPlus N m y θ :=
  rainbowSPlus_add_two_pi_int N m y θ m_y m_θ
theorem rainbowTMinus_add_two_pi_int (N m : ℕ) (y θ : Fin N → ℝ) (m_y m_θ : Fin N → ℤ) :
    rainbowTMinus N m (fun j ↦ y j + 2 * Real.pi * (m_y j : ℝ))
      (fun j ↦ θ j + 2 * Real.pi * (m_θ j : ℝ)) = rainbowTMinus N m y θ :=
  rainbowSMinus_add_two_pi_int N m y θ m_y m_θ

theorem rainbowWPlus_pi_cluster_shift (N m : ℕ) (x θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowWPlus N m (fun j ↦ x j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowWPlus N m x θ := by
  rw [rainbowWPlus_def, show (fun j ↦ (m : ℝ) * ((x j + (n j : ℝ) * Real.pi) +
      (θ j + (n j : ℝ) * Real.pi))) = fun j ↦ (m : ℝ) * (x j + θ j) +
      (((m : ℤ) * n j : ℤ) : ℝ) * (2 * Real.pi) by funext j; push_cast; ring,
    kuramotoMeanField_add_two_pi_int, ← rainbowWPlus_def]
theorem rainbowWMinus_pi_cluster_shift (N m : ℕ) (x θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowWMinus N m (fun j ↦ x j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowWMinus N m x θ := by
  rw [rainbowWMinus_def, show (fun j ↦ (m : ℝ) * ((x j + (n j : ℝ) * Real.pi) -
      (θ j + (n j : ℝ) * Real.pi))) = fun j ↦ (m : ℝ) * (x j - θ j) by funext j; ring,
    ← rainbowWMinus_def]
theorem rainbowZPlus_pi_cluster_shift (N m : ℕ) (y θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowZPlus N m (fun j ↦ y j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowZPlus N m y θ :=
  rainbowWPlus_pi_cluster_shift N m y θ n
theorem rainbowZMinus_pi_cluster_shift (N m : ℕ) (y θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowZMinus N m (fun j ↦ y j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowZMinus N m y θ :=
  rainbowWMinus_pi_cluster_shift N m y θ n
@[simp] theorem rainbowSPlus_pi_cluster_shift (N m : ℕ) (x θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowSPlus N m (fun j ↦ x j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowSPlus N m x θ := by
  rw [← norm_rainbowWPlus, rainbowWPlus_pi_cluster_shift, norm_rainbowWPlus]
@[simp] theorem rainbowSMinus_pi_cluster_shift (N m : ℕ) (x θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowSMinus N m (fun j ↦ x j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowSMinus N m x θ := by
  rw [← norm_rainbowWMinus, rainbowWMinus_pi_cluster_shift, norm_rainbowWMinus]
@[simp] theorem rainbowTPlus_pi_cluster_shift (N m : ℕ) (y θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowTPlus N m (fun j ↦ y j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowTPlus N m y θ :=
  rainbowSPlus_pi_cluster_shift N m y θ n
@[simp] theorem rainbowTMinus_pi_cluster_shift (N m : ℕ) (y θ : Fin N → ℝ) (n : Fin N → ℤ) :
    rainbowTMinus N m (fun j ↦ y j + (n j : ℝ) * Real.pi)
      (fun j ↦ θ j + (n j : ℝ) * Real.pi) = rainbowTMinus N m y θ :=
  rainbowSMinus_pi_cluster_shift N m y θ n

/-- On spatially constant $x = c_1$, $S_m^+$ reduces to the Kuramoto order parameter of $m\theta$.
-/
theorem rainbowSPlus_spatial_const (N m : ℕ) (c₁ : ℝ) (θ : Fin N → ℝ) :
    rainbowSPlus N m (fun _ ↦ c₁) θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) := by
  rw [rainbowSPlus_def, show (fun j ↦ (m : ℝ) * (c₁ + θ j)) =
      fun j ↦ (m : ℝ) * θ j + (m : ℝ) * c₁ by funext j; ring, kuramotoOrderParam_add_const]

/-- On spatially constant $x = c_1$, $S_m^-$ reduces to the Kuramoto order parameter of $m\theta$.
-/
theorem rainbowSMinus_spatial_const (N m : ℕ) (c₁ : ℝ) (θ : Fin N → ℝ) :
    rainbowSMinus N m (fun _ ↦ c₁) θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) := by
  have hconj : rainbowWMinus N m (fun _ ↦ c₁) θ =
      Complex.exp (Complex.I * (((m : ℝ) * c₁ : ℝ) : ℂ)) *
        star (kuramotoMeanField N (fun j ↦ (m : ℝ) * θ j)) := by
    rw [rainbowWMinus_def, kuramotoMeanField_def, kuramotoMeanField_def, Complex.star_def, map_mul,
      map_inv₀, Complex.conj_ofReal, mul_left_comm, map_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine congrArg (((N : ℝ) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [← Complex.exp_add]; congr 1; ring
  rw [← norm_rainbowWMinus, hconj, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_star,
    ← kuramotoOrderParam_def]

/-- On spatially constant $y = c_2$, $T_m^+$ reduces to the Kuramoto order parameter of $m\theta$.
-/
theorem rainbowTPlus_spatial_const (N m : ℕ) (c₂ : ℝ) (θ : Fin N → ℝ) :
    rainbowTPlus N m (fun _ ↦ c₂) θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) :=
  rainbowSPlus_spatial_const N m c₂ θ
/-- On spatially constant $y = c_2$, $T_m^-$ reduces to the Kuramoto order parameter of $m\theta$.
-/
theorem rainbowTMinus_spatial_const (N m : ℕ) (c₂ : ℝ) (θ : Fin N → ℝ) :
    rainbowTMinus N m (fun _ ↦ c₂) θ = kuramotoOrderParam N (fun j ↦ (m : ℝ) * θ j) :=
  rainbowSMinus_spatial_const N m c₂ θ
theorem rainbowSPlus_const {N : ℕ} (hN : 0 < N) (m : ℕ) (c₁ c₃ : ℝ) :
    rainbowSPlus N m (fun _ ↦ c₁) (fun _ ↦ c₃) = 1 := by
  rw [rainbowSPlus_def]; exact kuramotoOrderParam_const hN _
theorem rainbowSMinus_const {N : ℕ} (hN : 0 < N) (m : ℕ) (c₁ c₃ : ℝ) :
    rainbowSMinus N m (fun _ ↦ c₁) (fun _ ↦ c₃) = 1 := by
  rw [rainbowSMinus_def]; exact kuramotoOrderParam_const hN _
theorem rainbowTPlus_const {N : ℕ} (hN : 0 < N) (m : ℕ) (c₂ c₃ : ℝ) :
    rainbowTPlus N m (fun _ ↦ c₂) (fun _ ↦ c₃) = 1 := rainbowSPlus_const hN m c₂ c₃
theorem rainbowTMinus_const {N : ℕ} (hN : 0 < N) (m : ℕ) (c₂ c₃ : ℝ) :
    rainbowTMinus N m (fun _ ↦ c₂) (fun _ ↦ c₃) = 1 := rainbowSMinus_const hN m c₂ c₃

end RainbowOrderParameters

/-! ### 4. Exact Order-Parameter Formulation Equivalence -/

section OrderParamEquivalence

private lemma im_kuramotoMeanField_mul_exp (N : ℕ) (a : Fin N → ℝ) (b : ℝ) :
    (kuramotoMeanField N a * Complex.exp (-Complex.I * (b : ℂ))).im =
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (a j - b) := by
  rw [kuramotoMeanField_def, mul_assoc, Finset.sum_mul, ← Complex.ofReal_inv,
    Complex.im_ofReal_mul, Complex.im_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_add, show Complex.I * (a j : ℂ) + -Complex.I * (b : ℂ) =
    ((a j - b : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

private lemma im_kuramotoMeanField_double_mul_exp (N : ℕ) (a₁ a₂ : Fin N → ℝ) (b : ℝ) :
    (kuramotoMeanField N a₂ * star (kuramotoMeanField N a₁) *
        Complex.exp (-Complex.I * (b : ℂ))).im =
      ((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, Real.sin (a₂ j - a₁ k - b) := by
  rw [kuramotoMeanField_def, kuramotoMeanField_def, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, map_sum]
  have hexp_star : ∀ k : Fin N, (starRingEnd ℂ) (Complex.exp (Complex.I * (a₁ k : ℂ))) =
      Complex.exp (-Complex.I * (a₁ k : ℂ)) := fun k ↦ by
    rw [← Complex.exp_conj]; simp [Complex.conj_I, Complex.conj_ofReal]
  simp_rw [hexp_star]
  have hprod : ((((N : ℝ) : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (a₂ j : ℂ))) *
      (((N : ℝ) : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (-Complex.I * (a₁ k : ℂ))) *
      Complex.exp (-Complex.I * (b : ℂ))) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin N, ∑ k : Fin N, Complex.exp (((a₂ j - a₁ k - b : ℝ) : ℂ) * Complex.I) := by
    have hmul : (((N : ℝ) : ℂ)⁻¹ * ((N : ℝ) : ℂ)⁻¹) = ((((N : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; ring
    rw [show ((((N : ℝ) : ℂ)⁻¹ * ∑ j : Fin N, Complex.exp (Complex.I * (a₂ j : ℂ))) *
        (((N : ℝ) : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (-Complex.I * (a₁ k : ℂ))) *
        Complex.exp (-Complex.I * (b : ℂ))) = (((N : ℝ) : ℂ)⁻¹ * ((N : ℝ) : ℂ)⁻¹) *
        ((∑ j : Fin N, Complex.exp (Complex.I * (a₂ j : ℂ))) *
          (∑ k : Fin N, Complex.exp (-Complex.I * (a₁ k : ℂ))) *
          Complex.exp (-Complex.I * (b : ℂ))) by ring, hmul]
    congr 1; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hprod, Complex.im_ofReal_mul, Complex.im_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.im_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Complex.exp_ofReal_mul_I_im _

private lemma two_mul_sin_cos_eq_add (α β : ℝ) :
    2 * (Real.sin α * Real.cos β) = Real.sin (α + β) + Real.sin (α - β) := by
  rw [Real.sin_add, Real.sin_sub]; ring
private lemma two_mul_sin_cos_eq_sub (α β : ℝ) :
    2 * (Real.sin β * Real.cos α) = Real.sin (α + β) - Real.sin (α - β) := by
  rw [Real.sin_add, Real.sin_sub]; ring

/-- Exact equivalence between `velX` and the rainbow order-parameter $x$-equation. -/
theorem velX_eq_rainbowOrderParam {N : ℕ} (J : ℝ) (u x θ : Fin N → ℝ) (i : Fin N) :
    velX J u x θ i = u i + (J / 2) *
      ((rainbowWPlus N 1 x θ * Complex.exp (-Complex.I * ((x i + θ i : ℝ) : ℂ))).im +
       (rainbowWMinus N 1 x θ * Complex.exp (-Complex.I * ((x i - θ i : ℝ) : ℂ))).im) := by
  simp only [rainbowWPlus_def, rainbowWMinus_def, Nat.cast_one, one_mul]
  rw [im_kuramotoMeanField_mul_exp, im_kuramotoMeanField_mul_exp, ← mul_add,
    ← Finset.sum_add_distrib]
  have hsum : ∑ j : Fin N, (Real.sin ((x j + θ j) - (x i + θ i)) +
      Real.sin ((x j - θ j) - (x i - θ i))) =
      2 * ∑ j : Fin N, Real.sin (x j - x i) * Real.cos (θ j - θ i) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show x j + θ j - (x i + θ i) = (x j - x i) + (θ j - θ i) by ring,
      show x j - θ j - (x i - θ i) = (x j - x i) - (θ j - θ i) by ring, two_mul_sin_cos_eq_add]
  rw [hsum, velX_def]; ring

/-- Exact equivalence between `velY` and the rainbow order-parameter $y$-equation. -/
theorem velY_eq_rainbowOrderParam {N : ℕ} (J : ℝ) (v y θ : Fin N → ℝ) (i : Fin N) :
    velY J v y θ i = v i + (J / 2) *
      ((rainbowZPlus N 1 y θ * Complex.exp (-Complex.I * ((y i + θ i : ℝ) : ℂ))).im +
       (rainbowZMinus N 1 y θ * Complex.exp (-Complex.I * ((y i - θ i : ℝ) : ℂ))).im) :=
  velX_eq_rainbowOrderParam J v y θ i

private lemma pairwise_phase_order_part (N : ℕ) (a θ : Fin N → ℝ) (i : Fin N) :
    (kuramotoMeanField N (fun j ↦ a j + θ j) *
        Complex.exp (-Complex.I * ((a i + θ i : ℝ) : ℂ))).im -
      (kuramotoMeanField N (fun j ↦ a j - θ j) *
        Complex.exp (-Complex.I * ((a i - θ i : ℝ) : ℂ))).im =
      2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (θ j - θ i) * Real.cos (a j - a i)) := by
  rw [im_kuramotoMeanField_mul_exp, im_kuramotoMeanField_mul_exp, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show a j + θ j - (a i + θ i) = (a j - a i) + (θ j - θ i) by ring,
    show a j - θ j - (a i - θ i) = (a j - a i) - (θ j - θ i) by ring, ← two_mul_sin_cos_eq_sub]
  ring

private lemma triadic_phase_order_part (N : ℕ) (a θ : Fin N → ℝ) (i : Fin N) :
    (kuramotoMeanField N (fun j ↦ 2 * (a j + θ j)) *
        star (kuramotoMeanField N (fun j ↦ a j + θ j)) *
        Complex.exp (-Complex.I * ((a i + θ i : ℝ) : ℂ))).im -
      (kuramotoMeanField N (fun j ↦ 2 * (a j - θ j)) *
        star (kuramotoMeanField N (fun j ↦ a j - θ j)) *
        Complex.exp (-Complex.I * ((a i - θ i : ℝ) : ℂ))).im =
      2 * (((N : ℝ) ^ 2)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
        Real.sin (2 * θ j - θ k - θ i) * Real.cos (2 * a j - a k - a i)) := by
  rw [im_kuramotoMeanField_double_mul_exp, im_kuramotoMeanField_double_mul_exp, ← mul_sub,
    ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (a j + θ j) - (a k + θ k) - (a i + θ i) =
      (2 * a j - a k - a i) + (2 * θ j - θ k - θ i) by ring,
    show 2 * (a j - θ j) - (a k - θ k) - (a i - θ i) =
      (2 * a j - a k - a i) - (2 * θ j - θ k - θ i) by ring, ← two_mul_sin_cos_eq_sub]
  ring

/-- Exact equivalence between `velTheta` and the rainbow order-parameter phase equation. -/
theorem velTheta_eq_rainbowOrderParam {N : ℕ} (K₁ K₂ : ℝ) (ω x y θ : Fin N → ℝ) (i : Fin N) :
    velTheta K₁ K₂ ω x y θ i = ω i +
      (K₁ / 2) * ((rainbowWPlus N 1 x θ * Complex.exp (-Complex.I * ((x i + θ i : ℝ) : ℂ))).im -
        (rainbowWMinus N 1 x θ * Complex.exp (-Complex.I * ((x i - θ i : ℝ) : ℂ))).im +
        (rainbowZPlus N 1 y θ * Complex.exp (-Complex.I * ((y i + θ i : ℝ) : ℂ))).im -
        (rainbowZMinus N 1 y θ * Complex.exp (-Complex.I * ((y i - θ i : ℝ) : ℂ))).im) +
      (K₂ / 2) *
        ((rainbowWPlus N 2 x θ * star (rainbowWPlus N 1 x θ) *
            Complex.exp (-Complex.I * ((x i + θ i : ℝ) : ℂ))).im -
         (rainbowWMinus N 2 x θ * star (rainbowWMinus N 1 x θ) *
            Complex.exp (-Complex.I * ((x i - θ i : ℝ) : ℂ))).im +
         (rainbowZPlus N 2 y θ * star (rainbowZPlus N 1 y θ) *
            Complex.exp (-Complex.I * ((y i + θ i : ℝ) : ℂ))).im -
         (rainbowZMinus N 2 y θ * star (rainbowZMinus N 1 y θ) *
            Complex.exp (-Complex.I * ((y i - θ i : ℝ) : ℂ))).im) := by
  simp only [rainbowWPlus_def, rainbowWMinus_def, rainbowZPlus_def, rainbowZMinus_def,
    Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [add_sub_assoc, add_sub_assoc _ _ _, pairwise_phase_order_part, pairwise_phase_order_part,
    triadic_phase_order_part, triadic_phase_order_part, velTheta_def]
  simp_rw [mul_add, Finset.sum_add_distrib]; ring

end OrderParamEquivalence

/-! ### 5. Mean Speed $V$, Collective Order-Parameter Taxonomy, and Witnesses -/

section Taxonomy

/-- Instantaneous population mean speed $V = N^{-1} \sum_i \sqrt{\dot{x}_i^2 + \dot{y}_i^2 +
\dot{\theta}_i^2}$. -/
noncomputable def meanSpeed (N : ℕ) (dx dy dθ : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Real.sqrt (dx i ^ 2 + dy i ^ 2 + dθ i ^ 2)

theorem meanSpeed_def (N : ℕ) (dx dy dθ : Fin N → ℝ) : meanSpeed N dx dy dθ =
    (N : ℝ)⁻¹ * ∑ i : Fin N, Real.sqrt (dx i ^ 2 + dy i ^ 2 + dθ i ^ 2) := rfl
@[simp] theorem meanSpeed_zero_agents (dx dy dθ : Fin 0 → ℝ) :
    meanSpeed 0 dx dy dθ = 0 := by simp [meanSpeed_def]
theorem meanSpeed_nonneg (N : ℕ) (dx dy dθ : Fin N → ℝ) : 0 ≤ meanSpeed N dx dy dθ := by
  rw [meanSpeed_def]; exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
@[simp] theorem meanSpeed_zero_vel (N : ℕ) : meanSpeed N 0 0 0 = 0 := by simp [meanSpeed_def]

theorem meanSpeed_eq_zero_iff {N : ℕ} (hN : 0 < N) (dx dy dθ : Fin N → ℝ) :
    meanSpeed N dx dy dθ = 0 ↔ dx = 0 ∧ dy = 0 ∧ dθ = 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [meanSpeed_def, mul_eq_zero, inv_eq_zero, or_iff_right hNpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.sqrt_nonneg _]
  refine ⟨fun h ↦ ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩,
    fun ⟨hx, hy, hθ⟩ i _ ↦ by simp [hx, hy, hθ]⟩ <;>
  · have hsq : dx i ^ 2 + dy i ^ 2 + dθ i ^ 2 = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp (h i (Finset.mem_univ i))
    simp only [Pi.zero_apply]; nlinarith [sq_nonneg (dx i), sq_nonneg (dy i), sq_nonneg (dθ i)]

theorem meanSpeed_vectorField_eq_zero_iff_isEquilibrium {N : ℕ} (hN : 0 < N)
    (J K₁ K₂ : ℝ) (u v ω x y θ : Fin N → ℝ) :
    meanSpeed N (velX J u x θ) (velY J v y θ) (velTheta K₁ K₂ ω x y θ) = 0 ↔
      IsEquilibrium J K₁ K₂ u v ω x y θ :=
  (meanSpeed_eq_zero_iff hN _ _ _).trans (isEquilibrium_iff J K₁ K₂ u v ω x y θ).symm

/-- Full synchronization order-parameter signature $(1, 1, 1, 1)$. -/
def IsFullSyncOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  sPlus = 1 ∧ sMinus = 1 ∧ tPlus = 1 ∧ tMinus = 1
/-- Synchronous order-parameter signature $(S, S, S, S)$ with $S > 0$. -/
def IsSyncOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  0 < sPlus ∧ sPlus = sMinus ∧ sPlus = tPlus ∧ sPlus = tMinus
/-- Asynchronous (incoherent) order-parameter signature $(0, 0, 0, 0)$. -/
def IsAsyncOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  sPlus = 0 ∧ sMinus = 0 ∧ tPlus = 0 ∧ tMinus = 0
/-- Thin phase-wave order-parameter signature with one positive $(S, 0)$ component in each of
$(S_1^+, S_1^-)$ and $(T_1^+, T_1^-)$ for a common $S > 0$. -/
def IsThinPhaseWaveOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  ∃ S > 0, (sPlus = S ∧ sMinus = 0 ∨ sPlus = 0 ∧ sMinus = S) ∧
    (tPlus = S ∧ tMinus = 0 ∨ tPlus = 0 ∧ tMinus = S)
/-- Thick phase-wave order-parameter signature with exactly one positive component $S > 0$ among
$(S_1^+, S_1^-, T_1^+, T_1^-)$. -/
def IsThickPhaseWaveOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  ∃ S > 0, (sPlus = S ∧ sMinus = 0 ∧ tPlus = 0 ∧ tMinus = 0) ∨
    (sPlus = 0 ∧ sMinus = S ∧ tPlus = 0 ∧ tMinus = 0) ∨
    (sPlus = 0 ∧ sMinus = 0 ∧ tPlus = S ∧ tMinus = 0) ∨
    (sPlus = 0 ∧ sMinus = 0 ∧ tPlus = 0 ∧ tMinus = S)
/-- Mixed Type I order-parameter signature with one positive $(S_1, 0)$ in $x$ and a distinct
positive $(S_2, 0)$ in $y$ ($S_1 \neq S_2$). -/
def IsMixedTypeIOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  ((0 < sPlus ∧ sMinus = 0) ∨ (sPlus = 0 ∧ 0 < sMinus)) ∧
    ((0 < tPlus ∧ tMinus = 0) ∨ (tPlus = 0 ∧ 0 < tMinus)) ∧ sPlus + sMinus ≠ tPlus + tMinus
/-- Mixed Type II order-parameter signature with four positive components matching in distinct
pairs $(S_1, S_2)$ and $(S_1, S_2)$ ($S_1 \neq S_2$). -/
def IsMixedTypeIIOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  0 < sPlus ∧ 0 < sMinus ∧ 0 < tPlus ∧ 0 < tMinus ∧ sPlus ≠ sMinus ∧
    ((sPlus = tPlus ∧ sMinus = tMinus) ∨ (sPlus = tMinus ∧ sMinus = tPlus))
/-- Mixed Type III order-parameter signature with four pairwise distinct positive components. -/
def IsMixedTypeIIIOrderParams (sPlus sMinus tPlus tMinus : ℝ) : Prop :=
  0 < sPlus ∧ 0 < sMinus ∧ 0 < tPlus ∧ 0 < tMinus ∧ sPlus ≠ sMinus ∧ sPlus ≠ tPlus ∧
    sPlus ≠ tMinus ∧ sMinus ≠ tPlus ∧ sMinus ≠ tMinus ∧ tPlus ≠ tMinus

/-- Every full-sync signature satisfies `IsSyncOrderParams`. -/
theorem IsFullSyncOrderParams.isSyncOrderParams {sPlus sMinus tPlus tMinus : ℝ}
    (h : IsFullSyncOrderParams sPlus sMinus tPlus tMinus) :
    IsSyncOrderParams sPlus sMinus tPlus tMinus := by
  rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨one_pos, rfl, rfl, rfl⟩

/-! #### Pairwise mutual exclusivity of all seven collective order-parameter regimes -/

/-- `IsSyncOrderParams` is disjoint from every other collective order-parameter regime. -/
theorem IsSyncOrderParams.not_other_regimes {sPlus sMinus tPlus tMinus : ℝ}
    (h : IsSyncOrderParams sPlus sMinus tPlus tMinus) :
    ¬ IsAsyncOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsThinPhaseWaveOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsThickPhaseWaveOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIIOrderParams sPlus sMinus tPlus tMinus := by
  rcases h with ⟨hpos, hsm, _, _⟩
  refine ⟨fun ⟨h0, _⟩ ↦ by linarith, fun ⟨_, _, hx, _⟩ ↦ ?_, fun ⟨_, _, hc⟩ ↦ ?_,
    fun ⟨hx, _⟩ ↦ ?_, fun ⟨_, _, _, _, hne, _⟩ ↦ hne hsm, fun ⟨_, _, _, _, hne, _⟩ ↦ hne hsm⟩
  · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  · rcases hc with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
  · rcases hx with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith

/-- `IsAsyncOrderParams` is disjoint from all wave and mixed regimes. -/
theorem IsAsyncOrderParams.not_other_regimes {sPlus sMinus tPlus tMinus : ℝ}
    (h : IsAsyncOrderParams sPlus sMinus tPlus tMinus) :
    ¬ IsThinPhaseWaveOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsThickPhaseWaveOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIIOrderParams sPlus sMinus tPlus tMinus := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun ⟨_, _, hx, _⟩ ↦ ?_, fun ⟨_, _, hc⟩ ↦ ?_, fun ⟨hx, _⟩ ↦ ?_,
    fun ⟨hp, _⟩ ↦ by linarith, fun ⟨hp, _⟩ ↦ by linarith⟩
  · rcases hx with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> linarith
  · rcases hc with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl⟩ <;> linarith
  · rcases hx with ⟨hp, _⟩ | ⟨_, hp⟩ <;> linarith

/-- `IsThinPhaseWaveOrderParams` is disjoint from thick phase wave and all mixed regimes. -/
theorem IsThinPhaseWaveOrderParams.not_other_regimes {sPlus sMinus tPlus tMinus : ℝ}
    (h : IsThinPhaseWaveOrderParams sPlus sMinus tPlus tMinus) :
    ¬ IsThickPhaseWaveOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIIOrderParams sPlus sMinus tPlus tMinus := by
  rcases h with ⟨S, hS, hx, hy⟩
  refine ⟨fun ⟨_, _, hc⟩ ↦ ?_, fun ⟨_, _, hne⟩ ↦ ?_,
    fun ⟨h1, h2, _⟩ ↦ ?_, fun ⟨h1, h2, _⟩ ↦ ?_⟩
  · rcases hc with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      first | (rcases hy with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith) |
        (rcases hx with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith)
  · rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact hne (by ring)
  · rcases hx with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith
  · rcases hx with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith

/-- `IsThickPhaseWaveOrderParams` is disjoint from all three mixed regimes. -/
theorem IsThickPhaseWaveOrderParams.not_other_regimes {sPlus sMinus tPlus tMinus : ℝ}
    (h : IsThickPhaseWaveOrderParams sPlus sMinus tPlus tMinus) :
    ¬ IsMixedTypeIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIIOrderParams sPlus sMinus tPlus tMinus := by
  rcases h with ⟨S, hS, hc⟩
  refine ⟨fun ⟨hx, hy, _⟩ ↦ ?_, fun ⟨h1, h2, h3, h4, _⟩ ↦ ?_, fun ⟨h1, h2, h3, h4, _⟩ ↦ ?_⟩
  · rcases hc with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      first | (rcases hy with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith) |
        (rcases hx with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith)
  · rcases hc with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith
  · rcases hc with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> linarith

/-- `IsMixedTypeIOrderParams` is disjoint from `IsMixedTypeIIOrderParams` and
`IsMixedTypeIIIOrderParams`. -/
theorem IsMixedTypeIOrderParams.not_mixedTypeII_or_III {sPlus sMinus tPlus tMinus : ℝ}
    (h : IsMixedTypeIOrderParams sPlus sMinus tPlus tMinus) :
    ¬ IsMixedTypeIIOrderParams sPlus sMinus tPlus tMinus ∧
    ¬ IsMixedTypeIIIOrderParams sPlus sMinus tPlus tMinus := by
  rcases h with ⟨hx, _⟩
  refine ⟨fun ⟨h1, h2, _⟩ ↦ ?_, fun ⟨h1, h2, _⟩ ↦ ?_⟩ <;>
    (rcases hx with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> linarith)

/-- `IsMixedTypeIIOrderParams` is disjoint from `IsMixedTypeIIIOrderParams`. -/
theorem IsMixedTypeIIOrderParams.not_isMixedTypeIII {sPlus sMinus tPlus tMinus : ℝ}
    (h : IsMixedTypeIIOrderParams sPlus sMinus tPlus tMinus) :
    ¬ IsMixedTypeIIIOrderParams sPlus sMinus tPlus tMinus := by
  rintro ⟨_, _, _, _, _, hST, hST', _⟩
  rcases h.2.2.2.2.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hST rfl
  · exact hST' rfl

/-! #### Concrete `[Nontrivial]` configuration witnesses for all collective regimes -/

private noncomputable def qAngle (k : ℤ) : ℝ := (k : ℝ) * (Real.pi / 2)

private lemma exp_I_qAngle (k : ℤ) : Complex.exp (Complex.I * (qAngle k : ℂ)) = Complex.I ^ k := by
  have hhalf : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hmul : Complex.I * (qAngle k : ℂ) = (k : ℤ) * (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by
    simp only [qAngle, Complex.ofReal_mul, Complex.ofReal_intCast]; ring
  rw [hmul, Complex.exp_int_mul, hhalf]

private lemma rainbowSPlus_qAngle {N : ℕ} (a b : Fin N → ℤ) (z : ℂ)
    (hz : ∑ j : Fin N, Complex.I ^ (a j + b j) = z) :
    rainbowSPlus N 1 (fun j ↦ qAngle (a j)) (fun j ↦ qAngle (b j)) = ‖z‖ / N := by
  rw [rainbowSPlus_def, kuramotoOrderParam_def, kuramotoMeanField_def]
  have hq : ∀ j : Fin N, ((1 : ℕ) : ℝ) * (qAngle (a j) + qAngle (b j)) = qAngle (a j + b j) :=
    fun j ↦ by simp only [Nat.cast_one, one_mul, qAngle, Int.cast_add]; ring
  simp_rw [hq, exp_I_qAngle, hz, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg N)]
  ring

private lemma rainbowSMinus_qAngle {N : ℕ} (a b : Fin N → ℤ) (z : ℂ)
    (hz : ∑ j : Fin N, Complex.I ^ (a j - b j) = z) :
    rainbowSMinus N 1 (fun j ↦ qAngle (a j)) (fun j ↦ qAngle (b j)) = ‖z‖ / N := by
  rw [rainbowSMinus_def, kuramotoOrderParam_def, kuramotoMeanField_def]
  have hq : ∀ j : Fin N, ((1 : ℕ) : ℝ) * (qAngle (a j) - qAngle (b j)) = qAngle (a j - b j) :=
    fun j ↦ by simp only [Nat.cast_one, one_mul, qAngle, Int.cast_sub]; ring
  simp_rw [hq, exp_I_qAngle, hz, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg N)]
  ring

private noncomputable abbrev thinWaveX : Fin 4 → ℝ := fun j ↦ qAngle (![0, 1, 2, 3] j)
private noncomputable abbrev thinWaveTheta : Fin 4 → ℝ := fun j ↦ qAngle (![0, -1, -2, -3] j)
private lemma thinWave_sum_zero (j : Fin 4) : thinWaveX j + thinWaveTheta j = 0 := by
  fin_cases j <;> simp [qAngle]
private lemma thinWave_w1 : rainbowWPlus 4 1 thinWaveX thinWaveTheta = 1 := by
  rw [rainbowWPlus_def]; simp_rw [Nat.cast_one, one_mul, thinWave_sum_zero]
  simpa using kuramotoMeanField_const (by norm_num : 0 < 4) 0
private lemma thinWave_w2 : rainbowWPlus 4 2 thinWaveX thinWaveTheta = 1 := by
  rw [rainbowWPlus_def]; simp_rw [Nat.cast_ofNat, thinWave_sum_zero, mul_zero]
  simpa using kuramotoMeanField_const (by norm_num : 0 < 4) 0
private lemma thinWave_sMinus : rainbowSMinus 4 1 thinWaveX thinWaveTheta = 0 := by
  rw [rainbowSMinus_qAngle _ _ 0 (by rw [Fin.sum_univ_four]; simp), norm_zero, zero_div]

/-- Equilibrium witness on `Fin 2` realizing `IsFullSyncOrderParams`. -/
theorem exists_isFullSyncOrderParams_witness :
    ∃ x y θ : Fin 2 → ℝ, (∀ J K₁ K₂ : ℝ, IsEquilibrium J K₁ K₂ 0 0 0 x y θ) ∧
      IsFullSyncOrderParams (rainbowSPlus 2 1 x θ) (rainbowSMinus 2 1 x θ)
        (rainbowTPlus 2 1 y θ) (rainbowTMinus 2 1 y θ) :=
  ⟨0, 0, 0, fun J K₁ K₂ ↦ ⟨funext fun i ↦ velX_const J 0 0 0 i,
    funext fun i ↦ velY_const J 0 0 0 i, funext fun i ↦ velTheta_const K₁ K₂ 0 0 0 0 i⟩,
    ⟨rainbowSPlus_const (by norm_num) 1 0 0, rainbowSMinus_const (by norm_num) 1 0 0,
     rainbowTPlus_const (by norm_num) 1 0 0, rainbowTMinus_const (by norm_num) 1 0 0⟩⟩

/-- Configuration witness on `Fin 2` realizing `IsSyncOrderParams` with $S < 1$. -/
theorem exists_isSyncOrderParams_strict_lt_one_witness :
    ∃ x y θ : Fin 2 → ℝ, IsSyncOrderParams (rainbowSPlus 2 1 x θ) (rainbowSMinus 2 1 x θ)
      (rainbowTPlus 2 1 y θ) (rainbowTMinus 2 1 y θ) ∧ rainbowSPlus 2 1 x θ < 1 := by
  let ax : Fin 2 → ℤ := ![0, 1]; let x : Fin 2 → ℝ := fun j ↦ qAngle (ax j)
  have h0 : (0 : Fin 2 → ℝ) = fun j ↦ qAngle ((0 : Fin 2 → ℤ) j) := by ext; simp [qAngle]
  refine ⟨x, x, 0, ?_⟩
  have hsp : rainbowSPlus 2 1 x 0 = Real.sqrt 2 / 2 := by
    have hz : ∑ j : Fin 2, Complex.I ^ (ax j + (0 : Fin 2 → ℤ) j) = 1 + Complex.I := by
      rw [Fin.sum_univ_two]; simp [ax]
    have h := rainbowSPlus_qAngle ax 0 _ hz
    rw [Complex.norm_def, Complex.normSq_apply] at h; norm_num at h
    rw [h0]; exact h
  have hsm : rainbowSMinus 2 1 x 0 = Real.sqrt 2 / 2 := by
    have hz : ∑ j : Fin 2, Complex.I ^ (ax j - (0 : Fin 2 → ℤ) j) = 1 + Complex.I := by
      rw [Fin.sum_univ_two]; simp [ax]
    have h := rainbowSMinus_qAngle ax 0 _ hz
    rw [Complex.norm_def, Complex.normSq_apply] at h; norm_num at h
    rw [h0]; exact h
  rw [rainbowTPlus_def, rainbowTMinus_def, ← rainbowSPlus_def, ← rainbowSMinus_def, hsp, hsm]
  exact ⟨⟨by positivity, rfl, rfl, rfl⟩, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩

/-- Configuration witness on `Fin 2` realizing `IsAsyncOrderParams`. -/
theorem exists_isAsyncOrderParams_witness :
    ∃ x y θ : Fin 2 → ℝ, IsAsyncOrderParams (rainbowSPlus 2 1 x θ) (rainbowSMinus 2 1 x θ)
      (rainbowTPlus 2 1 y θ) (rainbowTMinus 2 1 y θ) := by
  refine ⟨![0, Real.pi], ![0, Real.pi], 0, ?_⟩
  have h1 : (fun j : Fin 2 ↦ ((1 : ℕ) : ℝ) * (![0, Real.pi] j + (0 : Fin 2 → ℝ) j)) =
      ![0, Real.pi] := by ext j; fin_cases j <;> simp
  have h2 : (fun j : Fin 2 ↦ ((1 : ℕ) : ℝ) * (![0, Real.pi] j - (0 : Fin 2 → ℝ) j)) =
      ![0, Real.pi] := by ext j; fin_cases j <;> simp
  rw [rainbowSPlus_def, rainbowSMinus_def, rainbowTPlus_def, rainbowTMinus_def, h1, h2,
    kuramotoOrderParam_two_zero_pi]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Equilibrium witness on `Fin 4` realizing `IsThinPhaseWaveOrderParams`. -/
theorem exists_isThinPhaseWaveOrderParams_witness :
    ∃ x y θ : Fin 4 → ℝ, (∀ J K₁ K₂ : ℝ, IsEquilibrium J K₁ K₂ 0 0 0 x y θ) ∧
      IsThinPhaseWaveOrderParams (rainbowSPlus 4 1 x θ) (rainbowSMinus 4 1 x θ)
        (rainbowTPlus 4 1 y θ) (rainbowTMinus 4 1 y θ) := by
  have hwm : rainbowWMinus 4 1 thinWaveX thinWaveTheta = 0 := by
    rw [← norm_eq_zero, norm_rainbowWMinus, thinWave_sMinus]
  refine ⟨thinWaveX, thinWaveX, thinWaveTheta, fun J K₁ K₂ ↦ ?_, 1, one_pos,
    Or.inl ⟨?_, thinWave_sMinus⟩, Or.inl ⟨?_, thinWave_sMinus⟩⟩
  · rw [isEquilibrium_iff_forall]; intro i
    rw [velX_eq_rainbowOrderParam, velY_eq_rainbowOrderParam, velTheta_eq_rainbowOrderParam]
    have hzp : rainbowZPlus 4 1 thinWaveX thinWaveTheta = 1 := thinWave_w1
    have hzp2 : rainbowZPlus 4 2 thinWaveX thinWaveTheta = 1 := thinWave_w2
    have hzm : rainbowZMinus 4 1 thinWaveX thinWaveTheta = 0 := hwm
    have hi : ((thinWaveX i : ℂ) + (thinWaveTheta i : ℂ)) = 0 := by
      rw [← Complex.ofReal_add, thinWave_sum_zero i, Complex.ofReal_zero]
    simp [thinWave_w1, thinWave_w2, hwm, hzp, hzp2, hzm, hi]
  · rw [← norm_rainbowWPlus, thinWave_w1, norm_one]
  · rw [rainbowTPlus_def, ← rainbowSPlus_def, ← norm_rainbowWPlus, thinWave_w1, norm_one]

/-- Equilibrium witness on `Fin 4` realizing `IsThickPhaseWaveOrderParams`. -/
theorem exists_isThickPhaseWaveOrderParams_witness :
    ∃ x y θ : Fin 4 → ℝ, (∀ J K₁ K₂ : ℝ, IsEquilibrium J K₁ K₂ 0 0 0 x y θ) ∧
      IsThickPhaseWaveOrderParams (rainbowSPlus 4 1 x θ) (rainbowSMinus 4 1 x θ)
        (rainbowTPlus 4 1 y θ) (rainbowTMinus 4 1 y θ) := by
  let ay : Fin 4 → ℤ := ![0, 2, 0, 2]; let y : Fin 4 → ℝ := fun j ↦ qAngle (ay j)
  have htp : rainbowTPlus 4 1 y thinWaveTheta = 0 := by
    rw [rainbowTPlus_def, ← rainbowSPlus_def,
      rainbowSPlus_qAngle ay _ 0 (by rw [Fin.sum_univ_four]; simp [ay]), norm_zero, zero_div]
  have htm : rainbowTMinus 4 1 y thinWaveTheta = 0 := by
    rw [rainbowTMinus_def, ← rainbowSMinus_def,
      rainbowSMinus_qAngle ay _ 0 (by rw [Fin.sum_univ_four]; simp [ay]), norm_zero, zero_div]
  have hwm : rainbowWMinus 4 1 thinWaveX thinWaveTheta = 0 := by
    rw [← norm_eq_zero, norm_rainbowWMinus, thinWave_sMinus]
  have hzp : rainbowZPlus 4 1 y thinWaveTheta = 0 := by
    rw [← norm_eq_zero, norm_rainbowZPlus, htp]
  have hzm : rainbowZMinus 4 1 y thinWaveTheta = 0 := by
    rw [← norm_eq_zero, norm_rainbowZMinus, htm]
  refine ⟨thinWaveX, y, thinWaveTheta, fun J K₁ K₂ ↦ ?_, 1, one_pos,
    Or.inl ⟨?_, thinWave_sMinus, htp, htm⟩⟩
  · rw [isEquilibrium_iff_forall]; intro i
    have hy0 : velY J 0 y thinWaveTheta i = 0 := by
      simp only [velY_def, Pi.zero_apply, zero_add]
      have hsin : ∀ j : Fin 4, Real.sin (y j - y i) = 0 := fun j ↦ by
        fin_cases i <;> fin_cases j <;> simp [y, ay, qAngle,
          show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
      simp [hsin]
    have hi : ((thinWaveX i : ℂ) + (thinWaveTheta i : ℂ)) = 0 := by
      rw [← Complex.ofReal_add, thinWave_sum_zero i, Complex.ofReal_zero]
    refine ⟨?_, hy0, ?_⟩
    · rw [velX_eq_rainbowOrderParam]; simp [thinWave_w1, hwm, hi]
    · rw [velTheta_eq_rainbowOrderParam]; simp [thinWave_w1, thinWave_w2, hwm, hzp, hzm, hi]
  · rw [← norm_rainbowWPlus, thinWave_w1, norm_one]

/-- Configuration witness on `Fin 4` realizing `IsMixedTypeIOrderParams`. -/
theorem exists_isMixedTypeIOrderParams_witness :
    ∃ x y θ : Fin 4 → ℝ, IsMixedTypeIOrderParams (rainbowSPlus 4 1 x θ) (rainbowSMinus 4 1 x θ)
      (rainbowTPlus 4 1 y θ) (rainbowTMinus 4 1 y θ) := by
  let ay : Fin 4 → ℤ := ![0, 1, -1, 0]; let y : Fin 4 → ℝ := fun j ↦ qAngle (ay j)
  refine ⟨thinWaveX, y, thinWaveTheta, ?_⟩
  have hsp : rainbowSPlus 4 1 thinWaveX thinWaveTheta = 1 := by
    rw [← norm_rainbowWPlus, thinWave_w1, norm_one]
  have htp : rainbowTPlus 4 1 y thinWaveTheta = Real.sqrt 2 / 2 := by
    rw [rainbowTPlus_def, ← rainbowSPlus_def, rainbowSPlus_qAngle ay _ (2 + 2 * Complex.I)
      (by rw [Fin.sum_univ_four]; simp [ay]; ring), Complex.norm_def, Complex.normSq_apply]
    norm_num
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  have htm : rainbowTMinus 4 1 y thinWaveTheta = 0 := by
    rw [rainbowTMinus_def, ← rainbowSMinus_def,
      rainbowSMinus_qAngle ay _ 0 (by rw [Fin.sum_univ_four]; simp [ay]), norm_zero, zero_div]
  rw [hsp, thinWave_sMinus, htp, htm]
  refine ⟨Or.inl ⟨one_pos, rfl⟩, Or.inl ⟨by positivity, rfl⟩, ?_⟩
  intro heq; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Configuration witness on `Fin 3` realizing `IsMixedTypeIIOrderParams`. -/
theorem exists_isMixedTypeIIOrderParams_witness :
    ∃ x y θ : Fin 3 → ℝ, IsMixedTypeIIOrderParams (rainbowSPlus 3 1 x θ) (rainbowSMinus 3 1 x θ)
      (rainbowTPlus 3 1 y θ) (rainbowTMinus 3 1 y θ) := by
  let ax : Fin 3 → ℤ := ![0, 0, 1]; let aθ : Fin 3 → ℤ := ![0, 1, 0]
  let x : Fin 3 → ℝ := fun j ↦ qAngle (ax j); let θ : Fin 3 → ℝ := fun j ↦ qAngle (aθ j)
  refine ⟨x, x, θ, ?_⟩
  have hsp : rainbowSPlus 3 1 x θ = Real.sqrt 5 / 3 := by
    rw [rainbowSPlus_qAngle ax aθ (1 + 2 * Complex.I)
      (by rw [Fin.sum_univ_three]; simp [ax, aθ]; ring), Complex.norm_def, Complex.normSq_apply]
    norm_num
  have hsm : rainbowSMinus 3 1 x θ = 1 / 3 := by
    rw [rainbowSMinus_qAngle ax aθ 1 (by rw [Fin.sum_univ_three]; simp [ax, aθ])]
    norm_num
  rw [rainbowTPlus_def, ← rainbowSPlus_def, rainbowTMinus_def, ← rainbowSMinus_def, hsp, hsm]
  refine ⟨by positivity, by norm_num, by positivity, by norm_num, ?_, Or.inl ⟨rfl, rfl⟩⟩
  intro heq; have hsq : Real.sqrt 5 = 1 := by linarith
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Configuration witness on `Fin 4` realizing `IsMixedTypeIIIOrderParams`. -/
theorem exists_isMixedTypeIIIOrderParams_witness :
    ∃ x y θ : Fin 4 → ℝ, IsMixedTypeIIIOrderParams (rainbowSPlus 4 1 x θ) (rainbowSMinus 4 1 x θ)
      (rainbowTPlus 4 1 y θ) (rainbowTMinus 4 1 y θ) := by
  let ax : Fin 4 → ℤ := ![0, 0, 1, 0]; let ay : Fin 4 → ℤ := ![0, 1, 1, 0]
  let aθ : Fin 4 → ℤ := ![0, 0, 0, 1]
  let x : Fin 4 → ℝ := fun j ↦ qAngle (ax j); let y : Fin 4 → ℝ := fun j ↦ qAngle (ay j)
  let θ : Fin 4 → ℝ := fun j ↦ qAngle (aθ j)
  refine ⟨x, y, θ, ?_⟩
  have hsp : rainbowSPlus 4 1 x θ = Real.sqrt 8 / 4 := by
    rw [rainbowSPlus_qAngle ax aθ (2 + 2 * Complex.I)
      (by rw [Fin.sum_univ_four]; simp [ax, aθ]; ring), Complex.norm_def, Complex.normSq_apply]
    norm_num
  have hsm : rainbowSMinus 4 1 x θ = 1 / 2 := by
    rw [rainbowSMinus_qAngle ax aθ 2 (by rw [Fin.sum_univ_four]; simp [ax, aθ]; norm_num)]
    norm_num
  have htp : rainbowTPlus 4 1 y θ = Real.sqrt 10 / 4 := by
    rw [rainbowTPlus_def, ← rainbowSPlus_def, rainbowSPlus_qAngle ay aθ (1 + 3 * Complex.I)
      (by rw [Fin.sum_univ_four]; simp [ay, aθ]; ring), Complex.norm_def, Complex.normSq_apply]
    norm_num
  have htm : rainbowTMinus 4 1 y θ = Real.sqrt 2 / 4 := by
    rw [rainbowTMinus_def, ← rainbowSMinus_def, rainbowSMinus_qAngle ay aθ (1 + Complex.I)
      (by rw [Fin.sum_univ_four]; simp [ay, aθ]), Complex.norm_def, Complex.normSq_apply]
    norm_num
  rw [hsp, hsm, htp, htm]
  have hs8 : 2 < Real.sqrt 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
  have hs8' : Real.sqrt 8 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8), Real.sqrt_nonneg 8]
  have hs10 : 3 < Real.sqrt 10 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_nonneg 10]
  have hs2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  refine ⟨by positivity, by norm_num, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith

end Taxonomy

end Papers.arxiv_2504_16599
