module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2ZDistCuspBounds
public import TauCeti.Analysis.Fourier.FourierCoeffOn

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Upper-Half-Plane Automorphic Lift, Fourier Modes, and Euler Zero-Mode ODE

This module derives the spectral differential equations on the upper half-plane $\mathcal{H}_+$
for the automorphic pairing `uhpPairFun ν γ₁ γ₂ x y := ν (uhpSpherical γ₁ γ₂ x y)` of a
$\mathrm{GL}_2(\mathbb{Z})$-invariant finite-order functional `ν` on `IsSmoothPrincipalSeries γ₁ γ₂`
(`HBGL2Qv2.tex:1095-1107, 1119-1142`, `\label{SphVect2}`):

- Automorphic invariance of `uhpPairFun` under $x \mapsto x + 1$, $x \mapsto -x$,
  $\mathrm{SL}_2(\mathbb{Z})$, and unit-circle inversion, plus vanishing of the unit-circle
  normal derivative `x * vx + y * vy = 0` on `x² + y² = 1`.
- Joint continuity, $x, y$-derivatives up to second order, and the hyperbolic Laplacian PDE
  `-y² (v_xx + v_yy) = s_E (1 - s_E) v`.
- Fourier mode ODE `c'' n y = ((2πn)² - s_E (1 - s_E) / y²) c n y`, exact Euler zero-mode
  decomposition `c 0 y = A y^{s_E} + B y^{1 - s_E}`, and normalization `A = 1` for `gl2ZDist`.

All declarations are verified under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix Filter Real Complex MeasureTheory
open scoped Topology

/-! ### 1. Automorphic invariance, smoothness, Laplacian PDE, and unit-circle normal derivative -/

/-- Automorphic lift `v(x, y) := ν (uhpSpherical γ₁ γ₂ x y)` on the upper half-plane `y > 0`. -/
@[expose] def uhpPairFun (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) : ℂ :=
  ν (uhpSpherical γ₁ γ₂ x y)

theorem uhpPairFun_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) :
    uhpPairFun ν γ₁ γ₂ x y = ν (uhpSpherical γ₁ γ₂ x y) := rfl

/-- First `x`-partial lift `ν (uhpSphericalX γ₁ γ₂ x y)`. -/
@[expose] def uhpPairX (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) : ℂ :=
  ν (uhpSphericalX γ₁ γ₂ x y)

theorem uhpPairX_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) :
    uhpPairX ν γ₁ γ₂ x y = ν (uhpSphericalX γ₁ γ₂ x y) := rfl

/-- Second `x`-partial lift `ν (uhpSphericalXX γ₁ γ₂ x y)`. -/
@[expose] def uhpPairXX (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) : ℂ :=
  ν (uhpSphericalXX γ₁ γ₂ x y)

theorem uhpPairXX_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) :
    uhpPairXX ν γ₁ γ₂ x y = ν (uhpSphericalXX γ₁ γ₂ x y) := rfl

/-- First `y`-partial lift `ν (uhpSphericalY γ₁ γ₂ x y)`. -/
@[expose] def uhpPairY (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) : ℂ :=
  ν (uhpSphericalY γ₁ γ₂ x y)

theorem uhpPairY_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) :
    uhpPairY ν γ₁ γ₂ x y = ν (uhpSphericalY γ₁ γ₂ x y) := rfl

/-- Second `y`-partial lift `ν (uhpSphericalYY γ₁ γ₂ x y)`. -/
@[expose] def uhpPairYY (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) : ℂ :=
  ν (uhpSphericalYY γ₁ γ₂ x y)

theorem uhpPairYY_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (x y : ℝ) :
    uhpPairYY ν γ₁ γ₂ x y = ν (uhpSphericalYY γ₁ γ₂ x y) := rfl

private lemma uhpQuad_apply (x y a b : ℝ) :
    uhpQuad x y a b = a ^ 2 * y ^ 2 + (a * x + b) ^ 2 := rfl

private lemma uhpSpherical_apply (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) :
    uhpSpherical γ₁ γ₂ x y g = sphericalInduced γ₁ γ₂ (g * uhpGL x y) := rfl

private lemma uhpSphericalX_apply (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) :
    uhpSphericalX γ₁ γ₂ x y g =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        (y : ℂ) ^ sEisenstein γ₁ γ₂ *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - 1) *
        (-2 * sEisenstein γ₁ γ₂ * ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) *
          (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ)) := rfl

private lemma uhpSphericalY_apply (γ₁ γ₂ : ℂ) (x y : ℝ) (g : GL (Fin 2) ℝ) :
    uhpSphericalY γ₁ γ₂ x y g =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        (y : ℂ) ^ (sEisenstein γ₁ γ₂ - 1) *
        ((uhpQuad x y ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) : ℝ) : ℂ) ^ (-sEisenstein γ₁ γ₂ - 1) *
        (sEisenstein γ₁ γ₂ *
          ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * x +
            (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℝ) : ℂ) ^ 2 -
            ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) ^ 2 * (y : ℂ) ^ 2)) := rfl

private lemma uhpSpherical_right_gl2Z_of_eq (γ₁ γ₂ : ℂ) {x y x' y' : ℝ} {γ : GL (Fin 2) ℤ}
    {k : GL (Fin 2) ℝ} (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (hmul : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * uhpGL x y = uhpGL x' y' * k) :
    (fun g : GL (Fin 2) ℝ ↦
      uhpSpherical γ₁ γ₂ x y (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) =
      uhpSpherical γ₁ γ₂ x' y' := by
  ext g
  rw [uhpSpherical_apply, uhpSpherical_apply, mul_assoc g _ (uhpGL x y), hmul,
    ← mul_assoc g (uhpGL x' y') k, sphericalInduced_mul_orthogonal γ₁ γ₂ _ k hk]

theorem uhpPairFun_add_one {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uhpPairFun ν γ₁ γ₂ (x + 1) y = uhpPairFun ν γ₁ γ₂ x y := by
  have hk1 : ((1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∈
      Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; simp
  have hmul : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) gl2ZGenT * uhpGL x y =
      uhpGL (x + 1) y * (1 : GL (Fin 2) ℝ) := by
    rw [mul_one]; exact uhpGL_gl2ZGenT_mul hy
  have hfun := uhpSpherical_right_gl2Z_of_eq γ₁ γ₂ hk1 hmul
  rw [uhpPairFun_def, uhpPairFun_def, ← hfun]
  exact hν_inv (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y) gl2ZGenT

theorem uhpPairFun_neg_x {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uhpPairFun ν γ₁ γ₂ (-x) y = uhpPairFun ν γ₁ γ₂ x y := by
  obtain ⟨k, hk, hmul⟩ := uhpGL_gl2ZGenR_mul (x := x) hy
  have hfun := uhpSpherical_right_gl2Z_of_eq γ₁ γ₂ hk hmul
  rw [uhpPairFun_def, uhpPairFun_def, ← hfun]
  exact hν_inv (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y) gl2ZGenR

theorem uhpPairFun_unitCircle_inv {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uhpPairFun ν γ₁ γ₂ (x / (x ^ 2 + y ^ 2)) (y / (x ^ 2 + y ^ 2)) =
      uhpPairFun ν γ₁ γ₂ x y := by
  obtain ⟨k, hk, hmul⟩ := uhpGL_gl2ZGenS_mul (x := x) hy
  have hfun := uhpSpherical_right_gl2Z_of_eq γ₁ γ₂ hk hmul
  rw [uhpPairFun_def, uhpPairFun_def, ← hfun]
  exact hν_inv (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y) gl2ZGenS

theorem uhpPairFun_sl2Z_mul {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) {x y : ℝ} (hy : 0 < y) :
    uhpPairFun ν γ₁ γ₂
        (γ • (⟨⟨x, y⟩, hy⟩ : UpperHalfPlane)).re
        (γ • (⟨⟨x, y⟩, hy⟩ : UpperHalfPlane)).im =
      uhpPairFun ν γ₁ γ₂ x y := by
  obtain ⟨k, hk, hmul⟩ := uhpGL_sl2Z_mul γ hy
  have hfun := uhpSpherical_right_gl2Z_of_eq γ₁ γ₂ hk hmul
  rw [uhpPairFun_def, uhpPairFun_def, ← hfun]
  exact hν_inv (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y) (γ : GL (Fin 2) ℤ)

theorem uhpPairFun_continuousOn {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uhpPairFun ν γ₁ γ₂ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  smoothPS_continuousOn_param_prod hν_add hν_smul hν_bd
    (fun x y _ ↦ isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y)
    (uhpSpherical_rotO2_contDiffOn γ₁ γ₂)

theorem uhpPairX_continuousOn {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uhpPairX ν γ₁ γ₂ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  smoothPS_continuousOn_param_prod hν_add hν_smul hν_bd
    (fun _ _ hy ↦ isSmoothPrincipalSeries_uhpSphericalX γ₁ γ₂ hy)
    (uhpSphericalX_rotO2_contDiffOn γ₁ γ₂)

theorem uhpPairXX_continuousOn {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uhpPairXX ν γ₁ γ₂ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  smoothPS_continuousOn_param_prod hν_add hν_smul hν_bd
    (fun _ _ hy ↦ isSmoothPrincipalSeries_uhpSphericalXX γ₁ γ₂ hy)
    (uhpSphericalXX_rotO2_contDiffOn γ₁ γ₂)

theorem uhpPairY_continuousOn {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uhpPairY ν γ₁ γ₂ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  smoothPS_continuousOn_param_prod hν_add hν_smul hν_bd
    (fun _ _ hy ↦ isSmoothPrincipalSeries_uhpSphericalY γ₁ γ₂ hy)
    (uhpSphericalY_rotO2_contDiffOn γ₁ γ₂)

theorem uhpPairYY_continuousOn {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) :
    ContinuousOn (fun p : ℝ × ℝ ↦ uhpPairYY ν γ₁ γ₂ p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  smoothPS_continuousOn_param_prod hν_add hν_smul hν_bd
    (fun _ _ hy ↦ isSmoothPrincipalSeries_uhpSphericalYY γ₁ γ₂ hy)
    (uhpSphericalYY_rotO2_contDiffOn γ₁ γ₂)

private lemma contDiffOn_slice_x {f : ℝ × ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    {y : ℝ} (hy : 0 < y) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ f (p.1, y, p.2)) ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  hf.comp (contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd))
    fun _ _ ↦ ⟨trivial, hy, trivial⟩

private lemma contDiffOn_slice_y {f : ℝ × ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    (x : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ f (x, p.1, p.2)) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  hf.comp (contDiffOn_const.prodMk (contDiffOn_fst.prodMk contDiffOn_snd))
    fun _ hp ↦ ⟨trivial, hp.1, trivial⟩

private lemma contDiffOn_slice_scale {f : ℝ × ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ⊤ f ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)))
    {x y : ℝ} (hy : 0 < y) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ f (p.1 * x, p.1 * y, p.2))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
  hf.comp ((contDiff_fst.mul contDiff_const).prodMk
    ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)).contDiffOn
    fun _ hp ↦ ⟨trivial, mul_pos hp.1 hy, trivial⟩

private lemma continuousOn_slice_x {g : ℝ → ℝ → ℂ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    {y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun x : ℝ ↦ g x y) (Set.uIcc 0 1) :=
  hg.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ ↦ ⟨trivial, hy⟩

theorem uhpPair_hasDerivAt_x {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ t y) (uhpPairX ν γ₁ γ₂ x y) x :=
  smoothPS_hasDerivAt_param hν_add hν_smul hν_bd isOpen_univ trivial
    (fun t _ ↦ isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ t y)
    (contDiffOn_slice_x (uhpSpherical_rotO2_contDiffOn γ₁ γ₂) hy)
    (uhpSpherical_hasDerivAt_x γ₁ γ₂ hy)

theorem uhpPairX_hasDerivAt_x {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ uhpPairX ν γ₁ γ₂ t y) (uhpPairXX ν γ₁ γ₂ x y) x :=
  smoothPS_hasDerivAt_param hν_add hν_smul hν_bd isOpen_univ trivial
    (fun _ _ ↦ isSmoothPrincipalSeries_uhpSphericalX γ₁ γ₂ hy)
    (contDiffOn_slice_x (uhpSphericalX_rotO2_contDiffOn γ₁ γ₂) hy)
    (uhpSphericalX_hasDerivAt_x γ₁ γ₂ hy)

theorem uhpPair_hasDerivAt_y {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ x t) (uhpPairY ν γ₁ γ₂ x y) y :=
  smoothPS_hasDerivAt_param hν_add hν_smul hν_bd isOpen_Ioi hy
    (fun t _ ↦ isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x t)
    (contDiffOn_slice_y (uhpSpherical_rotO2_contDiffOn γ₁ γ₂) x)
    (uhpSpherical_hasDerivAt_y γ₁ γ₂ hy)

theorem uhpPairY_hasDerivAt_y {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ uhpPairY ν γ₁ γ₂ x t) (uhpPairYY ν γ₁ γ₂ x y) y :=
  smoothPS_hasDerivAt_param hν_add hν_smul hν_bd isOpen_Ioi hy
    (fun _ ht ↦ isSmoothPrincipalSeries_uhpSphericalY γ₁ γ₂ ht)
    (contDiffOn_slice_y (uhpSphericalY_rotO2_contDiffOn γ₁ γ₂) x)
    (uhpSphericalY_hasDerivAt_y γ₁ γ₂ hy)

theorem uhpPairX_add_one {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    uhpPairX ν γ₁ γ₂ (x + 1) y = uhpPairX ν γ₁ γ₂ x y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ (t + 1) y)
      (uhpPairX ν γ₁ γ₂ (x + 1) y) x := by
    have hadd : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := by
      simpa using (hasDerivAt_id x).add_const 1
    have hcomp := (uhpPair_hasDerivAt_x hν_add hν_smul hν_bd (x + 1) hy).scomp x hadd
    simpa only [one_smul, Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ t y) (uhpPairX ν γ₁ γ₂ x y) x :=
    uhpPair_hasDerivAt_x hν_add hν_smul hν_bd x hy
  have heq : (fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ (t + 1) y) = fun t : ℝ ↦ uhpPairFun ν γ₁ γ₂ t y :=
    funext fun t ↦ uhpPairFun_add_one hν_inv t hy
  rw [heq] at h1
  exact h1.unique h2

theorem uhpPair_laplacian {γ₁ γ₂ : ℂ} {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    -((y : ℂ) ^ 2) * (uhpPairXX ν γ₁ γ₂ x y + uhpPairYY ν γ₁ γ₂ x y) =
      sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂) * uhpPairFun ν γ₁ γ₂ x y := by
  have hfun : -((y : ℂ) ^ 2) • (uhpSphericalXX γ₁ γ₂ x y + uhpSphericalYY γ₁ γ₂ x y) =
      (sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂)) • uhpSpherical γ₁ γ₂ x y := by
    ext g; exact uhpSpherical_laplacian γ₁ γ₂ hy g
  have hxx := isSmoothPrincipalSeries_uhpSphericalXX γ₁ γ₂ hy (x := x)
  have hyy := isSmoothPrincipalSeries_uhpSphericalYY γ₁ γ₂ hy (x := x)
  have h_lhs : ν (-((y : ℂ) ^ 2) • (uhpSphericalXX γ₁ γ₂ x y + uhpSphericalYY γ₁ γ₂ x y)) =
      -((y : ℂ) ^ 2) * (uhpPairXX ν γ₁ γ₂ x y + uhpPairYY ν γ₁ γ₂ x y) := by
    rw [hν_smul _ (isSmoothPrincipalSeries_add hxx hyy), hν_add hxx hyy]
    rfl
  have h_rhs : ν ((sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂)) • uhpSpherical γ₁ γ₂ x y) =
      sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂) * uhpPairFun ν γ₁ γ₂ x y :=
    hν_smul _ (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y)
  rw [← h_lhs, hfun, h_rhs]

private lemma hasDerivAt_ofReal_cpow_comp' {u : ℝ → ℝ} {t u' : ℝ}
    (hu : HasDerivAt u u' t) (hu_pos : 0 < u t) (w : ℂ) :
    HasDerivAt (fun x : ℝ ↦ ((u x : ℝ) : ℂ) ^ w)
      (w * ((u t : ℝ) : ℂ) ^ (w - 1) * (u' : ℂ)) t := by
  by_cases hw : w = 0
  · simp only [hw, zero_mul]
    have hev : (fun x : ℝ ↦ ((u x : ℝ) : ℂ) ^ (0 : ℂ)) = fun _ ↦ 1 := by ext x; simp
    rw [hev]; exact hasDerivAt_const t 1
  · have hbase := hasDerivAt_ofReal_cpow_const hu_pos.ne' (r := w) hw
    refine (hbase.hasFDerivAt.comp_hasDerivAt t hu).congr_deriv ?_
    simp only [ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul]; ring

private lemma hasDerivAt_uhpSpherical_scale (γ₁ γ₂ : ℂ) {x y : ℝ} (hy : 0 < y)
    (g : GL (Fin 2) ℝ) :
    HasDerivAt (fun t : ℝ ↦ uhpSpherical γ₁ γ₂ (t * x) (t * y) g)
      ((x : ℂ) * uhpSphericalX γ₁ γ₂ x y g + (y : ℂ) * uhpSphericalY γ₁ γ₂ x y g) 1 := by
  let a : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let b : ℝ := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  let s : ℂ := sEisenstein γ₁ γ₂
  let C₀ : ℂ := ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)
  let Q : ℝ := uhpQuad x y a b
  have hQ_pos : 0 < Q := uhpQuad_pos hy (row_sq_sum_pos g)
  have hlin : HasDerivAt (fun t : ℝ ↦ t * y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const y
  have hy_deriv : HasDerivAt (fun t : ℝ ↦ ((t * y : ℝ) : ℂ) ^ s)
      (s * (y : ℂ) ^ (s - 1) * (y : ℂ)) 1 := by
    simpa only [one_mul] using hasDerivAt_ofReal_cpow_comp' hlin (by simpa using hy) s
  have hQ_line : HasDerivAt (fun t : ℝ ↦ uhpQuad (t * x) (t * y) a b)
      (2 * a ^ 2 * y ^ 2 + 2 * a * x * (a * x + b)) 1 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 * (t * y) ^ 2) (2 * a ^ 2 * y ^ 2) 1 := by
      have hty := (hasDerivAt_id (1 : ℝ)).mul_const y
      have hsq := (hty.pow 2).const_mul (a ^ 2)
      refine hsq.congr_deriv ?_; simp; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ (a * (t * x) + b) ^ 2)
        (2 * a * x * (a * x + b)) 1 := by
      have htx : HasDerivAt (fun t : ℝ ↦ a * (t * x) + b) (a * x) 1 := by
        simpa using (((hasDerivAt_id (1 : ℝ)).mul_const x).const_mul a).add_const b
      refine (htx.pow 2).congr_deriv ?_; simp; ring
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hQ_cpow : HasDerivAt (fun t : ℝ ↦ ((uhpQuad (t * x) (t * y) a b : ℝ) : ℂ) ^ (-s))
      (-s * ((Q : ℝ) : ℂ) ^ (-s - 1) *
        ((2 * a ^ 2 * y ^ 2 + 2 * a * x * (a * x + b) : ℝ) : ℂ)) 1 := by
    have h1 : uhpQuad (1 * x) (1 * y) a b = Q := by simp [Q]
    have hpos1 : 0 < uhpQuad (1 * x) (1 * y) a b := by rw [h1]; exact hQ_pos
    have hc := hasDerivAt_ofReal_cpow_comp' hQ_line hpos1 (-s)
    rwa [h1] at hc
  have hev : (fun t : ℝ ↦ uhpSpherical γ₁ γ₂ (t * x) (t * y) g) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ C₀ * (((t * y : ℝ) : ℂ) ^ s *
        ((uhpQuad (t * x) (t * y) a b : ℝ) : ℂ) ^ (-s)) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with t ht
    rw [uhpSpherical_eq γ₁ γ₂ (mul_pos ht hy) g, mul_assoc]
  refine ((hy_deriv.mul hQ_cpow).const_mul C₀).congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hy_pow : (y : ℂ) ^ s = (y : ℂ) ^ (s - 1) * (y : ℂ) := by
    have hne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    calc (y : ℂ) ^ s = (y : ℂ) ^ ((s - 1) + 1) := by congr 1; ring
      _ = (y : ℂ) ^ (s - 1) * (y : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hne
      _ = _ := by rw [Complex.cpow_one]
  have hQ_pow : ((Q : ℝ) : ℂ) ^ (-s) = ((Q : ℝ) : ℂ) ^ (-s - 1) * ((Q : ℝ) : ℂ) := by
    have hne : ((Q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ_pos.ne'
    calc ((Q : ℝ) : ℂ) ^ (-s) = ((Q : ℝ) : ℂ) ^ ((-s - 1) + 1) := by congr 1; ring
      _ = ((Q : ℝ) : ℂ) ^ (-s - 1) * ((Q : ℝ) : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hne
      _ = _ := by rw [Complex.cpow_one]
  rw [uhpSphericalX_apply, uhpSphericalY_apply]
  have h1q : uhpQuad (1 * x) (1 * y) a b = Q := by simp [Q]
  rw [h1q, one_mul]
  change C₀ * (s * (y : ℂ) ^ (s - 1) * (y : ℂ) * ((Q : ℝ) : ℂ) ^ (-s) +
      (y : ℂ) ^ s * (-s * ((Q : ℝ) : ℂ) ^ (-s - 1) *
        ((2 * a ^ 2 * y ^ 2 + 2 * a * x * (a * x + b) : ℝ) : ℂ))) =
    (x : ℂ) * (C₀ * (y : ℂ) ^ s * ((Q : ℝ) : ℂ) ^ (-s - 1) *
        (-2 * s * (a : ℂ) * ((a * x + b : ℝ) : ℂ))) +
      (y : ℂ) * (C₀ * (y : ℂ) ^ (s - 1) * ((Q : ℝ) : ℂ) ^ (-s - 1) *
        (s * (((a * x + b : ℝ) : ℂ) ^ 2 - (a : ℂ) ^ 2 * (y : ℂ) ^ 2)))
  rw [hy_pow, hQ_pow]
  have hq : ((Q : ℝ) : ℂ) = (a : ℂ) ^ 2 * (y : ℂ) ^ 2 + ((a * x + b : ℝ) : ℂ) ^ 2 := by
    rw [show Q = uhpQuad x y a b from rfl, uhpQuad_apply]; push_cast; ring
  rw [hq]; push_cast; ring

theorem uhpPair_unitCircle_normal {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    {x y : ℝ} (hy : 0 < y) (hcirc : x ^ 2 + y ^ 2 = 1) :
    (x : ℂ) * uhpPairX ν γ₁ γ₂ x y + (y : ℂ) * uhpPairY ν γ₁ γ₂ x y = 0 := by
  let G : ℝ → GL (Fin 2) ℝ → ℂ := fun t g ↦ uhpSpherical γ₁ γ₂ (t * x) (t * y) g
  have hG_smooth : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ G p.1 (rotO2 false p.2))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) :=
    contDiffOn_slice_scale (uhpSpherical_rotO2_contDiffOn γ₁ γ₂) hy
  have h1_mem : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := zero_lt_one
  have h_sm := smoothPS_hasDerivAt_param hν_add hν_smul hν_bd isOpen_Ioi h1_mem
    (fun t _ ↦ isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ (t * x) (t * y))
    hG_smooth (hasDerivAt_uhpSpherical_scale γ₁ γ₂ hy)
  have hν_D : ν (fun g ↦ (x : ℂ) * uhpSphericalX γ₁ γ₂ x y g +
        (y : ℂ) * uhpSphericalY γ₁ γ₂ x y g) =
      (x : ℂ) * uhpPairX ν γ₁ γ₂ x y + (y : ℂ) * uhpPairY ν γ₁ γ₂ x y := by
    have hfun : (fun g ↦ (x : ℂ) * uhpSphericalX γ₁ γ₂ x y g +
          (y : ℂ) * uhpSphericalY γ₁ γ₂ x y g) =
        (x : ℂ) • uhpSphericalX γ₁ γ₂ x y + (y : ℂ) • uhpSphericalY γ₁ γ₂ x y := rfl
    have hx_ps := isSmoothPrincipalSeries_uhpSphericalX γ₁ γ₂ hy (x := x)
    have hy_ps := isSmoothPrincipalSeries_uhpSphericalY γ₁ γ₂ hy (x := x)
    rw [hfun, hν_add (isSmoothPrincipalSeries_smul _ hx_ps) (isSmoothPrincipalSeries_smul _ hy_ps),
      hν_smul _ hx_ps, hν_smul _ hy_ps, uhpPairX_def, uhpPairY_def]
  let f : ℝ → ℂ := fun t ↦ uhpPairFun ν γ₁ γ₂ (t * x) (t * y)
  let D : ℂ := (x : ℂ) * uhpPairX ν γ₁ γ₂ x y + (y : ℂ) * uhpPairY ν γ₁ γ₂ x y
  have hf_eq_G : (fun t : ℝ ↦ ν (G t)) = f := funext fun t ↦ (uhpPairFun_def _ _ _ _ _).symm
  have hf_deriv : HasDerivAt f D 1 := by
    rw [hf_eq_G, hν_D] at h_sm
    exact h_sm
  have hf_at_inv : HasDerivAt f D (1 : ℝ)⁻¹ := by rwa [inv_one]
  have hinv_deriv : HasDerivAt (fun t : ℝ ↦ f t⁻¹) (-D) 1 := by
    have hcomp := hf_at_inv.scomp 1 (hasDerivAt_inv (one_ne_zero' ℝ))
    refine hcomp.congr_deriv ?_
    rw [one_pow, inv_one, neg_smul, one_smul]
  have hev : (fun t : ℝ ↦ f t⁻¹) =ᶠ[𝓝 (1 : ℝ)] f := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with t ht
    have hinv := uhpPairFun_unitCircle_inv hν_inv (t * x) (mul_pos ht hy) (ν := ν) (γ₁ := γ₁)
      (γ₂ := γ₂)
    have hden : (t * x) ^ 2 + (t * y) ^ 2 = t ^ 2 := by
      calc (t * x) ^ 2 + (t * y) ^ 2 = t ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = t ^ 2 := by rw [hcirc, mul_one]
    have hx_eq : t * x / ((t * x) ^ 2 + (t * y) ^ 2) = t⁻¹ * x := by
      rw [hden]; field_simp [ht.ne']
    have hy_eq : t * y / ((t * x) ^ 2 + (t * y) ^ 2) = t⁻¹ * y := by
      rw [hden]; field_simp [ht.ne']
    rw [hx_eq, hy_eq] at hinv
    exact hinv
  have hD_neg : -D = D := (hinv_deriv.congr_of_eventuallyEq hev.symm).unique hf_deriv
  have h2 : (2 : ℂ) * D = 0 := by linear_combination -hD_neg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### 2. Fourier modes and radial Bessel/Euler ODE -/

/-- The `n`-th horizontal Fourier mode `c_n(y)` of `uhpPairFun ν γ₁ γ₂ · y` on `[0, 1]`. -/
@[expose] def uhpFourierCoeff (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (n : ℤ)
    (y : ℝ) : ℂ :=
  fourierCoeffOn zero_lt_one (fun x ↦ uhpPairFun ν γ₁ γ₂ x y) n

theorem uhpFourierCoeff_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (n : ℤ) (y : ℝ) :
    uhpFourierCoeff ν γ₁ γ₂ n y = fourierCoeffOn zero_lt_one (fun x ↦ uhpPairFun ν γ₁ γ₂ x y) n :=
  rfl

/-- First `y`-derivative Fourier mode `c'_n(y)` of `uhpPairY ν γ₁ γ₂ · y` on `[0, 1]`. -/
@[expose] def uhpFourierCoeffY (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (n : ℤ)
    (y : ℝ) : ℂ :=
  fourierCoeffOn zero_lt_one (fun x ↦ uhpPairY ν γ₁ γ₂ x y) n

theorem uhpFourierCoeffY_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (n : ℤ) (y : ℝ) :
    uhpFourierCoeffY ν γ₁ γ₂ n y = fourierCoeffOn zero_lt_one (fun x ↦ uhpPairY ν γ₁ γ₂ x y) n :=
  rfl

/-- Second `y`-derivative Fourier mode `c''_n(y)` of `uhpPairYY ν γ₁ γ₂ · y` on `[0, 1]`. -/
@[expose] def uhpFourierCoeffYY (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (n : ℤ)
    (y : ℝ) : ℂ :=
  fourierCoeffOn zero_lt_one (fun x ↦ uhpPairYY ν γ₁ γ₂ x y) n

theorem uhpFourierCoeffYY_def (ν : (GL (Fin 2) ℝ → ℂ) → ℂ) (γ₁ γ₂ : ℂ) (n : ℤ) (y : ℝ) :
    uhpFourierCoeffYY ν γ₁ γ₂ n y =
      fourierCoeffOn zero_lt_one (fun x ↦ uhpPairYY ν γ₁ γ₂ x y) n := rfl

private lemma continuous_fourier_coe (n : ℤ) :
    Continuous (fun x : ℝ ↦ fourier n (x : AddCircle (1 - 0 : ℝ))) :=
  (fourier n).continuous.comp (AddCircle.continuous_mk' _)

private lemma fourierCoeffOn_zero_one_eq (f : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn zero_lt_one f n =
      ∫ x in (0 : ℝ)..1, fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * f x := by
  rw [fourierCoeffOn_eq_integral]
  simp [smul_eq_mul]

private lemma parametric_fourierCoeffOn_hasDerivAt {g g' : ℝ → ℝ → ℂ} {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hg'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)))
    (hderiv : ∀ x : ℝ, ∀ y > 0, HasDerivAt (fun t ↦ g x t) (g' x y) y) (n : ℤ) :
    HasDerivAt (fun y : ℝ ↦ fourierCoeffOn zero_lt_one (fun x ↦ g x y) n)
      (fourierCoeffOn zero_lt_one (fun x ↦ g' x y₀) n) y₀ := by
  simp_rw [fourierCoeffOn_zero_one_eq]
  let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc (y₀ / 2) (3 * y₀ / 2)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ (Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    rintro ⟨x, y⟩ ⟨_, hy⟩
    exact ⟨trivial, lt_of_lt_of_le (half_pos hy₀) hy.1⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg'_cont.mono hK_sub)
  let s : Set ℝ := Metric.ball y₀ (y₀ / 2)
  have hs_nhds : s ∈ 𝓝 y₀ := Metric.ball_mem_nhds y₀ (half_pos hy₀)
  have hs_pos : ∀ y ∈ s, 0 < y := fun y hy ↦ by
    have := abs_lt.mp (by simpa [s, Metric.mem_ball, Real.dist_eq] using hy)
    linarith
  have hs_Icc : ∀ y ∈ s, y ∈ Set.Icc (y₀ / 2) (3 * y₀ / 2) := fun y hy ↦ by
    have := abs_lt.mp (by simpa [s, Metric.mem_ball, Real.dist_eq] using hy)
    exact ⟨by linarith, by linarith⟩
  let F : ℝ → ℝ → ℂ := fun y x ↦ fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * g x y
  let F' : ℝ → ℝ → ℂ := fun y x ↦ fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * g' x y
  have hF_cont : ∀ y, 0 < y → Continuous (F y) := fun y hy ↦
    (continuous_fourier_coe (-n)).mul
      (hg_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x ↦ ⟨trivial, hy⟩)
  have hF'_cont : Continuous (F' y₀) :=
    (continuous_fourier_coe (-n)).mul
      (hg'_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x ↦ ⟨trivial, hy₀⟩)
  have hF_meas : ∀ᶠ y in 𝓝 y₀, AEStronglyMeasurable (F y) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [hs_nhds] with y hy
    exact (hF_cont y (hs_pos y hy)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F y₀) volume 0 1 := (hF_cont y₀ hy₀).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (F' y₀) (volume.restrict (Set.uIoc 0 1)) :=
    hF'_cont.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ s, ‖F' y x‖ ≤ M :=
    Filter.Eventually.of_forall fun x hx y hy ↦ by
      have hx_icc : x ∈ Set.Icc (0 : ℝ) 1 := by
        rw [Set.uIoc_of_le zero_le_one] at hx; exact Set.Ioc_subset_Icc_self hx
      have hfnorm : ‖fourier (-n) (x : AddCircle (1 - 0 : ℝ))‖ = 1 := by
        rw [fourier_coe_apply, show 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) *
            (x : ℂ) / ((1 - 0 : ℝ) : ℂ) =
            ((2 * Real.pi * (-n : ℝ) * x : ℝ) : ℂ) * Complex.I by
          push_cast; simp only [sub_zero, div_one]; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [show F' y x = fourier (-n) (x : AddCircle (1 - 0 : ℝ)) * g' x y from rfl, norm_mul,
        hfnorm, one_mul]
      exact hM (x, y) ⟨hx_icc, hs_Icc y hy⟩
  have hdiff : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → ∀ y ∈ s,
      HasDerivAt (fun y' ↦ F y' x) (F' y x) y :=
    Filter.Eventually.of_forall fun x _ y hy ↦
      (hderiv x y (hs_pos y hy)).const_mul (fourier (-n) (x : AddCircle (1 - 0 : ℝ)))
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    hF'_meas hbound intervalIntegrable_const hdiff).2

theorem uhpFourierCoeff_hasDerivAt {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (uhpFourierCoeff ν γ₁ γ₂ n) (uhpFourierCoeffY ν γ₁ γ₂ n y) y :=
  parametric_fourierCoeffOn_hasDerivAt hy
    (uhpPairFun_continuousOn hν_add hν_smul hν_bd)
    (uhpPairY_continuousOn hν_add hν_smul hν_bd)
    (fun x _ ht ↦ uhpPair_hasDerivAt_y hν_add hν_smul hν_bd x ht) n

theorem uhpFourierCoeffY_hasDerivAt {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν) (n : ℤ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (uhpFourierCoeffY ν γ₁ γ₂ n) (uhpFourierCoeffYY ν γ₁ γ₂ n y) y :=
  parametric_fourierCoeffOn_hasDerivAt hy
    (uhpPairY_continuousOn hν_add hν_smul hν_bd)
    (uhpPairYY_continuousOn hν_add hν_smul hν_bd)
    (fun x _ ht ↦ uhpPairY_hasDerivAt_y hν_add hν_smul hν_bd x ht) n

private lemma uhpFourierCoeff_xx_eq {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    fourierCoeffOn zero_lt_one (fun x ↦ uhpPairXX ν γ₁ γ₂ x y) n =
      -((2 * Real.pi * (n : ℂ)) ^ 2) * uhpFourierCoeff ν γ₁ γ₂ n y := by
  let e : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle (1 - 0 : ℝ))
  let c₀ : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
  have he_10 : e 1 = e 0 := by
    change fourier (-n) ((1 : ℝ) : AddCircle (1 - 0 : ℝ)) =
      fourier (-n) ((0 : ℝ) : AddCircle (1 - 0 : ℝ))
    rw [fourier_coe_apply, fourier_coe_apply]
    simp only [sub_zero, Int.cast_neg, Complex.ofReal_one, div_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * -(n : ℂ) * 1 =
      ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have he_deriv : ∀ x : ℝ, HasDerivAt e (c₀ * e x) x := fun x ↦ by
    have h1 := hasDerivAt_fourier (T := 1 - 0) (-n) x
    refine h1.congr_deriv ?_
    simp only [e, c₀, sub_zero, Complex.ofReal_one, Int.cast_neg]
    ring
  have he_cont : ContinuousOn e (Set.uIcc 0 1) := (continuous_fourier_coe (-n)).continuousOn
  have hv_cont : ContinuousOn (fun x ↦ uhpPairFun ν γ₁ γ₂ x y) (Set.uIcc 0 1) :=
    continuousOn_slice_x (uhpPairFun_continuousOn hν_add hν_smul hν_bd) hy
  have hvx_cont : ContinuousOn (fun x ↦ uhpPairX ν γ₁ γ₂ x y) (Set.uIcc 0 1) :=
    continuousOn_slice_x (uhpPairX_continuousOn hν_add hν_smul hν_bd) hy
  have hvxx_cont : ContinuousOn (fun x ↦ uhpPairXX ν γ₁ γ₂ x y) (Set.uIcc 0 1) :=
    continuousOn_slice_x (uhpPairXX_continuousOn hν_add hν_smul hν_bd) hy
  have hv_10 : uhpPairFun ν γ₁ γ₂ 1 y = uhpPairFun ν γ₁ γ₂ 0 y := by
    simpa using uhpPairFun_add_one hν_inv 0 hy
  have hvx_10 : uhpPairX ν γ₁ γ₂ 1 y = uhpPairX ν γ₁ γ₂ 0 y := by
    simpa using uhpPairX_add_one hν_add hν_smul hν_bd hν_inv 0 hy
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt he_cont hvx_cont
    (fun x _ ↦ he_deriv x) (fun x _ ↦ uhpPairX_hasDerivAt_x hν_add hν_smul hν_bd x hy)
    (continuousOn_const.mul he_cont).intervalIntegrable hvxx_cont.intervalIntegrable
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt he_cont hv_cont
    (fun x _ ↦ he_deriv x) (fun x _ ↦ uhpPair_hasDerivAt_x hν_add hν_smul hν_bd x hy)
    (continuousOn_const.mul he_cont).intervalIntegrable hvx_cont.intervalIntegrable
  have hibp1' : ∫ x in (0 : ℝ)..1, e x * uhpPairXX ν γ₁ γ₂ x y =
      -c₀ * ∫ x in (0 : ℝ)..1, e x * uhpPairX ν γ₁ γ₂ x y := by
    rw [hibp1, he_10, hvx_10, sub_self, zero_sub]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    ring
  have hibp2' : ∫ x in (0 : ℝ)..1, e x * uhpPairX ν γ₁ γ₂ x y =
      -c₀ * ∫ x in (0 : ℝ)..1, e x * uhpPairFun ν γ₁ γ₂ x y := by
    rw [hibp2, he_10, hv_10, sub_self, zero_sub]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    ring
  rw [fourierCoeffOn_zero_one_eq, uhpFourierCoeff_def, fourierCoeffOn_zero_one_eq]
  change ∫ x in (0 : ℝ)..1, e x * uhpPairXX ν γ₁ γ₂ x y =
    -((2 * Real.pi * (n : ℂ)) ^ 2) * ∫ x in (0 : ℝ)..1, e x * uhpPairFun ν γ₁ γ₂ x y
  rw [hibp1', hibp2', ← mul_assoc]
  congr 1
  dsimp [c₀]
  calc -(-2 * Real.pi * Complex.I * (n : ℂ)) * -(-2 * Real.pi * Complex.I * (n : ℂ))
      = (2 * Real.pi * (n : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
    _ = -((2 * Real.pi * (n : ℂ)) ^ 2) := by rw [Complex.I_sq]; ring

theorem uhpFourierCoeffYY_eq {γ₁ γ₂ : ℂ} {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F)
    (n : ℤ) {y : ℝ} (hy : 0 < y) :
    uhpFourierCoeffYY ν γ₁ γ₂ n y =
      (((2 * Real.pi * (n : ℂ)) ^ 2) -
          sEisenstein γ₁ γ₂ * (1 - sEisenstein γ₁ γ₂) / (y : ℂ) ^ 2) *
        uhpFourierCoeff ν γ₁ γ₂ n y := by
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hy2 : -((y : ℂ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hyc)
  let s : ℂ := sEisenstein γ₁ γ₂
  have hvyy_eq : (fun x : ℝ ↦ uhpPairYY ν γ₁ γ₂ x y) =
      fun x : ℝ ↦ -(uhpPairXX ν γ₁ γ₂ x y) - (s * (1 - s) / (y : ℂ) ^ 2) *
        uhpPairFun ν γ₁ γ₂ x y := by
    ext x
    have hlap := uhpPair_laplacian hν_add hν_smul x hy (ν := ν)
    apply mul_left_cancel₀ hy2
    calc -((y : ℂ) ^ 2) * uhpPairYY ν γ₁ γ₂ x y
        = s * (1 - s) * uhpPairFun ν γ₁ γ₂ x y + ((y : ℂ) ^ 2) * uhpPairXX ν γ₁ γ₂ x y := by
          linear_combination hlap
      _ = -((y : ℂ) ^ 2) * (-(uhpPairXX ν γ₁ γ₂ x y) -
            (s * (1 - s) / (y : ℂ) ^ 2) * uhpPairFun ν γ₁ γ₂ x y) := by
          field_simp [hyc]; ring
  have hxx_int : IntervalIntegrable (fun x : ℝ ↦ uhpPairXX ν γ₁ γ₂ x y) volume 0 1 :=
    (continuousOn_slice_x (uhpPairXX_continuousOn hν_add hν_smul hν_bd) hy).intervalIntegrable
  have hv_int : IntervalIntegrable (fun x : ℝ ↦ uhpPairFun ν γ₁ γ₂ x y) volume 0 1 :=
    (continuousOn_slice_x (uhpPairFun_continuousOn hν_add hν_smul hν_bd) hy).intervalIntegrable
  rw [uhpFourierCoeffYY_def, hvyy_eq]
  have hsub := TauCeti.fourierCoeffOn_sub zero_lt_one hxx_int.neg
    (hv_int.const_mul (s * (1 - s) / (y : ℂ) ^ 2)) n
  rw [show (fun x : ℝ ↦ -uhpPairXX ν γ₁ γ₂ x y - (s * (1 - s) / (y : ℂ) ^ 2) *
      uhpPairFun ν γ₁ γ₂ x y) = fun t : ℝ ↦ (-fun x ↦ uhpPairXX ν γ₁ γ₂ x y) t -
        (s * (1 - s) / (y : ℂ) ^ 2) * uhpPairFun ν γ₁ γ₂ t y from rfl, hsub]
  have hneg : fourierCoeffOn zero_lt_one (-fun x ↦ uhpPairXX ν γ₁ γ₂ x y) n =
      -fourierCoeffOn zero_lt_one (fun x ↦ uhpPairXX ν γ₁ γ₂ x y) n := by
    simpa [smul_eq_mul] using
      fourierCoeffOn.const_smul (fun x ↦ uhpPairXX ν γ₁ γ₂ x y) (-1 : ℂ) n zero_lt_one
  have hsm : fourierCoeffOn zero_lt_one
        (fun x ↦ (s * (1 - s) / (y : ℂ) ^ 2) * uhpPairFun ν γ₁ γ₂ x y) n =
      (s * (1 - s) / (y : ℂ) ^ 2) * uhpFourierCoeff ν γ₁ γ₂ n y :=
    fourierCoeffOn.const_mul (fun x ↦ uhpPairFun ν γ₁ γ₂ x y) (s * (1 - s) / (y : ℂ) ^ 2) n
      zero_lt_one
  rw [hneg, hsm, uhpFourierCoeff_xx_eq hν_add hν_smul hν_bd hν_inv n hy]
  ring

/-! ### 3. Zero-mode Euler ODE and normalization for `gl2ZDist` -/

private lemma hasDerivAt_ofReal_cpow_var (w : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ w) (w * (y : ℂ) ^ (w - 1)) y := by
  by_cases hw : w = 0
  · simp only [hw, zero_mul]
    have hev : (fun t : ℝ ↦ (t : ℂ) ^ (0 : ℂ)) =ᶠ[𝓝 y] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds hy] with t _; simp
    exact (hasDerivAt_const y (1 : ℂ)).congr_of_eventuallyEq hev
  · simpa using hasDerivAt_ofReal_cpow_const hy.ne' (r := w) hw

private lemma const_on_Ioi_of_hasDerivAt_zero {W : ℝ → ℂ}
    (hW : ∀ {y : ℝ}, 0 < y → HasDerivAt W 0 y) {y : ℝ} (hy : 0 < y) :
    W y = W 1 := by
  have heq := IsOpen.eqOn_of_deriv_eq isOpen_Ioi isPreconnected_Ioi (g := fun _ : ℝ ↦ W 1)
    (fun t ht ↦ (hW ht).differentiableAt.differentiableWithinAt)
    (differentiable_const _).differentiableOn
    (fun t ht ↦ by rw [(hW ht).deriv, deriv_const]) (zero_lt_one' ℝ) rfl
  exact heq hy

/-- Zero-mode Euler ODE solution: `c_0(y) = A * y^{s_E} + B * y^{1 - s_E}` for all `y > 0`. -/
theorem uhpFourierCoeff_zero_euler {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) {k : ℕ} {C : ℝ}
    {ν : (GL (Fin 2) ℝ → ℂ) → ℂ}
    (hν_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      ν (F₁ + F₂) = ν F₁ + ν F₂)
    (hν_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → ν (a • F) = a * ν F)
    (hν_bd : IsSmoothPSBounded γ₁ γ₂ k C ν)
    (hν_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      ν (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = ν F) :
    ∃ A B : ℂ, ∀ {y : ℝ}, 0 < y →
      uhpFourierCoeff ν γ₁ γ₂ 0 y =
        A * (y : ℂ) ^ sEisenstein γ₁ γ₂ + B * (y : ℂ) ^ (1 - sEisenstein γ₁ γ₂) := by
  let s : ℂ := sEisenstein γ₁ γ₂
  let c : ℝ → ℂ := uhpFourierCoeff ν γ₁ γ₂ 0
  let c' : ℝ → ℂ := uhpFourierCoeffY ν γ₁ γ₂ 0
  let c'' : ℝ → ℂ := uhpFourierCoeffYY ν γ₁ γ₂ 0
  have hc' : ∀ {y : ℝ}, 0 < y → HasDerivAt c (c' y) y := fun hy ↦
    uhpFourierCoeff_hasDerivAt hν_add hν_smul hν_bd 0 hy
  have hc'' : ∀ {y : ℝ}, 0 < y → HasDerivAt c' (c'' y) y := fun hy ↦
    uhpFourierCoeffY_hasDerivAt hν_add hν_smul hν_bd 0 hy
  have hode : ∀ {y : ℝ}, 0 < y → (y : ℂ) ^ 2 * c'' y = s * (s - 1) * c y := fun {y} hy ↦ by
    have heq := uhpFourierCoeffYY_eq hν_add hν_smul hν_bd hν_inv 0 hy
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    change c'' y = ((2 * Real.pi * ((0 : ℤ) : ℂ)) ^ 2 - s * (1 - s) / (y : ℂ) ^ 2) * c y at heq
    rw [heq]; simp only [Int.cast_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_sub]
    field_simp [hyc]; ring
  let W₁ : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (s - 1) * ((y : ℂ) * c' y - s * c y)
  have hW₁_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt W₁ 0 y := fun {y} hy ↦ by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hpow := hasDerivAt_ofReal_cpow_var (s - 1) hy
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * c' t - s * c t)
        ((1 : ℂ) * c' y + (y : ℂ) * c'' y - s * c' y) y :=
      ((Complex.ofRealCLM.hasDerivAt.mul (hc'' hy)).sub ((hc' hy).const_mul s))
    have hprod := hpow.mul hlin
    refine hprod.congr_deriv ?_
    have hy_split : (y : ℂ) ^ (s - 1) = (y : ℂ) ^ (s - 2) * (y : ℂ) := by
      calc (y : ℂ) ^ (s - 1) = (y : ℂ) ^ ((s - 2) + 1) := by congr 1; ring
        _ = (y : ℂ) ^ (s - 2) * (y : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hyc
        _ = _ := by rw [Complex.cpow_one]
    rw [show s - 1 - 1 = s - 2 by ring, hy_split]
    calc (s - 1) * (y : ℂ) ^ (s - 2) * ((y : ℂ) * c' y - s * c y) +
          (y : ℂ) ^ (s - 2) * (y : ℂ) * ((1 : ℂ) * c' y + (y : ℂ) * c'' y - s * c' y)
        = (y : ℂ) ^ (s - 2) * ((y : ℂ) ^ 2 * c'' y - s * (s - 1) * c y) := by ring
      _ = 0 := by rw [hode hy, sub_self, mul_zero]
  let K₁ : ℂ := W₁ 1
  have hW₁_eq : ∀ {y : ℝ}, 0 < y → (y : ℂ) * c' y - s * c y = K₁ * (y : ℂ) ^ (1 - s) :=
    fun {y} hy ↦ by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hconst : W₁ y = K₁ := const_on_Ioi_of_hasDerivAt_zero hW₁_deriv hy
    have hmul := congrArg (fun z : ℂ ↦ (y : ℂ) ^ (1 - s) * z) hconst
    dsimp only [W₁] at hmul
    rw [← mul_assoc, ← Complex.cpow_add _ _ hyc,
      show (1 - s) + (s - 1) = 0 by ring, Complex.cpow_zero, one_mul] at hmul
    rw [hmul]; ring
  have h12s : 1 - 2 * s ≠ 0 := by
    have h := two_sEisenstein_sub_one_ne_zero hγ
    exact fun h0 ↦ h (by linear_combination -h0)
  let B : ℂ := K₁ / (1 - 2 * s)
  let W₂ : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (-s) * c y - B * (y : ℂ) ^ (1 - 2 * s)
  have hW₂_deriv : ∀ {y : ℝ}, 0 < y → HasDerivAt W₂ 0 y := fun {y} hy ↦ by
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have hp1 := (hasDerivAt_ofReal_cpow_var (-s) hy).mul (hc' hy)
    have hp2 := (hasDerivAt_ofReal_cpow_var (1 - 2 * s) hy).const_mul B
    refine (hp1.sub hp2).congr_deriv ?_
    have hy_split1 : (y : ℂ) ^ (-s) = (y : ℂ) ^ (-s - 1) * (y : ℂ) := by
      calc (y : ℂ) ^ (-s) = (y : ℂ) ^ ((-s - 1) + 1) := by congr 1; ring
        _ = (y : ℂ) ^ (-s - 1) * (y : ℂ) ^ (1 : ℂ) := Complex.cpow_add _ _ hyc
        _ = _ := by rw [Complex.cpow_one]
    have hy_split2 : (y : ℂ) ^ (1 - 2 * s - 1) = (y : ℂ) ^ (-s - 1) * (y : ℂ) ^ (1 - s) := by
      rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
    have hB_mul : B * (1 - 2 * s) = K₁ := div_mul_cancel₀ K₁ h12s
    rw [hy_split1, hy_split2]
    calc (-s * (y : ℂ) ^ (-s - 1) * c y + (y : ℂ) ^ (-s - 1) * (y : ℂ) * c' y) -
          B * ((1 - 2 * s) * ((y : ℂ) ^ (-s - 1) * (y : ℂ) ^ (1 - s)))
        = (y : ℂ) ^ (-s - 1) * (((y : ℂ) * c' y - s * c y) -
            (B * (1 - 2 * s)) * (y : ℂ) ^ (1 - s)) := by ring
      _ = 0 := by rw [hB_mul, hW₁_eq hy, sub_self, mul_zero]
  let A : ℂ := W₂ 1
  refine ⟨A, B, fun {y} hy ↦ ?_⟩
  have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hconst : W₂ y = A := const_on_Ioi_of_hasDerivAt_zero hW₂_deriv hy
  have hys : (y : ℂ) ^ s * (y : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add _ _ hyc, add_neg_cancel, Complex.cpow_zero]
  have hys2 : (y : ℂ) ^ s * (y : ℂ) ^ (1 - 2 * s) = (y : ℂ) ^ (1 - s) := by
    rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
  have hmul : (y : ℂ) ^ s * ((y : ℂ) ^ (-s) * c y - B * (y : ℂ) ^ (1 - 2 * s)) =
      (y : ℂ) ^ s * A :=
    congrArg (fun z : ℂ ↦ (y : ℂ) ^ s * z) hconst
  calc c y = ((y : ℂ) ^ s * (y : ℂ) ^ (-s)) * c y := by rw [hys, one_mul]
    _ = (y : ℂ) ^ s * ((y : ℂ) ^ (-s) * c y - B * (y : ℂ) ^ (1 - 2 * s)) +
          B * ((y : ℂ) ^ s * (y : ℂ) ^ (1 - 2 * s)) := by ring
    _ = (y : ℂ) ^ s * A + B * (y : ℂ) ^ (1 - s) := by rw [hmul, hys2]
    _ = A * (y : ℂ) ^ s + B * (y : ℂ) ^ (1 - s) := by ring

theorem gl2ZDist_uhpSpherical_eq (γ₁ γ₂ : ℂ) (x y : ℝ) :
    gl2ZDist γ₁ γ₂ (uhpSpherical γ₁ γ₂ x y)
        (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1 =
      gl2Eisenstein γ₁ γ₂ (uhpGL x y) :=
  gl2ZDist_sphericalInduced_right_mul γ₁ γ₂ (uhpGL x y)

theorem gl2ZDist_uhpFourierCoeff_zero_eq {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    ∃ B : ℂ, ∀ {y : ℝ}, 0 < y →
      fourierCoeffOn zero_lt_one
        (fun x ↦ gl2ZDist γ₁ γ₂ (uhpSpherical γ₁ γ₂ x y)
          (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1) 0 =
        (y : ℂ) ^ sEisenstein γ₁ γ₂ + B * (y : ℂ) ^ (1 - sEisenstein γ₁ γ₂) := by
  classical
  let Λ₀ : (GL (Fin 2) ℝ → ℂ) → ℂ := fun F ↦
    if h : IsInPrincipalSeries γ₁ γ₂ F then gl2ZDist γ₁ γ₂ F h else 0
  have hΛ₀_apply : ∀ {F : GL (Fin 2) ℝ → ℂ} (hF : IsInPrincipalSeries γ₁ γ₂ F),
      Λ₀ F = gl2ZDist γ₁ γ₂ F hF := fun hF ↦ by simp [Λ₀, hF]
  have hΛ₀_add : ∀ {F₁ F₂ : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F₁ → IsSmoothPrincipalSeries γ₁ γ₂ F₂ →
      Λ₀ (F₁ + F₂) = Λ₀ F₁ + Λ₀ F₂ := fun h1 h2 ↦ by
    rw [hΛ₀_apply (isInPrincipalSeries_add h1.1 h2.1), hΛ₀_apply h1.1, hΛ₀_apply h2.1]
    exact gl2ZDist_add hγ h1.continuous h1.1 h2.continuous h2.1
  have hΛ₀_smul : ∀ (a : ℂ) {F : GL (Fin 2) ℝ → ℂ},
      IsSmoothPrincipalSeries γ₁ γ₂ F → Λ₀ (a • F) = a * Λ₀ F := fun a {F} hF ↦ by
    rw [hΛ₀_apply (isInPrincipalSeries_smul a hF.1), hΛ₀_apply hF.1]
    exact gl2ZDist_smul a hF.1
  obtain ⟨C₀, _, hC₀⟩ := gl2ZDist_finiteOrder_bound hγ 0
  have hΛ₀_bd : IsSmoothPSBounded γ₁ γ₂ 0 C₀ Λ₀ := hC₀ Λ₀ (fun hF ↦ hΛ₀_apply hF)
  have hΛ₀_inv : ∀ {F : GL (Fin 2) ℝ → ℂ}, IsSmoothPrincipalSeries γ₁ γ₂ F → ∀ γ : GL (Fin 2) ℤ,
      Λ₀ (fun g ↦ F (g * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ)) = Λ₀ F :=
    fun hF γ ↦ by
    rw [hΛ₀_apply (isInPrincipalSeries_right_mul γ₁ γ₂ hF.1 _), hΛ₀_apply hF.1]
    exact gl2ZDist_right_mul γ₁ γ₂ hF.1 γ
  obtain ⟨A, B, hAB⟩ := uhpFourierCoeff_zero_euler hγ hΛ₀_add hΛ₀_smul hΛ₀_bd hΛ₀_inv
  obtain ⟨C_e, _, hC_e⟩ := gl2Eisenstein_uhpGL_asymptotic hγ
  set σ : ℝ := (γ₁ - γ₂).im
  set s : ℂ := sEisenstein γ₁ γ₂
  have hs_re : s.re = (1 + σ) / 2 := sEisenstein_re γ₁ γ₂
  have h1s_re : (1 - s).re = (1 - σ) / 2 := by simp [hs_re]; ring
  have hA1 : A = 1 := by
    suffices hle : ∀ {y : ℝ}, 1 ≤ y → ‖A - 1‖ ≤ (C_e + ‖B‖) * y ^ (-σ) by
      by_contra hne
      have hpos : 0 < ‖A - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hσ_pos : 0 < σ := lt_trans zero_lt_one hγ
      have htend : Tendsto (fun y : ℝ ↦ (C_e + ‖B‖) * y ^ (-σ)) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := C_e + ‖B‖)).mul
          (tendsto_rpow_neg_atTop hσ_pos)
      obtain ⟨Y, hY_lt, hY1⟩ := ((htend.eventually (gt_mem_nhds hpos)).and
        (eventually_ge_atTop (1 : ℝ))).exists
      linarith [hle hY1]
    intro y hy
    have hy0 : 0 < y := by linarith
    have heis_bd : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        ‖uhpPairFun Λ₀ γ₁ γ₂ x y - (y : ℂ) ^ s‖ ≤ C_e * y ^ ((1 - σ) / 2) := fun x _ ↦ by
      rw [uhpPairFun_def, hΛ₀_apply (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1,
        gl2ZDist_uhpSpherical_eq]
      exact hC_e hy
    have hcoeff_sub : uhpFourierCoeff Λ₀ γ₁ γ₂ 0 y - (y : ℂ) ^ s =
        fourierCoeffOn zero_lt_one (fun x ↦ uhpPairFun Λ₀ γ₁ γ₂ x y - (y : ℂ) ^ s) 0 := by
      have hv_int : IntervalIntegrable (fun x ↦ uhpPairFun Λ₀ γ₁ γ₂ x y) volume 0 1 :=
        (continuousOn_slice_x (uhpPairFun_continuousOn hΛ₀_add hΛ₀_smul hΛ₀_bd)
          hy0).intervalIntegrable
      have hsub := TauCeti.fourierCoeffOn_sub zero_lt_one hv_int
        (intervalIntegrable_const (c := (y : ℂ) ^ s)) 0
      have hc0 : fourierCoeffOn zero_lt_one (fun _ : ℝ ↦ (y : ℂ) ^ s) 0 = (y : ℂ) ^ s := by
        rw [fourierCoeffOn_zero_one_eq]
        simp only [neg_zero, fourier_zero, one_mul, intervalIntegral.integral_const, sub_zero,
          one_smul]
      rw [hsub, hc0, uhpFourierCoeff_def]
    have hnorm1 : ‖uhpFourierCoeff Λ₀ γ₁ γ₂ 0 y - (y : ℂ) ^ s‖ ≤ C_e * y ^ ((1 - σ) / 2) := by
      rw [hcoeff_sub]
      exact TauCeti.norm_fourierCoeffOn_le zero_lt_one heis_bd 0
    have hmul_eq : (A - 1) * (y : ℂ) ^ s =
        (uhpFourierCoeff Λ₀ γ₁ γ₂ 0 y - (y : ℂ) ^ s) - B * (y : ℂ) ^ (1 - s) := by
      rw [hAB hy0]; ring
    have hnorm_ys : ‖(y : ℂ) ^ s‖ = y ^ ((1 + σ) / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hs_re]
    have hnorm_y1s : ‖(y : ℂ) ^ (1 - s)‖ = y ^ ((1 - σ) / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, h1s_re]
    have hys_pos : 0 < y ^ ((1 + σ) / 2) := Real.rpow_pos_of_pos hy0 _
    have hprod_le : ‖A - 1‖ * y ^ ((1 + σ) / 2) ≤ (C_e + ‖B‖) * y ^ ((1 - σ) / 2) := by
      calc ‖A - 1‖ * y ^ ((1 + σ) / 2)
          = ‖(A - 1) * (y : ℂ) ^ s‖ := by rw [norm_mul, hnorm_ys]
        _ ≤ ‖uhpFourierCoeff Λ₀ γ₁ γ₂ 0 y - (y : ℂ) ^ s‖ + ‖B‖ * ‖(y : ℂ) ^ (1 - s)‖ := by
            rw [hmul_eq]; exact (norm_sub_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ C_e * y ^ ((1 - σ) / 2) + ‖B‖ * y ^ ((1 - σ) / 2) := by
            rw [hnorm_y1s]; gcongr
        _ = (C_e + ‖B‖) * y ^ ((1 - σ) / 2) := by ring
    calc ‖A - 1‖ = (‖A - 1‖ * y ^ ((1 + σ) / 2)) / y ^ ((1 + σ) / 2) := by
          field_simp [hys_pos.ne']
      _ ≤ ((C_e + ‖B‖) * y ^ ((1 - σ) / 2)) / y ^ ((1 + σ) / 2) := by gcongr
      _ = (C_e + ‖B‖) * y ^ (-σ) := by
          rw [mul_div_assoc, ← Real.rpow_sub hy0]
          congr 2; ring
  refine ⟨B, fun {y} hy ↦ ?_⟩
  have hfun_eq : (fun x ↦ gl2ZDist γ₁ γ₂ (uhpSpherical γ₁ γ₂ x y)
      (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1) =
      fun x ↦ uhpPairFun Λ₀ γ₁ γ₂ x y := by
    ext x
    rw [uhpPairFun_def, hΛ₀_apply (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ x y).1]
  rw [hfun_eq, ← uhpFourierCoeff_def Λ₀ γ₁ γ₂ 0 y]
  simpa [hA1] using hAB hy

theorem gl2ZDist_uhpSpherical_ne_zero {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im) :
    ∃ y > 0, gl2ZDist γ₁ γ₂ (uhpSpherical γ₁ γ₂ 0 y)
      (isSmoothPrincipalSeries_uhpSpherical γ₁ γ₂ 0 y).1 ≠ 0 := by
  obtain ⟨C, hC0, hC⟩ := gl2Eisenstein_uhpGL_asymptotic hγ
  set σ : ℝ := (γ₁ - γ₂).im
  set s : ℂ := sEisenstein γ₁ γ₂
  have hs_re : s.re = (1 + σ) / 2 := sEisenstein_re γ₁ γ₂
  have hσ_pos : 0 < σ := lt_trans zero_lt_one hγ
  obtain ⟨Y, hY1, hYC⟩ := (eventually_gt_atTop (1 : ℝ)).and
    ((tendsto_rpow_neg_atTop hσ_pos).eventually (gt_mem_nhds
      (by positivity : (0 : ℝ) < 1 / (2 * (C + 1))))) |>.exists
  have hY0 : 0 < Y := by linarith
  refine ⟨Y, hY0, ?_⟩
  rw [gl2ZDist_uhpSpherical_eq]
  intro h0
  have hbd := hC hY1.le (x := 0)
  rw [h0, zero_sub, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hY0, hs_re] at hbd
  have hdiv : Y ^ ((1 + σ) / 2) * Y ^ (-σ) = Y ^ ((1 - σ) / 2) := by
    rw [← Real.rpow_add hY0]; congr 1; ring
  have hY_pos1 : 0 < Y ^ ((1 + σ) / 2) := Real.rpow_pos_of_pos hY0 _
  have hCY : C * Y ^ (-σ) < 1 / 2 := by
    calc C * Y ^ (-σ) ≤ C * (1 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hYC.le hC0
      _ < (C + 1) * (1 / (2 * (C + 1))) :=
        mul_lt_mul_of_pos_right (lt_add_one C) (by positivity)
      _ = 1 / 2 := by field_simp
  have hlt : C * Y ^ ((1 - σ) / 2) < (1 / 2) * Y ^ ((1 + σ) / 2) := by
    rw [← hdiv]; nlinarith
  linarith

end HeckeBaxter
end Papers.arxiv_2507_09979
