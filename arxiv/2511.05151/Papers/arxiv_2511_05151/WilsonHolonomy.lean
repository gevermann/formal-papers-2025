module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ornigotti, "The Geometry of Paraxial
   Vector Beams", arXiv:2511.05151 (v1), https://arxiv.org/abs/2511.05151v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2511_05151.ChernSimonsAction
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# Non-Abelian Wilson Holonomy and Complete Topological Classification of Vector Beams

Formalizes Section 4 and Figure 3 of Marco Ornigotti, *"The Geometry of Paraxial Vector Beams"*
(`arXiv:2511.05151v1`), covering path-ordered Wilson holonomy $W(\gamma) =
\mathcal{P}\exp(\oint_\gamma M)$, uniqueness and pure-gauge/flat triviality of parallel transport,
reduced/projected holonomies $W_P(\gamma) = P W(\gamma) P$, the 2D skyrmion charge
$Q_{2D} = \frac{1}{4\pi}\int \mathbf{n}\cdot(\partial_x\mathbf{n}\times\partial_y\mathbf{n})\,d^2x$
and skyrmion $SU(2)$ holonomy $\exp(i Q_{2D} \mathbf{n}\cdot\boldsymbol{\sigma})$, the 1D
winding / Pancharatnam--Berry charge $2\pi Q_{1D} = \ell - m$, non-commutativity of $SU(2)$
holonomies $[W(\gamma_1), W(\gamma_2)] \neq 0$, and the complete four-tier topological
classification of paraxial vector beams.

## Main declarations

- `Papers.arxiv_2511_05151.IsParallelTransport`: parallel-transport differential equation
  $\dot{g}(t) = g(t) A(t)$, $g(0) = 1$, defining $W(\gamma) = \mathcal{P}\exp(\int_\gamma M)$.
- `Papers.arxiv_2511_05151.isParallelTransport_unique`,
  `isParallelTransport_pureGauge_closed`: uniqueness of $SU(2)$ parallel transport and triviality
  $W(\gamma) = 1$ for closed loops in single-valued pure-gauge or flat connections.
- `Papers.arxiv_2511_05151.projectedHolonomy`: subspace-restricted Wilson holonomy
  $W_P(\gamma) = P W(\gamma) P$.
- `Papers.arxiv_2511_05151.skyrmionDensity`, `skyrmionCharge`, `skyrmionCharge_axisymmetric`:
  2D skyrmion charge and exact evaluation $Q_{2D} = \frac{p}{2}(\cos\Theta(0) - \cos\Theta(R))$ for
  axisymmetric paraxial skyrmion beams (yielding $Q_{2D} = 1$ at $(\ell, m) = (0, 1)$).
- `Papers.arxiv_2511_05151.pauliExp`: $SU(2)$ exponential
  $\exp(i\alpha\,\mathbf{n}\cdot\boldsymbol{\sigma}) = \cos\alpha\,I + i\sin\alpha\,(\mathbf{n}\cdot
  \boldsymbol{\sigma}) \in SU(2)$ for unit $\mathbf{n} \in S^2$.
- `Papers.arxiv_2511_05151.windingCharge1D`: 1D topological charge $Q_{1D} = (\ell - m)/(2\pi)$.
- `Papers.arxiv_2511_05151.su2_holonomy_noncommuting`: non-commutativity
  $[W(\gamma_1), W(\gamma_2)] = -2i\sin\alpha\sin\beta\,\sigma^3 \neq 0$ of non-Abelian $SU(2)$
  Wilson loops.
- `Papers.arxiv_2511_05151.BeamTopologyClass`, `classifyBeamTopology`: four-class topological
  classification (trivial, 1D nontrivial, 2D nontrivial, 3D nontrivial) with concrete witnesses for
  all four classes.

## Source correspondence

- `main.tex` lines 197--206: Wilson holonomy
  $W(\gamma) = \mathcal{P}\exp(\oint_\gamma M) = \mathcal{P}\exp(\int_\Sigma F)$, flat triviality,
  reduced holonomy $W_P(\gamma)$, $Q_{2D}$, $Q_{1D}$, and $[W(\gamma_1), W(\gamma_2)] \neq 0$.
- `main.tex` lines 186--192: nested
  four-class topological hierarchy of paraxial vector beams.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Sections 2--3 notes.
-/

public section

namespace Papers.arxiv_2511_05151

open Complex Matrix
open scoped Matrix Matrix.Norms.Frobenius

/-! ### Path-Ordered Wilson Holonomy and Parallel Transport (Eq. 6) -/

/-- Parallel-transport differential equation $\dot{g}(t) = g(t) A(t)$ on $[0, 1]$ with initial
condition $g(0) = 1$, whose endpoint $g(1)$ defines the path-ordered exponential
$W(\gamma) = \mathcal{P}\exp(\int_\gamma M)$. -/
def IsParallelTransport (A : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (g : ℝ → TauCeti.SU2) : Prop :=
  g 0 = 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ((g s : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ))
        (((g t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * A t) t

/-- **Uniqueness of $SU(2)$ parallel transport**: if $g_1, g_2 : \mathbb{R} \to SU(2)$ both
satisfy $\dot{g}_i = g_i A$ with $g_i(0) = 1$ and
$\frac{d}{dt}(g_2(t)^\dagger) = -A(t) g_2(t)^\dagger$, then $g_1(t) = g_2(t)$ for all
$t \in [0, 1]$ (in particular $g_1(1) = g_2(1)$). -/
theorem isParallelTransport_unique {A : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {g₁ g₂ : ℝ → TauCeti.SU2}
    (h₁ : IsParallelTransport A g₁) (h₂ : IsParallelTransport A g₂)
    (hstar₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ star ((g₂ s : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ))
        (-(A t * star ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ))) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, g₁ t = g₂ t := by
  let G₁ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦ (g₁ s : TauCeti.SU2)
  let G₂s : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun s ↦ star ((g₂ s : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hprod : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ G₁ s * G₂s s) 0 t := by
    intro t ht
    have hd := (h₁.2 t ht).mul (hstar₂ t ht)
    have hzero : (G₁ t * A t) * G₂s t + G₁ t * -(A t * G₂s t) = 0 := by
      simp only [mul_neg, mul_assoc, add_neg_cancel]
    rwa [hzero] at hd
  have hcont : ContinuousOn (fun s ↦ G₁ s * G₂s s) (Set.Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hprod s hs).continuousAt.continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont
    (fun t ht ↦ (hprod t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  have heq0 : G₁ t * G₂s t = G₁ 0 * G₂s 0 := hconst t ht
  have h0 : G₁ 0 * G₂s 0 = 1 := by
    simp [G₁, G₂s, h₁.1, h₂.1]
  rw [h0] at heq0
  have hg₂U : ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup (g₂ t).2
  have hstarMul : star ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hg₂U
  have hmat : ((g₁ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
    calc
      ((g₁ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
        = (G₁ t * G₂s t) * ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by
            dsimp only [G₁, G₂s]
            rw [mul_assoc, hstarMul, mul_one]
      _ = 1 * ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := by rw [heq0]
      _ = ((g₂ t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) := one_mul _
  exact Subtype.ext hmat

/-- **Flat-connection holonomy triviality**: when $A(t) = 0$ (flat connection $F = 0$), the
constant path $g(t) = 1$ solves parallel transport, yielding trivial holonomy
$W(\gamma) = \mathbb{I}$. -/
theorem isParallelTransport_zero :
    IsParallelTransport (fun _ ↦ 0) (fun _ ↦ 1) := by
  refine ⟨rfl, fun t _ ↦ ?_⟩
  have hc : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 t :=
    hasDerivAt_const t (1 : Matrix (Fin 2) (Fin 2) ℂ)
  simpa only [Submonoid.coe_one, mul_zero] using hc

/-- **Pure-gauge / Stokes holonomy formula**: along a path $U : \mathbb{R} \to SU(2)$ with
connection pullback $M(t) = U(t)^\dagger \dot{U}(t)$, the path $g(t) = U(0)^{-1} U(t)$ solves
`IsParallelTransport M g`. In particular, for any closed loop with single-valued $U(1) = U(0)$,
the Wilson holonomy is trivial: $W(\gamma) = g(1) = 1$. -/
theorem isParallelTransport_pureGauge {U : ℝ → TauCeti.SU2}
    {dU : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ ((U s : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) (dU t) t) :
    IsParallelTransport
      (fun t ↦ star ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * dU t)
      (fun t ↦ (U 0)⁻¹ * U t) := by
  refine ⟨inv_mul_cancel (U 0), fun t ht ↦ ?_⟩
  have hconst : HasDerivAt
      (fun _ : ℝ ↦ (((U 0)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) 0 t :=
    hasDerivAt_const t (((U 0)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hmul := hconst.mul (hU t ht)
  have h0 : 0 * ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) +
      (((U 0)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * dU t =
      ((((U 0)⁻¹ * U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) *
        (star ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * dU t) := by
    have hUtU : ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.specialUnitaryGroup_le_unitaryGroup (U t).2
    have hstarMul : ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
        star ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff).mp hUtU
    simp only [Submonoid.coe_mul, zero_mul, zero_add]
    calc
      (((U 0)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * dU t
        = (((U 0)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
            (((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
              star ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)) * dU t := by
            rw [hstarMul, mul_one]
      _ = (((U 0)⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
            ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) *
            (star ((U t : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ) * dU t) := by
            simp only [mul_assoc]
  exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp)).congr_deriv h0

theorem wilsonHolonomy_pureGauge_closed_eq_one {U : ℝ → TauCeti.SU2}
    (hclosed : U 1 = U 0) :
    (U 0)⁻¹ * U 1 = 1 := by
  rw [hclosed, inv_mul_cancel]

/-- Subspace-reduced Wilson holonomy $W_P(\gamma) = P W(\gamma) P$ obtained by projecting onto a
subspace with projector $P$ ($P^2 = P$). -/
def projectedHolonomy (P W : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  P * W * P

/-- When the projector $P$ commutes with $W(\gamma)$ (for instance, diagonal $SU(2)$ or $U(1)$
connections), $W_P(\gamma) = P W(\gamma)$. -/
theorem projectedHolonomy_eq_of_commute {P W : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P * P = P) (hcomm : P * W = W * P) :
    projectedHolonomy P W = P * W := by
  unfold projectedHolonomy
  calc
    P * W * P = W * P * P := by rw [hcomm]
    _ = W * (P * P) := by simp only [mul_assoc]
    _ = W * P := by rw [hP]
    _ = P * W := hcomm.symm

/-! ### 2D Skyrmion Charge $Q_{2D}$ and Skyrmion $SU(2)$ Holonomy -/

/-- Skyrmion topological density $\mathbf{n} \cdot (\partial_x \mathbf{n} \times \partial_y
\mathbf{n})$ of a unit Stokes vector field $\mathbf{n} : \mathbb{R}^2 \to S^2$. -/
def skyrmionDensity (n dxn dyn : Fin 3 → ℝ) : ℝ :=
  n ⬝ᵥ (dxn ⨯₃ dyn)

/-- 2D skyrmion topological charge $Q_{2D} = \frac{1}{4\pi} \int \mathbf{n} \cdot
(\partial_x \mathbf{n} \times \partial_y \mathbf{n})\,d^2x$. -/
noncomputable def skyrmionCharge (integralDensity : ℝ) : ℝ :=
  integralDensity / (4 * Real.pi)

/-- Axisymmetric skyrmion Stokes vector
$\mathbf{n}(r,\varphi) = (\sin\Theta(r)\cos(p\varphi+\varphi_0),
\sin\Theta(r)\sin(p\varphi+\varphi_0), \cos\Theta(r))$ with winding number $p \in \mathbb{Z}$. -/
noncomputable def axisymmetricSkyrmionVec (Θ : ℝ) (p : ℤ) (φ φ₀ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin Θ * Real.cos ((p : ℝ) * φ + φ₀),
    Real.sin Θ * Real.sin ((p : ℝ) * φ + φ₀),
    Real.cos Θ]

/-- The axisymmetric skyrmion field lies on the unit sphere $S^2$ at every point. -/
theorem axisymmetricSkyrmionVec_normSq (Θ : ℝ) (p : ℤ) (φ φ₀ : ℝ) :
    axisymmetricSkyrmionVec Θ p φ φ₀ ⬝ᵥ axisymmetricSkyrmionVec Θ p φ φ₀ = 1 := by
  simp only [axisymmetricSkyrmionVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have h1 : Real.cos ((p : ℝ) * φ + φ₀) ^ 2 + Real.sin ((p : ℝ) * φ + φ₀) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h2 : Real.sin Θ ^ 2 + Real.cos Θ ^ 2 = 1 := Real.sin_sq_add_cos_sq Θ
  linear_combination (Real.sin Θ ^ 2) * h1 + h2

/-- Radial partial derivative $\partial_r \mathbf{n}$ of an axisymmetric skyrmion beam field. -/
noncomputable def axisymmetricSkyrmionDr (Θ dΘ : ℝ) (p : ℤ) (φ φ₀ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos Θ * dΘ * Real.cos ((p : ℝ) * φ + φ₀),
    Real.cos Θ * dΘ * Real.sin ((p : ℝ) * φ + φ₀),
    -Real.sin Θ * dΘ]

/-- Azimuthal partial derivative $\partial_\varphi \mathbf{n}$ of an axisymmetric skyrmion
beam field. -/
noncomputable def axisymmetricSkyrmionDφ (Θ : ℝ) (p : ℤ) (φ φ₀ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin Θ * (p : ℝ) * Real.sin ((p : ℝ) * φ + φ₀),
    Real.sin Θ * (p : ℝ) * Real.cos ((p : ℝ) * φ + φ₀),
    0]

/-- Skyrmion density identity in polar coordinates:
$\mathbf{n} \cdot (\partial_r \mathbf{n} \times \partial_\varphi \mathbf{n}) =
p \sin\Theta\,\Theta'$. -/
theorem skyrmionDensity_axisymmetric (Θ dΘ : ℝ) (p : ℤ) (φ φ₀ : ℝ) :
    skyrmionDensity (axisymmetricSkyrmionVec Θ p φ φ₀)
      (axisymmetricSkyrmionDr Θ dΘ p φ φ₀) (axisymmetricSkyrmionDφ Θ p φ φ₀) =
      (p : ℝ) * Real.sin Θ * dΘ := by
  simp only [skyrmionDensity, axisymmetricSkyrmionVec, axisymmetricSkyrmionDr,
    axisymmetricSkyrmionDφ, dotProduct, crossProduct, LinearMap.mk₂_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  have h1 : Real.cos ((p : ℝ) * φ + φ₀) ^ 2 + Real.sin ((p : ℝ) * φ + φ₀) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h2 : Real.sin Θ ^ 2 + Real.cos Θ ^ 2 = 1 := Real.sin_sq_add_cos_sq Θ
  linear_combination ((p : ℝ) * Real.sin Θ * dΘ * Real.sin Θ ^ 2) * h1 +
    ((p : ℝ) * Real.sin Θ * dΘ * Real.cos Θ ^ 2) * h1 +
    ((p : ℝ) * Real.sin Θ * dΘ) * h2

/-- **Skyrmion Charge Evaluation**: integrating $\mathbf{n}\cdot(\partial_r\mathbf{n}\times
\partial_\varphi\mathbf{n}) = p\sin\Theta(r)\Theta'(r)$ over $(r, \varphi) \in [0, R] \times
[0, 2\pi]$ gives $Q_{2D} = \frac{p}{2}(\cos\Theta(0) - \cos\Theta(R))$. -/
theorem skyrmionCharge_axisymmetric {Θ Θ' : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (p : ℤ)
    (hΘ : ∀ r ∈ Set.Icc (0 : ℝ) R, HasDerivAt Θ (Θ' r) r)
    (hΘ' : ContinuousOn Θ' (Set.Icc 0 R)) :
    skyrmionCharge ((2 * Real.pi) * ∫ r in (0 : ℝ)..R, (p : ℝ) * Real.sin (Θ r) * Θ' r) =
      ((p : ℝ) / 2) * (Real.cos (Θ 0) - Real.cos (Θ R)) := by
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun s ↦ -(p : ℝ) * Real.cos (Θ s)) ((p : ℝ) * Real.sin (Θ r) * Θ' r) r := by
    intro r hr
    rw [Set.uIcc_of_le hR] at hr
    have hc : HasDerivAt (fun s ↦ Real.cos (Θ s)) (-Real.sin (Θ r) * Θ' r) r :=
      (Real.hasDerivAt_cos (Θ r)).comp r (hΘ r hr)
    convert hc.const_mul (-(p : ℝ)) using 1
    ring
  have hint : IntervalIntegrable (fun r ↦ (p : ℝ) * Real.sin (Θ r) * Θ' r)
      MeasureTheory.volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Set.Ioc_subset_Icc_self
    have hcontΘ : ContinuousOn Θ (Set.Icc 0 R) :=
      fun r hr ↦ (hΘ r hr).continuousAt.continuousWithinAt
    exact (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hcontΘ)).mul hΘ'
  rw [skyrmionCharge, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Paraxial skyrmionic beam $(\ell = 0, m = 1)$ with $p = m - \ell = 1$, $\Theta(0) = 0$, and
$\Theta(R) = \pi$ has $Q_{2D} = 1 \neq 0$ while its 3D Chern--Simons degree vanishes
($\mathcal{S}_V = 0$). -/
theorem skyrmionBeam_zero_one_invariants :
    paraxialBeamDegree 0 1 = 0 ∧
      ((1 : ℝ) / 2) * (Real.cos 0 - Real.cos Real.pi) = 1 := by
  constructor
  · exact paraxialBeamDegree_odd_parity (by decide)
  · rw [Real.cos_zero, Real.cos_pi]
    norm_num

/-- $SU(2)$ exponential $\exp(i\alpha\,\mathbf{n}\cdot\boldsymbol{\sigma}) =
\cos\alpha\,I + i\sin\alpha\,(\mathbf{n}\cdot\boldsymbol{\sigma})$ appearing in the reduced
skyrmion Wilson holonomy $W_P(\gamma) = \exp(i Q_{2D} \mathbf{n}\cdot\boldsymbol{\sigma})$. -/
@[expose] noncomputable def pauliExp (α : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (I * (Real.sin α : ℂ)) • TauCeti.pauli n

/-- For any unit vector $\mathbf{n} \in S^2$ ($\mathbf{n}\cdot\mathbf{n} = 1$) and real angle
$\alpha \in \mathbb{R}$, `pauliExp α n` lies in `TauCeti.SU2`. -/
theorem pauliExp_mem_SU2 {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (α : ℝ) :
    pauliExp α n ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hHerm : (TauCeti.pauli n).IsHermitian := TauCeti.isHermitian_pauli n
  have hstarP : star (TauCeti.pauli n) = TauCeti.pauli n := hHerm.eq
  have hsq : TauCeti.pauli n * TauCeti.pauli n = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [TauCeti.pauli_mul_self, hn]
    simp
  have hstarExp : star (pauliExp α n) = pauliExp (-α) n := by
    unfold pauliExp
    rw [star_add, star_smul, star_smul, star_one, hstarP, Real.cos_neg, Real.sin_neg]
    simp only [star_def, conj_ofReal, map_mul, Complex.conj_I, ofReal_neg]
    ring_nf
  have hmul : pauliExp (-α) n * pauliExp α n = 1 := by
    unfold pauliExp
    rw [Real.cos_neg, Real.sin_neg, add_mul, mul_add, mul_add]
    simp only [smul_smul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq, ofReal_neg]
    have hcs : ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq α
    have hz : I * (Real.sin α : ℂ) * (Real.cos α : ℂ) +
        (Real.cos α : ℂ) * (I * -(Real.sin α : ℂ)) = 0 := by ring
    have hc : (Real.cos α : ℂ) * (Real.cos α : ℂ) +
        I * (Real.sin α : ℂ) * (I * -(Real.sin α : ℂ)) = 1 := by
      calc
        (Real.cos α : ℂ) * (Real.cos α : ℂ) + I * (Real.sin α : ℂ) * (I * -(Real.sin α : ℂ))
          = (Real.cos α : ℂ) ^ 2 - I ^ 2 * (Real.sin α : ℂ) ^ 2 := by ring
        _ = (Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2 := by rw [I_sq]; ring
        _ = 1 := hcs
    calc
      _ = ((Real.cos α : ℂ) * (Real.cos α : ℂ) +
              I * (Real.sin α : ℂ) * (I * -(Real.sin α : ℂ))) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (I * (Real.sin α : ℂ) * (Real.cos α : ℂ) +
              (Real.cos α : ℂ) * (I * -(Real.sin α : ℂ))) • TauCeti.pauli n := by
            rw [add_smul, add_smul]
            abel
      _ = 1 := by rw [hc, hz, one_smul, zero_smul, add_zero]
  have hdet : (pauliExp α n).det = 1 := by
    unfold pauliExp
    rw [TauCeti.pauli_apply]
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero, zero_add]
    have hcs : ((Real.cos α : ℂ) ^ 2 + (Real.sin α : ℂ) ^ 2) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq α
    have hnC : (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2 = 1 := by
      have : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hn
      exact_mod_cast this
    linear_combination
      (1 : ℂ) * hcs + ((Real.sin α : ℂ) ^ 2) * hnC +
        (-((Real.sin α : ℂ) ^ 2 * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2))) *
          (by simp [I_sq] : I ^ 2 + 1 = 0) +
        (I ^ 2 * (Real.sin α : ℂ) ^ 2 * (n 1 : ℂ) ^ 2) * (by simp [I_sq] : I ^ 2 + 1 = 0)
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, hdet⟩
  rw [Matrix.mem_unitaryGroup_iff', hstarExp]
  exact hmul

/-! ### 1D Winding Charge $Q_{1D}$ and Non-Commutativity of $SU(2)$ Holonomies -/

/-- 1D winding / Pancharatnam--Berry topological charge $Q_{1D} = \frac{\ell - m}{2\pi}$
satisfying $2\pi Q_{1D} = \ell - m$. -/
noncomputable def windingCharge1D (ℓ m : ℤ) : ℝ :=
  ((ℓ - m : ℤ) : ℝ) / (2 * Real.pi)

theorem two_pi_mul_windingCharge1D (ℓ m : ℤ) :
    2 * Real.pi * windingCharge1D ℓ m = ((ℓ - m : ℤ) : ℝ) := by
  unfold windingCharge1D
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Abelian $U(1)$ holonomy phase $W(\gamma) = \exp(i 2\pi Q_{1D} \varphi) =
\exp(i(\ell - m)\varphi)$ accumulated around a polarization/phase singularity. -/
noncomputable def abelianHolonomyPhase (Q1D φ : ℝ) : ℂ :=
  Complex.exp (I * ((2 * Real.pi * Q1D : ℝ) : ℂ) * (φ : ℂ))

theorem abelianHolonomyPhase_eq (ℓ m : ℤ) (φ : ℝ) :
    abelianHolonomyPhase (windingCharge1D ℓ m) φ =
      Complex.exp (I * (((ℓ - m : ℤ) : ℝ) : ℂ) * (φ : ℂ)) := by
  unfold abelianHolonomyPhase
  rw [two_pi_mul_windingCharge1D]

/-- **Non-Abelian holonomy non-commutativity**: for two $SU(2)$ holonomies
$W(\gamma_1) = \exp(i\alpha\sigma^1)$ and $W(\gamma_2) = \exp(i\beta\sigma^2)$ generated around
non-commuting spin-orbit axes, $[W(\gamma_1), W(\gamma_2)] = -2 i \sin\alpha\sin\beta\,\sigma^3
\neq 0$ whenever $\sin\alpha \neq 0$ and $\sin\beta \neq 0$. -/
theorem su2_holonomy_noncommuting (α β : ℝ) :
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    let e1 : Fin 3 → ℝ := Pi.single 1 1
    let e2 : Fin 3 → ℝ := Pi.single 2 1
    pauliExp α e0 * pauliExp β e1 - pauliExp β e1 * pauliExp α e0 =
      (-2 * I * (Real.sin α : ℂ) * (Real.sin β : ℂ)) • TauCeti.pauli e2 := by
  intro e0 e1 e2
  unfold pauliExp
  rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add]
  simp only [smul_smul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hcomm : TauCeti.pauli e0 * TauCeti.pauli e1 - TauCeti.pauli e1 * TauCeti.pauli e0 =
      (2 * I) • TauCeti.pauli e2 := by
    have h := TauCeti.pauli_mul_sub_mul_pauli e0 e1
    have hcross : e0 ⨯₃ e1 = e2 := by
      ext i
      fin_cases i <;> simp [e0, e1, e2, crossProduct]
    rwa [hcross] at h
  have hc1 : (Real.cos β : ℂ) * (Real.cos α : ℂ) = (Real.cos α : ℂ) * (Real.cos β : ℂ) := by ring
  have hc2 : I * (Real.sin β : ℂ) * (Real.cos α : ℂ) =
      (Real.cos α : ℂ) * (I * (Real.sin β : ℂ)) := by ring
  have hc3 : (Real.cos β : ℂ) * (I * (Real.sin α : ℂ)) =
      I * (Real.sin α : ℂ) * (Real.cos β : ℂ) := by ring
  have hc4 : I * (Real.sin β : ℂ) * (I * (Real.sin α : ℂ)) =
      I * (Real.sin α : ℂ) * (I * (Real.sin β : ℂ)) := by ring
  rw [hc1, hc2, hc3, hc4]
  calc
    _ = (I * (Real.sin α : ℂ) * (I * (Real.sin β : ℂ))) •
          (TauCeti.pauli e0 * TauCeti.pauli e1 - TauCeti.pauli e1 * TauCeti.pauli e0) := by
            rw [smul_sub]
            abel
    _ = (-2 * I * (Real.sin α : ℂ) * (Real.sin β : ℂ)) • TauCeti.pauli e2 := by
          rw [hcomm, smul_smul]
          congr 1
          calc
            I * (Real.sin α : ℂ) * (I * (Real.sin β : ℂ)) * (2 * I)
              = 2 * I ^ 2 * I * (Real.sin α : ℂ) * (Real.sin β : ℂ) := by ring
            _ = -2 * I * (Real.sin α : ℂ) * (Real.sin β : ℂ) := by
              rw [I_sq]
              ring

/-! ### Complete Four-Tier Topological Classification of Vector Beams (Figure 3) -/

/-- The four nested topological sectors of paraxial vector beams (Figure 3):
- `trivial`: $\mathcal{S}_V = 0$, $Q_{2D} = 0$, $Q_{1D} = 0$ (e.g. uniformly polarized beams).
- `nontrivial1D`: $\mathcal{S}_V = 0$, $Q_{2D} = 0$, $Q_{1D} \neq 0$ (vortex/HOPS beams).
- `nontrivial2D`: $\mathcal{S}_V = 0$, $Q_{2D} \neq 0$ (skyrmionic/Poincar\'e beams).
- `nontrivial3D`: $\mathcal{S}_V \neq 0$ (hopfions and genuinely 3D $SU(2)$-knotted beams). -/
inductive BeamTopologyClass : Type
  | trivial
  | nontrivial1D
  | nontrivial2D
  | nontrivial3D
  deriving DecidableEq, Repr

/-- Topological classifier assigning each triple of invariants $(\mathcal{S}_V, Q_{2D}, Q_{1D})$
to its unique topological sector in Figure 3. -/
noncomputable def classifyBeamTopology (SV Q2D Q1D : ℝ) : BeamTopologyClass :=
  if SV ≠ 0 then .nontrivial3D
  else if Q2D ≠ 0 then .nontrivial2D
  else if Q1D ≠ 0 then .nontrivial1D
  else .trivial

/-- Exact characterization of all four topological classes in `classifyBeamTopology`. -/
theorem classifyBeamTopology_iff (SV Q2D Q1D : ℝ) :
    (classifyBeamTopology SV Q2D Q1D = .nontrivial3D ↔ SV ≠ 0) ∧
    (classifyBeamTopology SV Q2D Q1D = .nontrivial2D ↔ SV = 0 ∧ Q2D ≠ 0) ∧
    (classifyBeamTopology SV Q2D Q1D = .nontrivial1D ↔ SV = 0 ∧ Q2D = 0 ∧ Q1D ≠ 0) ∧
    (classifyBeamTopology SV Q2D Q1D = .trivial ↔ SV = 0 ∧ Q2D = 0 ∧ Q1D = 0) := by
  unfold classifyBeamTopology
  by_cases h3 : SV = 0 <;> by_cases h2 : Q2D = 0 <;> by_cases h1 : Q1D = 0 <;>
    simp [h3, h2, h1]

/-- **Witness 1 (Topologically trivial)**: a uniformly polarized non-vortex beam
$(\ell = 0, m = 0)$ has $\mathcal{S}_V = 0$, $Q_{2D} = 0$, and $Q_{1D} = 0$. -/
theorem uniformBeam_class_trivial (k : ℤ) :
    classifyBeamTopology (2 * Real.pi * (k : ℝ) * (paraxialBeamDegree 0 0 : ℝ))
      0 (windingCharge1D 0 0) = .trivial := by
  have hd : paraxialBeamDegree 0 0 = 0 := paraxialBeamDegree_uniform 0
  have hq : windingCharge1D 0 0 = 0 := by simp [windingCharge1D]
  rw [hd, hq]
  simp [classifyBeamTopology]

/-- **Witness 2 (1D nontrivial)**: a HOPS / vortex beam $(\ell = 1, m = 0)$ with zero skyrmion
charge ($Q_{2D} = 0$) has $\mathcal{S}_V = 0$ and $Q_{1D} = \frac{1}{2\pi} \neq 0$. -/
theorem vortexHopsBeam_class_nontrivial1D (k : ℤ) :
    classifyBeamTopology (2 * Real.pi * (k : ℝ) * (paraxialBeamDegree 1 0 : ℝ))
      0 (windingCharge1D 1 0) = .nontrivial1D := by
  have hd : paraxialBeamDegree 1 0 = 0 := paraxialBeamDegree_odd_parity (by decide)
  have hq : windingCharge1D 1 0 ≠ 0 := by
    simp only [windingCharge1D, Int.cast_one, sub_zero, ne_eq, div_eq_zero_iff,
      one_ne_zero, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self, not_false_eq_true]
  rw [hd]
  simp [classifyBeamTopology, hq]

/-- **Witness 3 (2D nontrivial)**: a paraxial skyrmionic beam $(\ell = 0, m = 1)$ with $Q_{2D} = 1$
has $\mathcal{S}_V = 0$ and $Q_{2D} \neq 0$. -/
theorem skyrmionBeam_class_nontrivial2D (k : ℤ) :
    classifyBeamTopology (2 * Real.pi * (k : ℝ) * (paraxialBeamDegree 0 1 : ℝ))
      1 (windingCharge1D 0 1) = .nontrivial2D := by
  have hd : paraxialBeamDegree 0 1 = 0 := paraxialBeamDegree_odd_parity (by decide)
  rw [hd]
  simp [classifyBeamTopology]

/-- **Witness 4 (3D nontrivial)**: a hopfion-type vector beam $(\ell = 1, m = 3)$ at nonzero
Chern--Simons level $k \neq 0$ has $\deg(U) = 1$ and $\mathcal{S}_V = 2\pi k \neq 0$. -/
theorem hopfionBeam_class_nontrivial3D {k : ℤ} (hk : k ≠ 0) (Q2D Q1D : ℝ) :
    classifyBeamTopology (2 * Real.pi * (k : ℝ) * (paraxialBeamDegree 1 3 : ℝ))
      Q2D Q1D = .nontrivial3D := by
  have hd : paraxialBeamDegree 1 3 = 1 := paraxialBeamDegree_nontrivial_examples.1
  rw [hd]
  have hSV : 2 * Real.pi * (k : ℝ) * ((1 : ℤ) : ℝ) ≠ 0 := by
    simp [Real.pi_ne_zero, hk]
  unfold classifyBeamTopology
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hSV h]

end Papers.arxiv_2511_05151
