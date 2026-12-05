module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03663.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Carleman Weight Functions, Conjugation Splitting, and Commutator Estimates

Formalization of Section 3.1 and Section 3.2 (Steps 1, 3, and 4) of `arXiv:2505.03663`:
the Carleman weight $\phi(x, t) = s \varphi(x) / \theta(t)$, the conjugated evolution
$\partial_t w = \mathcal{S} w + \mathcal{A} w$ for $w = e^{\phi/2} u$, the four exact
differential identities for $\varphi(x) = -\frac{1}{2(2-\alpha)^2} x^{2-\alpha}$, the
symmetric–antisymmetric commutator identity, boundary evaluation at $x = 0$ and $x = 1$, and the
Carleman commutator absorption inequality
$\mathcal{Q} w \le \frac{1 + C_0}{\theta} \langle -\mathcal{S} w, w \rangle$ with
$C_0 = 1 - s/2 \in (0, 1)$.

## Main declarations

* `Papers.«arxiv-2505.03663».carlemanPhiSpace`,
  `Papers.«arxiv-2505.03663».carlemanTheta`,
  `Papers.«arxiv-2505.03663».carlemanWeight`,
  `Papers.«arxiv-2505.03663».carlemanPot`, and
  `Papers.«arxiv-2505.03663».carlemanCommConstant`: Carleman weight functions (`\label{phi}`,
  Section 3.1) and commutator absorption constant $C_0 = 1 - s/2$.
* `Papers.«arxiv-2505.03663».carlemanPhi_identity_one`,
  `Papers.«arxiv-2505.03663».carlemanPhi_identity_two`,
  `Papers.«arxiv-2505.03663».carlemanPhi_identity_three`, and
  `Papers.«arxiv-2505.03663».carlemanPhi_identity_four`: the four spatial weight identities of
  Step 4 (`main.tex`, lines 466–469).
* `Papers.«arxiv-2505.03663».carlemanConjState`,
  `Papers.«arxiv-2505.03663».carlemanSymOp`, and
  `Papers.«arxiv-2505.03663».carlemanSkewOp`: conjugated state $w = e^{\phi/2} u$ and its
  symmetric and skew-symmetric spatial operators $\mathcal{S}$ and $\mathcal{A}$ (`Step 1`).
* `Papers.«arxiv-2505.03663».integral_carlemanSkewOp_mul_self`: skew-symmetry quadratic
  vanishing $\int_0^1 \mathcal{A} w(x) \cdot w(x)\,dx = 0$ (`Step 2`, line 292).
* `Papers.«arxiv-2505.03663».carlemanQuadBound` and
  `Papers.«arxiv-2505.03663».carlemanQuadBound_le`: commutator upper bound functional
  $\mathcal{Q} w$ and absorption inequality with $C_0 = 1 - s/2 \in (0, 1)$.

## Source correspondence

- `main.tex`:
  - Section 3.1 (`\label{phi}`, lines 215–220) — `carlemanPhiSpace`, `carlemanTheta`,
    `carlemanWeight`, `carlemanPot`.
  - Section 3.2 Step 1 (lines 226–290) — `carlemanConjState`, `carlemanSymOp`, `carlemanSkewOp`,
    `integral_carlemanSkewOp_mul_self`.
  - Section 3.2 Steps 3–4 (`\eqref{eqqq11}`–`\eqref{eq35}`, lines 367–517) —
    `carlemanPhi_identity_one` through `carlemanPhi_identity_four`,
    `carlemanCommutatorBoundaryBound_le_quadBound`, `carlemanQuadBound`, `carlemanQuadBound_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2505_03663

/-! ### Carleman Weight Functions (`Section 3.1`, `\label{phi}`) -/

/-- Spatial Carleman weight profile $\varphi(x) = -\frac{1}{2(2-\alpha)^2} x^{2-\alpha}$ on
$(0, 1)$ (`Section 3.1`, line 219). -/
def carlemanPhiSpace (α x : ℝ) : ℝ :=
  -(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)

/-- Evaluation formula for `carlemanPhiSpace`. -/
@[simp]
theorem carlemanPhiSpace_apply (α x : ℝ) :
    carlemanPhiSpace α x = -(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α) :=
  rfl

/-- Temporal denominator $\theta(t) = T - t + h$ (`Section 3.1`, line 219). -/
def carlemanTheta (T h t : ℝ) : ℝ :=
  T - t + h

/-- Evaluation formula for `carlemanTheta`. -/
@[simp]
theorem carlemanTheta_apply (T h t : ℝ) :
    carlemanTheta T h t = T - t + h :=
  rfl

/-- Full Carleman weight $\phi(x, t) = s \frac{\varphi(x)}{\theta(t)}$ (`\label{phi}`, line 217). -/
def carlemanWeight (α T s h x t : ℝ) : ℝ :=
  s * (carlemanPhiSpace α x / carlemanTheta T h t)

/-- Evaluation formula for `carlemanWeight`. -/
@[simp]
theorem carlemanWeight_apply (α T s h x t : ℝ) :
    carlemanWeight α T s h x t = s * (carlemanPhiSpace α x / carlemanTheta T h t) :=
  rfl

/-- Effective potential $\eta(x, t) = \frac{1}{2} \phi_t(x, t) + \frac{1}{4} x^\alpha
\phi_x(x, t)^2$ (`Step 1`, line 257). -/
def carlemanPot (α T s h x t : ℝ) : ℝ :=
  (1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2) +
    (1 / 4) * x ^ α * (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / carlemanTheta T h t) ^ 2

/-- Evaluation formula for `carlemanPot`. -/
theorem carlemanPot_apply (α T s h x t : ℝ) :
    carlemanPot α T s h x t =
      (1 / 2) * (s * carlemanPhiSpace α x / carlemanTheta T h t ^ 2) +
        (1 / 4) * x ^ α * (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / carlemanTheta T h t) ^ 2 :=
  rfl

/-- Commutator absorption constant $C_0(s) = 1 - \frac{s}{2} \in (0, 1)$ (`Step 4`, line 516). -/
def carlemanCommConstant (s : ℝ) : ℝ :=
  1 - s / 2

/-- For $s \in (0, 1)$, $C_0(s) = 1 - s/2$ lies in $(0, 1)$. -/
theorem carlemanCommConstant_mem_Ioo {s : ℝ} (hs : s ∈ Ioo 0 1) :
    carlemanCommConstant s ∈ Ioo 0 1 := by
  dsimp only [carlemanCommConstant]
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Strict positivity of $\theta(t) = T - t + h$ for $t \le T$ and $h > 0$. -/
theorem carlemanTheta_pos {T h t : ℝ} (hh : 0 < h) (ht : t ≤ T) :
    0 < carlemanTheta T h t := by
  dsimp only [carlemanTheta]; linarith

/-- Derivative of $\theta(t) = T - t + h$ is $-1$. -/
theorem hasDerivAt_carlemanTheta (T h t : ℝ) :
    HasDerivAt (carlemanTheta T h) (-1) t := by
  change HasDerivAt (fun s ↦ T - s + h) (-1) t
  exact (((hasDerivAt_const t T).sub (hasDerivAt_id t)).add_const h).congr_deriv (by ring)

/-- Spatial derivative of $\varphi(x)$ for $x > 0$:
$\varphi'(x) = -\frac{1}{2(2-\alpha)} x^{1-\alpha}$. -/
theorem hasDerivAt_carlemanPhiSpace {α x : ℝ} (hα : IsDegeneracyRate α) (hx : 0 < x) :
    HasDerivAt (carlemanPhiSpace α) (-(1 / (2 * (2 - α))) * x ^ (1 - α)) x := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  change HasDerivAt (fun y ↦ -(1 / (2 * (2 - α) ^ 2)) * y ^ (2 - α)) _ x
  have hd := (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := 2 - α)).const_mul
    (-(1 / (2 * (2 - α) ^ 2)))
  refine hd.congr_deriv ?_
  have hexp : 2 - α - 1 = 1 - α := by ring
  rw [hexp]
  field_simp [h2α]

/-- Key cancellation $x^\alpha \varphi'(x) = -\frac{1}{2(2-\alpha)} x$ for $x > 0$. -/
theorem rpow_mul_carlemanPhiSpace_deriv (α : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ α * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) = -(1 / (2 * (2 - α))) * x := by
  have hrpow : x ^ α * x ^ (1 - α) = x := by
    rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
  calc x ^ α * (-(1 / (2 * (2 - α))) * x ^ (1 - α))
      = -(1 / (2 * (2 - α))) * (x ^ α * x ^ (1 - α)) := by ring
    _ = -(1 / (2 * (2 - α))) * x := by rw [hrpow]

private lemma rpow_mul_carlemanPhiSpace_deriv_sq {α x : ℝ} (hα : IsDegeneracyRate α) (hx : 0 < x) :
    x ^ α * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) ^ 2 = (1 / (4 * (2 - α) ^ 2)) * x ^ (2 - α) := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have h1 := rpow_mul_carlemanPhiSpace_deriv α hx
  have hrpow1 : x * x ^ (1 - α) = x ^ (2 - α) := by
    calc x * x ^ (1 - α) = x ^ (1 : ℝ) * x ^ (1 - α) := by rw [Real.rpow_one]
      _ = x ^ (1 + (1 - α)) := (Real.rpow_add hx 1 (1 - α)).symm
      _ = x ^ (2 - α) := by ring_nf
  calc x ^ α * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) ^ 2
      = (x ^ α * (-(1 / (2 * (2 - α))) * x ^ (1 - α))) *
          (-(1 / (2 * (2 - α))) * x ^ (1 - α)) := by ring
    _ = (-(1 / (2 * (2 - α))) * x) * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) := by rw [h1]
    _ = (1 / (4 * (2 - α) ^ 2)) * (x * x ^ (1 - α)) := by field_simp [h2α]; ring
    _ = (1 / (4 * (2 - α) ^ 2)) * x ^ (2 - α) := by rw [hrpow1]

/-- Identity 1 of Step 4 (`main.tex`, line 466):
$(x^\alpha \varphi_x)_{xx} = 0$ on $(0, \infty)$. -/
theorem carlemanPhi_identity_one {α x : ℝ} (hα : IsDegeneracyRate α) (hx : 0 < x) :
    HasDerivAt (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y) (-(1 / (2 * (2 - α)))) x ∧
      deriv (fun z ↦ deriv (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y) z) x = 0 := by
  have hlin : EqOn (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y)
      (fun y ↦ -(1 / (2 * (2 - α))) * y) (Ioi 0) := by
    intro y hy
    dsimp only
    rw [(hasDerivAt_carlemanPhiSpace hα hy).deriv]
    exact rpow_mul_carlemanPhiSpace_deriv α hy
  have hd1 (z : ℝ) : HasDerivAt (fun y ↦ -(1 / (2 * (2 - α))) * y) (-(1 / (2 * (2 - α)))) z := by
    simpa using (hasDerivAt_id z).const_mul (-(1 / (2 * (2 - α))))
  have hd1' : HasDerivAt (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y)
      (-(1 / (2 * (2 - α)))) x :=
    (hd1 x).congr_of_eventuallyEq (hlin.eventuallyEq_of_mem (Ioi_mem_nhds hx))
  have hconst : EqOn (fun z ↦ deriv (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y) z)
      (fun _ ↦ -(1 / (2 * (2 - α)))) (Ioi 0) := by
    intro z hz
    dsimp only
    have hz0 : 0 < z := hz
    exact ((hd1 z).congr_of_eventuallyEq (hlin.eventuallyEq_of_mem (Ioi_mem_nhds hz0))).deriv
  have hd2 : HasDerivAt (fun z ↦ deriv (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y) z) 0 x :=
    (hasDerivAt_const x (-(1 / (2 * (2 - α))))).congr_of_eventuallyEq
      (hconst.eventuallyEq_of_mem (Ioi_mem_nhds hx))
  exact ⟨hd1', hd2.deriv⟩

/-- Identity 2 of Step 4 (`main.tex`, line 467): exact boundary factor
$x^\alpha \varphi_x (\frac{s^2}{2} x^\alpha \varphi_x^2 + \varphi) =
\frac{4 - s^2}{16(2-\alpha)^3} x^{3-\alpha}$. -/
theorem carlemanPhi_identity_two {α s x : ℝ} (hα : IsDegeneracyRate α) (hx : 0 < x) :
    (x ^ α * deriv (carlemanPhiSpace α) x) *
      ((s ^ 2 / 2) * (x ^ α * deriv (carlemanPhiSpace α) x ^ 2) + carlemanPhiSpace α x) =
      ((4 - s ^ 2) / (16 * (2 - α) ^ 3)) * x ^ (3 - α) := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  rw [(hasDerivAt_carlemanPhiSpace hα hx).deriv]
  have h1 := rpow_mul_carlemanPhiSpace_deriv α hx
  have hrpow2 : x * x ^ (2 - α) = x ^ (3 - α) := by
    calc x * x ^ (2 - α) = x ^ (1 : ℝ) * x ^ (2 - α) := by rw [Real.rpow_one]
      _ = x ^ (1 + (2 - α)) := (Real.rpow_add hx 1 (2 - α)).symm
      _ = x ^ (3 - α) := by ring_nf
  rw [h1, rpow_mul_carlemanPhiSpace_deriv_sq hα hx]
  dsimp only [carlemanPhiSpace]
  calc -(1 / (2 * (2 - α))) * x *
        (s ^ 2 / 2 * (1 / (4 * (2 - α) ^ 2) * x ^ (2 - α)) +
          -(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α))
      = ((4 - s ^ 2) / (16 * (2 - α) ^ 3)) * (x * x ^ (2 - α)) := by field_simp [h2α]; ring
    _ = ((4 - s ^ 2) / (16 * (2 - α) ^ 3)) * x ^ (3 - α) := by rw [hrpow2]

/-- Identity 3 of Step 4 (`main.tex`, line 468):
$(x^\alpha \varphi_x)_x + x^\alpha \varphi_{xx} = -\frac{1}{2}$ for $x > 0$. -/
theorem carlemanPhi_identity_three {α x : ℝ} (hα : IsDegeneracyRate α) (hx : 0 < x) :
    deriv (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y) x +
      x ^ α * deriv (deriv (carlemanPhiSpace α)) x = -(1 / 2) := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have hd1 := (carlemanPhi_identity_one hα hx).1.deriv
  have hd2_eq : EqOn (deriv (carlemanPhiSpace α))
      (fun y ↦ -(1 / (2 * (2 - α))) * y ^ (1 - α)) (Ioi 0) :=
    fun y hy ↦ (hasDerivAt_carlemanPhiSpace hα hy).deriv
  have hd2_at : HasDerivAt (fun y ↦ -(1 / (2 * (2 - α))) * y ^ (1 - α))
      (-(1 / (2 * (2 - α))) * ((1 - α) * x ^ (1 - α - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := 1 - α)).const_mul _
  have hd2 : deriv (deriv (carlemanPhiSpace α)) x =
      -(1 / (2 * (2 - α))) * ((1 - α) * x ^ (-α)) := by
    have h := (hd2_at.congr_of_eventuallyEq (hd2_eq.eventuallyEq_of_mem (Ioi_mem_nhds hx))).deriv
    have hexp : 1 - α - 1 = -α := by ring
    rwa [hexp] at h
  rw [hd1, hd2]
  have hrpow : x ^ α * x ^ (-α) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  calc -(1 / (2 * (2 - α))) + x ^ α * (-(1 / (2 * (2 - α))) * ((1 - α) * x ^ (-α)))
      = -(1 / (2 * (2 - α))) - ((1 - α) / (2 * (2 - α))) * (x ^ α * x ^ (-α)) := by ring
    _ = -(1 / (2 * (2 - α))) - (1 - α) / (2 * (2 - α)) := by rw [hrpow, mul_one]
    _ = -(1 / 2) := by field_simp [h2α]; ring

/-- Identity 4 of Step 4 (`main.tex`, lines 456 & 469):
$2\varphi + 2s x^\alpha \varphi_x^2 + \frac{s^2}{2} x^\alpha \varphi_x^2
((x^\alpha \varphi_x)_x + x^\alpha \varphi_{xx}) =
-\frac{(4 - s)^2}{16(2-\alpha)^2} x^{2-\alpha}$. -/
theorem carlemanPhi_identity_four {α s x : ℝ} (hα : IsDegeneracyRate α) (hx : 0 < x) :
    2 * carlemanPhiSpace α x + 2 * s * (x ^ α * deriv (carlemanPhiSpace α) x ^ 2) +
      (s ^ 2 / 2) * (x ^ α * deriv (carlemanPhiSpace α) x ^ 2) *
        (deriv (fun y ↦ y ^ α * deriv (carlemanPhiSpace α) y) x +
          x ^ α * deriv (deriv (carlemanPhiSpace α)) x) =
      -((4 - s) ^ 2 / (16 * (2 - α) ^ 2)) * x ^ (2 - α) := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  rw [carlemanPhi_identity_three hα hx, (hasDerivAt_carlemanPhiSpace hα hx).deriv,
    rpow_mul_carlemanPhiSpace_deriv_sq hα hx]
  dsimp only [carlemanPhiSpace]
  field_simp [h2α]
  ring

/-- Closed-form expression for $\eta(x, t)$ (`main.tex`, line 498):
$\eta(x, t) = -\frac{s(4 - s)}{16(2-\alpha)^2 \theta(t)^2} x^{2-\alpha}$. -/
theorem carlemanPot_eq {α T s h x t : ℝ} (hα : IsDegeneracyRate α) (hx : 0 < x)
    (hθ : carlemanTheta T h t ≠ 0) :
    carlemanPot α T s h x t =
      -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)) * x ^ (2 - α) := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  dsimp only [carlemanPot, carlemanPhiSpace]
  calc 1 / 2 * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / carlemanTheta T h t ^ 2) +
        1 / 4 * x ^ α * (s * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) / carlemanTheta T h t) ^ 2
      = 1 / 2 * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / carlemanTheta T h t ^ 2) +
          (s ^ 2 / (4 * carlemanTheta T h t ^ 2)) *
            (x ^ α * (-(1 / (2 * (2 - α))) * x ^ (1 - α)) ^ 2) := by ring
    _ = 1 / 2 * (s * (-(1 / (2 * (2 - α) ^ 2)) * x ^ (2 - α)) / carlemanTheta T h t ^ 2) +
          (s ^ 2 / (4 * carlemanTheta T h t ^ 2)) * ((1 / (4 * (2 - α) ^ 2)) * x ^ (2 - α)) := by
          rw [rpow_mul_carlemanPhiSpace_deriv_sq hα hx]
    _ = -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)) * x ^ (2 - α) := by
          field_simp [h2α, hθ]; ring

/-! ### Conjugated Evolution and Symmetric–Skew-Symmetric Splitting (`Step 1`) -/

/-- Conjugated state $w(x, t) = e^{\phi(x, t) / 2} u(x, t)$ (`Section 3.2`, line 227). -/
def carlemanConjState (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.exp (carlemanWeight α T s h x t / 2) * u t x

/-- Evaluation formula for `carlemanConjState`. -/
@[simp]
theorem carlemanConjState_apply (α T s h : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    carlemanConjState α T s h u t x = Real.exp (carlemanWeight α T s h x t / 2) * u t x :=
  rfl

/-- Symmetric spatial operator $\mathcal{S} w(x) = (x^\alpha w_x)_x + \eta(x, t) w(x)$
(`Section 3.2`, line 286). -/
def carlemanSymOp (α T s h t : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  degenerateRobinOp α w x + carlemanPot α T s h x t * w x

/-- Evaluation formula for `carlemanSymOp`. -/
theorem carlemanSymOp_apply (α T s h t : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    carlemanSymOp α T s h t w x =
      degenerateRobinOp α w x + carlemanPot α T s h x t * w x :=
  rfl

/-- Skew-symmetric spatial operator
$\mathcal{A} w(x) = -x^\alpha \phi_x(x, t) w_x(x) - \frac{1}{2}(x^\alpha \phi_x)_x(x, t) w(x)$
(`Section 3.2`, line 284). -/
def carlemanSkewOp (α T s h t : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x ^ α * deriv (fun y ↦ carlemanWeight α T s h y t) x * deriv w x) -
    (1 / 2) * deriv (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y) x * w x

/-- Evaluation formula for `carlemanSkewOp`. -/
theorem carlemanSkewOp_apply (α T s h t : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    carlemanSkewOp α T s h t w x =
      -(x ^ α * deriv (fun y ↦ carlemanWeight α T s h y t) x * deriv w x) -
        (1 / 2) * deriv (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y) x * w x :=
  rfl

/-- Skew-symmetry of $\mathcal{A}$ on $(0, 1)$ (`Step 2`, line 292): for any
$w \in H^2_\alpha(0, 1)$ with $w(1) = 0$, $\int_0^1 \mathcal{A} w(x) \cdot w(x)\,dx = 0$ because
$x^\alpha \phi_x(x, t) = -\frac{s}{2(2-\alpha)\theta(t)} x$ vanishes at $x = 0$ and $w(1) = 0$. -/
theorem integral_carlemanSkewOp_mul_self {α T s h t : ℝ} (hα : IsDegeneracyRate α)
    (hθ : carlemanTheta T h t ≠ 0) {w : ℝ → ℝ}
    (hw_ac : AbsolutelyContinuousOnInterval w 0 1) (hw1 : w 1 = 0) :
    ∫ x in (0 : ℝ)..1, carlemanSkewOp α T s h t w x * w x = 0 := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  set c : ℝ := -(s / (2 * (2 - α) * carlemanTheta T h t))
  have hflux_eq : EqOn (fun x ↦ x ^ α * deriv (fun y ↦ carlemanWeight α T s h y t) x)
      (fun x ↦ c * x) (Ioi 0) := by
    intro x hx
    dsimp only
    have hd : HasDerivAt (fun y ↦ carlemanWeight α T s h y t)
        (s * ((-(1 / (2 * (2 - α))) * x ^ (1 - α)) / carlemanTheta T h t)) x := by
      dsimp only [carlemanWeight]
      exact ((hasDerivAt_carlemanPhiSpace hα hx).div_const _).const_mul s
    rw [hd.deriv]
    have h1 := rpow_mul_carlemanPhiSpace_deriv α hx
    calc x ^ α * (s * ((-(1 / (2 * (2 - α))) * x ^ (1 - α)) / carlemanTheta T h t))
        = (s / carlemanTheta T h t) * (x ^ α * (-(1 / (2 * (2 - α))) * x ^ (1 - α))) := by ring
      _ = (s / carlemanTheta T h t) * (-(1 / (2 * (2 - α))) * x) := by rw [h1]
      _ = c * x := by dsimp only [c]; field_simp [h2α, hθ]
  have hderiv_eq :
      EqOn (fun x ↦ deriv (fun y ↦ y ^ α * deriv (fun z ↦ carlemanWeight α T s h z t) y) x)
        (fun _ ↦ c) (Ioi 0) := by
    intro x hx
    dsimp only
    have hd : HasDerivAt (fun y ↦ c * y) c x := by simpa using (hasDerivAt_id x).const_mul c
    exact (hd.congr_of_eventuallyEq (hflux_eq.eventuallyEq_of_mem (Ioi_mem_nhds hx))).deriv
  have hint_congr : (∫ x in (0 : ℝ)..1, carlemanSkewOp α T s h t w x * w x) =
      ∫ x in (0 : ℝ)..1, (-c * x * deriv w x * w x - (1 / 2) * c * w x ^ 2) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have hfl := hflux_eq hx.1
    have hdv := hderiv_eq hx.1
    dsimp only [carlemanSkewOp] at *
    rw [hfl, hdv]
    ring
  rw [hint_congr]
  have hac_lin : AbsolutelyContinuousOnInterval (fun x ↦ c * x) 0 1 :=
    ((contDiff_const.mul contDiff_id).contDiffOn (n := 1)).absolutelyContinuousOnInterval
  have hibp := hac_lin.integral_mul_deriv_eq_deriv_mul (hw_ac.mul hw_ac)
  dsimp only [Pi.mul_apply] at hibp
  have hd_lin : ∀ x, deriv (fun y ↦ c * y) x = c := fun x ↦ by simp
  have hd_sq : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 →
      deriv (fun y ↦ w y * w y) x = 2 * deriv w x * w x := by
    filter_upwards [hw_ac.ae_differentiableAt] with x hx hmem
    have hdiff := hx (Ioc_subset_Icc_self hmem)
    exact ((hdiff.hasDerivAt.mul hdiff.hasDerivAt).congr_deriv (by ring)).deriv
  have hlhs : (∫ x in (0 : ℝ)..1, (c * x) * deriv (fun y ↦ w y * w y) x) =
      ∫ x in (0 : ℝ)..1, 2 * c * x * deriv w x * w x := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd_sq] with x hx hmem
    rw [hx hmem]; ring
  have hrhs : (∫ x in (0 : ℝ)..1, deriv (fun y ↦ c * y) x * (w x * w x)) =
      ∫ x in (0 : ℝ)..1, c * w x ^ 2 := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hd_lin x]; ring
  have hderiv_ww : deriv (w * w) = deriv (fun y ↦ w y * w y) := rfl
  rw [hderiv_ww, hlhs, hrhs, hw1] at hibp
  have heq : (∫ x in (0 : ℝ)..1, (2 * c * x * deriv w x * w x + c * w x ^ 2)) =
      (∫ x in (0 : ℝ)..1, 2 * c * x * deriv w x * w x) + ∫ x in (0 : ℝ)..1, c * w x ^ 2 := by
    refine intervalIntegral.integral_add ?_ ?_
    · have hint1 : IntervalIntegrable (fun x ↦ (c * x) * deriv (w * w) x) volume 0 1 :=
        (hw_ac.mul hw_ac).intervalIntegrable_deriv.continuousOn_mul hac_lin.continuousOn
      refine hint1.congr_ae ?_
      rw [hderiv_ww, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hd_sq] with x hx hmem
      rw [hx hmem]; ring
    · have hc_sq : ContinuousOn (fun x ↦ c * w x ^ 2) (uIcc 0 1) := by
        have hw_sq : ContinuousOn (w ^ 2) (uIcc 0 1) := hw_ac.continuousOn.pow 2
        exact continuousOn_const.mul hw_sq
      exact hc_sq.intervalIntegrable
  have hzero_sum : (∫ x in (0 : ℝ)..1, (2 * c * x * deriv w x * w x + c * w x ^ 2)) = 0 := by
    rw [heq]; linarith
  have hscale : (∫ x in (0 : ℝ)..1, (-c * x * deriv w x * w x - (1 / 2) * c * w x ^ 2)) =
      -(1 / 2) * ∫ x in (0 : ℝ)..1, (2 * c * x * deriv w x * w x + c * w x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hscale, hzero_sum, mul_zero]

/-! ### Carleman Commutator Coercivity Bound (`Step 4`, `\eqref{eq35}`) -/

/-- Upper bound functional $\mathcal{Q} w$ (`Step 4`, line 492):
$\mathcal{Q} w := \frac{\beta_0}{\beta_1} \frac{s}{2(2-\alpha)\theta} w(0)^2 +
\frac{s}{2\theta} \int_0^1 x^\alpha w_x^2\,dx +
\frac{s(4-s)^2}{32(2-\alpha)^2 \theta^3} \int_0^1 x^{2-\alpha} w^2\,dx$. -/
def carlemanQuadBound (α β₀ β₁ T s h t : ℝ) (w : ℝ → ℝ) : ℝ :=
  (β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2 +
    (s / (2 * carlemanTheta T h t)) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) +
    (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
      (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2)

/-- Unfolding formula for `carlemanQuadBound`. -/
theorem carlemanQuadBound_def (α β₀ β₁ T s h t : ℝ) (w : ℝ → ℝ) :
    carlemanQuadBound α β₀ β₁ T s h t w =
      (β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2 +
        (s / (2 * carlemanTheta T h t)) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) +
        (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
          (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2) :=
  rfl

/-- Expanded Dirichlet quadratic form $\frac{1}{\theta} \langle -\mathcal{S} w, w \rangle$
(`Step 4`, equation `\eqref{ineg2}`, line 502):
$\frac{1}{\theta} \int_0^1 (-\mathcal{S} w) w\,dx =
\frac{1}{\theta} \frac{\beta_0}{\beta_1} w(0)^2 +
\frac{1}{\theta} \int_0^1 x^\alpha w_x^2\,dx +
\frac{s(4-s)}{16(2-\alpha)^2 \theta^3} \int_0^1 x^{2-\alpha} w^2\,dx$. -/
theorem inv_theta_mul_neg_integral_carlemanSymOp_eq {α β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hβ₁ : β₁ ≠ 0) (hθ : carlemanTheta T h t ≠ 0)
    {w : ℝ → ℝ} (hw : MemDegenerateRobinDomain α β₀ β₁ w) :
    (1 / carlemanTheta T h t) * (∫ x in (0 : ℝ)..1, (-carlemanSymOp α T s h t w x) * w x) =
      (1 / carlemanTheta T h t) * ((β₀ / β₁) * w 0 ^ 2) +
        (1 / carlemanTheta T h t) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) +
        (s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
          (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2) := by
  have h2α : 2 - α ≠ 0 := by linarith [hα.2]
  have h2α_pos : 0 < 2 - α := by linarith [hα.2]
  have hA := integral_degenerateRobinOp_mul_self hβ₁ hw
  have hint_Aw : IntervalIntegrable (fun x ↦ degenerateRobinOp α w x * w x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    obtain ⟨g, _, hg_eq, hdg_lp⟩ := hw.1.2
    exact IntegrableOn.congr_fun (hdg_lp.integrable_mul hw.1.1.1)
      (fun x hx ↦ by rw [Pi.mul_apply, degenerateRobinOp_eq_deriv_of_eqOn hg_eq hx])
      measurableSet_Ioo
  have hint_pot : IntervalIntegrable (fun x ↦ carlemanPot α T s h x t * w x ^ 2) volume 0 1 := by
    have hcont : ContinuousOn (fun x ↦ carlemanPot α T s h x t * w x ^ 2) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      have hpot_cont : ContinuousOn (fun x ↦ carlemanPot α T s h x t) (Icc 0 1) := by
        have heq : EqOn (fun x ↦ carlemanPot α T s h x t)
            (fun x ↦ -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)) *
              x ^ (2 - α)) (Icc 0 1) := by
          intro x hx
          rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
          · dsimp only [carlemanPot, carlemanPhiSpace]
            rw [Real.zero_rpow h2α_pos.ne', Real.zero_rpow (by linarith [hα.2] : 1 - α ≠ 0)]
            ring
          · exact carlemanPot_eq hα hx_pos hθ
        refine ContinuousOn.congr ?_ heq
        exact continuousOn_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr h2α_pos.le).continuousOn
      have hw_sq_cont : ContinuousOn (w ^ 2) (Icc 0 1) := by
        rw [← uIcc_of_le zero_le_one]
        exact hw.1.1.2.1.continuousOn.pow 2
      exact hpot_cont.mul hw_sq_cont
    exact hcont.intervalIntegrable
  have hsplit : (∫ x in (0 : ℝ)..1, (-carlemanSymOp α T s h t w x) * w x) =
      -(∫ x in (0 : ℝ)..1, degenerateRobinOp α w x * w x) -
        ∫ x in (0 : ℝ)..1, carlemanPot α T s h x t * w x ^ 2 := by
    have h1 : ∀ x, (-carlemanSymOp α T s h t w x) * w x =
        -(degenerateRobinOp α w x * w x + carlemanPot α T s h x t * w x ^ 2) := by
      intro x; dsimp only [carlemanSymOp]; ring
    simp_rw [h1]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hint_Aw hint_pot]
    ring
  have hpot_int : (∫ x in (0 : ℝ)..1, carlemanPot α T s h x t * w x ^ 2) =
      -(s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 2)) *
        ∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [carlemanPot_eq hα hx.1 hθ]
    ring
  rw [hsplit, hA, hpot_int]
  field_simp [h2α, hθ]
  ring

/-- Commutator absorption inequality (`Step 4`, equation `\eqref{eq35}`, line 514):
for $\alpha \in (0, 1)$, $s \in (0, 1)$, $\theta(t) > 0$, $\beta_0 / \beta_1 \ge 0$, and
$w \in D(\mathcal{A})$,
$\mathcal{Q} w \le \frac{1 + C_0(s)}{\theta(t)} \int_0^1 (-\mathcal{S} w(x)) w(x)\,dx$
with $C_0(s) = 1 - s/2 \in (0, 1)$. -/
theorem carlemanQuadBound_le {α κ β₀ β₁ T s h t : ℝ}
    (hα : IsDegeneracyRate α) (hH : IsRobinControlHypothesis κ β₀ β₁)
    (hs : s ∈ Ioo 0 1) (hθ : 0 < carlemanTheta T h t)
    {w : ℝ → ℝ} (hw : MemDegenerateRobinDomain α β₀ β₁ w) :
    carlemanQuadBound α β₀ β₁ T s h t w ≤
      ((1 + carlemanCommConstant s) / carlemanTheta T h t) *
        ∫ x in (0 : ℝ)..1, (-carlemanSymOp α T s h t w x) * w x := by
  have h2α_pos : 0 < 2 - α := by linarith [hα.2]
  have h2α_gt1 : 1 < 2 - α := by linarith [hα.2]
  have hfactor : (1 + carlemanCommConstant s) / carlemanTheta T h t =
      ((4 - s) / 2) * (1 / carlemanTheta T h t) := by
    dsimp only [carlemanCommConstant]; ring
  rw [hfactor, mul_assoc,
    inv_theta_mul_neg_integral_carlemanSymOp_eq hα hH.2.2 hθ.ne' hw]
  dsimp only [carlemanQuadBound]
  have hterm1 : (β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2 ≤
      ((4 - s) / 2) * ((1 / carlemanTheta T h t) * ((β₀ / β₁) * w 0 ^ 2)) := by
    have hcoeff : s / (2 * (2 - α) * carlemanTheta T h t) ≤
        ((4 - s) / 2) * (1 / carlemanTheta T h t) := by
      have hs_le : s ≤ (4 - s) * (2 - α) := by nlinarith [hs.1, hs.2, h2α_gt1]
      rw [div_le_iff₀ (by positivity)]
      calc s ≤ (4 - s) * (2 - α) := hs_le
        _ = (4 - s) / 2 * (1 / carlemanTheta T h t) * (2 * (2 - α) * carlemanTheta T h t) := by
              field_simp [h2α_pos.ne', hθ.ne']
    have hnonneg : 0 ≤ (β₀ / β₁) * w 0 ^ 2 := mul_nonneg hH.div_nonneg (sq_nonneg _)
    calc (β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2
        = (s / (2 * (2 - α) * carlemanTheta T h t)) * ((β₀ / β₁) * w 0 ^ 2) := by ring
      _ ≤ ((4 - s) / 2 * (1 / carlemanTheta T h t)) * ((β₀ / β₁) * w 0 ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = ((4 - s) / 2) * ((1 / carlemanTheta T h t) * ((β₀ / β₁) * w 0 ^ 2)) := by ring
  have hterm2 : (s / (2 * carlemanTheta T h t)) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) ≤
      ((4 - s) / 2) * ((1 / carlemanTheta T h t) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2)) := by
    have hcoeff : s / (2 * carlemanTheta T h t) ≤ ((4 - s) / 2) * (1 / carlemanTheta T h t) := by
      rw [div_le_iff₀ (by positivity)]
      calc s ≤ 4 - s := by linarith [hs.2]
        _ = (4 - s) / 2 * (1 / carlemanTheta T h t) * (2 * carlemanTheta T h t) := by
              field_simp [hθ.ne']
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.1 α) (sq_nonneg _)
    calc (s / (2 * carlemanTheta T h t)) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2)
        ≤ ((4 - s) / 2 * (1 / carlemanTheta T h t)) *
            (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = ((4 - s) / 2) * ((1 / carlemanTheta T h t) *
            (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2)) := by ring
  have hterm3 : (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
        (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2) =
      ((4 - s) / 2) * ((s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
        (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2)) := by
    field_simp [h2α_pos.ne', hθ.ne']; ring
  calc (β₀ / β₁) * (s / (2 * (2 - α) * carlemanTheta T h t)) * w 0 ^ 2 +
        (s / (2 * carlemanTheta T h t)) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) +
        (s * (4 - s) ^ 2 / (32 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
          (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2)
      ≤ ((4 - s) / 2) * ((1 / carlemanTheta T h t) * ((β₀ / β₁) * w 0 ^ 2)) +
          ((4 - s) / 2) * ((1 / carlemanTheta T h t) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2)) +
          ((4 - s) / 2) * ((s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
            (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2)) := by
        linarith [hterm1, hterm2, hterm3]
    _ = ((4 - s) / 2) *
          ((1 / carlemanTheta T h t) * ((β₀ / β₁) * w 0 ^ 2) +
            (1 / carlemanTheta T h t) * (∫ x in (0 : ℝ)..1, x ^ α * deriv w x ^ 2) +
            (s * (4 - s) / (16 * (2 - α) ^ 2 * carlemanTheta T h t ^ 3)) *
              (∫ x in (0 : ℝ)..1, x ^ (2 - α) * w x ^ 2)) := by
        ring

end Papers.arxiv_2505_03663
