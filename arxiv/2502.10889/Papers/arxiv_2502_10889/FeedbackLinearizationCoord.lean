module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Vernekar, "Nonlinear Feedback
   Linearization and LQG/LTR Control: A Comparative Study for a Single-Machine Infinite-Bus
   System", arXiv:2502.10889 (v1), https://arxiv.org/abs/2502.10889v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FeedbackLinearization.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2502_10889.ControlDesignModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Nonlinear Feedback Linearization Coordinates and Lie-Derivative Structure

This module formalizes Steps 1–2 of the Nonlinear Feedback Linearization Control (NFLC/INFLC)
design for the fifth-order Control-Design Model (CDM) of the single-machine infinite-bus (SMIB)
system in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2502_10889.nflcOutput1`, `Papers.arxiv_2502_10889.nflcOutput2`,
  `Papers.arxiv_2502_10889.nflcOutput`: alternate NFLC/INFLC regulated output map
  $\tilde{y}(x) = [\delta, T_m]^{\mathrm{T}}$.
- `Papers.arxiv_2502_10889.nflcSigma1`, `Papers.arxiv_2502_10889.nflcGamma1`,
  `Papers.arxiv_2502_10889.nflcSigma2`, `Papers.arxiv_2502_10889.nflcGamma2`: exact drift
  and decoupling Lie-derivative expressions (`p31`..`p39`, `q31`..`q35`, `r31`..`r33`,
  `p51`..`p53`, `r51`).
- `Papers.arxiv_2502_10889.nflcOutput1_hasNonlinearRelativeDegreeOn`,
  `Papers.arxiv_2502_10889.nflcOutput2_hasNonlinearRelativeDegreeOn`,
  `Papers.arxiv_2502_10889.nflc_total_relative_degree`: vector relative degree $(r_1, r_2) =
  (3, 2)$ with $r_1 + r_2 = 5 = \dim_{\mathbb{R}} \mathbb{R}^5$ (zero internal dynamics).
- `Papers.arxiv_2502_10889.nflcTransform`, `Papers.arxiv_2502_10889.contDiff_nflcTransform`,
  `Papers.arxiv_2502_10889.nflcJacobian`, `Papers.arxiv_2502_10889.hasFDerivAt_nflcTransform`,
  `Papers.arxiv_2502_10889.nflcJacobian_det`,
  `Papers.arxiv_2502_10889.fderiv_nflcTransform_bijective`,
  `Papers.arxiv_2502_10889.exists_localDiffeomorph_nflcTransform`: feedback-linearizing
  coordinate map $z = T(x)$, exact Jacobian matrix and determinant, and local $C^\infty$
  diffeomorphism away from the singular locus.
- `Papers.arxiv_2502_10889.nflcNegBranchDomain`,
  `Papers.arxiv_2502_10889.nflcNegBranchTarget`,
  `Papers.arxiv_2502_10889.nflcNegBranchInv`,
  `Papers.arxiv_2502_10889.nflcNegBranchDiffeomorph`,
  `Papers.arxiv_2502_10889.benchmarkOpPointI_mem_nflcNegBranchDomain`,
  `Papers.arxiv_2502_10889.benchmarkOpPointII_mem_nflcNegBranchDomain`: explicit closed-form
  global $C^\infty$ diffeomorphism on the negative-branch half-region containing benchmark
  Operating Points I and II.
- `Papers.arxiv_2502_10889.nflcTransform_not_globally_invertible`: explicit witness showing
  non-injectivity and Jacobian/decoupling singularity inside $0 < \delta < \pi$.

## Source correspondence

- Pratik Vernekar, *Nonlinear Feedback Linearization and LQG/LTR Control: A Comparative Study
  for a Single-Machine Infinite-Bus System*, `arXiv:2502.10889v1`:
  - Section IV, Step 1 (`\eqref{nfc_0}`): relative degree $r_1 = 3$, $r_2 = 2$, $r_1 + r_2 = 5$.
  - Section IV, Step 2 (`\eqref{nfc1}`–`\eqref{nfc3}`): feedback-linearizing coordinate
    transformation $z = T(x)$ and exact Lie derivatives $\sigma_1, \gamma_1, \sigma_2, \gamma_2$.
  - Section V, Table 2: benchmark Operating Points I and II.

## Formalization Notes

- Section IV, Step 2 (`arXiv:2502.10889v1`, immediately following `\eqref{nfc1}`) states that
  $z = T(x)$ is invertible throughout the operating region $0^\circ < \delta < 180^\circ$
  ($0 < x_2 < \pi$). Because $z_3 = L_f^2 \tilde{h}_1(x)$ is quadratic in $x_0 = E'_q$ with
  coefficient $f_{21} \neq 0$, the map fails to be injective on $\{x \in \mathbb{R}^5 \mid
  0 < x_2 < \pi\}$ and its Jacobian determinant vanishes along $2 f_{21} E'_q +
  f_{22}\cos(\delta - \alpha) + f_{23}\sin(\delta - \alpha) = 0$ (where $\gamma_1(x) = 0$).
  `nflcTransform_not_globally_invertible` exhibits explicit positive-$E'_q$ states at
  $\delta = 0.08 \in (0, \pi)$ witnessing both non-injectivity and vanishing Jacobian
  determinant for `benchmarkCDMParams`. Invertibility holds on each signed branch half-region
  such as `nflcNegBranchDomain`, which contains both benchmark Operating Points I and II.
-/

public section

namespace Papers.arxiv_2502_10889

open Matrix
open scoped ContDiff Manifold

/-! ### 1. Alternate NFLC/INFLC Outputs -/

/-- First alternate NFLC/INFLC output $\tilde{h}_1(x) = \delta = x_2$. -/
def nflcOutput1 (x : Fin 5 → ℝ) : ℝ := x 2

/-- Definitional equation for `nflcOutput1`. -/
theorem nflcOutput1_def (x : Fin 5 → ℝ) : nflcOutput1 x = x 2 := by rfl

@[simp, grind =]
theorem nflcOutput1_apply (x : Fin 5 → ℝ) : nflcOutput1 x = x 2 := by rfl

/-- Second alternate NFLC/INFLC output $\tilde{h}_2(x) = T_m = x_3$. -/
def nflcOutput2 (x : Fin 5 → ℝ) : ℝ := x 3

/-- Definitional equation for `nflcOutput2`. -/
theorem nflcOutput2_def (x : Fin 5 → ℝ) : nflcOutput2 x = x 3 := by rfl

@[simp, grind =]
theorem nflcOutput2_apply (x : Fin 5 → ℝ) : nflcOutput2 x = x 3 := by rfl

/-- Combined alternate NFLC/INFLC output vector $\tilde{y}(x) = [\delta, T_m]^{\mathrm{T}}$. -/
def nflcOutput (x : Fin 5 → ℝ) : Fin 2 → ℝ := ![x 2, x 3]

/-- Definitional equation for `nflcOutput`. -/
theorem nflcOutput_def (x : Fin 5 → ℝ) : nflcOutput x = ![x 2, x 3] := by rfl

@[simp, grind =]
theorem nflcOutput_apply (x : Fin 5 → ℝ) : nflcOutput x = ![x 2, x 3] := by rfl

/-! ### 2. Lie Derivatives and Relative Degree Computation -/

/-- Third-order drift Lie derivative $\sigma_1(x) = L_f^3 \tilde{h}_1(x)$ for channel 1. -/
noncomputable def nflcSigma1 (c : CDMParams) (x : Fin 5 → ℝ) : ℝ :=
  let θ := x 2 - c.alpha
  let cs := Real.cos θ
  let sn := Real.sin θ
  let p31 := 2 * c.f11 * c.f21 + c.f27 * c.f21
  let p32 := 2 * c.f21 * c.f12 + c.f22 * c.f11 - c.f23 + c.f27 * c.f22
  let p33 := 2 * c.f21 * c.f13 + c.f22 + c.f23 * c.f11 + c.f27 * c.f23
  let p34 := c.f22 * c.f12 - c.f24 + c.f27 * c.f25
  let p35 := c.f23 * c.f13 + c.f24 + c.f27 * c.f26
  let p36 := c.f22 * c.f13 + c.f23 * c.f12 + 2 * c.f25 - 2 * c.f26 + c.f27 * c.f24
  let p37 := c.f27 ^ 2
  let p38 := c.f27 * c.f28 + c.f28 * c.f41
  let p39 := c.f28 * c.f42
  let q31 := c.f23
  let q32 := -c.f22
  let q33 := c.f24
  let q34 := -c.f24
  let q35 := -2 * c.f25 + 2 * c.f26
  p31 * x 0 ^ 2 + p32 * x 0 * cs + p33 * x 0 * sn + p34 * cs ^ 2 + p35 * sn ^ 2 +
    p36 * sn * cs + p37 * x 1 + p38 * x 3 + p39 * x 4 +
    q31 * x 0 * x 1 * cs + q32 * x 0 * x 1 * sn + q33 * x 1 * cs ^ 2 +
    q34 * x 1 * sn ^ 2 + q35 * x 1 * sn * cs

/-- Definitional equation for `nflcSigma1`. -/
theorem nflcSigma1_def (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcSigma1 c x =
      let θ := x 2 - c.alpha
      let cs := Real.cos θ
      let sn := Real.sin θ
      let p31 := 2 * c.f11 * c.f21 + c.f27 * c.f21
      let p32 := 2 * c.f21 * c.f12 + c.f22 * c.f11 - c.f23 + c.f27 * c.f22
      let p33 := 2 * c.f21 * c.f13 + c.f22 + c.f23 * c.f11 + c.f27 * c.f23
      let p34 := c.f22 * c.f12 - c.f24 + c.f27 * c.f25
      let p35 := c.f23 * c.f13 + c.f24 + c.f27 * c.f26
      let p36 := c.f22 * c.f13 + c.f23 * c.f12 + 2 * c.f25 - 2 * c.f26 + c.f27 * c.f24
      let p37 := c.f27 ^ 2
      let p38 := c.f27 * c.f28 + c.f28 * c.f41
      let p39 := c.f28 * c.f42
      let q31 := c.f23
      let q32 := -c.f22
      let q33 := c.f24
      let q34 := -c.f24
      let q35 := -2 * c.f25 + 2 * c.f26
      p31 * x 0 ^ 2 + p32 * x 0 * cs + p33 * x 0 * sn + p34 * cs ^ 2 + p35 * sn ^ 2 +
        p36 * sn * cs + p37 * x 1 + p38 * x 3 + p39 * x 4 +
        q31 * x 0 * x 1 * cs + q32 * x 0 * x 1 * sn + q33 * x 1 * cs ^ 2 +
        q34 * x 1 * sn ^ 2 + q35 * x 1 * sn * cs := by
  rfl

@[simp, grind =]
theorem nflcSigma1_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcSigma1 c x =
      (2 * c.f11 * c.f21 + c.f27 * c.f21) * x 0 ^ 2 +
        (2 * c.f21 * c.f12 + c.f22 * c.f11 - c.f23 + c.f27 * c.f22) *
          x 0 * Real.cos (x 2 - c.alpha) +
        (2 * c.f21 * c.f13 + c.f22 + c.f23 * c.f11 + c.f27 * c.f23) *
          x 0 * Real.sin (x 2 - c.alpha) +
        (c.f22 * c.f12 - c.f24 + c.f27 * c.f25) * Real.cos (x 2 - c.alpha) ^ 2 +
        (c.f23 * c.f13 + c.f24 + c.f27 * c.f26) * Real.sin (x 2 - c.alpha) ^ 2 +
        (c.f22 * c.f13 + c.f23 * c.f12 + 2 * c.f25 - 2 * c.f26 + c.f27 * c.f24) *
          Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha) +
        c.f27 ^ 2 * x 1 + (c.f27 * c.f28 + c.f28 * c.f41) * x 3 + (c.f28 * c.f42) * x 4 +
        c.f23 * x 0 * x 1 * Real.cos (x 2 - c.alpha) +
        (-c.f22) * x 0 * x 1 * Real.sin (x 2 - c.alpha) +
        c.f24 * x 1 * Real.cos (x 2 - c.alpha) ^ 2 +
        (-c.f24) * x 1 * Real.sin (x 2 - c.alpha) ^ 2 +
        (-2 * c.f25 + 2 * c.f26) * x 1 *
          Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha) := by
  rfl

/-- Decoupling coefficient $\gamma_1(x) = L_{g_1} L_f^2 \tilde{h}_1(x)$ for channel 1. -/
noncomputable def nflcGamma1 (c : CDMParams) (x : Fin 5 → ℝ) : ℝ :=
  let r31 := 2 * c.f21 * c.g11
  let r32 := c.f22 * c.g11
  let r33 := c.f23 * c.g11
  r31 * x 0 + r32 * Real.cos (x 2 - c.alpha) + r33 * Real.sin (x 2 - c.alpha)

/-- Definitional equation for `nflcGamma1`. -/
theorem nflcGamma1_def (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcGamma1 c x =
      (2 * c.f21 * c.g11) * x 0 + (c.f22 * c.g11) * Real.cos (x 2 - c.alpha) +
        (c.f23 * c.g11) * Real.sin (x 2 - c.alpha) := by
  rfl

@[simp, grind =]
theorem nflcGamma1_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcGamma1 c x =
      (2 * c.f21 * c.g11) * x 0 + (c.f22 * c.g11) * Real.cos (x 2 - c.alpha) +
        (c.f23 * c.g11) * Real.sin (x 2 - c.alpha) := by
  rfl

/-- Second-order drift Lie derivative $\sigma_2(x) = L_f^2 \tilde{h}_2(x)$ for channel 2. -/
def nflcSigma2 (c : CDMParams) (x : Fin 5 → ℝ) : ℝ :=
  let p51 := c.f42 * c.f51
  let p52 := c.f41 ^ 2
  let p53 := c.f41 * c.f42 + c.f42 * c.f52
  p51 * x 1 + p52 * x 3 + p53 * x 4

/-- Definitional equation for `nflcSigma2`. -/
theorem nflcSigma2_def (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcSigma2 c x =
      c.f42 * c.f51 * x 1 + c.f41 ^ 2 * x 3 + (c.f41 * c.f42 + c.f42 * c.f52) * x 4 := by
  rfl

@[simp, grind =]
theorem nflcSigma2_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcSigma2 c x =
      c.f42 * c.f51 * x 1 + c.f41 ^ 2 * x 3 + (c.f41 * c.f42 + c.f42 * c.f52) * x 4 := by
  rfl

/-- Constant decoupling coefficient $\gamma_2 = L_{g_2} L_f \tilde{h}_2(x) = f_{42} g_{55}$
for channel 2. -/
def nflcGamma2 (c : CDMParams) : ℝ := c.f42 * c.g55

/-- Definitional equation for `nflcGamma2`. -/
theorem nflcGamma2_def (c : CDMParams) : nflcGamma2 c = c.f42 * c.g55 := by rfl

@[simp, grind =]
theorem nflcGamma2_apply (c : CDMParams) : nflcGamma2 c = c.f42 * c.g55 := by rfl

private lemma contDiff_coord (i : Fin 5) :
    ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).contDiff

private lemma contDiff_cos_sub (alpha : ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ ↦ Real.cos (x 2 - alpha)) :=
  Real.contDiff_cos.comp ((contDiff_coord 2).sub contDiff_const)

private lemma contDiff_sin_sub (alpha : ℝ) :
    ContDiff ℝ ⊤ (fun x : Fin 5 → ℝ ↦ Real.sin (x 2 - alpha)) :=
  Real.contDiff_sin.comp ((contDiff_coord 2).sub contDiff_const)

private lemma hasFDerivAt_coord (i : Fin 5) (x : Fin 5 → ℝ) :
    HasFDerivAt (fun y : Fin 5 → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i).hasFDerivAt

private noncomputable def cdmDriftOneGrad (c : CDMParams) (x : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  let p := fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i
  let θ := x 2 - c.alpha
  let cs := Real.cos θ
  let sn := Real.sin θ
  (2 * c.f21 * x 0 + c.f22 * cs + c.f23 * sn) • p 0 +
    c.f27 • p 1 +
    (-c.f22 * x 0 * sn + c.f23 * x 0 * cs + c.f24 * (cs ^ 2 - sn ^ 2) -
      2 * c.f25 * cs * sn + 2 * c.f26 * sn * cs) • p 2 +
    c.f28 • p 3

private lemma hasFDerivAt_cdmDrift_one (c : CDMParams) (x : Fin 5 → ℝ) :
    HasFDerivAt (fun y : Fin 5 → ℝ ↦ cdmDrift c y 1) (cdmDriftOneGrad c x) x := by
  have hp0 := hasFDerivAt_coord 0 x
  have hp1 := hasFDerivAt_coord 1 x
  have hp2 := hasFDerivAt_coord 2 x
  have hp3 := hasFDerivAt_coord 3 x
  have hcos : HasFDerivAt (fun y : Fin 5 → ℝ ↦ Real.cos (y 2 - c.alpha))
      ((-Real.sin (x 2 - c.alpha)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) x :=
    (hp2.sub_const c.alpha).cos
  have hsin : HasFDerivAt (fun y : Fin 5 → ℝ ↦ Real.sin (y 2 - c.alpha))
      (Real.cos (x 2 - c.alpha) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) 2) x :=
    (hp2.sub_const c.alpha).sin
  have h1 := ((hp0.pow 2).const_mul c.f21).add ((hp0.const_mul c.f22).mul hcos)
  have h2 := h1.add ((hp0.const_mul c.f23).mul hsin)
  have h3 := h2.add ((hsin.const_mul c.f24).mul hcos)
  have h4 := h3.add ((hcos.pow 2).const_mul c.f25)
  have h5 := h4.add ((hsin.pow 2).const_mul c.f26)
  have hall := (h5.add (hp1.const_mul c.f27)).add (hp3.const_mul c.f28)
  have heq : (fun y : Fin 5 → ℝ ↦ cdmDrift c y 1) =
      (fun y : Fin 5 → ℝ ↦
        c.f21 * y 0 ^ 2 + c.f22 * y 0 * Real.cos (y 2 - c.alpha) +
          c.f23 * y 0 * Real.sin (y 2 - c.alpha) +
          c.f24 * Real.sin (y 2 - c.alpha) * Real.cos (y 2 - c.alpha) +
          c.f25 * Real.cos (y 2 - c.alpha) ^ 2 + c.f26 * Real.sin (y 2 - c.alpha) ^ 2 +
          c.f27 * y 1 + c.f28 * y 3) :=
    funext fun y ↦ cdmDrift_one c y
  rw [heq]
  refine hall.congr_fderiv ?_
  ext v
  simp [cdmDriftOneGrad]
  ring

private lemma lieDeriv_cdmDrift_one (c : CDMParams) (V : (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv V (fun y : Fin 5 → ℝ ↦ cdmDrift c y 1) x =
      (2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
        c.f23 * Real.sin (x 2 - c.alpha)) * V x 0 +
      c.f27 * V x 1 +
      (-c.f22 * x 0 * Real.sin (x 2 - c.alpha) + c.f23 * x 0 * Real.cos (x 2 - c.alpha) +
        c.f24 * (Real.cos (x 2 - c.alpha) ^ 2 - Real.sin (x 2 - c.alpha) ^ 2) -
        2 * c.f25 * Real.cos (x 2 - c.alpha) * Real.sin (x 2 - c.alpha) +
        2 * c.f26 * Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha)) * V x 2 +
      c.f28 * V x 3 := by
  rw [Dynamics.lieDeriv_def, (hasFDerivAt_cdmDrift_one c x).fderiv]
  simp [cdmDriftOneGrad]

/-- Zeroth drift Lie derivative of `nflcOutput1` is $\delta = x_2$. -/
theorem iteratedLieDeriv_cdmDrift_nflcOutput1_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 0 nflcOutput1 x = x 2 := by rfl

/-- First drift Lie derivative of `nflcOutput1` is $\omega - 1 = x_1 - 1$. -/
theorem iteratedLieDeriv_cdmDrift_nflcOutput1_one (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput1 x = x 1 - 1 := by
  rw [Dynamics.iteratedLieDeriv_one]
  change Dynamics.lieDeriv (cdmDrift c) (fun y : Fin 5 → ℝ ↦ y 2) x = _
  rw [Dynamics.lieDeriv_apply, cdmDrift_two]

private lemma iteratedLieDeriv_cdmDrift_nflcOutput1_one_fun (c : CDMParams) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput1 = fun y : Fin 5 → ℝ ↦ y 1 - 1 :=
  funext (iteratedLieDeriv_cdmDrift_nflcOutput1_one c)

/-- Second drift Lie derivative of `nflcOutput1` is the swing-equation drift `cdmDrift c x 1`. -/
theorem iteratedLieDeriv_cdmDrift_nflcOutput1_two (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 2 nflcOutput1 x = cdmDrift c x 1 := by
  rw [Dynamics.iteratedLieDeriv_succ, iteratedLieDeriv_cdmDrift_nflcOutput1_one_fun,
    Dynamics.lieDeriv_fun_sub (hasFDerivAt_coord 1 x).differentiableAt (differentiableAt_const 1),
    Dynamics.lieDeriv_apply, Dynamics.lieDeriv_fun_const, sub_zero]

private lemma iteratedLieDeriv_cdmDrift_nflcOutput1_two_fun (c : CDMParams) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 2 nflcOutput1 = fun y : Fin 5 → ℝ ↦ cdmDrift c y 1 :=
  funext (iteratedLieDeriv_cdmDrift_nflcOutput1_two c)

/-- Third drift Lie derivative of `nflcOutput1` equals `nflcSigma1 c x`. -/
theorem iteratedLieDeriv_cdmDrift_nflcOutput1_three (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 3 nflcOutput1 x = nflcSigma1 c x := by
  rw [Dynamics.iteratedLieDeriv_succ, iteratedLieDeriv_cdmDrift_nflcOutput1_two_fun,
    lieDeriv_cdmDrift_one, cdmDrift_zero, cdmDrift_one, cdmDrift_two, cdmDrift_three,
    nflcSigma1_apply]
  ring

/-- Input column 1 annihilates the zeroth drift Lie derivative of `nflcOutput1`. -/
theorem lieDeriv_cdmInputCol1_nflcOutput1_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 0 nflcOutput1) x = 0 := by
  rw [Dynamics.iteratedLieDeriv_zero]
  change Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c) (fun y : Fin 5 → ℝ ↦ y 2) x = 0
  rw [Dynamics.lieDeriv_apply, cdmInputCol1_two]

/-- Input column 1 annihilates the first drift Lie derivative of `nflcOutput1`. -/
theorem lieDeriv_cdmInputCol1_nflcOutput1_one (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput1) x = 0 := by
  rw [iteratedLieDeriv_cdmDrift_nflcOutput1_one_fun,
    Dynamics.lieDeriv_fun_sub (hasFDerivAt_coord 1 x).differentiableAt (differentiableAt_const 1),
    Dynamics.lieDeriv_apply, Dynamics.lieDeriv_fun_const, cdmInputCol1_one, sub_zero]

/-- Input column 1 applied to the second drift Lie derivative of `nflcOutput1` gives
`nflcGamma1 c x`. -/
theorem lieDeriv_cdmInputCol1_nflcOutput1_two (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 2 nflcOutput1) x = nflcGamma1 c x := by
  rw [iteratedLieDeriv_cdmDrift_nflcOutput1_two_fun, lieDeriv_cdmDrift_one, cdmInputCol1_zero,
    cdmInputCol1_one, cdmInputCol1_two, cdmInputCol1_three, nflcGamma1_apply]
  ring

/-- Input column 2 annihilates the zeroth drift Lie derivative of `nflcOutput1`. -/
theorem lieDeriv_cdmInputCol2_nflcOutput1_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 0 nflcOutput1) x = 0 := by
  rw [Dynamics.iteratedLieDeriv_zero]
  change Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c) (fun y : Fin 5 → ℝ ↦ y 2) x = 0
  rw [Dynamics.lieDeriv_apply, cdmInputCol2_two]

/-- Input column 2 annihilates the first drift Lie derivative of `nflcOutput1`. -/
theorem lieDeriv_cdmInputCol2_nflcOutput1_one (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput1) x = 0 := by
  rw [iteratedLieDeriv_cdmDrift_nflcOutput1_one_fun,
    Dynamics.lieDeriv_fun_sub (hasFDerivAt_coord 1 x).differentiableAt (differentiableAt_const 1),
    Dynamics.lieDeriv_apply, Dynamics.lieDeriv_fun_const, cdmInputCol2_one, sub_zero]

/-- Input column 2 annihilates the second drift Lie derivative of `nflcOutput1` (channel
decoupling). -/
theorem lieDeriv_cdmInputCol2_nflcOutput1_two (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 2 nflcOutput1) x = 0 := by
  rw [iteratedLieDeriv_cdmDrift_nflcOutput1_two_fun, lieDeriv_cdmDrift_one, cdmInputCol2_zero,
    cdmInputCol2_one, cdmInputCol2_two, cdmInputCol2_three]
  ring

/-- Channel 1 (`nflcOutput1`, $u_1 = E_{FD}$) has nonlinear relative degree `3` on the open locus
`{x | nflcGamma1 c x ≠ 0}`. -/
theorem nflcOutput1_hasNonlinearRelativeDegreeOn (c : CDMParams) :
    Dynamics.HasNonlinearRelativeDegreeOn (cdmDrift c) (fun _ ↦ cdmInputCol1 c) nflcOutput1
      {x | nflcGamma1 c x ≠ 0} 3 := by
  refine ⟨by norm_num, fun k hk x _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · exact lieDeriv_cdmInputCol1_nflcOutput1_zero c x
    · exact lieDeriv_cdmInputCol1_nflcOutput1_one c x
  · change Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 2 nflcOutput1) x ≠ 0
    rw [lieDeriv_cdmInputCol1_nflcOutput1_two]
    exact hx

/-- Zeroth drift Lie derivative of `nflcOutput2` is $T_m = x_3$. -/
theorem iteratedLieDeriv_cdmDrift_nflcOutput2_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 0 nflcOutput2 x = x 3 := by rfl

/-- First drift Lie derivative of `nflcOutput2` is $f_{41} x_3 + f_{42} x_4$. -/
theorem iteratedLieDeriv_cdmDrift_nflcOutput2_one (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput2 x = c.f41 * x 3 + c.f42 * x 4 := by
  rw [Dynamics.iteratedLieDeriv_one]
  change Dynamics.lieDeriv (cdmDrift c) (fun y : Fin 5 → ℝ ↦ y 3) x = _
  rw [Dynamics.lieDeriv_apply, cdmDrift_three]

private lemma iteratedLieDeriv_cdmDrift_nflcOutput2_one_fun (c : CDMParams) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput2 =
      fun y : Fin 5 → ℝ ↦ c.f41 * y 3 + c.f42 * y 4 :=
  funext (iteratedLieDeriv_cdmDrift_nflcOutput2_one c)

private lemma lieDeriv_nflcOutput2_one (c : CDMParams) (V : (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv V (Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput2) x =
      c.f41 * V x 3 + c.f42 * V x 4 := by
  rw [iteratedLieDeriv_cdmDrift_nflcOutput2_one_fun,
    Dynamics.lieDeriv_fun_add ((hasFDerivAt_coord 3 x).differentiableAt.const_mul c.f41)
      ((hasFDerivAt_coord 4 x).differentiableAt.const_mul c.f42),
    Dynamics.lieDeriv_fun_const_mul, Dynamics.lieDeriv_fun_const_mul,
    Dynamics.lieDeriv_apply, Dynamics.lieDeriv_apply]

/-- Second drift Lie derivative of `nflcOutput2` equals `nflcSigma2 c x`. -/
theorem iteratedLieDeriv_cdmDrift_nflcOutput2_two (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.iteratedLieDeriv (cdmDrift c) 2 nflcOutput2 x = nflcSigma2 c x := by
  rw [Dynamics.iteratedLieDeriv_succ, lieDeriv_nflcOutput2_one, cdmDrift_three, cdmDrift_four,
    nflcSigma2_apply]
  ring

/-- Input column 1 annihilates the zeroth drift Lie derivative of `nflcOutput2`. -/
theorem lieDeriv_cdmInputCol1_nflcOutput2_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 0 nflcOutput2) x = 0 := by
  rw [Dynamics.iteratedLieDeriv_zero]
  change Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c) (fun y : Fin 5 → ℝ ↦ y 3) x = 0
  rw [Dynamics.lieDeriv_apply, cdmInputCol1_three]

/-- Input column 1 annihilates the first drift Lie derivative of `nflcOutput2` (channel
decoupling). -/
theorem lieDeriv_cdmInputCol1_nflcOutput2_one (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol1 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput2) x = 0 := by
  rw [lieDeriv_nflcOutput2_one, cdmInputCol1_three, cdmInputCol1_four]
  ring

/-- Input column 2 annihilates the zeroth drift Lie derivative of `nflcOutput2`. -/
theorem lieDeriv_cdmInputCol2_nflcOutput2_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 0 nflcOutput2) x = 0 := by
  rw [Dynamics.iteratedLieDeriv_zero]
  change Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c) (fun y : Fin 5 → ℝ ↦ y 3) x = 0
  rw [Dynamics.lieDeriv_apply, cdmInputCol2_three]

/-- Input column 2 applied to the first drift Lie derivative of `nflcOutput2` gives
`nflcGamma2 c`. -/
theorem lieDeriv_cdmInputCol2_nflcOutput2_one (c : CDMParams) (x : Fin 5 → ℝ) :
    Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput2) x = nflcGamma2 c := by
  rw [lieDeriv_nflcOutput2_one, cdmInputCol2_three, cdmInputCol2_four, nflcGamma2_apply]
  ring

/-- When `nflcGamma2 c ≠ 0`, channel 2 (`nflcOutput2`, $u_2 = u_T$) has global nonlinear relative
degree `2` on `Set.univ`. -/
theorem nflcOutput2_hasNonlinearRelativeDegreeOn (c : CDMParams) (hgamma2 : nflcGamma2 c ≠ 0) :
    Dynamics.HasNonlinearRelativeDegreeOn (cdmDrift c) (fun _ ↦ cdmInputCol2 c) nflcOutput2
      Set.univ 2 := by
  refine ⟨by norm_num, fun k hk x _ ↦ ?_, fun x _ ↦ ?_⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    exact lieDeriv_cdmInputCol2_nflcOutput2_zero c x
  · change Dynamics.lieDeriv (fun _ ↦ cdmInputCol2 c)
      (Dynamics.iteratedLieDeriv (cdmDrift c) 1 nflcOutput2) x ≠ 0
    rw [lieDeriv_cdmInputCol2_nflcOutput2_one]
    exact hgamma2

/-- Total vector relative degree $r_1 + r_2 = 3 + 2 = 5 = \dim_{\mathbb{R}}(\mathbb{R}^5)$,
leaving zero internal dynamics whenever both channels have nonvanishing decoupling. -/
theorem nflc_total_relative_degree (c : CDMParams) {x : Fin 5 → ℝ}
    (h1 : nflcGamma1 c x ≠ 0) (h2 : nflcGamma2 c ≠ 0) :
    Dynamics.HasNonlinearRelativeDegreeOn (cdmDrift c) (fun _ ↦ cdmInputCol1 c)
        nflcOutput1 {y | nflcGamma1 c y ≠ 0} 3 ∧
      Dynamics.HasNonlinearRelativeDegreeOn (cdmDrift c) (fun _ ↦ cdmInputCol2 c)
        nflcOutput2 Set.univ 2 ∧
      (∀ r₁ r₂,
        Dynamics.HasNonlinearRelativeDegreeOn (cdmDrift c) (fun _ ↦ cdmInputCol1 c)
          nflcOutput1 {y | nflcGamma1 c y ≠ 0} r₁ →
        Dynamics.HasNonlinearRelativeDegreeOn (cdmDrift c) (fun _ ↦ cdmInputCol2 c)
          nflcOutput2 Set.univ r₂ →
        r₁ + r₂ = Module.finrank ℝ (Fin 5 → ℝ)) := by
  have hr1 := nflcOutput1_hasNonlinearRelativeDegreeOn c
  have hr2 := nflcOutput2_hasNonlinearRelativeDegreeOn c h2
  refine ⟨hr1, hr2, fun r₁ r₂ h_r1 h_r2 ↦ ?_⟩
  rw [← hr1.unique h_r1 ⟨x, h1⟩, ← hr2.unique h_r2 ⟨x, Set.mem_univ x⟩, Module.finrank_fin_fun]

/-! ### 3. Coordinate Transformation, Jacobian, and Local Diffeomorphism -/

/-- Feedback-linearizing state coordinate transformation $z = T(x) \in \mathbb{R}^5$ defined by
$[\delta, \omega - 1, f_2(x), T_m, f_{41} T_m + f_{42} G_V]^{\mathrm{T}}$. -/
noncomputable def nflcTransform (c : CDMParams) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![x 2, x 1 - 1, cdmDrift c x 1, x 3, c.f41 * x 3 + c.f42 * x 4]

/-- Definitional equation for `nflcTransform`. -/
theorem nflcTransform_def (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x = ![x 2, x 1 - 1, cdmDrift c x 1, x 3, c.f41 * x 3 + c.f42 * x 4] := by
  rfl

@[simp, grind =]
theorem nflcTransform_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x = ![x 2, x 1 - 1, cdmDrift c x 1, x 3, c.f41 * x 3 + c.f42 * x 4] := by
  rfl

/-- `nflcTransform c x` coincides componentwise with the normal output-derivative coordinates of
`nflcOutput1` (orders `0, 1, 2`) and `nflcOutput2` (orders `0, 1`). -/
theorem nflcTransform_eq_normalOutputCoord (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x =
      ![Dynamics.normalOutputCoord (cdmDrift c) nflcOutput1 3 x 0,
        Dynamics.normalOutputCoord (cdmDrift c) nflcOutput1 3 x 1,
        Dynamics.normalOutputCoord (cdmDrift c) nflcOutput1 3 x 2,
        Dynamics.normalOutputCoord (cdmDrift c) nflcOutput2 2 x 0,
        Dynamics.normalOutputCoord (cdmDrift c) nflcOutput2 2 x 1] := by
  ext i
  fin_cases i
  · rfl
  · exact (iteratedLieDeriv_cdmDrift_nflcOutput1_one c x).symm
  · exact (iteratedLieDeriv_cdmDrift_nflcOutput1_two c x).symm
  · rfl
  · exact (iteratedLieDeriv_cdmDrift_nflcOutput2_one c x).symm

/-- `nflcTransform c` is globally $C^\infty$ smooth (real analytic) on $\mathbb{R}^5$. -/
theorem contDiff_nflcTransform (c : CDMParams) : ContDiff ℝ ⊤ (nflcTransform c) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_coord 2
  · exact (contDiff_coord 1).sub contDiff_const
  · exact (contDiff_coord 1).comp (contDiff_cdmDrift c)
  · exact contDiff_coord 3
  · exact ((contDiff_const (c := c.f41)).mul (contDiff_coord 3)).add
      ((contDiff_const (c := c.f42)).mul (contDiff_coord 4))

/-- Explicit $5 \times 5$ Jacobian matrix $DT(x)$ of `nflcTransform c` at $x$. -/
noncomputable def nflcJacobian (c : CDMParams) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let θ := x 2 - c.alpha
  let cs := Real.cos θ
  let sn := Real.sin θ
  let j20 := 2 * c.f21 * x 0 + c.f22 * cs + c.f23 * sn
  let j22 := -c.f22 * x 0 * sn + c.f23 * x 0 * cs + c.f24 * (cs ^ 2 - sn ^ 2) -
    2 * c.f25 * cs * sn + 2 * c.f26 * sn * cs
  Matrix.of
    ![![0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0],
      ![j20, c.f27, j22, c.f28, 0],
      ![0, 0, 0, 1, 0],
      ![0, 0, 0, c.f41, c.f42]]

/-- Definitional equation for `nflcJacobian`. -/
theorem nflcJacobian_def (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcJacobian c x =
      let θ := x 2 - c.alpha
      let cs := Real.cos θ
      let sn := Real.sin θ
      let j20 := 2 * c.f21 * x 0 + c.f22 * cs + c.f23 * sn
      let j22 := -c.f22 * x 0 * sn + c.f23 * x 0 * cs + c.f24 * (cs ^ 2 - sn ^ 2) -
        2 * c.f25 * cs * sn + 2 * c.f26 * sn * cs
      Matrix.of
        ![![0, 0, 1, 0, 0],
          ![0, 1, 0, 0, 0],
          ![j20, c.f27, j22, c.f28, 0],
          ![0, 0, 0, 1, 0],
          ![0, 0, 0, c.f41, c.f42]] := by
  rfl

@[simp, grind =]
theorem nflcJacobian_apply (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcJacobian c x =
      Matrix.of
        ![![0, 0, 1, 0, 0],
          ![0, 1, 0, 0, 0],
          ![2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
              c.f23 * Real.sin (x 2 - c.alpha),
            c.f27,
            -c.f22 * x 0 * Real.sin (x 2 - c.alpha) + c.f23 * x 0 * Real.cos (x 2 - c.alpha) +
              c.f24 * (Real.cos (x 2 - c.alpha) ^ 2 - Real.sin (x 2 - c.alpha) ^ 2) -
              2 * c.f25 * Real.cos (x 2 - c.alpha) * Real.sin (x 2 - c.alpha) +
              2 * c.f26 * Real.sin (x 2 - c.alpha) * Real.cos (x 2 - c.alpha),
            c.f28, 0],
          ![0, 0, 0, 1, 0],
          ![0, 0, 0, c.f41, c.f42]] := by
  rfl

/-- Exact Fréchet derivative of `nflcTransform c` at `x` given by `nflcJacobian c x`. -/
theorem hasFDerivAt_nflcTransform (c : CDMParams) (x : Fin 5 → ℝ) :
    HasFDerivAt (nflcTransform c)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (nflcJacobian c x))) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · exact (hasFDerivAt_coord 2 x).congr_fderiv (by
      ext v; simp [dotProduct, Fin.sum_univ_five])
  · exact ((hasFDerivAt_coord 1 x).sub_const 1).congr_fderiv (by
      ext v; simp [dotProduct, Fin.sum_univ_five])
  · exact (hasFDerivAt_cdmDrift_one c x).congr_fderiv (by
      ext v; simp [cdmDriftOneGrad, dotProduct, Fin.sum_univ_five])
  · exact (hasFDerivAt_coord 3 x).congr_fderiv (by
      ext v; simp [dotProduct, Fin.sum_univ_five])
  · exact (((hasFDerivAt_coord 3 x).const_mul c.f41).add
      ((hasFDerivAt_coord 4 x).const_mul c.f42)).congr_fderiv (by
        ext v; simp [dotProduct, Fin.sum_univ_five])

private def nflcJacRowEquiv : Fin 5 ≃ Fin 5 where
  toFun
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 2
  invFun
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 2
    | 4 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def nflcJacColEquiv : Fin 5 ≃ Fin 5 where
  toFun
    | 0 => 2
    | 1 => 1
    | 2 => 3
    | 3 => 4
    | 4 => 0
  invFun
    | 0 => 4
    | 1 => 1
    | 2 => 0
    | 3 => 2
    | 4 => 3
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Explicit determinant of `nflcJacobian c x` (note the minus sign from swapping rows `0` and
`2`). -/
theorem nflcJacobian_det (c : CDMParams) (x : Fin 5 → ℝ) :
    (nflcJacobian c x).det =
      -(c.f42 * (2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
        c.f23 * Real.sin (x 2 - c.alpha))) := by
  let J := nflcJacobian c x
  let Q := J.submatrix nflcJacRowEquiv nflcJacColEquiv
  let σ : Equiv.Perm (Fin 5) := nflcJacColEquiv.trans nflcJacRowEquiv.symm
  have hσ_eq : σ = Equiv.swap 0 4 := by
    ext i
    fin_cases i <;> rfl
  have hσ_sign : Equiv.Perm.sign σ = -1 := by
    rw [hσ_eq, Equiv.Perm.sign_swap (by decide)]
  have hQ_det : Q.det = -J.det := by
    have hsub : Q = (J.submatrix nflcJacRowEquiv nflcJacRowEquiv).submatrix id σ := by
      ext i j
      simp [Q, σ]
    rw [hsub, Matrix.det_permute', hσ_sign, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one, Matrix.det_submatrix_equiv_self]
    ring
  have hQt_tri : Qᵀ.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> rfl
  have hQ_prod : Q.det = ∏ i : Fin 5, Q i i := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hQt_tri]
    rfl
  have hprod : ∏ i : Fin 5, Q i i =
      c.f42 * (2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
        c.f23 * Real.sin (x 2 - c.alpha)) := by
    rw [Fin.prod_univ_five]
    change (1 : ℝ) * 1 * 1 * c.f42 *
        (2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
          c.f23 * Real.sin (x 2 - c.alpha)) = _
    ring
  linarith [hQ_det, hQ_prod, hprod]

/-- Factoring `(nflcJacobian c x).det` through the channel-1 decoupling coefficient `nflcGamma1`
when `c.g11 ≠ 0`. -/
theorem nflcJacobian_det_eq_gamma (c : CDMParams) (x : Fin 5 → ℝ) (hg11 : c.g11 ≠ 0) :
    (nflcJacobian c x).det = -(c.f42 / c.g11) * nflcGamma1 c x := by
  rw [nflcJacobian_det, nflcGamma1_apply]
  field_simp [hg11]

/-- Bijectivity of `fderiv ℝ (nflcTransform c) x` whenever `c.f42 ≠ 0` and
`2 * c.f21 * x 0 + c.f22 * cos(x 2 - α) + c.f23 * sin(x 2 - α) ≠ 0`. -/
theorem fderiv_nflcTransform_bijective (c : CDMParams) (x : Fin 5 → ℝ) (hf42 : c.f42 ≠ 0)
    (hreg : 2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
      c.f23 * Real.sin (x 2 - c.alpha) ≠ 0) :
    Function.Bijective (fderiv ℝ (nflcTransform c) x) := by
  rw [(hasFDerivAt_nflcTransform c x).fderiv]
  have hdet0 : (nflcJacobian c x).det ≠ 0 := by
    rw [nflcJacobian_det]
    exact neg_ne_zero.mpr (mul_ne_zero hf42 hreg)
  have hunit : IsUnit (nflcJacobian c x).det := Ne.isUnit hdet0
  refine ⟨Matrix.mulVec_injective_of_det_ne_zero hdet0, fun y ↦
    ⟨(nflcJacobian c x)⁻¹ *ᵥ y, ?_⟩⟩
  change nflcJacobian c x *ᵥ ((nflcJacobian c x)⁻¹ *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Local $C^\infty$ diffeomorphism around any regular state `x` with `c.f42 ≠ 0` and
`2 * c.f21 * x 0 + c.f22 * cos(x 2 - α) + c.f23 * sin(x 2 - α) ≠ 0`. -/
theorem exists_localDiffeomorph_nflcTransform (c : CDMParams) (x : Fin 5 → ℝ) (hf42 : c.f42 ≠ 0)
    (hreg : 2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
      c.f23 * Real.sin (x 2 - c.alpha) ≠ 0) :
    ∃ Θ : OpenPartialHomeomorph (Fin 5 → ℝ) (Fin 5 → ℝ),
      (Θ : (Fin 5 → ℝ) → (Fin 5 → ℝ)) = nflcTransform c ∧
      x ∈ Θ.source ∧
      nflcTransform c x ∈ Θ.target ∧
      ContDiffOn ℝ ⊤ Θ.symm Θ.target := by
  have hbij := fderiv_nflcTransform_bijective c x hf42 hreg
  let e : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ (nflcTransform c) x : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ))
      hbij).toContinuousLinearEquiv
  have he : HasFDerivAt (nflcTransform c) (e : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) x := by
    change HasFDerivAt (nflcTransform c) (fderiv ℝ (nflcTransform c) x) x
    exact (contDiff_nflcTransform c).contDiffAt.differentiableAt (by simp) |>.hasFDerivAt
  have hcd : ContDiffAt ℝ ⊤ (nflcTransform c) x := (contDiff_nflcTransform c).contDiffAt
  let Θ := hcd.toOpenPartialHomeomorph (nflcTransform c) he (by simp)
  have hstrict : HasStrictFDerivAt (nflcTransform c) (e : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ)) x :=
    hcd.hasStrictFDerivAt he (by simp)
  exact ⟨Θ, rfl, hcd.mem_toOpenPartialHomeomorph_source he (by simp),
    hcd.image_mem_toOpenPartialHomeomorph_target he (by simp),
    hstrict.contDiffOn_toOpenPartialHomeomorph_symm (contDiff_nflcTransform c).contDiffOn⟩

/-! ### 4. Closed-Form Diffeomorphism on the Negative Branch and Operating Points -/

/-- Open negative-branch domain `{x | c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧ 2 * c.f21 * x 0 + ... < 0}`
where the quadratic coordinate $z_3$ is globally invertible by its negative square-root branch. -/
def nflcNegBranchDomain (c : CDMParams) : TopologicalSpace.Opens (Fin 5 → ℝ) where
  carrier :=
    {x : Fin 5 → ℝ |
      c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧
        2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
          c.f23 * Real.sin (x 2 - c.alpha) < 0}
  is_open' := by
    refine isOpen_const.and (isOpen_const.and (isOpen_lt ?_ continuous_const))
    exact (((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_apply 2).sub continuous_const)))).add
      (continuous_const.mul (Real.continuous_sin.comp
        ((continuous_apply 2).sub continuous_const))))

/-- Definitional equation for `nflcNegBranchDomain`. -/
theorem nflcNegBranchDomain_def (c : CDMParams) :
    (nflcNegBranchDomain c : Set (Fin 5 → ℝ)) =
      {x : Fin 5 → ℝ |
        c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧
          2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
            c.f23 * Real.sin (x 2 - c.alpha) < 0} := by
  rfl

@[simp, grind =]
theorem mem_nflcNegBranchDomain_iff (c : CDMParams) (x : Fin 5 → ℝ) :
    x ∈ nflcNegBranchDomain c ↔
      c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧
        2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
          c.f23 * Real.sin (x 2 - c.alpha) < 0 :=
  Iff.rfl

/-- Quadratic discriminant $\Delta(z) = (f_{22}\cos(z_0-\alpha) + f_{23}\sin(z_0-\alpha))^2 +
4 f_{21} (z_2 - c_0(z))$ for inverting `nflcTransform c`. -/
noncomputable def nflcNegBranchDisc (c : CDMParams) (z : Fin 5 → ℝ) : ℝ :=
  let θ := z 0 - c.alpha
  let cs := Real.cos θ
  let sn := Real.sin θ
  let b := c.f22 * cs + c.f23 * sn
  let c0 := c.f24 * sn * cs + c.f25 * cs ^ 2 + c.f26 * sn ^ 2 + c.f27 * (z 1 + 1) + c.f28 * z 3
  b ^ 2 + 4 * c.f21 * (z 2 - c0)

/-- Definitional equation for `nflcNegBranchDisc`. -/
theorem nflcNegBranchDisc_def (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchDisc c z =
      (c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) ^ 2 +
        4 * c.f21 *
          (z 2 -
            (c.f24 * Real.sin (z 0 - c.alpha) * Real.cos (z 0 - c.alpha) +
              c.f25 * Real.cos (z 0 - c.alpha) ^ 2 +
              c.f26 * Real.sin (z 0 - c.alpha) ^ 2 +
              c.f27 * (z 1 + 1) + c.f28 * z 3)) := by
  rfl

@[simp, grind =]
theorem nflcNegBranchDisc_apply (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchDisc c z =
      (c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) ^ 2 +
        4 * c.f21 *
          (z 2 -
            (c.f24 * Real.sin (z 0 - c.alpha) * Real.cos (z 0 - c.alpha) +
              c.f25 * Real.cos (z 0 - c.alpha) ^ 2 +
              c.f26 * Real.sin (z 0 - c.alpha) ^ 2 +
              c.f27 * (z 1 + 1) + c.f28 * z 3)) := by
  rfl

private lemma contDiff_nflcNegBranchDisc (c : CDMParams) :
    ContDiff ℝ ⊤ (nflcNegBranchDisc c) := by
  have hfun : nflcNegBranchDisc c = fun z : Fin 5 → ℝ ↦
      (c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) ^ 2 +
        4 * c.f21 *
          (z 2 -
            (c.f24 * Real.sin (z 0 - c.alpha) * Real.cos (z 0 - c.alpha) +
              c.f25 * Real.cos (z 0 - c.alpha) ^ 2 +
              c.f26 * Real.sin (z 0 - c.alpha) ^ 2 +
              c.f27 * (z 1 + 1) + c.f28 * z 3)) :=
    funext (nflcNegBranchDisc_apply c)
  rw [hfun]
  have hcos : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ Real.cos (z 0 - c.alpha)) :=
    Real.contDiff_cos.comp ((contDiff_coord 0).sub contDiff_const)
  have hsin : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ Real.sin (z 0 - c.alpha)) :=
    Real.contDiff_sin.comp ((contDiff_coord 0).sub contDiff_const)
  have hb :=
    ((contDiff_const (c := c.f22)).mul hcos).add ((contDiff_const (c := c.f23)).mul hsin)
  have hc0 : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦
      c.f24 * Real.sin (z 0 - c.alpha) * Real.cos (z 0 - c.alpha) +
        c.f25 * Real.cos (z 0 - c.alpha) ^ 2 +
        c.f26 * Real.sin (z 0 - c.alpha) ^ 2 +
        c.f27 * (z 1 + 1) + c.f28 * z 3) := by
    have h1 : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦
        c.f24 * Real.sin (z 0 - c.alpha) * Real.cos (z 0 - c.alpha)) :=
      ((contDiff_const (c := c.f24)).mul hsin).mul hcos
    have h2 : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ c.f25 * Real.cos (z 0 - c.alpha) ^ 2) :=
      (contDiff_const (c := c.f25)).mul (hcos.pow 2)
    have h3 : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ c.f26 * Real.sin (z 0 - c.alpha) ^ 2) :=
      (contDiff_const (c := c.f26)).mul (hsin.pow 2)
    have h4 : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ c.f27 * (z 1 + 1)) :=
      (contDiff_const (c := c.f27)).mul ((contDiff_coord 1).add (contDiff_const (c := (1 : ℝ))))
    have h5 : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ c.f28 * z 3) :=
      (contDiff_const (c := c.f28)).mul (contDiff_coord 3)
    exact (((h1.add h2).add h3).add h4).add h5
  exact (hb.pow 2).add ((contDiff_const (c := 4 * c.f21)).mul ((contDiff_coord 2).sub hc0))

/-- Open target region `{z | c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧ 0 < nflcNegBranchDisc c z}` of
`nflcTransform c` on `nflcNegBranchDomain c`. -/
def nflcNegBranchTarget (c : CDMParams) : TopologicalSpace.Opens (Fin 5 → ℝ) where
  carrier := {z : Fin 5 → ℝ | c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧ 0 < nflcNegBranchDisc c z}
  is_open' := isOpen_const.and (isOpen_const.and
    (isOpen_lt continuous_const (contDiff_nflcNegBranchDisc c).continuous))

/-- Definitional equation for `nflcNegBranchTarget`. -/
theorem nflcNegBranchTarget_def (c : CDMParams) :
    (nflcNegBranchTarget c : Set (Fin 5 → ℝ)) =
      {z : Fin 5 → ℝ | c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧ 0 < nflcNegBranchDisc c z} := by
  rfl

@[simp, grind =]
theorem mem_nflcNegBranchTarget_iff (c : CDMParams) (z : Fin 5 → ℝ) :
    z ∈ nflcNegBranchTarget c ↔ c.f21 ≠ 0 ∧ c.f42 ≠ 0 ∧ 0 < nflcNegBranchDisc c z :=
  Iff.rfl

/-- Explicit closed-form inverse of `nflcTransform c` on `nflcNegBranchTarget c`. -/
noncomputable def nflcNegBranchInv (c : CDMParams) (z : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![(-(c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) -
      Real.sqrt (nflcNegBranchDisc c z)) / (2 * c.f21),
    z 1 + 1,
    z 0,
    z 3,
    (z 4 - c.f41 * z 3) / c.f42]

/-- Definitional equation for `nflcNegBranchInv`. -/
theorem nflcNegBranchInv_def (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchInv c z =
      ![(-(c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) -
          Real.sqrt (nflcNegBranchDisc c z)) / (2 * c.f21),
        z 1 + 1,
        z 0,
        z 3,
        (z 4 - c.f41 * z 3) / c.f42] := by
  rfl

@[simp, grind =]
theorem nflcNegBranchInv_apply (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchInv c z =
      ![(-(c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) -
          Real.sqrt (nflcNegBranchDisc c z)) / (2 * c.f21),
        z 1 + 1,
        z 0,
        z 3,
        (z 4 - c.f41 * z 3) / c.f42] := by
  rfl

private lemma nflcNegBranchDisc_comp (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcNegBranchDisc c (nflcTransform c x) =
      (2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
        c.f23 * Real.sin (x 2 - c.alpha)) ^ 2 := by
  simp [nflcNegBranchDisc_apply, nflcTransform_apply, cdmDrift_one]
  ring

private lemma nflcNegBranchInv_zero (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchInv c z 0 =
      (-(c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) -
        Real.sqrt (nflcNegBranchDisc c z)) / (2 * c.f21) := by rfl

private lemma nflcNegBranchInv_one (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchInv c z 1 = z 1 + 1 := by rfl

private lemma nflcNegBranchInv_two (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchInv c z 2 = z 0 := by rfl

private lemma nflcNegBranchInv_three (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchInv c z 3 = z 3 := by rfl

private lemma nflcNegBranchInv_four (c : CDMParams) (z : Fin 5 → ℝ) :
    nflcNegBranchInv c z 4 = (z 4 - c.f41 * z 3) / c.f42 := by rfl

private lemma nflcTransform_zero (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x 0 = x 2 := by rfl

private lemma nflcTransform_one (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x 1 = x 1 - 1 := by rfl

private lemma nflcTransform_two (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x 2 = cdmDrift c x 1 := by rfl

private lemma nflcTransform_three (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x 3 = x 3 := by rfl

private lemma nflcTransform_four (c : CDMParams) (x : Fin 5 → ℝ) :
    nflcTransform c x 4 = c.f41 * x 3 + c.f42 * x 4 := by rfl

/-- Global $C^\infty$ diffeomorphism realized by `nflcTransform c` and its explicit closed-form
inverse `nflcNegBranchInv c` between `nflcNegBranchDomain c` and `nflcNegBranchTarget c`. -/
noncomputable def nflcNegBranchDiffeomorph (c : CDMParams) :
    nflcNegBranchDomain c ≃ₘ^⊤⟮𝓘(ℝ, Fin 5 → ℝ), 𝓘(ℝ, Fin 5 → ℝ)⟯ nflcNegBranchTarget c :=
  Diffeomorph.ofContDiffOn (nflcNegBranchDomain c) (nflcNegBranchTarget c)
    (nflcTransform c) (nflcNegBranchInv c)
    (fun x hx ↦ by
      rw [mem_nflcNegBranchTarget_iff]
      refine ⟨hx.1, hx.2.1, ?_⟩
      rw [nflcNegBranchDisc_comp]
      exact sq_pos_of_neg hx.2.2)
    (fun z hz ↦ by
      rw [mem_nflcNegBranchDomain_iff]
      refine ⟨hz.1, hz.2.1, ?_⟩
      have hsq : 0 < Real.sqrt (nflcNegBranchDisc c z) := Real.sqrt_pos.mpr hz.2.2
      rw [nflcNegBranchInv_zero, nflcNegBranchInv_two]
      have hid : 2 * c.f21 *
          ((-(c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) -
              Real.sqrt (nflcNegBranchDisc c z)) / (2 * c.f21)) +
          c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha) =
          -Real.sqrt (nflcNegBranchDisc c z) := by
        field_simp [hz.1]
        ring
      linarith)
    (fun x hx ↦ by
      have hneg := hx.2.2
      have hsqrt : Real.sqrt
          ((2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
            c.f23 * Real.sin (x 2 - c.alpha)) ^ 2) =
          -(2 * c.f21 * x 0 + c.f22 * Real.cos (x 2 - c.alpha) +
            c.f23 * Real.sin (x 2 - c.alpha)) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      ext i
      fin_cases i
      · change nflcNegBranchInv c (nflcTransform c x) 0 = x 0
        rw [nflcNegBranchInv_zero, nflcTransform_zero, nflcNegBranchDisc_comp, hsqrt]
        field_simp [hx.1]
        ring
      · change nflcNegBranchInv c (nflcTransform c x) 1 = x 1
        rw [nflcNegBranchInv_one, nflcTransform_one]
        ring
      · change nflcNegBranchInv c (nflcTransform c x) 2 = x 2
        rw [nflcNegBranchInv_two, nflcTransform_zero]
      · change nflcNegBranchInv c (nflcTransform c x) 3 = x 3
        rw [nflcNegBranchInv_three, nflcTransform_three]
      · change nflcNegBranchInv c (nflcTransform c x) 4 = x 4
        rw [nflcNegBranchInv_four, nflcTransform_four, nflcTransform_three]
        field_simp [hx.2.1]
        ring)
    (fun z hz ↦ by
      have hsq : Real.sqrt (nflcNegBranchDisc c z) ^ 2 = nflcNegBranchDisc c z :=
        Real.sq_sqrt hz.2.2.le
      ext i
      fin_cases i
      · change nflcTransform c (nflcNegBranchInv c z) 0 = z 0
        rw [nflcTransform_zero, nflcNegBranchInv_two]
      · change nflcTransform c (nflcNegBranchInv c z) 1 = z 1
        rw [nflcTransform_one, nflcNegBranchInv_one]
        ring
      · change nflcTransform c (nflcNegBranchInv c z) 2 = z 2
        rw [nflcTransform_two, cdmDrift_one, nflcNegBranchInv_zero, nflcNegBranchInv_one,
          nflcNegBranchInv_two, nflcNegBranchInv_three]
        have hd_eq :
            (c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) ^ 2 +
              4 * c.f21 *
                (z 2 -
                  (c.f24 * Real.sin (z 0 - c.alpha) * Real.cos (z 0 - c.alpha) +
                    c.f25 * Real.cos (z 0 - c.alpha) ^ 2 +
                    c.f26 * Real.sin (z 0 - c.alpha) ^ 2 +
                    c.f27 * (z 1 + 1) + c.f28 * z 3)) =
              Real.sqrt (nflcNegBranchDisc c z) ^ 2 :=
          (nflcNegBranchDisc_apply c z).symm.trans hsq.symm
        field_simp [hz.1]
        linear_combination -hd_eq
      · change nflcTransform c (nflcNegBranchInv c z) 3 = z 3
        rw [nflcTransform_three, nflcNegBranchInv_three]
      · change nflcTransform c (nflcNegBranchInv c z) 4 = z 4
        rw [nflcTransform_four, nflcNegBranchInv_three, nflcNegBranchInv_four]
        field_simp [hz.2.1]
        ring)
    (contDiff_nflcTransform c).contDiffOn
    (by
      rw [contDiffOn_pi]
      intro i
      fin_cases i
      · change ContDiffOn ℝ ⊤ (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 0)
          (nflcNegBranchTarget c)
        have hfun : (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 0) =
            fun z : Fin 5 → ℝ ↦
              (-(c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)) -
                Real.sqrt (nflcNegBranchDisc c z)) / (2 * c.f21) :=
          funext (nflcNegBranchInv_zero c)
        rw [hfun]
        have hcos : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ Real.cos (z 0 - c.alpha)) :=
          Real.contDiff_cos.comp ((contDiff_coord 0).sub contDiff_const)
        have hsin : ContDiff ℝ ⊤ (fun z : Fin 5 → ℝ ↦ Real.sin (z 0 - c.alpha)) :=
          Real.contDiff_sin.comp ((contDiff_coord 0).sub contDiff_const)
        have hb : ContDiffOn ℝ ⊤
            (fun z : Fin 5 → ℝ ↦
              -(c.f22 * Real.cos (z 0 - c.alpha) + c.f23 * Real.sin (z 0 - c.alpha)))
            (nflcNegBranchTarget c) :=
          (((contDiff_const (c := c.f22)).mul hcos).add
            ((contDiff_const (c := c.f23)).mul hsin)).neg.contDiffOn
        have hsq : ContDiffOn ℝ ⊤ (fun z : Fin 5 → ℝ ↦ Real.sqrt (nflcNegBranchDisc c z))
            (nflcNegBranchTarget c) := fun z hz ↦
          ((contDiff_nflcNegBranchDisc c).contDiffAt.sqrt hz.2.2.ne').contDiffWithinAt
        exact (hb.sub hsq).div_const (2 * c.f21)
      · change ContDiffOn ℝ ⊤ (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 1)
          (nflcNegBranchTarget c)
        have hfun : (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 1) = fun z : Fin 5 → ℝ ↦ z 1 + 1 :=
          funext (nflcNegBranchInv_one c)
        rw [hfun]
        exact ((contDiff_coord 1).add (contDiff_const (c := (1 : ℝ)))).contDiffOn
      · change ContDiffOn ℝ ⊤ (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 2)
          (nflcNegBranchTarget c)
        have hfun : (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 2) = fun z : Fin 5 → ℝ ↦ z 0 :=
          funext (nflcNegBranchInv_two c)
        rw [hfun]
        exact (contDiff_coord 0).contDiffOn
      · change ContDiffOn ℝ ⊤ (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 3)
          (nflcNegBranchTarget c)
        have hfun : (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 3) = fun z : Fin 5 → ℝ ↦ z 3 :=
          funext (nflcNegBranchInv_three c)
        rw [hfun]
        exact (contDiff_coord 3).contDiffOn
      · change ContDiffOn ℝ ⊤ (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 4)
          (nflcNegBranchTarget c)
        have hfun : (fun z : Fin 5 → ℝ ↦ nflcNegBranchInv c z 4) =
            fun z : Fin 5 → ℝ ↦ (z 4 - c.f41 * z 3) / c.f42 :=
          funext (nflcNegBranchInv_four c)
        rw [hfun]
        exact (((contDiff_coord 4).sub
          ((contDiff_const (c := c.f41)).mul (contDiff_coord 3))).div_const c.f42).contDiffOn)

@[simp, grind =]
theorem coe_nflcNegBranchDiffeomorph_apply (c : CDMParams) (x : nflcNegBranchDomain c) :
    ((nflcNegBranchDiffeomorph c x : nflcNegBranchTarget c) : Fin 5 → ℝ) = nflcTransform c x :=
  Diffeomorph.coe_ofContDiffOn_apply (nflcNegBranchDomain c) (nflcNegBranchTarget c)
    _ _ _ _ _ _ _ _ x

@[simp, grind =]
theorem coe_nflcNegBranchDiffeomorph_symm_apply (c : CDMParams) (z : nflcNegBranchTarget c) :
    (((nflcNegBranchDiffeomorph c).symm z : nflcNegBranchDomain c) : Fin 5 → ℝ) =
      nflcNegBranchInv c z :=
  Diffeomorph.coe_ofContDiffOn_symm_apply (nflcNegBranchDomain c) (nflcNegBranchTarget c)
    _ _ _ _ _ _ _ _ z

/-- Benchmark Operating Point I (nominal operating condition) state
$[E'_{q0}, \omega_0, \delta_0, T_{m0}, G_{V0}]^{\mathrm{T}} =
[1.1925, 1, 1, 1.0012, 1.0012]^{\mathrm{T}}$. -/
def benchmarkOpPointI : Fin 5 → ℝ := ![1.1925, 1, 1, 1.0012, 1.0012]

/-- Definitional equation for `benchmarkOpPointI`. -/
theorem benchmarkOpPointI_def :
    benchmarkOpPointI = ![1.1925, 1, 1, 1.0012, 1.0012] := by rfl

/-- Benchmark Operating Point II (increased machine loading) state
$[E'_{q0}, \omega_0, \delta_0, T_{m0}, G_{V0}]^{\mathrm{T}} =
[1.6078, 1, 0.88676, 1.34899, 1.34899]^{\mathrm{T}}$. -/
def benchmarkOpPointII : Fin 5 → ℝ := ![1.6078, 1, 0.88676, 1.34899, 1.34899]

/-- Definitional equation for `benchmarkOpPointII`. -/
theorem benchmarkOpPointII_def :
    benchmarkOpPointII = ![1.6078, 1, 0.88676, 1.34899, 1.34899] := by rfl

private lemma benchmark_alpha_bounds :
    (0.062 : ℝ) < benchmarkCDMParams.alpha ∧ benchmarkCDMParams.alpha < 0.0622 := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have ha_eq : benchmarkCDMParams.alpha = 3.5598 * Real.pi / 180 := by
    rw [benchmarkCDMParams_def]
  rw [ha_eq]
  constructor <;> linarith

private lemma benchmark_f21_eq : benchmarkCDMParams.f21 = -0.0101 := by
  rw [benchmarkCDMParams_def]

private lemma benchmark_f22_eq : benchmarkCDMParams.f22 = 0.0171 := by
  rw [benchmarkCDMParams_def]

private lemma benchmark_f23_eq : benchmarkCDMParams.f23 = -0.3269 := by
  rw [benchmarkCDMParams_def]

private lemma benchmark_f42_eq : benchmarkCDMParams.f42 = 2 := by
  rw [benchmarkCDMParams_def]

private lemma sin_ge_half_of_angle_mem {δ : ℝ} (hlo : (0.8 : ℝ) ≤ δ) (hhi : δ ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.sin (δ - benchmarkCDMParams.alpha) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  obtain ⟨ha_lo, ha_hi⟩ := benchmark_alpha_bounds
  have hθ_lo : Real.pi / 6 ≤ δ - benchmarkCDMParams.alpha := by linarith
  have hθ_hi : δ - benchmarkCDMParams.alpha ≤ Real.pi / 2 := by linarith
  rw [← Real.sin_pi_div_six]
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨by linarith, by linarith⟩ ⟨by linarith, hθ_hi⟩ hθ_lo

/-- Benchmark Operating Point I lies inside `nflcNegBranchDomain benchmarkCDMParams`. -/
theorem benchmarkOpPointI_mem_nflcNegBranchDomain :
    benchmarkOpPointI ∈ nflcNegBranchDomain benchmarkCDMParams := by
  have hx0 : benchmarkOpPointI 0 = 1.1925 := by rw [benchmarkOpPointI_def]; rfl
  have hx2 : benchmarkOpPointI 2 = 1 := by rw [benchmarkOpPointI_def]; rfl
  rw [mem_nflcNegBranchDomain_iff, hx0, hx2, benchmark_f21_eq, benchmark_f22_eq,
    benchmark_f23_eq, benchmark_f42_eq]
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hcos : Real.cos (1 - benchmarkCDMParams.alpha) ≤ 1 := Real.cos_le_one _
  have hsin : (1 / 2 : ℝ) ≤ Real.sin (1 - benchmarkCDMParams.alpha) :=
    sin_ge_half_of_angle_mem (by norm_num) (by norm_num)
  linarith

/-- Benchmark Operating Point II lies inside `nflcNegBranchDomain benchmarkCDMParams`. -/
theorem benchmarkOpPointII_mem_nflcNegBranchDomain :
    benchmarkOpPointII ∈ nflcNegBranchDomain benchmarkCDMParams := by
  have hx0 : benchmarkOpPointII 0 = 1.6078 := by rw [benchmarkOpPointII_def]; rfl
  have hx2 : benchmarkOpPointII 2 = 0.88676 := by rw [benchmarkOpPointII_def]; rfl
  rw [mem_nflcNegBranchDomain_iff, hx0, hx2, benchmark_f21_eq, benchmark_f22_eq,
    benchmark_f23_eq, benchmark_f42_eq]
  refine ⟨by norm_num, by norm_num, ?_⟩
  have hcos : Real.cos (0.88676 - benchmarkCDMParams.alpha) ≤ 1 := Real.cos_le_one _
  have hsin : (1 / 2 : ℝ) ≤ Real.sin (0.88676 - benchmarkCDMParams.alpha) :=
    sin_ge_half_of_angle_mem (by norm_num) (by norm_num)
  linarith

/-! ### 5. Counterexample to Global Invertibility on $0 < \delta < \pi$ -/

private lemma benchmark_quad_linearCoeff_gt :
    (0.011 : ℝ) < benchmarkCDMParams.f22 * Real.cos (0.08 - benchmarkCDMParams.alpha) +
      benchmarkCDMParams.f23 * Real.sin (0.08 - benchmarkCDMParams.alpha) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  obtain ⟨ha_lo, ha_hi⟩ := benchmark_alpha_bounds
  set θ : ℝ := 0.08 - benchmarkCDMParams.alpha
  have hθ_def : θ = 0.08 - benchmarkCDMParams.alpha := rfl
  have hθ_nn : 0 ≤ θ := by linarith
  have hθ_le : θ ≤ 0.018 := by linarith
  have hθ_pi2 : θ ≤ Real.pi / 2 := by linarith
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith)
  have hsin_le : Real.sin θ ≤ 0.018 := (Real.sin_le hθ_nn).trans hθ_le
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ_pi2⟩
  have hcs2 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcos_gt : (0.99 : ℝ) < Real.cos θ := by nlinarith
  rw [benchmark_f22_eq, benchmark_f23_eq]
  nlinarith

/-- Counterexample refuting global invertibility of `nflcTransform benchmarkCDMParams` on
`{x | 0 < x 2 ∧ x 2 < Real.pi}` ($0^\circ < \delta < 180^\circ$): exhibits distinct
positive-$E'_q$ states `x₁ ≠ x₂` at $\delta = 0.08 \in (0, \pi)$ with identical image under
`nflcTransform benchmarkCDMParams`, and a positive-$E'_q$ fold state `xStar` in
$0 < \delta < \pi$ where both `nflcGamma1` and `(nflcJacobian benchmarkCDMParams xStar).det`
vanish. -/
theorem nflcTransform_not_globally_invertible :
    ¬ Set.InjOn (nflcTransform benchmarkCDMParams) {x : Fin 5 → ℝ | 0 < x 2 ∧ x 2 < Real.pi} ∧
    (∃ x₁ x₂ xStar : Fin 5 → ℝ,
      x₁ ≠ x₂ ∧
      0 < x₁ 0 ∧ 0 < x₁ 2 ∧ x₁ 2 < Real.pi ∧
      0 < x₂ 0 ∧ 0 < x₂ 2 ∧ x₂ 2 < Real.pi ∧
      nflcTransform benchmarkCDMParams x₁ = nflcTransform benchmarkCDMParams x₂ ∧
      0 < xStar 0 ∧ 0 < xStar 2 ∧ xStar 2 < Real.pi ∧
      nflcGamma1 benchmarkCDMParams xStar = 0 ∧
      (nflcJacobian benchmarkCDMParams xStar).det = 0) := by
  set B : ℝ :=
    benchmarkCDMParams.f22 * Real.cos (0.08 - benchmarkCDMParams.alpha) +
      benchmarkCDMParams.f23 * Real.sin (0.08 - benchmarkCDMParams.alpha)
  have hB : (0.011 : ℝ) < B := benchmark_quad_linearCoeff_gt
  have hf21 := benchmark_f21_eq
  have hpi : (0.08 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  let x₁ : Fin 5 → ℝ := ![0.2, 1, 0.08, 1, 1]
  let x₂ : Fin 5 → ℝ := ![-(B / benchmarkCDMParams.f21) - 0.2, 1, 0.08, 1, 1]
  let xStar : Fin 5 → ℝ := ![-(B / (2 * benchmarkCDMParams.f21)), 1, 0.08, 1, 1]
  have hx₁0 : x₁ 0 = 0.2 := rfl
  have hx₁2 : x₁ 2 = 0.08 := rfl
  have hx₂0 : x₂ 0 = -(B / benchmarkCDMParams.f21) - 0.2 := rfl
  have hx₂2 : x₂ 2 = 0.08 := rfl
  have hxS0 : xStar 0 = -(B / (2 * benchmarkCDMParams.f21)) := rfl
  have hxS2 : xStar 2 = 0.08 := rfl
  have hx₂_gt : (0.5 : ℝ) < x₂ 0 := by
    rw [hx₂0, hf21]
    have hdiv : -(B / (-0.0101 : ℝ)) = (10000 / 101 : ℝ) * B := by ring
    rw [hdiv]
    linarith
  have hx₂_pos : 0 < x₂ 0 := by linarith
  have hxStar_pos : 0 < xStar 0 := by
    rw [hxS0, hf21]
    have hdiv : -(B / (2 * (-0.0101 : ℝ))) = (5000 / 101 : ℝ) * B := by ring
    rw [hdiv]
    linarith
  have hne : x₁ ≠ x₂ := fun heq ↦ by
    have h0 := congrFun heq 0
    rw [hx₁0] at h0
    linarith
  have hT : nflcTransform benchmarkCDMParams x₁ = nflcTransform benchmarkCDMParams x₂ := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · change nflcTransform benchmarkCDMParams x₁ 2 = nflcTransform benchmarkCDMParams x₂ 2
      rw [nflcTransform_two, nflcTransform_two, cdmDrift_one, cdmDrift_one, hx₁0, hx₁2, hx₂0,
        hx₂2]
      have hx₁1 : x₁ 1 = 1 := rfl
      have hx₁3 : x₁ 3 = 1 := rfl
      have hx₂1 : x₂ 1 = 1 := rfl
      have hx₂3 : x₂ 3 = 1 := rfl
      rw [hx₁1, hx₁3, hx₂1, hx₂3]
      have hBdef :
          benchmarkCDMParams.f22 * Real.cos (0.08 - benchmarkCDMParams.alpha) +
            benchmarkCDMParams.f23 * Real.sin (0.08 - benchmarkCDMParams.alpha) = B := rfl
      have hf21_ne : benchmarkCDMParams.f21 ≠ 0 := by rw [hf21]; norm_num
      calc
        benchmarkCDMParams.f21 * (0.2 : ℝ) ^ 2 +
            benchmarkCDMParams.f22 * 0.2 * Real.cos (0.08 - benchmarkCDMParams.alpha) +
            benchmarkCDMParams.f23 * 0.2 * Real.sin (0.08 - benchmarkCDMParams.alpha) +
            benchmarkCDMParams.f24 * Real.sin (0.08 - benchmarkCDMParams.alpha) *
              Real.cos (0.08 - benchmarkCDMParams.alpha) +
            benchmarkCDMParams.f25 * Real.cos (0.08 - benchmarkCDMParams.alpha) ^ 2 +
            benchmarkCDMParams.f26 * Real.sin (0.08 - benchmarkCDMParams.alpha) ^ 2 +
            benchmarkCDMParams.f27 * 1 + benchmarkCDMParams.f28 * 1
          = benchmarkCDMParams.f21 * (0.2 : ℝ) ^ 2 + B * 0.2 +
              (benchmarkCDMParams.f24 * Real.sin (0.08 - benchmarkCDMParams.alpha) *
                Real.cos (0.08 - benchmarkCDMParams.alpha) +
              benchmarkCDMParams.f25 * Real.cos (0.08 - benchmarkCDMParams.alpha) ^ 2 +
              benchmarkCDMParams.f26 * Real.sin (0.08 - benchmarkCDMParams.alpha) ^ 2 +
              benchmarkCDMParams.f27 * 1 + benchmarkCDMParams.f28 * 1) := by
            linear_combination -0.2 * hBdef
        _ = benchmarkCDMParams.f21 * (-(B / benchmarkCDMParams.f21) - 0.2) ^ 2 +
              B * (-(B / benchmarkCDMParams.f21) - 0.2) +
              (benchmarkCDMParams.f24 * Real.sin (0.08 - benchmarkCDMParams.alpha) *
                Real.cos (0.08 - benchmarkCDMParams.alpha) +
              benchmarkCDMParams.f25 * Real.cos (0.08 - benchmarkCDMParams.alpha) ^ 2 +
              benchmarkCDMParams.f26 * Real.sin (0.08 - benchmarkCDMParams.alpha) ^ 2 +
              benchmarkCDMParams.f27 * 1 + benchmarkCDMParams.f28 * 1) := by
            field_simp [hf21_ne]; ring
        _ = _ := by linear_combination (-(B / benchmarkCDMParams.f21) - 0.2) * hBdef
    · rfl
    · rfl
  have hgamma : nflcGamma1 benchmarkCDMParams xStar = 0 := by
    rw [nflcGamma1_apply, hxS0, hxS2]
    have hBdef :
        benchmarkCDMParams.f22 * Real.cos (0.08 - benchmarkCDMParams.alpha) +
          benchmarkCDMParams.f23 * Real.sin (0.08 - benchmarkCDMParams.alpha) = B := rfl
    have h1 : 2 * benchmarkCDMParams.f21 ≠ 0 := by rw [hf21]; norm_num
    calc
      2 * benchmarkCDMParams.f21 * benchmarkCDMParams.g11 * (-(B / (2 * benchmarkCDMParams.f21))) +
          benchmarkCDMParams.f22 * benchmarkCDMParams.g11 *
            Real.cos (0.08 - benchmarkCDMParams.alpha) +
          benchmarkCDMParams.f23 * benchmarkCDMParams.g11 *
            Real.sin (0.08 - benchmarkCDMParams.alpha)
        = 2 * benchmarkCDMParams.f21 * benchmarkCDMParams.g11 *
            (-(B / (2 * benchmarkCDMParams.f21))) + benchmarkCDMParams.g11 * B := by
          linear_combination -benchmarkCDMParams.g11 * hBdef
      _ = 0 := by field_simp [h1]; ring
  have hdet : (nflcJacobian benchmarkCDMParams xStar).det = 0 := by
    rw [nflcJacobian_det, hxS0, hxS2]
    have hBdef :
        benchmarkCDMParams.f22 * Real.cos (0.08 - benchmarkCDMParams.alpha) +
          benchmarkCDMParams.f23 * Real.sin (0.08 - benchmarkCDMParams.alpha) = B := rfl
    have h1 : 2 * benchmarkCDMParams.f21 ≠ 0 := by rw [hf21]; norm_num
    calc
      -(benchmarkCDMParams.f42 *
          (2 * benchmarkCDMParams.f21 * (-(B / (2 * benchmarkCDMParams.f21))) +
            benchmarkCDMParams.f22 * Real.cos (0.08 - benchmarkCDMParams.alpha) +
            benchmarkCDMParams.f23 * Real.sin (0.08 - benchmarkCDMParams.alpha)))
        = -(benchmarkCDMParams.f42 *
            (2 * benchmarkCDMParams.f21 * (-(B / (2 * benchmarkCDMParams.f21))) + B)) := by
          linear_combination benchmarkCDMParams.f42 * hBdef
      _ = 0 := by field_simp [h1]; ring
  have hinj : ¬ Set.InjOn (nflcTransform benchmarkCDMParams)
      {x : Fin 5 → ℝ | 0 < x 2 ∧ x 2 < Real.pi} := fun h ↦
    hne (h ⟨by rw [hx₁2]; norm_num, by rw [hx₁2]; exact hpi⟩
      ⟨by rw [hx₂2]; norm_num, by rw [hx₂2]; exact hpi⟩ hT)
  exact ⟨hinj, x₁, x₂, xStar, hne, by rw [hx₁0]; norm_num, by rw [hx₁2]; norm_num,
    by rw [hx₁2]; exact hpi, hx₂_pos, by rw [hx₂2]; norm_num, by rw [hx₂2]; exact hpi, hT,
    hxStar_pos, by rw [hxS2]; norm_num, by rw [hxS2]; exact hpi, hgamma, hdet⟩

end Papers.arxiv_2502_10889

end
