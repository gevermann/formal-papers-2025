module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remi Abgrall, Yongle Liu, Mario Ricchiuto,
   "Positivity-preserving Well-balanced PAMPA Schemes with Global Flux quadrature for
   One-dimensional Shallow Water Models", arXiv:2510.26862 (v1),
   https://arxiv.org/abs/2510.26862. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shallow Water Balance Laws and the PAMPA Quadratic Approximation Space

Core physical balance-law models and quadratic Point-Average-Moment PolynomiAl-interpreted (PAMPA)
element reconstructions for `arXiv:2510.26862v1` under standard Lean axioms:

1. **Uniform 1-D mesh, jump/average operators, and continuous global flux**:
   mesh nodes $x_j$, cell midpoints $x_{j+1/2}$, sub-cell quarter points $x_{j+1/4}$, two-point
   difference and average operators $\llbracket \cdot \rrbracket_{l,k}$ and
   $\{\!\{\cdot\}\!\}_{l,k}$, and continuous global flux
   $\mathbf{G}(\mathbf{u}, x) = \mathbf{f}(\mathbf{u}(x)) -
   \int_{\widehat{x}}^x \mathbf{S}(\mathbf{u}(\xi), \xi)\,\mathrm{d}\xi$.
2. **Shallow water models and near-dry velocity desingularization**:
   the 2-component Saint–Venant system with Manning friction (`svFlux`, `manningFriction`,
   `svSource`, `svWaveSpeed`, `svJacobian`, `svSignMatrixPos`, `svSignMatrixNeg`), the
   3-component rotating shallow water system with Coriolis forces (`coriolisLinear`, `rswFlux`,
   `rswSource`, `rswWaveSpeed`, `rswJacobian`, `rswSignMatrixPos`, `rswSignMatrixNeg`), and the
   near-dry desingularized velocity filter (`filterPoly`, `filteredVelocity`).
3. **PAMPA quadratic finite element space**:
   quadratic basis functions $\varphi_j, \bar{\varphi}_{j+1/2}, \varphi_{j+1}$, element
   reconstruction $\mathbf{u}_{\mathrm{h}}(x)$, raw and positivity-limited midpoint states
   $\mathring{\mathbf{u}}_{j+1/2}$ and $\mathbf{u}_{j+1/2}$, and sub-cell quarter-point
   interpolation $\mathbf{u}_{j+1/4}$.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `gridNode`, `cellMidpoint`, `cellQuarter`, `pairJump`, `pairAvg`,
  `continuousGlobalFlux`, `svVelocity`, `filterPoly`, `filteredVelocity`, `svFlux`,
  `manningFriction`, `svSource`, `svWaveSpeed`, `svJacobian`, `eigSignPos`, `eigSignNeg`,
  `svSignMatrixWith`, `svSignMatrixPos`, `svSignMatrixNeg`, `coriolisLinear`, `rswVelocityU`,
  `rswVelocityV`, `rswFlux`, `rswSource`, `rswWaveSpeed`, `rswJacobian`, `rswSignMatrixWith`,
  `rswSignMatrixPos`, `rswSignMatrixNeg`, `pampaBasisLeft`, `pampaBasisAvg`, `pampaBasisRight`,
  `pampaCellEval`, `pampaRawMidpoint`, `pampaMidpointEps`, `pampaMidpointEta`,
  `pampaLimitedMidpoint`, `pampaQuarterPoint`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Equations `\label{1.2}`, `\label{1.2a}`, `\label{1.3}`, `\label{1.3a}` (L80–129):
    `continuousGlobalFlux`, `svFlux`, `manningFriction`, `svSource`, `coriolisLinear`, `rswFlux`,
    `rswSource`.
  - Table `\label{tab_notation}` & Equation `\label{2.1}` (L153–198):
    `gridNode`, `cellMidpoint`, `cellQuarter`, `pairJump`, `pairAvg`, `pampaBasisLeft`,
    `pampaBasisAvg`, `pampaBasisRight`, `pampaCellEval`.
  - Equation `\label{eq:scLIII2}`, Equation `\label{h_C}`, upwind sign matrices (L512–515,
    L675–695), and Remark at L1024–1034:
    `pampaQuarterPoint`, `pampaRawMidpoint`, `pampaMidpointEps`, `pampaMidpointEta`,
    `pampaLimitedMidpoint`, `svSignMatrixPos`, `svSignMatrixNeg`, `rswSignMatrixPos`,
    `rswSignMatrixNeg`, `filterPoly`, `filteredVelocity`.
-/

public section

namespace Papers.arxiv_2510_26862

/-! ### 1. Uniform 1-D Grid, Jump/Average Operators, and Continuous Global Flux -/

/-- Mesh node $x_j = x_0 + j\,\Delta x$ of the uniform 1-D spatial partition. -/
def gridNode (x₀ dx : ℝ) (j : ℤ) : ℝ :=
  x₀ + (j : ℝ) * dx

theorem gridNode_def (x₀ dx : ℝ) :
    gridNode x₀ dx = fun (j : ℤ) ↦ x₀ + (j : ℝ) * dx := by rfl

@[simp]
theorem gridNode_apply (x₀ dx : ℝ) (j : ℤ) : gridNode x₀ dx j = x₀ + (j : ℝ) * dx := by rfl

/-- Cell midpoint $x_{j+1/2} = x_0 + (j + 1/2)\,\Delta x$ of element
$K_{j+1/2} = [x_j, x_{j+1}]$. -/
noncomputable def cellMidpoint (x₀ dx : ℝ) (j : ℤ) : ℝ :=
  x₀ + ((j : ℝ) + 1 / 2) * dx

theorem cellMidpoint_def (x₀ dx : ℝ) :
    cellMidpoint x₀ dx = fun (j : ℤ) ↦ x₀ + ((j : ℝ) + 1 / 2) * dx := by rfl

@[simp]
theorem cellMidpoint_apply (x₀ dx : ℝ) (j : ℤ) :
    cellMidpoint x₀ dx j = x₀ + ((j : ℝ) + 1 / 2) * dx := by rfl

/-- Sub-cell quarter point $x_{j+1/4} = x_0 + (j + 1/4)\,\Delta x$ in $K_{j+1/2}$. -/
noncomputable def cellQuarter (x₀ dx : ℝ) (j : ℤ) : ℝ :=
  x₀ + ((j : ℝ) + 1 / 4) * dx

theorem cellQuarter_def (x₀ dx : ℝ) :
    cellQuarter x₀ dx = fun (j : ℤ) ↦ x₀ + ((j : ℝ) + 1 / 4) * dx := by rfl

@[simp]
theorem cellQuarter_apply (x₀ dx : ℝ) (j : ℤ) :
    cellQuarter x₀ dx j = x₀ + ((j : ℝ) + 1 / 4) * dx := by rfl

/-- Two-state difference $\llbracket a, b \rrbracket = a - b$. -/
def pairJump {E : Type*} [Sub E] (a b : E) : E :=
  a - b

theorem pairJump_def {E : Type*} [Sub E] : pairJump (E := E) = fun a b ↦ a - b := by rfl

@[simp]
theorem pairJump_apply {E : Type*} [Sub E] (a b : E) : pairJump a b = a - b := by rfl

/-- Two-state arithmetic average $\{\!\{a, b\}\!\} = \frac{1}{2}(a + b)$. -/
noncomputable def pairAvg {E : Type*} [Add E] [SMul ℝ E] (a b : E) : E :=
  (1 / 2 : ℝ) • (a + b)

theorem pairAvg_def {E : Type*} [Add E] [SMul ℝ E] :
    pairAvg (E := E) = fun a b ↦ (1 / 2 : ℝ) • (a + b) := by rfl

@[simp]
theorem pairAvg_apply {E : Type*} [Add E] [SMul ℝ E] (a b : E) :
    pairAvg a b = (1 / 2 : ℝ) • (a + b) := by rfl

/-- Continuous global flux $\mathbf{G}(\mathbf{u}, x) = \mathbf{f}(\mathbf{u}(x)) -
\int_{\widehat{x}}^x \mathbf{S}(\mathbf{u}(\xi), \xi)\,\mathrm{d}\xi$. -/
noncomputable def continuousGlobalFlux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : E → ℝ → E) (xHat : ℝ) (u : ℝ → E) (x : ℝ) : E :=
  f (u x) - ∫ ξ in xHat..x, S (u ξ) ξ

theorem continuousGlobalFlux_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : E → ℝ → E) (xHat : ℝ) (u : ℝ → E) :
    continuousGlobalFlux f S xHat u = fun x ↦ f (u x) - ∫ ξ in xHat..x, S (u ξ) ξ := by rfl

@[simp]
theorem continuousGlobalFlux_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (S : E → ℝ → E) (xHat : ℝ) (u : ℝ → E) (x : ℝ) :
    continuousGlobalFlux f S xHat u x = f (u x) - ∫ ξ in xHat..x, S (u ξ) ξ := by rfl

/-! ### 2. Shallow Water Systems (Saint–Venant with Manning Friction & Rotating Coriolis) -/

/-- Fluid velocity $u = (hu)/h$ extracted from a 2-component Saint–Venant state $(h, hu)^\top$,
returning $0$ at dry states $h = 0$. -/
noncomputable def svVelocity (u : Fin 2 → ℝ) : ℝ :=
  if u 0 = 0 then 0 else u 1 / u 0

theorem svVelocity_def : svVelocity = fun u ↦ if u 0 = 0 then 0 else u 1 / u 0 := by rfl

@[simp]
theorem svVelocity_apply (u : Fin 2 → ℝ) :
    svVelocity u = if u 0 = 0 then 0 else u 1 / u 0 := by rfl

/-- Cubic filter polynomial $f_{\mathrm{filt}}(h) = 2(h/h_0)^3 - 3(h/h_0)^2 + 1$ for near-dry
velocity desingularization. -/
noncomputable def filterPoly (h₀ h : ℝ) : ℝ :=
  2 * (h / h₀) ^ 3 - 3 * (h / h₀) ^ 2 + 1

theorem filterPoly_def (h₀ : ℝ) :
    filterPoly h₀ = fun h ↦ 2 * (h / h₀) ^ 3 - 3 * (h / h₀) ^ 2 + 1 := by rfl

@[simp]
theorem filterPoly_apply (h₀ h : ℝ) :
    filterPoly h₀ h = 2 * (h / h₀) ^ 3 - 3 * (h / h₀) ^ 2 + 1 := by rfl

/-- Near-dry desingularized velocity: $0$ for $h \le h_{\mathrm{dry}}$, filtered ratio
$(hu)\,h / (h^2 + f_{\mathrm{filt}}(h)\,\varepsilon)$ for $h_{\mathrm{dry}} < h < h_0$, and
$(hu)/h$ for $h \ge h_0$. -/
noncomputable def filteredVelocity (hDry h₀ ε h hu : ℝ) : ℝ :=
  if h ≤ hDry then 0
  else if h < h₀ then hu * h / (h ^ 2 + filterPoly h₀ h * ε)
  else hu / h

theorem filteredVelocity_def (hDry h₀ ε : ℝ) :
    filteredVelocity hDry h₀ ε = fun h hu ↦
      if h ≤ hDry then 0
      else if h < h₀ then hu * h / (h ^ 2 + filterPoly h₀ h * ε)
      else hu / h := by rfl

@[simp]
theorem filteredVelocity_apply (hDry h₀ ε h hu : ℝ) :
    filteredVelocity hDry h₀ ε h hu =
      if h ≤ hDry then 0
      else if h < h₀ then hu * h / (h ^ 2 + filterPoly h₀ h * ε)
      else hu / h := by rfl

/-- Physical flux $\mathbf{f}(\mathbf{u}) = (hu,\; hu^2 + \frac{g}{2}h^2)^\top$ of the 1-D
Saint–Venant shallow water equations. -/
noncomputable def svFlux (g : ℝ) (u : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![u 1, (if u 0 = 0 then 0 else (u 1) ^ 2 / u 0) + g / 2 * (u 0) ^ 2]

theorem svFlux_def (g : ℝ) :
    svFlux g = fun u ↦
      ![u 1, (if u 0 = 0 then 0 else (u 1) ^ 2 / u 0) + g / 2 * (u 0) ^ 2] := by rfl

@[simp]
theorem svFlux_zero (g : ℝ) (u : Fin 2 → ℝ) : svFlux g u 0 = u 1 := by rfl

@[simp]
theorem svFlux_one (g : ℝ) (u : Fin 2 → ℝ) :
    svFlux g u 1 = (if u 0 = 0 then 0 else (u 1) ^ 2 / u 0) + g / 2 * (u 0) ^ 2 := by rfl

/-- Manning friction term $\frac{g n^2}{h^{7/3}} \lvert hu \rvert (hu)$ for $h > 0$ (and $0$ for
non-positive water depth $h \le 0$). -/
noncomputable def manningFriction (g n : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  if u 0 ≤ 0 then 0 else g * n ^ 2 * |u 1| * u 1 / Real.rpow (u 0) ((7 : ℝ) / 3)

theorem manningFriction_def (g n : ℝ) :
    manningFriction g n = fun u ↦
      if u 0 ≤ 0 then 0 else g * n ^ 2 * |u 1| * u 1 / Real.rpow (u 0) ((7 : ℝ) / 3) := by rfl

@[simp]
theorem manningFriction_apply (g n : ℝ) (u : Fin 2 → ℝ) :
    manningFriction g n u =
      if u 0 ≤ 0 then 0 else g * n ^ 2 * |u 1| * u 1 / Real.rpow (u 0) ((7 : ℝ) / 3) := by rfl

/-- Source term $\mathbf{S}(\mathbf{u}, x) = (0,\; -g h B_x(x) - \frac{g n^2}{h^{7/3}}
\lvert hu \rvert hu)^\top$ of the Saint–Venant system with Manning friction. -/
noncomputable def svSource (g n : ℝ) (dB : ℝ → ℝ) (u : Fin 2 → ℝ) (x : ℝ) : Fin 2 → ℝ :=
  ![0, -g * u 0 * dB x - manningFriction g n u]

theorem svSource_def (g n : ℝ) (dB : ℝ → ℝ) :
    svSource g n dB = fun u x ↦ ![0, -g * u 0 * dB x - manningFriction g n u] := by rfl

@[simp]
theorem svSource_zero (g n : ℝ) (dB : ℝ → ℝ) (u : Fin 2 → ℝ) (x : ℝ) :
    svSource g n dB u x 0 = 0 := by rfl

@[simp]
theorem svSource_one (g n : ℝ) (dB : ℝ → ℝ) (u : Fin 2 → ℝ) (x : ℝ) :
    svSource g n dB u x 1 = -g * u 0 * dB x - manningFriction g n u := by rfl

/-- Spectral radius $\rho(J(\mathbf{u})) = \lvert u \rvert + \sqrt{g \max(h, 0)}$ of the
Saint–Venant flux Jacobian. -/
noncomputable def svWaveSpeed (g : ℝ) (u : Fin 2 → ℝ) : ℝ :=
  |svVelocity u| + Real.sqrt (g * max (u 0) 0)

theorem svWaveSpeed_def (g : ℝ) :
    svWaveSpeed g = fun u ↦ |svVelocity u| + Real.sqrt (g * max (u 0) 0) := by rfl

@[simp]
theorem svWaveSpeed_apply (g : ℝ) (u : Fin 2 → ℝ) :
    svWaveSpeed g u = |svVelocity u| + Real.sqrt (g * max (u 0) 0) := by rfl

/-- Flux Jacobian matrix $J(\mathbf{u}) = \begin{pmatrix} 0 & 1 \\ gh - u^2 & 2u \end{pmatrix}$
of the 1-D Saint–Venant system. -/
noncomputable def svJacobian (g : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => g * u 0 - (svVelocity u) ^ 2
    | 1, 1 => 2 * svVelocity u

@[simp]
theorem svJacobian_apply (g : ℝ) (u : Fin 2 → ℝ) (i j : Fin 2) :
    svJacobian g u i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => g * u 0 - (svVelocity u) ^ 2
      | 1, 1 => 2 * svVelocity u := by rfl

/-- Scalar positive indicator $\lambda^+ / \lambda$ used in the upwind Jacobian sign matrix
$\widetilde{J}^+ = \mathcal{R} \Lambda^+ \Lambda^{-1} \mathcal{R}^{-1}$. -/
noncomputable def eigSignPos (lam : ℝ) : ℝ :=
  if 0 < lam then 1 else 0

@[simp]
theorem eigSignPos_apply (lam : ℝ) : eigSignPos lam = if 0 < lam then 1 else 0 := by rfl

/-- Scalar negative indicator $\lambda^- / \lambda$ used in the upwind Jacobian sign matrix
$\widetilde{J}^- = \mathcal{R} \Lambda^- \Lambda^{-1} \mathcal{R}^{-1}$. -/
noncomputable def eigSignNeg (lam : ℝ) : ℝ :=
  if lam < 0 then 1 else 0

@[simp]
theorem eigSignNeg_apply (lam : ℝ) : eigSignNeg lam = if lam < 0 then 1 else 0 := by rfl

/-- Upwind sign matrix $\widetilde{J}^\pm(\mathbf{u})$ for the 2-component Saint–Venant Jacobian
with eigenvalues $\lambda_{1,2} = u \mp c$, $c = \sqrt{gh}$. -/
noncomputable def svSignMatrixWith (sgn : ℝ → ℝ) (g : ℝ) (u : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let v := svVelocity u
  let c := Real.sqrt (g * u 0)
  let s1 := sgn (v - c)
  let s2 := sgn (v + c)
  if c = 0 then sgn v • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  else
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ((v + c) * s1 - (v - c) * s2) / (2 * c)
      | 0, 1 => (s2 - s1) / (2 * c)
      | 1, 0 => (v ^ 2 - c ^ 2) * (s1 - s2) / (2 * c)
      | 1, 1 => ((v + c) * s2 - (v - c) * s1) / (2 * c)

@[simp]
theorem svSignMatrixWith_apply (sgn : ℝ → ℝ) (g : ℝ) (u : Fin 2 → ℝ) (i j : Fin 2) :
    svSignMatrixWith sgn g u i j =
      let v := svVelocity u
      let c := Real.sqrt (g * u 0)
      let s1 := sgn (v - c)
      let s2 := sgn (v + c)
      if c = 0 then (sgn v • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
      else
        match i, j with
        | 0, 0 => ((v + c) * s1 - (v - c) * s2) / (2 * c)
        | 0, 1 => (s2 - s1) / (2 * c)
        | 1, 0 => (v ^ 2 - c ^ 2) * (s1 - s2) / (2 * c)
        | 1, 1 => ((v + c) * s2 - (v - c) * s1) / (2 * c) := by
  dsimp only [svSignMatrixWith]
  split_ifs <;> rfl

/-- Positive upwind sign matrix $\widetilde{J}^+(\mathbf{u})$ for the Saint–Venant system. -/
noncomputable def svSignMatrixPos (g : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  svSignMatrixWith eigSignPos g u

@[simp]
theorem svSignMatrixPos_apply (g : ℝ) (u : Fin 2 → ℝ) (i j : Fin 2) :
    svSignMatrixPos g u i j = svSignMatrixWith eigSignPos g u i j := by rfl

/-- Negative upwind sign matrix $\widetilde{J}^-(\mathbf{u})$ for the Saint–Venant system. -/
noncomputable def svSignMatrixNeg (g : ℝ) (u : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  svSignMatrixWith eigSignNeg g u

@[simp]
theorem svSignMatrixNeg_apply (g : ℝ) (u : Fin 2 → ℝ) (i j : Fin 2) :
    svSignMatrixNeg g u i j = svSignMatrixWith eigSignNeg g u i j := by rfl

/-- Beta-plane Coriolis parameter $f(x) = f_0 + \beta x$. -/
def coriolisLinear (f₀ β x : ℝ) : ℝ :=
  f₀ + β * x

theorem coriolisLinear_def (f₀ β : ℝ) : coriolisLinear f₀ β = fun x ↦ f₀ + β * x := by rfl

@[simp]
theorem coriolisLinear_apply (f₀ β x : ℝ) : coriolisLinear f₀ β x = f₀ + β * x := by rfl

/-- Longitudinal velocity $u = (hu)/h$ of a 3-component rotating shallow water state
$(h, hu, hv)^\top$. -/
noncomputable def rswVelocityU (u : Fin 3 → ℝ) : ℝ :=
  if u 0 = 0 then 0 else u 1 / u 0

@[simp]
theorem rswVelocityU_apply (u : Fin 3 → ℝ) :
    rswVelocityU u = if u 0 = 0 then 0 else u 1 / u 0 := by rfl

/-- Transverse velocity $v = (hv)/h$ of a 3-component rotating shallow water state
$(h, hu, hv)^\top$. -/
noncomputable def rswVelocityV (u : Fin 3 → ℝ) : ℝ :=
  if u 0 = 0 then 0 else u 2 / u 0

@[simp]
theorem rswVelocityV_apply (u : Fin 3 → ℝ) :
    rswVelocityV u = if u 0 = 0 then 0 else u 2 / u 0 := by rfl

/-- Physical flux $\mathbf{f}(\mathbf{u}) = (hu,\; hu^2 + \frac{g}{2}h^2,\; huv)^\top$ of the
1-D rotating shallow water equations with Coriolis forces. -/
noncomputable def rswFlux (g : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1,
    (if u 0 = 0 then 0 else (u 1) ^ 2 / u 0) + g / 2 * (u 0) ^ 2,
    if u 0 = 0 then 0 else u 1 * u 2 / u 0]

theorem rswFlux_def (g : ℝ) :
    rswFlux g = fun u ↦
      ![u 1,
        (if u 0 = 0 then 0 else (u 1) ^ 2 / u 0) + g / 2 * (u 0) ^ 2,
        if u 0 = 0 then 0 else u 1 * u 2 / u 0] := by rfl

@[simp]
theorem rswFlux_zero (g : ℝ) (u : Fin 3 → ℝ) : rswFlux g u 0 = u 1 := by rfl

@[simp]
theorem rswFlux_one (g : ℝ) (u : Fin 3 → ℝ) :
    rswFlux g u 1 = (if u 0 = 0 then 0 else (u 1) ^ 2 / u 0) + g / 2 * (u 0) ^ 2 := by rfl

@[simp]
theorem rswFlux_two (g : ℝ) (u : Fin 3 → ℝ) :
    rswFlux g u 2 = if u 0 = 0 then 0 else u 1 * u 2 / u 0 := by rfl

/-- Source term $\mathbf{S}(\mathbf{u}, x) = (0,\; -g h B_x(x) + f(x) hv,\; -f(x) hu)^\top$ of
the rotating shallow water equations. -/
noncomputable def rswSource (g : ℝ) (dB fCor : ℝ → ℝ) (u : Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  ![0, -g * u 0 * dB x + fCor x * u 2, -fCor x * u 1]

theorem rswSource_def (g : ℝ) (dB fCor : ℝ → ℝ) :
    rswSource g dB fCor = fun u x ↦ ![0, -g * u 0 * dB x + fCor x * u 2, -fCor x * u 1] := by rfl

@[simp]
theorem rswSource_zero (g : ℝ) (dB fCor : ℝ → ℝ) (u : Fin 3 → ℝ) (x : ℝ) :
    rswSource g dB fCor u x 0 = 0 := by rfl

@[simp]
theorem rswSource_one (g : ℝ) (dB fCor : ℝ → ℝ) (u : Fin 3 → ℝ) (x : ℝ) :
    rswSource g dB fCor u x 1 = -g * u 0 * dB x + fCor x * u 2 := by rfl

@[simp]
theorem rswSource_two (g : ℝ) (dB fCor : ℝ → ℝ) (u : Fin 3 → ℝ) (x : ℝ) :
    rswSource g dB fCor u x 2 = -fCor x * u 1 := by rfl

/-- Spectral radius $\rho(J(\mathbf{u})) = \lvert u \rvert + \sqrt{g \max(h, 0)}$ of the
rotating shallow water flux Jacobian. -/
noncomputable def rswWaveSpeed (g : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  |rswVelocityU u| + Real.sqrt (g * max (u 0) 0)

@[simp]
theorem rswWaveSpeed_apply (g : ℝ) (u : Fin 3 → ℝ) :
    rswWaveSpeed g u = |rswVelocityU u| + Real.sqrt (g * max (u 0) 0) := by rfl

/-- Flux Jacobian matrix $J(\mathbf{u})$ of the 3-component rotating shallow water system. -/
noncomputable def rswJacobian (g : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let vu := rswVelocityU u
  let vv := rswVelocityV u
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => g * u 0 - vu ^ 2
    | 1, 1 => 2 * vu
    | 1, 2 => 0
    | 2, 0 => -vu * vv
    | 2, 1 => vv
    | 2, 2 => vu

@[simp]
theorem rswJacobian_apply (g : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    rswJacobian g u i j =
      let vu := rswVelocityU u
      let vv := rswVelocityV u
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 0, 2 => 0
      | 1, 0 => g * u 0 - vu ^ 2
      | 1, 1 => 2 * vu
      | 1, 2 => 0
      | 2, 0 => -vu * vv
      | 2, 1 => vv
      | 2, 2 => vu := by rfl

/-- Upwind sign matrix $\widetilde{J}^\pm(\mathbf{u})$ for the 3-component rotating shallow water
Jacobian with eigenvalues $u - c, u, u + c$. -/
noncomputable def rswSignMatrixWith (sgn : ℝ → ℝ) (g : ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let vu := rswVelocityU u
  let vv := rswVelocityV u
  let c := Real.sqrt (g * u 0)
  let s1 := sgn (vu - c)
  let s2 := sgn vu
  let s3 := sgn (vu + c)
  if c = 0 then sgn vu • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  else
    Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => ((vu + c) * s1 - (vu - c) * s3) / (2 * c)
      | 0, 1 => (s3 - s1) / (2 * c)
      | 0, 2 => 0
      | 1, 0 => (vu ^ 2 - c ^ 2) * (s1 - s3) / (2 * c)
      | 1, 1 => ((vu + c) * s3 - (vu - c) * s1) / (2 * c)
      | 1, 2 => 0
      | 2, 0 => vv * (((vu + c) * s1 - (vu - c) * s3) / (2 * c) - s2)
      | 2, 1 => vv * (s3 - s1) / (2 * c)
      | 2, 2 => s2

@[simp]
theorem rswSignMatrixWith_apply (sgn : ℝ → ℝ) (g : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    rswSignMatrixWith sgn g u i j =
      let vu := rswVelocityU u
      let vv := rswVelocityV u
      let c := Real.sqrt (g * u 0)
      let s1 := sgn (vu - c)
      let s2 := sgn vu
      let s3 := sgn (vu + c)
      if c = 0 then (sgn vu • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j
      else
        match i, j with
        | 0, 0 => ((vu + c) * s1 - (vu - c) * s3) / (2 * c)
        | 0, 1 => (s3 - s1) / (2 * c)
        | 0, 2 => 0
        | 1, 0 => (vu ^ 2 - c ^ 2) * (s1 - s3) / (2 * c)
        | 1, 1 => ((vu + c) * s3 - (vu - c) * s1) / (2 * c)
        | 1, 2 => 0
        | 2, 0 => vv * (((vu + c) * s1 - (vu - c) * s3) / (2 * c) - s2)
        | 2, 1 => vv * (s3 - s1) / (2 * c)
        | 2, 2 => s2 := by
  dsimp only [rswSignMatrixWith]
  split_ifs <;> rfl

/-- Positive upwind sign matrix $\widetilde{J}^+(\mathbf{u})$ for rotating shallow water. -/
noncomputable def rswSignMatrixPos (g : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rswSignMatrixWith eigSignPos g u

@[simp]
theorem rswSignMatrixPos_apply (g : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    rswSignMatrixPos g u i j = rswSignMatrixWith eigSignPos g u i j := by rfl

/-- Negative upwind sign matrix $\widetilde{J}^-(\mathbf{u})$ for rotating shallow water. -/
noncomputable def rswSignMatrixNeg (g : ℝ) (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rswSignMatrixWith eigSignNeg g u

@[simp]
theorem rswSignMatrixNeg_apply (g : ℝ) (u : Fin 3 → ℝ) (i j : Fin 3) :
    rswSignMatrixNeg g u i j = rswSignMatrixWith eigSignNeg g u i j := by rfl

/-! ### 3. PAMPA Quadratic Finite Element Space and Local Midpoint/Quarter Reconstruction -/

/-- Left-endpoint PAMPA quadratic basis function $\varphi_0(\xi) = (1 - \xi)(1 - 3\xi)$ on
reference coordinate $\xi \in [0, 1]$. -/
def pampaBasisLeft (ξ : ℝ) : ℝ :=
  (1 - ξ) * (1 - 3 * ξ)

@[simp]
theorem pampaBasisLeft_apply (ξ : ℝ) : pampaBasisLeft ξ = (1 - ξ) * (1 - 3 * ξ) := by rfl

/-- Cell-average PAMPA quadratic basis function $\bar{\varphi}(\xi) = 6\xi(1 - \xi)$ on reference
coordinate $\xi \in [0, 1]$. -/
def pampaBasisAvg (ξ : ℝ) : ℝ :=
  6 * ξ * (1 - ξ)

@[simp]
theorem pampaBasisAvg_apply (ξ : ℝ) : pampaBasisAvg ξ = 6 * ξ * (1 - ξ) := by rfl

/-- Right-endpoint PAMPA quadratic basis function $\varphi_1(\xi) = \xi(3\xi - 2)$ on reference
coordinate $\xi \in [0, 1]$. -/
def pampaBasisRight (ξ : ℝ) : ℝ :=
  ξ * (3 * ξ - 2)

@[simp]
theorem pampaBasisRight_apply (ξ : ℝ) : pampaBasisRight ξ = ξ * (3 * ξ - 2) := by rfl

/-- Local PAMPA quadratic finite element approximation $\mathbf{u}_{\mathrm{h}}(x) =
\varphi_j(x)\,\mathbf{u}_j + \varphi_{j+1}(x)\,\mathbf{u}_{j+1} +
\bar{\varphi}_{j+1/2}(x)\,\bar{\mathbf{u}}_{j+1/2}$ on cell $K_{j+1/2} = [x_j, x_{j+1}]$. -/
noncomputable def pampaCellEval {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dx : ℝ) (uL uAvg uR : E) (j : ℤ) (x : ℝ) : E :=
  let ξ := (x - gridNode x₀ dx j) / dx
  pampaBasisLeft ξ • uL + pampaBasisRight ξ • uR + pampaBasisAvg ξ • uAvg

@[simp]
theorem pampaCellEval_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ dx : ℝ) (uL uAvg uR : E) (j : ℤ) (x : ℝ) :
    pampaCellEval x₀ dx uL uAvg uR j x =
      pampaBasisLeft ((x - gridNode x₀ dx j) / dx) • uL +
      pampaBasisRight ((x - gridNode x₀ dx j) / dx) • uR +
      pampaBasisAvg ((x - gridNode x₀ dx j) / dx) • uAvg := by rfl

/-- Unclipped PAMPA midpoint value $\mathring{\mathbf{u}}_{j+1/2} = \frac{3}{2}
\bar{\mathbf{u}}_{j+1/2} - \frac{1}{4}(\mathbf{u}_j + \mathbf{u}_{j+1})$ obtained by evaluating
the quadratic approximation at $\xi = 1/2$. -/
noncomputable def pampaRawMidpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uL uAvg uR : E) : E :=
  (3 / 2 : ℝ) • uAvg - (1 / 4 : ℝ) • (uL + uR)

theorem pampaRawMidpoint_def {E : Type*} [AddCommGroup E] [Module ℝ E] :
    pampaRawMidpoint (E := E) =
      fun uL uAvg uR ↦ (3 / 2 : ℝ) • uAvg - (1 / 4 : ℝ) • (uL + uR) := by rfl

@[simp]
theorem pampaRawMidpoint_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (uL uAvg uR : E) :
    pampaRawMidpoint uL uAvg uR = (3 / 2 : ℝ) • uAvg - (1 / 4 : ℝ) • (uL + uR) := by rfl

/-- Cell-level positivity floor $\varepsilon_h = \min(10^{-13}, \bar{h}_{j+1/2})$ used in the
local scaling midpoint limiter. -/
noncomputable def pampaMidpointEps (hAvg : ℝ) : ℝ :=
  min (10 ^ (-13 : ℤ) : ℝ) hAvg

@[simp]
theorem pampaMidpointEps_apply (hAvg : ℝ) :
    pampaMidpointEps hAvg = min (10 ^ (-13 : ℤ) : ℝ) hAvg := by rfl

/-- Local scaling factor $\eta \in [0, 1]$ for positivity-preserving midpoint evaluation:
$\eta = 1$ when $\mathring{h}_{j+1/2} \ge \varepsilon_h$, and
$\min(1, (\bar{h}_{j+1/2} - \varepsilon_h) / (\bar{h}_{j+1/2} - \mathring{h}_{j+1/2}))$
otherwise. -/
noncomputable def pampaMidpointEta (hAvg hRaw epsH : ℝ) : ℝ :=
  if epsH ≤ hRaw then 1
  else if hAvg ≤ epsH then 0
  else min 1 ((hAvg - epsH) / (hAvg - hRaw))

@[simp]
theorem pampaMidpointEta_apply (hAvg hRaw epsH : ℝ) :
    pampaMidpointEta hAvg hRaw epsH =
      if epsH ≤ hRaw then 1
      else if hAvg ≤ epsH then 0
      else min 1 ((hAvg - epsH) / (hAvg - hRaw)) := by rfl

/-- Positivity-limited midpoint state $\mathbf{u}_{j+1/2} = (1 - \eta)\,\bar{\mathbf{u}}_{j+1/2}
+ \eta\,\mathring{\mathbf{u}}_{j+1/2}$. -/
noncomputable def pampaLimitedMidpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (uL uAvg uR : E) : E :=
  (1 - η) • uAvg + η • pampaRawMidpoint uL uAvg uR

@[simp]
theorem pampaLimitedMidpoint_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (η : ℝ) (uL uAvg uR : E) :
    pampaLimitedMidpoint η uL uAvg uR =
      (1 - η) • uAvg + η • pampaRawMidpoint uL uAvg uR := by rfl

/-- Sub-cell quarter-point state $\mathbf{u}_{j+1/4} = \frac{3}{16}\mathbf{u}_j +
\frac{9}{8}\bar{\mathbf{u}}_{j+1/2} - \frac{5}{16}\mathbf{u}_{j+1}$ obtained from quadratic
interpolation at $\xi = 1/4$. -/
noncomputable def pampaQuarterPoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    (uL uAvg uR : E) : E :=
  (3 / 16 : ℝ) • uL + (9 / 8 : ℝ) • uAvg - (5 / 16 : ℝ) • uR

theorem pampaQuarterPoint_def {E : Type*} [AddCommGroup E] [Module ℝ E] :
    pampaQuarterPoint (E := E) =
      fun uL uAvg uR ↦ (3 / 16 : ℝ) • uL + (9 / 8 : ℝ) • uAvg - (5 / 16 : ℝ) • uR := by rfl

@[simp]
theorem pampaQuarterPoint_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (uL uAvg uR : E) :
    pampaQuarterPoint uL uAvg uR =
      (3 / 16 : ℝ) • uL + (9 / 8 : ℝ) • uAvg - (5 / 16 : ℝ) • uR := by rfl

end Papers.arxiv_2510_26862
