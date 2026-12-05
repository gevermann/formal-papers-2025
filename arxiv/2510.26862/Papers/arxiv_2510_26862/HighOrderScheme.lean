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

public import Papers.arxiv_2510_26862.LowOrderScheme
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.SplitSDC

/-!
# High-Order Global Flux Quadrature, Biased Residuals, and Convex Limiters

High-order PAMPA global fluxes, upwind biased finite-difference residuals, monolithic convex
positivity limiters, and oscillation-eliminating blending weights for `arXiv:2510.26862v1` under
standard Lean axioms:

1. **LobattoIIIA and sub-cell LobattoIII source-primitive quadrature**:
   matrices `lobattoIIIAMatrix` and `scLobattoIIIMatrix`, cell half-interval and full-interval
   source increments, and cumulative source primitive `cumulativeIntSum` on $\mathbb{Z}$.
2. **High-order global fluxes and upwind biased finite-difference residuals**:
   `highGlobalFlux`, left- and right-biased third-order derivative stencils `fdDerivLeftBiased`
   and `fdDerivRightBiased`, and upwind high-order fluctuations `highResRight` and `highResLeft`.
3. **Blended updates, monolithic positivity limiters, and oscillation damping**:
   convex blending `blendedValue`, semi-discrete and forward-Euler updates, flux limiter
   `fluxPPTheta`, point-value limiters (`paperNodePPThetaRight`, `paperNodePPThetaLeft`,
   `repairedNodePPThetaRight`, `repairedNodePPThetaLeft`), derivative-jump sensor
   `oscillationJumpMode` / `oscillationSigma`, steady-state cutoff `steadyCutoffH` /
   `steadyIndicatorPhi`, and equilibrium-gated damping `oscillationThetaOE` /
   `effectiveThetaOE`.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `lobattoIIIAMatrix`, `lobattoIIIACellHalf`, `lobattoIIIACellFull`,
  `scLobattoIIIMatrix`, `scLobattoIIICellHalf`, `scLobattoIIICellFull`, `cumulativeIntSum`,
  `cumulativeIntSum_self`, `cumulativeIntSum_add_one`, `cumulativeIntSum_shift`,
  `highGlobalFlux`, `fdDerivLeftBiased`, `fdDerivRightBiased`, `highResRight`, `highResLeft`,
  `blendedValue`, `cellAvgSemiDiscreteRHS`, `nodeSemiDiscreteRHS`, `cellAvgEulerStep`,
  `nodeEulerStep`, `fluxPPTheta`, `paperNodePPThetaRight`, `paperNodePPThetaLeft`,
  `repairedNodePPThetaRight`, `repairedNodePPThetaLeft`, `oscillationJumpMode`,
  `oscillationSigma`, `steadyCutoffH`, `steadyIndicatorPhi`, `oscillationThetaOE`,
  `effectiveThetaOE`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Equations `\label{2.2a}`, `\label{2.2b}`, `\label{2.3}`, `\label{2.4}`, `\label{2.5}`,
    `\label{eq.collocation1}`, `\label{eq.collocation12}`, `\label{eq:scLIII1}`,
    `\label{eq:scLIII2}` (L200–219, L436–515):
    `cellAvgSemiDiscreteRHS`, `nodeSemiDiscreteRHS`, `blendedValue`, `lobattoIIIAMatrix`,
    `lobattoIIIACellHalf`, `lobattoIIIACellFull`, `scLobattoIIIMatrix`, `scLobattoIIICellHalf`,
    `scLobattoIIICellFull`, `cumulativeIntSum`, `highGlobalFlux`.
  - Equations `\label{2.6}`, `\label{2.6b}`, `\label{2.6c}` (L533–540, L662–673):
    `fdDerivLeftBiased`, `fdDerivRightBiased`, `highResRight`, `highResLeft`.
  - Equations `\label{theta_j2}`, `\label{theta_jh2}`, `\label{theta_OE}`, `\label{Hfunc}`,
    `\label{phi_s}` (L880–1022):
    `fluxPPTheta`, `paperNodePPThetaRight`, `paperNodePPThetaLeft`, `repairedNodePPThetaRight`,
    `repairedNodePPThetaLeft`, `oscillationJumpMode`, `oscillationSigma`, `oscillationThetaOE`,
    `steadyCutoffH`, `steadyIndicatorPhi`, `effectiveThetaOE`.

## Formalization notes

In Equation `\label{theta_jh2}` (L904–905), the point-value positivity blending formulas write
$h_{j-1/4}^+$ and $h_{j+1/4}^-$ in place of $h_{j-1/4}^-$ and $h_{j+1/4}^+$ and omit the
$\Delta x / 2$ residual scaling from `\label{low_res_b1}`–`\label{low_res2_b2}`. Both the
literal definitions (`paperNodePPThetaRight`, `paperNodePPThetaLeft`) and the repaired
definitions (`repairedNodePPThetaRight`, `repairedNodePPThetaLeft`) are formalized here; see
`README.md#formalization-notes` and `Errata.lean`.
-/

public section

namespace Papers.arxiv_2510_26862

/-! ### 1. LobattoIIIA and Sub-Cell LobattoIII Source-Primitive Quadrature -/

/-- Scaled LobattoIIIA collocation matrix $\mathrm{I}_{\mathrm{LIIIA}} = \Delta x \begin{bmatrix}
0 & 0 & 0 \\ 5/24 & 1/3 & -1/24 \\ 1/6 & 2/3 & 1/6 \end{bmatrix}$. -/
noncomputable def lobattoIIIAMatrix (dx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dx • Matrix.of fun (i : Fin 3) (j : Fin 3) ↦
    (match i, j with
    | 0, _ => 0
    | 1, 0 => 5 / 24
    | 1, 1 => 1 / 3
    | 1, 2 => -1 / 24
    | 2, 0 => 1 / 6
    | 2, 1 => 2 / 3
    | 2, 2 => 1 / 6 : ℝ)

@[simp]
theorem lobattoIIIAMatrix_apply (dx : ℝ) (i j : Fin 3) :
    lobattoIIIAMatrix dx i j =
      dx * (match i, j with
        | 0, _ => 0
        | 1, 0 => 5 / 24
        | 1, 1 => 1 / 3
        | 1, 2 => -1 / 24
        | 2, 0 => 1 / 6
        | 2, 1 => 2 / 3
        | 2, 2 => 1 / 6 : ℝ) := by rfl

/-- Half-cell LobattoIIIA source increment $\mathbf{R}_{j+1/2} - \mathbf{R}_j = \Delta x
\big(\frac{5}{24}\mathbf{S}_j + \frac{1}{3}\mathbf{S}_{j+1/2} -
\frac{1}{24}\mathbf{S}_{j+1}\big)$. -/
noncomputable def lobattoIIIACellHalf {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uMid uR : E) (j : ℤ) : E :=
  dx • ((5 / 24 : ℝ) • S uL (gridNode x₀ dx j) +
    (1 / 3 : ℝ) • S uMid (cellMidpoint x₀ dx j) -
    (1 / 24 : ℝ) • S uR (gridNode x₀ dx (j + 1)))

@[simp]
theorem lobattoIIIACellHalf_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uMid uR : E) (j : ℤ) :
    lobattoIIIACellHalf S x₀ dx uL uMid uR j =
      dx • ((5 / 24 : ℝ) • S uL (gridNode x₀ dx j) +
        (1 / 3 : ℝ) • S uMid (cellMidpoint x₀ dx j) -
        (1 / 24 : ℝ) • S uR (gridNode x₀ dx (j + 1))) := by rfl

/-- Full-cell LobattoIIIA / Simpson source increment $\mathbf{R}_{j+1} - \mathbf{R}_j = \Delta x
\big(\frac{1}{6}\mathbf{S}_j + \frac{2}{3}\mathbf{S}_{j+1/2} +
\frac{1}{6}\mathbf{S}_{j+1}\big)$. -/
noncomputable def lobattoIIIACellFull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uMid uR : E) (j : ℤ) : E :=
  dx • ((1 / 6 : ℝ) • S uL (gridNode x₀ dx j) +
    (2 / 3 : ℝ) • S uMid (cellMidpoint x₀ dx j) +
    (1 / 6 : ℝ) • S uR (gridNode x₀ dx (j + 1)))

@[simp]
theorem lobattoIIIACellFull_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uMid uR : E) (j : ℤ) :
    lobattoIIIACellFull S x₀ dx uL uMid uR j =
      dx • ((1 / 6 : ℝ) • S uL (gridNode x₀ dx j) +
        (2 / 3 : ℝ) • S uMid (cellMidpoint x₀ dx j) +
        (1 / 6 : ℝ) • S uR (gridNode x₀ dx (j + 1))) := by rfl

/-- Scaled sub-cell LobattoIII quadrature matrix $\mathrm{I}_{\mathrm{sc\text{-}LIII}} = \Delta x
\begin{bmatrix} 0 & 0 & 0 & 0 \\ 1/12 & 1/3 & 1/12 & 0 \\ 1/6 & 0 & 2/3 & 1/6 \end{bmatrix}$. -/
noncomputable def scLobattoIIIMatrix (dx : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  dx • Matrix.of fun (i : Fin 3) (j : Fin 4) ↦
    (match i, j with
    | 0, _ => 0
    | 1, 0 => 1 / 12
    | 1, 1 => 1 / 3
    | 1, 2 => 1 / 12
    | 1, 3 => 0
    | 2, 0 => 1 / 6
    | 2, 1 => 0
    | 2, 2 => 2 / 3
    | 2, 3 => 1 / 6 : ℝ)

@[simp]
theorem scLobattoIIIMatrix_apply (dx : ℝ) (i : Fin 3) (j : Fin 4) :
    scLobattoIIIMatrix dx i j =
      dx * (match i, j with
        | 0, _ => 0
        | 1, 0 => 1 / 12
        | 1, 1 => 1 / 3
        | 1, 2 => 1 / 12
        | 1, 3 => 0
        | 2, 0 => 1 / 6
        | 2, 1 => 0
        | 2, 2 => 2 / 3
        | 2, 3 => 1 / 6 : ℝ) := by rfl

/-- Half-cell sub-cell LobattoIII source increment $\mathbf{R}_{j+1/2} - \mathbf{R}_j = \Delta x
\big(\frac{1}{12}\mathbf{S}(\mathbf{u}_j, x_j) + \frac{1}{3}\mathbf{S}(\mathbf{u}_{j+1/4},
x_{j+1/4}) + \frac{1}{12}\mathbf{S}(\mathbf{u}_{j+1/2}, x_{j+1/2})\big)$. -/
noncomputable def scLobattoIIICellHalf {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uQ uMid : E) (j : ℤ) : E :=
  dx • ((1 / 12 : ℝ) • S uL (gridNode x₀ dx j) +
    (1 / 3 : ℝ) • S uQ (cellQuarter x₀ dx j) +
    (1 / 12 : ℝ) • S uMid (cellMidpoint x₀ dx j))

@[simp]
theorem scLobattoIIICellHalf_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uQ uMid : E) (j : ℤ) :
    scLobattoIIICellHalf S x₀ dx uL uQ uMid j =
      dx • ((1 / 12 : ℝ) • S uL (gridNode x₀ dx j) +
        (1 / 3 : ℝ) • S uQ (cellQuarter x₀ dx j) +
        (1 / 12 : ℝ) • S uMid (cellMidpoint x₀ dx j)) := by rfl

/-- Full-cell sub-cell LobattoIII source increment $\mathbf{R}_{j+1} - \mathbf{R}_j = \Delta x
\big(\frac{1}{6}\mathbf{S}(\mathbf{u}_j, x_j) + \frac{2}{3}\mathbf{S}(\mathbf{u}_{j+1/2},
x_{j+1/2}) + \frac{1}{6}\mathbf{S}(\mathbf{u}_{j+1}, x_{j+1})\big)$. -/
noncomputable def scLobattoIIICellFull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uMid uR : E) (j : ℤ) : E :=
  lobattoIIIACellFull S x₀ dx uL uMid uR j

@[simp]
theorem scLobattoIIICellFull_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : E → ℝ → E) (x₀ dx : ℝ) (uL uMid uR : E) (j : ℤ) :
    scLobattoIIICellFull S x₀ dx uL uMid uR j =
      dx • ((1 / 6 : ℝ) • S uL (gridNode x₀ dx j) +
        (2 / 3 : ℝ) • S uMid (cellMidpoint x₀ dx j) +
        (1 / 6 : ℝ) • S uR (gridNode x₀ dx (j + 1))) := by rfl

/-- Cumulative discrete primitive $\mathbf{R}_j$ on $\mathbb{Z}$ anchored by $\mathbf{R}_{j_0} =
\mathbf{R}_0$ and satisfying $\mathbf{R}_{j+1} = \mathbf{R}_j + \delta_j$ for all $j \in
\mathbb{Z}$. -/
def cumulativeIntSum {E : Type*} [AddCommGroup E] (δ : ℤ → E) (j₀ : ℤ) (R₀ : E) (j : ℤ) : E :=
  if j₀ ≤ j then R₀ + ∑ k ∈ Finset.Ico j₀ j, δ k
  else R₀ - ∑ k ∈ Finset.Ico j j₀, δ k

theorem cumulativeIntSum_def {E : Type*} [AddCommGroup E] (δ : ℤ → E) (j₀ : ℤ) (R₀ : E) (j : ℤ) :
    cumulativeIntSum δ j₀ R₀ j =
      if j₀ ≤ j then R₀ + ∑ k ∈ Finset.Ico j₀ j, δ k
      else R₀ - ∑ k ∈ Finset.Ico j j₀, δ k := by rfl

@[simp]
theorem cumulativeIntSum_self {E : Type*} [AddCommGroup E] (δ : ℤ → E) (j₀ : ℤ) (R₀ : E) :
    cumulativeIntSum δ j₀ R₀ j₀ = R₀ := by
  simp [cumulativeIntSum]

/-- Exact one-cell recurrence $\mathbf{R}_{j+1} = \mathbf{R}_j + \delta_j$ for all $j \in
\mathbb{Z}$. -/
@[simp]
theorem cumulativeIntSum_add_one {E : Type*} [AddCommGroup E] (δ : ℤ → E) (j₀ : ℤ) (R₀ : E)
    (j : ℤ) :
    cumulativeIntSum δ j₀ R₀ (j + 1) = cumulativeIntSum δ j₀ R₀ j + δ j := by
  rw [cumulativeIntSum_def, cumulativeIntSum_def]
  by_cases h1 : j₀ ≤ j
  · have h2 : j₀ ≤ j + 1 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    have hIco : Finset.Ico j₀ (j + 1) = insert j (Finset.Ico j₀ j) := by
      ext k; simp; omega
    rw [hIco, Finset.sum_insert (by simp)]
    abel_nf
  · by_cases h2 : j₀ ≤ j + 1
    · have hj : j + 1 = j₀ := by omega
      subst hj
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_refl _) h,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hIco : Finset.Ico j (j + 1) = {j} := by
        ext k; simp; omega
      rw [hIco]
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      have hIco : Finset.Ico j j₀ = insert j (Finset.Ico (j + 1) j₀) := by
        ext k; simp; omega
      rw [hIco, Finset.sum_insert (by simp)]
      abel_nf

/-- Shifting the anchor value $\mathbf{R}_0 \mapsto \mathbf{R}_0 + C$ shifts every nodal
primitive value by the same constant $C$. -/
theorem cumulativeIntSum_shift {E : Type*} [AddCommGroup E] (δ : ℤ → E) (j₀ : ℤ) (R₀ C : E)
    (j : ℤ) :
    cumulativeIntSum δ j₀ (R₀ + C) j = cumulativeIntSum δ j₀ R₀ j + C := by
  rw [cumulativeIntSum_def, cumulativeIntSum_def]
  split_ifs <;> abel_nf

/-! ### 2. High-Order Global Fluxes and Upwind Biased Finite-Difference Residuals -/

/-- High-order global flux evaluation $\mathbf{G}(\mathbf{u}, \mathbf{R}) = \mathbf{f}(\mathbf{u})
- \mathbf{R}$. -/
def highGlobalFlux {E : Type*} [Sub E] (f : E → E) (u R : E) : E :=
  f u - R

@[simp]
theorem highGlobalFlux_apply {E : Type*} [Sub E] (f : E → E) (u R : E) :
    highGlobalFlux f u R = f u - R := by rfl

/-- Left-biased third-order finite-difference approximation $\partial_x^+ \mathbf{G}_j =
\frac{1}{\Delta x}(\mathbf{G}_{j-1} - 4\mathbf{G}_{j-1/2} + 3\mathbf{G}_j)$ at node $x_j$. -/
noncomputable def fdDerivLeftBiased {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (j : ℤ) : E :=
  dx⁻¹ • (gNode (j - 1) - (4 : ℝ) • gHalf (j - 1) + (3 : ℝ) • gNode j)

@[simp]
theorem fdDerivLeftBiased_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (j : ℤ) :
    fdDerivLeftBiased dx gNode gHalf j =
      dx⁻¹ • (gNode (j - 1) - (4 : ℝ) • gHalf (j - 1) + (3 : ℝ) • gNode j) := by rfl

/-- Right-biased third-order finite-difference approximation $\partial_x^- \mathbf{G}_j =
\frac{1}{\Delta x}(-3\mathbf{G}_j + 4\mathbf{G}_{j+1/2} - \mathbf{G}_{j+1})$ at node $x_j$. -/
noncomputable def fdDerivRightBiased {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (j : ℤ) : E :=
  dx⁻¹ • (-(3 : ℝ) • gNode j + (4 : ℝ) • gHalf j - gNode (j + 1))

@[simp]
theorem fdDerivRightBiased_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gNode gHalf : ℤ → E) (j : ℤ) :
    fdDerivRightBiased dx gNode gHalf j =
      dx⁻¹ • (-(3 : ℝ) • gNode j + (4 : ℝ) • gHalf j - gNode (j + 1)) := by rfl

/-- High-order right-going residual $\overrightarrow{\mathbf{\Phi}}_{j-1/2} =
\widetilde{J}^+(\mathbf{u}_j)\,\partial_x^+ \mathbf{G}_j$ at node $x_j$. -/
noncomputable def highResRight {n : ℕ} (jSignPos : Matrix (Fin n) (Fin n) ℝ) (dx : ℝ)
    (gNode gHalf : ℤ → Fin n → ℝ) (j : ℤ) : Fin n → ℝ :=
  jSignPos.mulVec (fdDerivLeftBiased dx gNode gHalf j)

@[simp]
theorem highResRight_apply {n : ℕ} (jSignPos : Matrix (Fin n) (Fin n) ℝ) (dx : ℝ)
    (gNode gHalf : ℤ → Fin n → ℝ) (j : ℤ) :
    highResRight jSignPos dx gNode gHalf j =
      jSignPos.mulVec (fdDerivLeftBiased dx gNode gHalf j) := by rfl

/-- High-order left-going residual $\overleftarrow{\mathbf{\Phi}}_{j+1/2} =
\widetilde{J}^-(\mathbf{u}_j)\,\partial_x^- \mathbf{G}_j$ at node $x_j$. -/
noncomputable def highResLeft {n : ℕ} (jSignNeg : Matrix (Fin n) (Fin n) ℝ) (dx : ℝ)
    (gNode gHalf : ℤ → Fin n → ℝ) (j : ℤ) : Fin n → ℝ :=
  jSignNeg.mulVec (fdDerivRightBiased dx gNode gHalf j)

@[simp]
theorem highResLeft_apply {n : ℕ} (jSignNeg : Matrix (Fin n) (Fin n) ℝ) (dx : ℝ)
    (gNode gHalf : ℤ → Fin n → ℝ) (j : ℤ) :
    highResLeft jSignNeg dx gNode gHalf j =
      jSignNeg.mulVec (fdDerivRightBiased dx gNode gHalf j) := by rfl

/-! ### 3. Blended Updates, Monolithic Positivity Limiters, and Oscillation Elimination -/

/-- Convex combination $\widehat{V} = \widetilde{V} + \theta (V - \widetilde{V})$ blending a
low-order flux/residual $\widetilde{V}$ and a high-order flux/residual $V$. -/
def blendedValue {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : ℝ) (vLow vHigh : E) : E :=
  vLow + θ • (vHigh - vLow)

@[simp]
theorem blendedValue_apply {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : ℝ) (vLow vHigh : E) :
    blendedValue θ vLow vHigh = vLow + θ • (vHigh - vLow) := by rfl

/-- Semi-discrete cell-average rate of change $-\frac{1}{\Delta x}(\widehat{\mathbf{G}}_{j+1} -
\widehat{\mathbf{G}}_j)$ on element $K_{j+1/2}$. -/
noncomputable def cellAvgSemiDiscreteRHS {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gHatLeft gHatRight : E) : E :=
  -(dx⁻¹ • (gHatRight - gHatLeft))

@[simp]
theorem cellAvgSemiDiscreteRHS_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dx : ℝ) (gHatLeft gHatRight : E) :
    cellAvgSemiDiscreteRHS dx gHatLeft gHatRight = -(dx⁻¹ • (gHatRight - gHatLeft)) := by rfl

/-- Semi-discrete point-value rate of change $-(\widehat{\overrightarrow{\mathbf{\Phi}}}_{j-1/2}
+ \widehat{\overleftarrow{\mathbf{\Phi}}}_{j+1/2})$ at node $x_j$. -/
def nodeSemiDiscreteRHS {E : Type*} [AddCommGroup E] (phiHatRight phiHatLeft : E) : E :=
  -(phiHatRight + phiHatLeft)

@[simp]
theorem nodeSemiDiscreteRHS_apply {E : Type*} [AddCommGroup E] (phiHatRight phiHatLeft : E) :
    nodeSemiDiscreteRHS phiHatRight phiHatLeft = -(phiHatRight + phiHatLeft) := by rfl

/-- Forward-Euler cell-average update $\bar{\mathbf{u}}_{j+1/2}^{t+\Delta t} =
\bar{\mathbf{u}}_{j+1/2} - \frac{\Delta t}{\Delta x}(\widehat{\mathbf{G}}_{j+1} -
\widehat{\mathbf{G}}_j)$. -/
noncomputable def cellAvgEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) (uAvgCell gHatLeft gHatRight : E) : E :=
  uAvgCell - (dt / dx) • (gHatRight - gHatLeft)

@[simp]
theorem cellAvgEulerStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt dx : ℝ) (uAvgCell gHatLeft gHatRight : E) :
    cellAvgEulerStep dt dx uAvgCell gHatLeft gHatRight =
      uAvgCell - (dt / dx) • (gHatRight - gHatLeft) := by rfl

/-- Forward-Euler point-value update $\mathbf{u}_j^{t+\Delta t} = \mathbf{u}_j - \Delta t\,
(\widehat{\overrightarrow{\mathbf{\Phi}}}_{j-1/2} +
\widehat{\overleftarrow{\mathbf{\Phi}}}_{j+1/2})$. -/
noncomputable def nodeEulerStep {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (uNodePt phiHatRight phiHatLeft : E) : E :=
  uNodePt - dt • (phiHatRight + phiHatLeft)

@[simp]
theorem nodeEulerStep_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (dt : ℝ) (uNodePt phiHatRight phiHatLeft : E) :
    nodeEulerStep dt uNodePt phiHatRight phiHatLeft =
      uNodePt - dt • (phiHatRight + phiHatLeft) := by rfl

/-- Positivity-preserving flux blending coefficient $\theta_j = \min\big(1,
\frac{\alpha_j (h_j^+ / 2)(1 - \bar{u}_{j+1/2}/\alpha_j)}{\lvert \Delta G_j^{(1)} \rvert},
\frac{\alpha_j (h_j^- / 2)(1 + \bar{u}_{j-1/2}/\alpha_j)}{\lvert \Delta G_j^{(1)} \rvert}\big)$
(equal to $1$ when $\Delta G_j^{(1)} = 0$). -/
noncomputable def fluxPPTheta (αInt hPlus hMinus uAvgR uAvgL deltaG1 : ℝ) : ℝ :=
  if |deltaG1| = 0 then 1
  else
    min 1 (min (αInt * (hPlus / 2) * (1 - uAvgR / αInt) / |deltaG1|)
               (αInt * (hMinus / 2) * (1 + uAvgL / αInt) / |deltaG1|))

@[simp]
theorem fluxPPTheta_apply (αInt hPlus hMinus uAvgR uAvgL deltaG1 : ℝ) :
    fluxPPTheta αInt hPlus hMinus uAvgR uAvgL deltaG1 =
      if |deltaG1| = 0 then 1
      else
        min 1 (min (αInt * (hPlus / 2) * (1 - uAvgR / αInt) / |deltaG1|)
                   (αInt * (hMinus / 2) * (1 + uAvgL / αInt) / |deltaG1|)) := by rfl

/-- Unscaled right-going point-value positivity blending coefficient $\theta_{j-1/2}$ evaluated
using $h_{j-1/4}^+$ and $\lvert \Delta \overrightarrow{\Phi}_{j-1/2}^{(1)} \rvert$. -/
noncomputable def paperNodePPThetaRight (αSubL hSubLP uAvgL deltaPhiR1 : ℝ) : ℝ :=
  if |deltaPhiR1| = 0 then 1
  else min 1 (αSubL * ((hSubLP / 2) * (1 + uAvgL / αSubL)) / |deltaPhiR1|)

@[simp]
theorem paperNodePPThetaRight_apply (αSubL hSubLP uAvgL deltaPhiR1 : ℝ) :
    paperNodePPThetaRight αSubL hSubLP uAvgL deltaPhiR1 =
      if |deltaPhiR1| = 0 then 1
      else min 1 (αSubL * ((hSubLP / 2) * (1 + uAvgL / αSubL)) / |deltaPhiR1|) := by rfl

/-- Unscaled left-going point-value positivity blending coefficient $\theta_{j+1/2}$ evaluated
using $h_{j+1/4}^-$ and $\lvert \Delta \overleftarrow{\Phi}_{j+1/2}^{(1)} \rvert$. -/
noncomputable def paperNodePPThetaLeft (αSubR hSubRM uAvgR deltaPhiL1 : ℝ) : ℝ :=
  if |deltaPhiL1| = 0 then 1
  else min 1 (αSubR * ((hSubRM / 2) * (1 - uAvgR / αSubR)) / |deltaPhiL1|)

@[simp]
theorem paperNodePPThetaLeft_apply (αSubR hSubRM uAvgR deltaPhiL1 : ℝ) :
    paperNodePPThetaLeft αSubR hSubRM uAvgR deltaPhiL1 =
      if |deltaPhiL1| = 0 then 1
      else min 1 (αSubR * ((hSubRM / 2) * (1 - uAvgR / αSubR)) / |deltaPhiL1|) := by rfl

/-- Repaired right-going point-value positivity blending coefficient $\theta_{j-1/2}$ using
$h_{j-1/4}^-$ and the $(\Delta x / 2)$ residual normalization factor. -/
noncomputable def repairedNodePPThetaRight (dx αSubL hSubLM uAvgL deltaPhiR1 : ℝ) : ℝ :=
  if |(dx / 2) * deltaPhiR1| = 0 then 1
  else min 1 (αSubL * ((hSubLM / 2) * (1 + uAvgL / αSubL)) / |(dx / 2) * deltaPhiR1|)

@[simp]
theorem repairedNodePPThetaRight_apply (dx αSubL hSubLM uAvgL deltaPhiR1 : ℝ) :
    repairedNodePPThetaRight dx αSubL hSubLM uAvgL deltaPhiR1 =
      if |(dx / 2) * deltaPhiR1| = 0 then 1
      else
        min 1 (αSubL * ((hSubLM / 2) * (1 + uAvgL / αSubL)) / |(dx / 2) * deltaPhiR1|) := by rfl

/-- Repaired left-going point-value positivity blending coefficient $\theta_{j+1/2}$ using
$h_{j+1/4}^+$ and the $(\Delta x / 2)$ residual normalization factor. -/
noncomputable def repairedNodePPThetaLeft (dx αSubR hSubRP uAvgR deltaPhiL1 : ℝ) : ℝ :=
  if |(dx / 2) * deltaPhiL1| = 0 then 1
  else min 1 (αSubR * ((hSubRP / 2) * (1 - uAvgR / αSubR)) / |(dx / 2) * deltaPhiL1|)

@[simp]
theorem repairedNodePPThetaLeft_apply (dx αSubR hSubRP uAvgR deltaPhiL1 : ℝ) :
    repairedNodePPThetaLeft dx αSubR hSubRP uAvgR deltaPhiL1 =
      if |(dx / 2) * deltaPhiL1| = 0 then 1
      else
        min 1 (αSubR * ((hSubRP / 2) * (1 - uAvgR / αSubR)) / |(dx / 2) * deltaPhiL1|) := by rfl

/-- Derivative-jump mode $\sigma_{j+1/2}^m(h_{\mathrm{h}})$ of order $m \in \{0, 1, 2\}$ across
interfaces $x_j$ and $x_{j+1}$ normalized by $2 \lVert h_{\mathrm{h}} - \langle h_{\mathrm{h}}
\rangle_\Omega \rVert_{L^\infty(\Omega)}$. -/
noncomputable def oscillationJumpMode (dx normDev : ℝ) (m : ℕ) (jumpL jumpR : ℝ) : ℝ :=
  if normDev = 0 then 0
  else dx ^ m * ((|jumpL| + |jumpR|) / (2 * normDev))

@[simp]
theorem oscillationJumpMode_apply (dx normDev : ℝ) (m : ℕ) (jumpL jumpR : ℝ) :
    oscillationJumpMode dx normDev m jumpL jumpR =
      if normDev = 0 then 0
      else dx ^ m * ((|jumpL| + |jumpR|) / (2 * normDev)) := by rfl

/-- Total interface derivative-jump oscillation sensor $\sigma_{j+1/2}(h_{\mathrm{h}}) =
\sum_{m=0}^2 \sigma_{j+1/2}^m(h_{\mathrm{h}})$. -/
noncomputable def oscillationSigma (dx normDev : ℝ) (jumpL jumpR : Fin 3 → ℝ) : ℝ :=
  ∑ m : Fin 3, oscillationJumpMode dx normDev m.val (jumpL m) (jumpR m)

@[simp]
theorem oscillationSigma_apply (dx normDev : ℝ) (jumpL jumpR : Fin 3 → ℝ) :
    oscillationSigma dx normDev jumpL jumpR =
      ∑ m : Fin 3, oscillationJumpMode dx normDev m.val (jumpL m) (jumpR m) := by rfl

/-- Smooth equilibrium-detection cutoff function $\mathcal{H}(\phi) = \frac{(C\phi)^\kappa}{1 +
(C\phi)^\kappa}$. -/
noncomputable def steadyCutoffH (C : ℝ) (κ : ℕ) (φ : ℝ) : ℝ :=
  (C * φ) ^ κ / (1 + (C * φ) ^ κ)

@[simp]
theorem steadyCutoffH_apply (C : ℝ) (κ : ℕ) (φ : ℝ) :
    steadyCutoffH C κ φ = (C * φ) ^ κ / (1 + (C * φ) ^ κ) := by rfl

/-- Dimensionless local steady-state deviation indicator $\phi_{j+1/2} = \frac{G^{(2)}_{j+1} -
G^{(2)}_j}{\Delta x} \cdot \frac{\lvert \Omega \rvert}{\max(G^{(2)}_j, G^{(2)}_{j+1/2},
G^{(2)}_{j+1})}$. -/
noncomputable def steadyIndicatorPhi (dx domainLen g2L g2Mid g2R : ℝ) : ℝ :=
  ((g2R - g2L) / dx) * (domainLen / max g2L (max g2Mid g2R))

@[simp]
theorem steadyIndicatorPhi_apply (dx domainLen g2L g2Mid g2R : ℝ) :
    steadyIndicatorPhi dx domainLen g2L g2Mid g2R =
      ((g2R - g2L) / dx) * (domainLen / max g2L (max g2Mid g2R)) := by rfl

/-- Oscillation-eliminating blending weight $\theta^{\mathrm{OE}}_{j+1/2} =
\exp(-\alpha_{j+1/2}\,\Delta t\,\sigma_{j+1/2} / \Delta x)$. -/
noncomputable def oscillationThetaOE (αCell dt dx σCell : ℝ) : ℝ :=
  Real.exp (-(αCell * dt * σCell / dx))

@[simp]
theorem oscillationThetaOE_apply (αCell dt dx σCell : ℝ) :
    oscillationThetaOE αCell dt dx σCell = Real.exp (-(αCell * dt * σCell / dx)) := by rfl

/-- Equilibrium-gated oscillation-eliminating factor: deactivated ($= 1$) near local steady
states where $\mathcal{H}(\phi_{j+1/2}) \le 10^{-3}$, and equal to $\theta^{\mathrm{OE}}_{j+1/2}$
otherwise. -/
noncomputable def effectiveThetaOE (C : ℝ) (κ : ℕ) (φ αCell dt dx σCell : ℝ) : ℝ :=
  if steadyCutoffH C κ φ ≤ (10 ^ (-3 : ℤ) : ℝ) then 1
  else oscillationThetaOE αCell dt dx σCell

@[simp]
theorem effectiveThetaOE_apply (C : ℝ) (κ : ℕ) (φ αCell dt dx σCell : ℝ) :
    effectiveThetaOE C κ φ αCell dt dx σCell =
      if steadyCutoffH C κ φ ≤ (10 ^ (-3 : ℤ) : ℝ) then 1
      else oscillationThetaOE αCell dt dx σCell := by rfl

end Papers.arxiv_2510_26862
