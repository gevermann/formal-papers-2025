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

public import Papers.arxiv_2510_26862.Defs
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs

/-!
# Hydrostatic Reconstructions and Low-Order LLF Fluxes and Residuals

First-order local Lax–Friedrichs global fluxes and point-value residuals with Audusse hydrostatic
reconstructions for `arXiv:2510.26862v1` under standard Lean axioms:

1. **Interface Lax–Friedrichs numerical flux**:
   `interfaceLLFFlux` defined directly in terms of the canonical shared carrier
   `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`.
2. **Cell-interface and sub-cell Audusse hydrostatic reconstructions**:
   reconstructed topography values $B_j^\pm, B_{j \pm 1/4}^\pm$, non-negative water depths
   $h_j^\pm, h_{j \pm 1/4}^\pm$, and reconstructed conserved states for both the Saint–Venant
   system and the rotating shallow water equations.
3. **Low-order cell-interface fluxes and point-value residuals**:
   $\widetilde{\mathbf{G}}_j, \widetilde{\mathbf{G}}_{j+1}$ and
   $\widetilde{\overrightarrow{\mathbf{\Phi}}}_{j-1/2},
   \widetilde{\overleftarrow{\mathbf{\Phi}}}_{j+1/2}$ for both shallow water systems.

## Main declarations

- `Papers.«arxiv-2510.26862»`: `interfaceLLFFlux`, `bInterfacePlus`, `bInterfaceMinus`,
  `hInterfacePlus`, `hInterfaceMinus`, `svInterfaceStatePlus`, `svInterfaceStateMinus`,
  `rswInterfaceStatePlus`, `rswInterfaceStateMinus`, `bSubcellRightPlus`, `bSubcellRightMinus`,
  `hSubcellRightPlus`, `hSubcellRightMinus`, `bSubcellLeftPlus`, `bSubcellLeftMinus`,
  `hSubcellLeftPlus`, `hSubcellLeftMinus`, `svSubcellRightPlus`, `svSubcellRightMinus`,
  `svSubcellLeftPlus`, `svSubcellLeftMinus`, `rswSubcellRightPlus`, `rswSubcellRightMinus`,
  `rswSubcellLeftPlus`, `rswSubcellLeftMinus`, `svLowFluxLeft`, `svLowFluxRight`,
  `rswLowFluxLeft`, `rswLowFluxRight`, `svLowResRight`, `svLowResLeft`, `rswLowResRight`,
  `rswLowResLeft`.

## Source correspondence

- `Abgrall_Liu_Ricchiuto.tex` (`arXiv:2510.26862v1`):
  - Equations `\label{eq.Gtil}`, `\label{flux2Al}`, `\label{flux2Ar}`, `\label{flux2Al2}`,
    `\label{flux2Ar2}` (L221–426):
    `interfaceLLFFlux`, `bInterfacePlus`, `bInterfaceMinus`, `hInterfacePlus`, `hInterfaceMinus`,
    `svInterfaceStatePlus`, `svInterfaceStateMinus`, `rswInterfaceStatePlus`,
    `rswInterfaceStateMinus`, `svLowFluxLeft`, `svLowFluxRight`, `rswLowFluxLeft`,
    `rswLowFluxRight`.
  - Equations `\label{low_res_b1}`, `\label{low_res_b2}`, `\label{low_res2_b1}`,
    `\label{low_res2_b2}` (L593–659):
    `bSubcellRightPlus`, `bSubcellRightMinus`, `hSubcellRightPlus`, `hSubcellRightMinus`,
    `bSubcellLeftPlus`, `bSubcellLeftMinus`, `hSubcellLeftPlus`, `hSubcellLeftMinus`,
    `svSubcellRightPlus`, `svSubcellRightMinus`, `svSubcellLeftPlus`, `svSubcellLeftMinus`,
    `rswSubcellRightPlus`, `rswSubcellRightMinus`, `rswSubcellLeftPlus`, `rswSubcellLeftMinus`,
    `svLowResRight`, `svLowResLeft`, `rswLowResRight`, `rswLowResLeft`.
-/

public section

namespace Papers.arxiv_2510_26862

open NumericalAnalysis.FiniteVolume

/-! ### 1. Interface Local Lax–Friedrichs Flux -/

/-- Local Lax–Friedrichs numerical flux $\bm{\mathcal{F}}^{\mathrm{LLF}}(\mathbf{u}^+,
\mathbf{u}^-) = \frac{1}{2}(\mathbf{f}(\mathbf{u}^+) + \mathbf{f}(\mathbf{u}^-)) -
\frac{\alpha}{2}(\mathbf{u}^+ - \mathbf{u}^-)$, defined via the canonical upstream carrier
`NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`. -/
noncomputable def interfaceLLFFlux {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α : ℝ) (uPlus uMinus : E) : E :=
  laxFriedrichsFlux f α uMinus uPlus

theorem interfaceLLFFlux_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α : ℝ) (uPlus uMinus : E) :
    interfaceLLFFlux f α uPlus uMinus = laxFriedrichsFlux f α uMinus uPlus := by rfl

@[simp]
theorem interfaceLLFFlux_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (α : ℝ) (uPlus uMinus : E) :
    interfaceLLFFlux f α uPlus uMinus =
      (1 / 2 : ℝ) • (f uMinus + f uPlus - α • (uPlus - uMinus)) := by
  rw [interfaceLLFFlux_def, laxFriedrichsFlux_def]

/-! ### 2. Cell-Interface and Sub-Cell Hydrostatic Reconstructions -/

/-- Right-side reconstructed interface topography $B_j^+ = \min(\bar{h}_{j+1/2} +
\bar{B}_{j+1/2}, \max(\bar{B}_{j+1/2}, \bar{B}_{j-1/2}))$ at cell interface $x_j$. -/
noncomputable def bInterfacePlus (hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (hAvg j + bAvg j) (max (bAvg j) (bAvg (j - 1)))

@[simp]
theorem bInterfacePlus_apply (hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    bInterfacePlus hAvg bAvg j = min (hAvg j + bAvg j) (max (bAvg j) (bAvg (j - 1))) := by rfl

/-- Left-side reconstructed interface topography $B_j^- = \min(\bar{h}_{j-1/2} +
\bar{B}_{j-1/2}, \max(\bar{B}_{j+1/2}, \bar{B}_{j-1/2}))$ at cell interface $x_j$. -/
noncomputable def bInterfaceMinus (hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (hAvg (j - 1) + bAvg (j - 1)) (max (bAvg j) (bAvg (j - 1)))

@[simp]
theorem bInterfaceMinus_apply (hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    bInterfaceMinus hAvg bAvg j =
      min (hAvg (j - 1) + bAvg (j - 1)) (max (bAvg j) (bAvg (j - 1))) := by rfl

/-- Right-side hydrostatically reconstructed water depth $h_j^+ = \bar{h}_{j+1/2} +
\bar{B}_{j+1/2} - B_j^+$ at cell interface $x_j$. -/
noncomputable def hInterfacePlus (hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  hAvg j + bAvg j - bInterfacePlus hAvg bAvg j

@[simp]
theorem hInterfacePlus_apply (hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    hInterfacePlus hAvg bAvg j = hAvg j + bAvg j - bInterfacePlus hAvg bAvg j := by rfl

/-- Left-side hydrostatically reconstructed water depth $h_j^- = \bar{h}_{j-1/2} +
\bar{B}_{j-1/2} - B_j^-$ at cell interface $x_j$. -/
noncomputable def hInterfaceMinus (hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  hAvg (j - 1) + bAvg (j - 1) - bInterfaceMinus hAvg bAvg j

@[simp]
theorem hInterfaceMinus_apply (hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    hInterfaceMinus hAvg bAvg j =
      hAvg (j - 1) + bAvg (j - 1) - bInterfaceMinus hAvg bAvg j := by rfl

/-- Right reconstructed Saint–Venant state $\mathbf{u}_j^+ = (h_j^+, h_j^+ u_j^+)^\top$ at $x_j$. -/
noncomputable def svInterfaceStatePlus (uAvg : ℤ → Fin 2 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    Fin 2 → ℝ :=
  let hP := hInterfacePlus (fun k ↦ uAvg k 0) bAvg j
  ![hP, hP * svVelocity (uAvg j)]

@[simp]
theorem svInterfaceStatePlus_zero (uAvg : ℤ → Fin 2 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    svInterfaceStatePlus uAvg bAvg j 0 = hInterfacePlus (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem svInterfaceStatePlus_one (uAvg : ℤ → Fin 2 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    svInterfaceStatePlus uAvg bAvg j 1 =
      hInterfacePlus (fun k ↦ uAvg k 0) bAvg j * svVelocity (uAvg j) := by rfl

/-- Left reconstructed Saint–Venant state $\mathbf{u}_j^- = (h_j^-, h_j^- u_j^-)^\top$ at $x_j$. -/
noncomputable def svInterfaceStateMinus (uAvg : ℤ → Fin 2 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    Fin 2 → ℝ :=
  let hM := hInterfaceMinus (fun k ↦ uAvg k 0) bAvg j
  ![hM, hM * svVelocity (uAvg (j - 1))]

@[simp]
theorem svInterfaceStateMinus_zero (uAvg : ℤ → Fin 2 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    svInterfaceStateMinus uAvg bAvg j 0 = hInterfaceMinus (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem svInterfaceStateMinus_one (uAvg : ℤ → Fin 2 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    svInterfaceStateMinus uAvg bAvg j 1 =
      hInterfaceMinus (fun k ↦ uAvg k 0) bAvg j * svVelocity (uAvg (j - 1)) := by rfl

/-- Right reconstructed rotating shallow water state $\mathbf{u}_j^+$ at $x_j$. -/
noncomputable def rswInterfaceStatePlus (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  let hP := hInterfacePlus (fun k ↦ uAvg k 0) bAvg j
  ![hP, hP * rswVelocityU (uAvg j), hP * rswVelocityV (uAvg j)]

@[simp]
theorem rswInterfaceStatePlus_zero (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    rswInterfaceStatePlus uAvg bAvg j 0 = hInterfacePlus (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem rswInterfaceStatePlus_one (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    rswInterfaceStatePlus uAvg bAvg j 1 =
      hInterfacePlus (fun k ↦ uAvg k 0) bAvg j * rswVelocityU (uAvg j) := by rfl

@[simp]
theorem rswInterfaceStatePlus_two (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    rswInterfaceStatePlus uAvg bAvg j 2 =
      hInterfacePlus (fun k ↦ uAvg k 0) bAvg j * rswVelocityV (uAvg j) := by rfl

/-- Left reconstructed rotating shallow water state $\mathbf{u}_j^-$ at $x_j$. -/
noncomputable def rswInterfaceStateMinus (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    Fin 3 → ℝ :=
  let hM := hInterfaceMinus (fun k ↦ uAvg k 0) bAvg j
  ![hM, hM * rswVelocityU (uAvg (j - 1)), hM * rswVelocityV (uAvg (j - 1))]

@[simp]
theorem rswInterfaceStateMinus_zero (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    rswInterfaceStateMinus uAvg bAvg j 0 = hInterfaceMinus (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem rswInterfaceStateMinus_one (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    rswInterfaceStateMinus uAvg bAvg j 1 =
      hInterfaceMinus (fun k ↦ uAvg k 0) bAvg j * rswVelocityU (uAvg (j - 1)) := by rfl

@[simp]
theorem rswInterfaceStateMinus_two (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (j : ℤ) :
    rswInterfaceStateMinus uAvg bAvg j 2 =
      hInterfaceMinus (fun k ↦ uAvg k 0) bAvg j * rswVelocityV (uAvg (j - 1)) := by rfl

/-- Right-side reconstructed topography $B_{j+1/4}^+ = \min(\bar{h}_{j+1/2} + \bar{B}_{j+1/2},
\max(\bar{B}_{j+1/2}, B_j))$ at sub-cell location $x_{j+1/4}$. -/
noncomputable def bSubcellRightPlus (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (hAvg j + bAvg j) (max (bAvg j) (bNode j))

@[simp]
theorem bSubcellRightPlus_apply (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    bSubcellRightPlus bNode hAvg bAvg j =
      min (hAvg j + bAvg j) (max (bAvg j) (bNode j)) := by rfl

/-- Left-side reconstructed topography $B_{j+1/4}^- = \min(h_j + B_j, \max(\bar{B}_{j+1/2}, B_j))$
at sub-cell location $x_{j+1/4}$. -/
noncomputable def bSubcellRightMinus (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (hNode j + bNode j) (max (bAvg j) (bNode j))

@[simp]
theorem bSubcellRightMinus_apply (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) :
    bSubcellRightMinus hNode bNode bAvg j =
      min (hNode j + bNode j) (max (bAvg j) (bNode j)) := by rfl

/-- Right-side reconstructed water depth $h_{j+1/4}^+ = \bar{h}_{j+1/2} + \bar{B}_{j+1/2} -
B_{j+1/4}^+$ at $x_{j+1/4}$. -/
noncomputable def hSubcellRightPlus (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  hAvg j + bAvg j - bSubcellRightPlus bNode hAvg bAvg j

@[simp]
theorem hSubcellRightPlus_apply (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    hSubcellRightPlus bNode hAvg bAvg j =
      hAvg j + bAvg j - bSubcellRightPlus bNode hAvg bAvg j := by rfl

/-- Left-side reconstructed water depth $h_{j+1/4}^- = h_j + B_j - B_{j+1/4}^-$ at $x_{j+1/4}$. -/
noncomputable def hSubcellRightMinus (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  hNode j + bNode j - bSubcellRightMinus hNode bNode bAvg j

@[simp]
theorem hSubcellRightMinus_apply (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) :
    hSubcellRightMinus hNode bNode bAvg j =
      hNode j + bNode j - bSubcellRightMinus hNode bNode bAvg j := by rfl

/-- Right-side reconstructed topography $B_{j-1/4}^+ = \min(h_j + B_j, \max(B_j,
\bar{B}_{j-1/2}))$ at sub-cell location $x_{j-1/4}$ (between $x_{j-1/2}$ and $x_j$). -/
noncomputable def bSubcellLeftPlus (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (hNode j + bNode j) (max (bNode j) (bAvg (j - 1)))

@[simp]
theorem bSubcellLeftPlus_apply (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) :
    bSubcellLeftPlus hNode bNode bAvg j =
      min (hNode j + bNode j) (max (bNode j) (bAvg (j - 1))) := by rfl

/-- Left-side reconstructed topography $B_{j-1/4}^- = \min(\bar{h}_{j-1/2} + \bar{B}_{j-1/2},
\max(B_j, \bar{B}_{j-1/2}))$ at sub-cell location $x_{j-1/4}$. -/
noncomputable def bSubcellLeftMinus (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  min (hAvg (j - 1) + bAvg (j - 1)) (max (bNode j) (bAvg (j - 1)))

@[simp]
theorem bSubcellLeftMinus_apply (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    bSubcellLeftMinus bNode hAvg bAvg j =
      min (hAvg (j - 1) + bAvg (j - 1)) (max (bNode j) (bAvg (j - 1))) := by rfl

/-- Right-side reconstructed water depth $h_{j-1/4}^+ = h_j + B_j - B_{j-1/4}^+$ at
$x_{j-1/4}$. -/
noncomputable def hSubcellLeftPlus (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  hNode j + bNode j - bSubcellLeftPlus hNode bNode bAvg j

@[simp]
theorem hSubcellLeftPlus_apply (hNode bNode bAvg : ℤ → ℝ) (j : ℤ) :
    hSubcellLeftPlus hNode bNode bAvg j =
      hNode j + bNode j - bSubcellLeftPlus hNode bNode bAvg j := by rfl

/-- Left-side reconstructed water depth $h_{j-1/4}^- = \bar{h}_{j-1/2} + \bar{B}_{j-1/2} -
B_{j-1/4}^-$ at $x_{j-1/4}$. -/
noncomputable def hSubcellLeftMinus (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) : ℝ :=
  hAvg (j - 1) + bAvg (j - 1) - bSubcellLeftMinus bNode hAvg bAvg j

@[simp]
theorem hSubcellLeftMinus_apply (bNode hAvg bAvg : ℤ → ℝ) (j : ℤ) :
    hSubcellLeftMinus bNode hAvg bAvg j =
      hAvg (j - 1) + bAvg (j - 1) - bSubcellLeftMinus bNode hAvg bAvg j := by rfl

/-- Reconstructed Saint–Venant sub-cell state $\mathbf{u}_{j+1/4}^+$. -/
noncomputable def svSubcellRightPlus (uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 2 → ℝ :=
  let hP := hSubcellRightPlus bNode (fun k ↦ uAvg k 0) bAvg j
  ![hP, hP * svVelocity (uAvg j)]

/-- Reconstructed Saint–Venant sub-cell state $\mathbf{u}_{j+1/4}^-$. -/
noncomputable def svSubcellRightMinus (uNode : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 2 → ℝ :=
  let hM := hSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j
  ![hM, hM * svVelocity (uNode j)]

/-- Reconstructed Saint–Venant sub-cell state $\mathbf{u}_{j-1/4}^+$. -/
noncomputable def svSubcellLeftPlus (uNode : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 2 → ℝ :=
  let hP := hSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j
  ![hP, hP * svVelocity (uNode j)]

/-- Reconstructed Saint–Venant sub-cell state $\mathbf{u}_{j-1/4}^-$. -/
noncomputable def svSubcellLeftMinus (uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 2 → ℝ :=
  let hM := hSubcellLeftMinus bNode (fun k ↦ uAvg k 0) bAvg j
  ![hM, hM * svVelocity (uAvg (j - 1))]

@[simp]
theorem svSubcellRightPlus_zero (uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellRightPlus uAvg bNode bAvg j 0 =
      hSubcellRightPlus bNode (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem svSubcellRightPlus_one (uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellRightPlus uAvg bNode bAvg j 1 =
      hSubcellRightPlus bNode (fun k ↦ uAvg k 0) bAvg j * svVelocity (uAvg j) := by rfl

@[simp]
theorem svSubcellRightMinus_zero (uNode : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellRightMinus uNode bNode bAvg j 0 =
      hSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j := by rfl

@[simp]
theorem svSubcellRightMinus_one (uNode : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellRightMinus uNode bNode bAvg j 1 =
      hSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j * svVelocity (uNode j) := by rfl

@[simp]
theorem svSubcellLeftPlus_zero (uNode : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellLeftPlus uNode bNode bAvg j 0 =
      hSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j := by rfl

@[simp]
theorem svSubcellLeftPlus_one (uNode : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellLeftPlus uNode bNode bAvg j 1 =
      hSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j * svVelocity (uNode j) := by rfl

@[simp]
theorem svSubcellLeftMinus_zero (uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellLeftMinus uAvg bNode bAvg j 0 =
      hSubcellLeftMinus bNode (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem svSubcellLeftMinus_one (uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svSubcellLeftMinus uAvg bNode bAvg j 1 =
      hSubcellLeftMinus bNode (fun k ↦ uAvg k 0) bAvg j * svVelocity (uAvg (j - 1)) := by rfl

/-- Reconstructed rotating shallow water sub-cell state $\mathbf{u}_{j+1/4}^+$. -/
noncomputable def rswSubcellRightPlus (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 3 → ℝ :=
  let hP := hSubcellRightPlus bNode (fun k ↦ uAvg k 0) bAvg j
  ![hP, hP * rswVelocityU (uAvg j), hP * rswVelocityV (uAvg j)]

/-- Reconstructed rotating shallow water sub-cell state $\mathbf{u}_{j+1/4}^-$. -/
noncomputable def rswSubcellRightMinus (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 3 → ℝ :=
  let hM := hSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j
  ![hM, hM * rswVelocityU (uNode j), hM * rswVelocityV (uNode j)]

/-- Reconstructed rotating shallow water sub-cell state $\mathbf{u}_{j-1/4}^+$. -/
noncomputable def rswSubcellLeftPlus (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 3 → ℝ :=
  let hP := hSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j
  ![hP, hP * rswVelocityU (uNode j), hP * rswVelocityV (uNode j)]

/-- Reconstructed rotating shallow water sub-cell state $\mathbf{u}_{j-1/4}^-$. -/
noncomputable def rswSubcellLeftMinus (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ)
    (j : ℤ) : Fin 3 → ℝ :=
  let hM := hSubcellLeftMinus bNode (fun k ↦ uAvg k 0) bAvg j
  ![hM, hM * rswVelocityU (uAvg (j - 1)), hM * rswVelocityV (uAvg (j - 1))]

@[simp]
theorem rswSubcellRightPlus_zero (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellRightPlus uAvg bNode bAvg j 0 =
      hSubcellRightPlus bNode (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem rswSubcellRightPlus_one (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellRightPlus uAvg bNode bAvg j 1 =
      hSubcellRightPlus bNode (fun k ↦ uAvg k 0) bAvg j * rswVelocityU (uAvg j) := by rfl

@[simp]
theorem rswSubcellRightPlus_two (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellRightPlus uAvg bNode bAvg j 2 =
      hSubcellRightPlus bNode (fun k ↦ uAvg k 0) bAvg j * rswVelocityV (uAvg j) := by rfl

@[simp]
theorem rswSubcellRightMinus_zero (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellRightMinus uNode bNode bAvg j 0 =
      hSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j := by rfl

@[simp]
theorem rswSubcellRightMinus_one (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellRightMinus uNode bNode bAvg j 1 =
      hSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j * rswVelocityU (uNode j) := by rfl

@[simp]
theorem rswSubcellRightMinus_two (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellRightMinus uNode bNode bAvg j 2 =
      hSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j * rswVelocityV (uNode j) := by rfl

@[simp]
theorem rswSubcellLeftPlus_zero (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellLeftPlus uNode bNode bAvg j 0 =
      hSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j := by rfl

@[simp]
theorem rswSubcellLeftPlus_one (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellLeftPlus uNode bNode bAvg j 1 =
      hSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j * rswVelocityU (uNode j) := by rfl

@[simp]
theorem rswSubcellLeftPlus_two (uNode : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellLeftPlus uNode bNode bAvg j 2 =
      hSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j * rswVelocityV (uNode j) := by rfl

@[simp]
theorem rswSubcellLeftMinus_zero (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellLeftMinus uAvg bNode bAvg j 0 =
      hSubcellLeftMinus bNode (fun k ↦ uAvg k 0) bAvg j := by rfl

@[simp]
theorem rswSubcellLeftMinus_one (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellLeftMinus uAvg bNode bAvg j 1 =
      hSubcellLeftMinus bNode (fun k ↦ uAvg k 0) bAvg j * rswVelocityU (uAvg (j - 1)) := by rfl

@[simp]
theorem rswSubcellLeftMinus_two (uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswSubcellLeftMinus uAvg bNode bAvg j 2 =
      hSubcellLeftMinus bNode (fun k ↦ uAvg k 0) bAvg j * rswVelocityV (uAvg (j - 1)) := by rfl

/-! ### 3. Low-Order Fluxes and Point-Value Residuals -/

/-- Left cell-interface low-order Saint–Venant global flux $\widetilde{\mathbf{G}}_j$ on element
$K_{j+1/2}$. -/
noncomputable def svLowFluxLeft (g n dx : ℝ) (αInt : ℤ → ℝ) (uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  let uP := svInterfaceStatePlus uAvg bAvg j
  let uM := svInterfaceStateMinus uAvg bAvg j
  let bP := bInterfacePlus (fun k ↦ uAvg k 0) bAvg j
  interfaceLLFFlux (svFlux g) (αInt j) uP uM -
    ![0, g * pairAvg (uAvg j 0) (uP 0) * pairJump (bAvg j) bP] -
    ![0, (dx / 2) * pairAvg (manningFriction g n (uAvg j)) (manningFriction g n uP)] -
    rHalf j

@[simp]
theorem svLowFluxLeft_apply (g n dx : ℝ) (αInt : ℤ → ℝ) (uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) :
    svLowFluxLeft g n dx αInt uAvg bAvg rHalf j =
      interfaceLLFFlux (svFlux g) (αInt j)
        (svInterfaceStatePlus uAvg bAvg j) (svInterfaceStateMinus uAvg bAvg j) -
      ![0, g * pairAvg (uAvg j 0) (svInterfaceStatePlus uAvg bAvg j 0) *
        pairJump (bAvg j) (bInterfacePlus (fun k ↦ uAvg k 0) bAvg j)] -
      ![0, (dx / 2) * pairAvg (manningFriction g n (uAvg j))
        (manningFriction g n (svInterfaceStatePlus uAvg bAvg j))] -
      rHalf j := by rfl

/-- Right cell-interface low-order Saint–Venant global flux $\widetilde{\mathbf{G}}_{j+1}$ on
element $K_{j+1/2}$. -/
noncomputable def svLowFluxRight (g n dx : ℝ) (αInt : ℤ → ℝ) (uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  let uP := svInterfaceStatePlus uAvg bAvg (j + 1)
  let uM := svInterfaceStateMinus uAvg bAvg (j + 1)
  let bM := bInterfaceMinus (fun k ↦ uAvg k 0) bAvg (j + 1)
  interfaceLLFFlux (svFlux g) (αInt (j + 1)) uP uM +
    ![0, g * pairAvg (uM 0) (uAvg j 0) * pairJump bM (bAvg j)] +
    ![0, (dx / 2) * pairAvg (manningFriction g n uM) (manningFriction g n (uAvg j))] -
    rHalf j

@[simp]
theorem svLowFluxRight_apply (g n dx : ℝ) (αInt : ℤ → ℝ) (uAvg : ℤ → Fin 2 → ℝ)
    (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 2 → ℝ) (j : ℤ) :
    svLowFluxRight g n dx αInt uAvg bAvg rHalf j =
      interfaceLLFFlux (svFlux g) (αInt (j + 1))
        (svInterfaceStatePlus uAvg bAvg (j + 1)) (svInterfaceStateMinus uAvg bAvg (j + 1)) +
      ![0, g * pairAvg (svInterfaceStateMinus uAvg bAvg (j + 1) 0) (uAvg j 0) *
        pairJump (bInterfaceMinus (fun k ↦ uAvg k 0) bAvg (j + 1)) (bAvg j)] +
      ![0, (dx / 2) * pairAvg (manningFriction g n (svInterfaceStateMinus uAvg bAvg (j + 1)))
        (manningFriction g n (uAvg j))] -
      rHalf j := by rfl

/-- Left cell-interface low-order rotating shallow water global flux $\widetilde{\mathbf{G}}_j$ on
element $K_{j+1/2}$. -/
noncomputable def rswLowFluxLeft (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  let uP := rswInterfaceStatePlus uAvg bAvg j
  let uM := rswInterfaceStateMinus uAvg bAvg j
  let bP := bInterfacePlus (fun k ↦ uAvg k 0) bAvg j
  let fMid := fCor (cellMidpoint x₀ dx j)
  let fL := fCor (gridNode x₀ dx j)
  interfaceLLFFlux (rswFlux g) (αInt j) uP uM -
    ![0,
      g * pairAvg (uAvg j 0) (uP 0) * pairJump (bAvg j) bP -
        (dx / 2) * pairAvg (fMid * uAvg j 2) (fL * uP 2),
      (dx / 2) * pairAvg (fMid * uAvg j 1) (fL * uP 1)] -
    rHalf j

@[simp]
theorem rswLowFluxLeft_apply (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) :
    rswLowFluxLeft g x₀ dx fCor αInt uAvg bAvg rHalf j =
      interfaceLLFFlux (rswFlux g) (αInt j)
        (rswInterfaceStatePlus uAvg bAvg j) (rswInterfaceStateMinus uAvg bAvg j) -
      ![0,
        g * pairAvg (uAvg j 0) (rswInterfaceStatePlus uAvg bAvg j 0) *
          pairJump (bAvg j) (bInterfacePlus (fun k ↦ uAvg k 0) bAvg j) -
          (dx / 2) * pairAvg (fCor (cellMidpoint x₀ dx j) * uAvg j 2)
            (fCor (gridNode x₀ dx j) * rswInterfaceStatePlus uAvg bAvg j 2),
        (dx / 2) * pairAvg (fCor (cellMidpoint x₀ dx j) * uAvg j 1)
          (fCor (gridNode x₀ dx j) * rswInterfaceStatePlus uAvg bAvg j 1)] -
      rHalf j := by rfl

/-- Right cell-interface low-order rotating shallow water global flux
$\widetilde{\mathbf{G}}_{j+1}$ on element $K_{j+1/2}$. -/
noncomputable def rswLowFluxRight (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  let uP := rswInterfaceStatePlus uAvg bAvg (j + 1)
  let uM := rswInterfaceStateMinus uAvg bAvg (j + 1)
  let bM := bInterfaceMinus (fun k ↦ uAvg k 0) bAvg (j + 1)
  let fMid := fCor (cellMidpoint x₀ dx j)
  let fR := fCor (gridNode x₀ dx (j + 1))
  interfaceLLFFlux (rswFlux g) (αInt (j + 1)) uP uM +
    ![0,
      g * pairAvg (uM 0) (uAvg j 0) * pairJump bM (bAvg j) -
        (dx / 2) * pairAvg (fR * uM 2) (fMid * uAvg j 2),
      (dx / 2) * pairAvg (fR * uM 1) (fMid * uAvg j 1)] -
    rHalf j

@[simp]
theorem rswLowFluxRight_apply (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αInt : ℤ → ℝ)
    (uAvg : ℤ → Fin 3 → ℝ) (bAvg : ℤ → ℝ) (rHalf : ℤ → Fin 3 → ℝ) (j : ℤ) :
    rswLowFluxRight g x₀ dx fCor αInt uAvg bAvg rHalf j =
      interfaceLLFFlux (rswFlux g) (αInt (j + 1))
        (rswInterfaceStatePlus uAvg bAvg (j + 1)) (rswInterfaceStateMinus uAvg bAvg (j + 1)) +
      ![0,
        g * pairAvg (rswInterfaceStateMinus uAvg bAvg (j + 1) 0) (uAvg j 0) *
          pairJump (bInterfaceMinus (fun k ↦ uAvg k 0) bAvg (j + 1)) (bAvg j) -
          (dx / 2) * pairAvg (fCor (gridNode x₀ dx (j + 1)) *
              rswInterfaceStateMinus uAvg bAvg (j + 1) 2)
            (fCor (cellMidpoint x₀ dx j) * uAvg j 2),
        (dx / 2) * pairAvg (fCor (gridNode x₀ dx (j + 1)) *
            rswInterfaceStateMinus uAvg bAvg (j + 1) 1)
          (fCor (cellMidpoint x₀ dx j) * uAvg j 1)] -
      rHalf j := by rfl

/-- Low-order right-going point-value residual $\widetilde{\overrightarrow{\mathbf{\Phi}}}_{j-1/2}$
acting at node $x_j$ for the Saint–Venant system. -/
noncomputable def svLowResRight (g n dx : ℝ) (αSubL : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  let uP := svSubcellLeftPlus uNode bNode bAvg j
  let uM := svSubcellLeftMinus uAvg bNode bAvg j
  let bP := bSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j
  (2 / dx) •
    (svFlux g (uNode j) - interfaceLLFFlux (svFlux g) (αSubL j) uP uM +
      ![0, g * pairAvg (uNode j 0) (uP 0) * pairJump (bNode j) bP] +
      ![0, (dx / 4) * pairAvg (manningFriction g n (uNode j)) (manningFriction g n uP)])

@[simp]
theorem svLowResRight_apply (g n dx : ℝ) (αSubL : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svLowResRight g n dx αSubL uNode uAvg bNode bAvg j =
      (2 / dx) •
        (svFlux g (uNode j) -
          interfaceLLFFlux (svFlux g) (αSubL j)
            (svSubcellLeftPlus uNode bNode bAvg j) (svSubcellLeftMinus uAvg bNode bAvg j) +
          ![0, g * pairAvg (uNode j 0) (svSubcellLeftPlus uNode bNode bAvg j 0) *
            pairJump (bNode j) (bSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j)] +
          ![0, (dx / 4) * pairAvg (manningFriction g n (uNode j))
            (manningFriction g n (svSubcellLeftPlus uNode bNode bAvg j))]) := by rfl

/-- Low-order left-going point-value residual $\widetilde{\overleftarrow{\mathbf{\Phi}}}_{j+1/2}$
acting at node $x_j$ for the Saint–Venant system. -/
noncomputable def svLowResLeft (g n dx : ℝ) (αSubR : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) : Fin 2 → ℝ :=
  let uP := svSubcellRightPlus uAvg bNode bAvg j
  let uM := svSubcellRightMinus uNode bNode bAvg j
  let bM := bSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j
  (2 / dx) •
    (interfaceLLFFlux (svFlux g) (αSubR j) uP uM - svFlux g (uNode j) +
      ![0, g * pairAvg (uM 0) (uNode j 0) * pairJump bM (bNode j)] +
      ![0, (dx / 4) * pairAvg (manningFriction g n uM) (manningFriction g n (uNode j))])

@[simp]
theorem svLowResLeft_apply (g n dx : ℝ) (αSubR : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 2 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    svLowResLeft g n dx αSubR uNode uAvg bNode bAvg j =
      (2 / dx) •
        (interfaceLLFFlux (svFlux g) (αSubR j)
            (svSubcellRightPlus uAvg bNode bAvg j)
            (svSubcellRightMinus uNode bNode bAvg j) -
          svFlux g (uNode j) +
          ![0, g * pairAvg (svSubcellRightMinus uNode bNode bAvg j 0) (uNode j 0) *
            pairJump (bSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j) (bNode j)] +
          ![0, (dx / 4) * pairAvg (manningFriction g n (svSubcellRightMinus uNode bNode bAvg j))
            (manningFriction g n (uNode j))]) := by rfl

/-- Low-order right-going point-value residual $\widetilde{\overrightarrow{\mathbf{\Phi}}}_{j-1/2}$
acting at node $x_j$ for the rotating shallow water equations. -/
noncomputable def rswLowResRight (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αSubL : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  let uP := rswSubcellLeftPlus uNode bNode bAvg j
  let uM := rswSubcellLeftMinus uAvg bNode bAvg j
  let bP := bSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j
  let fNode := fCor (gridNode x₀ dx j)
  let fSubL := fCor (gridNode x₀ dx j - dx / 4)
  (2 / dx) •
    (rswFlux g (uNode j) - interfaceLLFFlux (rswFlux g) (αSubL j) uP uM +
      ![0, g * pairAvg (uNode j 0) (uP 0) * pairJump (bNode j) bP, 0] -
      ![0,
        (dx / 4) * pairAvg (fNode * uNode j 2) (fSubL * uP 2),
        -(dx / 4) * pairAvg (fNode * uNode j 1) (fSubL * uP 1)])

@[simp]
theorem rswLowResRight_apply (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αSubL : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswLowResRight g x₀ dx fCor αSubL uNode uAvg bNode bAvg j =
      (2 / dx) •
        (rswFlux g (uNode j) -
          interfaceLLFFlux (rswFlux g) (αSubL j)
            (rswSubcellLeftPlus uNode bNode bAvg j) (rswSubcellLeftMinus uAvg bNode bAvg j) +
          ![0, g * pairAvg (uNode j 0) (rswSubcellLeftPlus uNode bNode bAvg j 0) *
            pairJump (bNode j) (bSubcellLeftPlus (fun k ↦ uNode k 0) bNode bAvg j), 0] -
          ![0,
            (dx / 4) * pairAvg (fCor (gridNode x₀ dx j) * uNode j 2)
              (fCor (gridNode x₀ dx j - dx / 4) * rswSubcellLeftPlus uNode bNode bAvg j 2),
            -(dx / 4) * pairAvg (fCor (gridNode x₀ dx j) * uNode j 1)
              (fCor (gridNode x₀ dx j - dx / 4) * rswSubcellLeftPlus uNode bNode bAvg j 1)]) :=
  by rfl

/-- Low-order left-going point-value residual $\widetilde{\overleftarrow{\mathbf{\Phi}}}_{j+1/2}$
acting at node $x_j$ for the rotating shallow water equations. -/
noncomputable def rswLowResLeft (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αSubR : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) : Fin 3 → ℝ :=
  let uP := rswSubcellRightPlus uAvg bNode bAvg j
  let uM := rswSubcellRightMinus uNode bNode bAvg j
  let bM := bSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j
  let fNode := fCor (gridNode x₀ dx j)
  let fSubR := fCor (cellQuarter x₀ dx j)
  (2 / dx) •
    (interfaceLLFFlux (rswFlux g) (αSubR j) uP uM - rswFlux g (uNode j) +
      ![0, g * pairAvg (uM 0) (uNode j 0) * pairJump bM (bNode j), 0] -
      ![0,
        (dx / 4) * pairAvg (fSubR * uM 2) (fNode * uNode j 2),
        -(dx / 4) * pairAvg (fSubR * uM 1) (fNode * uNode j 1)])

@[simp]
theorem rswLowResLeft_apply (g x₀ dx : ℝ) (fCor : ℝ → ℝ) (αSubR : ℤ → ℝ)
    (uNode uAvg : ℤ → Fin 3 → ℝ) (bNode bAvg : ℤ → ℝ) (j : ℤ) :
    rswLowResLeft g x₀ dx fCor αSubR uNode uAvg bNode bAvg j =
      (2 / dx) •
        (interfaceLLFFlux (rswFlux g) (αSubR j)
            (rswSubcellRightPlus uAvg bNode bAvg j)
            (rswSubcellRightMinus uNode bNode bAvg j) -
          rswFlux g (uNode j) +
          ![0, g * pairAvg (rswSubcellRightMinus uNode bNode bAvg j 0) (uNode j 0) *
            pairJump (bSubcellRightMinus (fun k ↦ uNode k 0) bNode bAvg j) (bNode j), 0] -
          ![0,
            (dx / 4) * pairAvg (fCor (cellQuarter x₀ dx j) *
                rswSubcellRightMinus uNode bNode bAvg j 2)
              (fCor (gridNode x₀ dx j) * uNode j 2),
            -(dx / 4) * pairAvg (fCor (cellQuarter x₀ dx j) *
                rswSubcellRightMinus uNode bNode bAvg j 1)
              (fCor (gridNode x₀ dx j) * uNode j 1)]) := by rfl

end Papers.arxiv_2510_26862
