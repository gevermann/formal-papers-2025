module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Moreno Pintore and Bruno Després,
"A 3D Machine Learning based Volume Of Fluid scheme without explicit interface reconstruction",
arXiv:2507.05218 (v1), https://arxiv.org/abs/2507.05218. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Order.Interval.Set.ProjIcc
public import Papers.arxiv_2507_05218.StencilSymmetries

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3D Directional Splitting, Upwind Stencils, Discrete Conservation, and Admissibility Bounds

Formalization of the 3D directional splitting finite-volume scheme, upwind-oriented cubic stencil
extraction (unified with `StencilSymmetries`), raw VOF-ML neural-network numerical flux, discrete
volume conservation on periodic grids, complementary fluid evolution, flux admissibility bounds, and
metric interval projection (`Set.projIcc`) from Sections 2.4 and 3.2 of Moreno Pintore and Bruno
Després, *A 3D Machine Learning based Volume Of Fluid scheme without explicit interface
reconstruction* (`arXiv:2507.05218v1`, `main.tex`). Proved under
standard Lean axioms.

## Main declarations

- **Finite-volume step & complementary fluid**: `fvStep6Faces`, `complementField`,
  `complementField_involutive`, `complementField_mem_Icc_iff`.
- **Directional splitting & upwind stencils**: `conservativeFaceOutFlux`,
  `fvStep6Faces_eq_conservative`, `sweepX`, `sweepY`, `sweepZ`, `splitStep3D`, `sweepXNeg`,
  `sweepYNeg`, `sweepZNeg`, `sweepXSigned`, `sweepYSigned`, `sweepZSigned`, `stencilOffset`,
  `extractLocalStencil`, `extractDirectionalStencil`, `upwindOrientationSymm`,
  `upwindOrientationSymm_inv_mem_fluxVaryingTransversal`, `extractDirectionalStencil_eq_smul`,
  `extractDirectionalStencil_zero_true`, `extractDirectionalStencil_center`,
  `extractDirectionalStencil_complementField`.
- **Flattened stencil & raw VOF-ML flux**: `flattenStencil`, `flattenStencil_stencilFin3Equiv`,
  `flattenStencil_one_sub`, `flattenStencil_fluidSwitch`, `flattenStencil_smul`,
  `vofmlNetworkInput`, `evalFluxANN`, `vofmlRawFlux`, `vofmlRawFluxANN`.
- **Discrete conservation & complementary evolution**: `sum_fvStep6Faces_of_conservative`,
  `sum_sweepX`, `sum_sweepY`, `sum_sweepZ`, `sum_splitStep3D`, `sum_sweepXSigned`,
  `sum_sweepYSigned`, `sum_sweepZSigned`, `complementField_sweepX`, `complementField_sweepY`,
  `complementField_sweepZ`, `sweepX_mem_Icc_iff_nonneg_complement`.
- **Admissibility bounds & metric clamping**: `fluxLowerBound`, `fluxUpperBound`,
  `mem_fluxBounds_iff_nm4`, `self_mem_fluxBounds`, `fluxLowerBound_le_fluxUpperBound`,
  `fluxBounds_subset_Icc_zero_one`, `fluxLowerBound_one_sub`, `fluxUpperBound_one_sub`,
  `clampIcc`, `clampIcc_eq_coe_projIcc`, `clampIcc_mem_Icc`, `clampIcc_eq_self`,
  `abs_clampIcc_sub_le`, `projIcc_sub_dist_le`, `clampIcc_one_sub`.

## Source correspondence

From `main.tex` (`arXiv:2507.05218v1`): Section 2.4
(`\label{sec:nn_in_FV}`, lines 431–521: `\label{eq:fv_step}`, `\label{eq:fv_split}`, Definition 2.3
`\label{eq:dudu}`) and Section 3.2 (`\label{sec:non-neg}`, lines 777–903: `\label{eq:cd1}`,
`\label{eq:cd2}`, `\label{eq:nm4}`, compatibility remark, and metric interval projection).
-/

public section

namespace Papers.arxiv_2507_05218

/-! ### 1. Unsplit Six-Face Finite-Volume Step and Complementary Fluid -/

section BasicFVAndComplement
variable {I : Type*}

/-- Unsplit six-face finite-volume update subtracting outward signed face fluxes. -/
def fvStep6Faces (α : I → I → I → ℝ) (g : Fin 3 × Bool → I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - ∑ f : Fin 3 × Bool, g f i j k
lemma fvStep6Faces_def (α : I → I → I → ℝ) (g : Fin 3 × Bool → I → I → I → ℝ) (i j k : I) :
    fvStep6Faces α g i j k = α i j k - ∑ f : Fin 3 × Bool, g f i j k := by rfl

/-- Complementary fluid volume-fraction field `μ = 1 - α`. -/
def complementField (α : I → I → I → ℝ) (i j k : I) : ℝ := 1 - α i j k
lemma complementField_def (α : I → I → I → ℝ) (i j k : I) :
    complementField α i j k = 1 - α i j k := by rfl
@[simp, grind =] lemma complementField_apply (α : I → I → I → ℝ) (i j k : I) :
    complementField α i j k = 1 - α i j k := by rfl
/-- Applying `complementField` twice recovers the original volume-fraction field. -/
@[simp, grind =] theorem complementField_involutive (α : I → I → I → ℝ) :
    complementField (complementField α) = α := by ext i j k; simp
/-- Complementary volume fraction membership in `[0, 1]` matches primary membership in `[0, 1]`. -/
theorem complementField_mem_Icc_iff (α : I → I → I → ℝ) (i j k : I) :
    complementField α i j k ∈ Set.Icc 0 1 ↔ α i j k ∈ Set.Icc 0 1 := by
  simp only [Set.mem_Icc, complementField_apply]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
end BasicFVAndComplement

/-! ### 2. Directional Splitting Sweeps and Upwind Stencil Extraction -/

section GridAndSplitting
variable {I : Type*} [AddCommGroup I] [One I]

/-- Conservative six-face outward signed flux tuple from directional fluxes and Courant numbers. -/
def conservativeFaceOutFlux (βx βy βz : ℝ) (fx fy fz : I → I → I → ℝ) :
    Fin 3 × Bool → I → I → I → ℝ
  | (0, true), i, j, k => βx * fx i j k
  | (0, false), i, j, k => -βx * fx (i - 1) j k
  | (1, true), i, j, k => βy * fy i j k
  | (1, false), i, j, k => -βy * fy i (j - 1) k
  | (2, true), i, j, k => βz * fz i j k
  | (2, false), i, j, k => -βz * fz i j (k - 1)
@[simp, grind =] lemma conservativeFaceOutFlux_zero_true (βx βy βz : ℝ) (fx fy fz : I → I → I → ℝ)
    (i j k : I) :
    conservativeFaceOutFlux βx βy βz fx fy fz (0, true) i j k = βx * fx i j k := by rfl
@[simp, grind =] lemma conservativeFaceOutFlux_zero_false (βx βy βz : ℝ) (fx fy fz : I → I → I → ℝ)
    (i j k : I) :
    conservativeFaceOutFlux βx βy βz fx fy fz (0, false) i j k = -βx * fx (i - 1) j k := by rfl
@[simp, grind =] lemma conservativeFaceOutFlux_one_true (βx βy βz : ℝ) (fx fy fz : I → I → I → ℝ)
    (i j k : I) :
    conservativeFaceOutFlux βx βy βz fx fy fz (1, true) i j k = βy * fy i j k := by rfl
@[simp, grind =] lemma conservativeFaceOutFlux_one_false (βx βy βz : ℝ) (fx fy fz : I → I → I → ℝ)
    (i j k : I) :
    conservativeFaceOutFlux βx βy βz fx fy fz (1, false) i j k = -βy * fy i (j - 1) k := by rfl
@[simp, grind =] lemma conservativeFaceOutFlux_two_true (βx βy βz : ℝ) (fx fy fz : I → I → I → ℝ)
    (i j k : I) :
    conservativeFaceOutFlux βx βy βz fx fy fz (2, true) i j k = βz * fz i j k := by rfl
@[simp, grind =] lemma conservativeFaceOutFlux_two_false (βx βy βz : ℝ) (fx fy fz : I → I → I → ℝ)
    (i j k : I) :
    conservativeFaceOutFlux βx βy βz fx fy fz (2, false) i j k = -βz * fz i j (k - 1) := by rfl

/-- Reduction of `fvStep6Faces` under `conservativeFaceOutFlux` to three-axis divergence form. -/
theorem fvStep6Faces_eq_conservative (βx βy βz : ℝ) (α fx fy fz : I → I → I → ℝ) (i j k : I) :
    fvStep6Faces α (conservativeFaceOutFlux βx βy βz fx fy fz) i j k =
      α i j k - (βx * (fx i j k - fx (i - 1) j k) + βy * (fy i j k - fy i (j - 1) k) +
        βz * (fz i j k - fz i j (k - 1))) := by
  rw [fvStep6Faces_def, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_bool, conservativeFaceOutFlux_zero_true,
    conservativeFaceOutFlux_zero_false, conservativeFaceOutFlux_one_true,
    conservativeFaceOutFlux_one_false, conservativeFaceOutFlux_two_true,
    conservativeFaceOutFlux_two_false]; ring

/-- Conservative one-dimensional positive-velocity `x`-direction sweep. -/
def sweepX (βx : ℝ) (α fluxX : I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - βx * (fluxX i j k - fluxX (i - 1) j k)
lemma sweepX_def (βx : ℝ) (α fluxX : I → I → I → ℝ) (i j k : I) :
    sweepX βx α fluxX i j k = α i j k - βx * (fluxX i j k - fluxX (i - 1) j k) := by rfl
@[simp, grind =] lemma sweepX_apply (βx : ℝ) (α fluxX : I → I → I → ℝ) (i j k : I) :
    sweepX βx α fluxX i j k = α i j k - βx * (fluxX i j k - fluxX (i - 1) j k) := by rfl
/-- Conservative one-dimensional positive-velocity `y`-direction sweep. -/
def sweepY (βy : ℝ) (α fluxY : I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - βy * (fluxY i j k - fluxY i (j - 1) k)
lemma sweepY_def (βy : ℝ) (α fluxY : I → I → I → ℝ) (i j k : I) :
    sweepY βy α fluxY i j k = α i j k - βy * (fluxY i j k - fluxY i (j - 1) k) := by rfl
@[simp, grind =] lemma sweepY_apply (βy : ℝ) (α fluxY : I → I → I → ℝ) (i j k : I) :
    sweepY βy α fluxY i j k = α i j k - βy * (fluxY i j k - fluxY i (j - 1) k) := by rfl
/-- Conservative one-dimensional positive-velocity `z`-direction sweep. -/
def sweepZ (βz : ℝ) (α fluxZ : I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - βz * (fluxZ i j k - fluxZ i j (k - 1))
lemma sweepZ_def (βz : ℝ) (α fluxZ : I → I → I → ℝ) (i j k : I) :
    sweepZ βz α fluxZ i j k = α i j k - βz * (fluxZ i j k - fluxZ i j (k - 1)) := by rfl
@[simp, grind =] lemma sweepZ_apply (βz : ℝ) (α fluxZ : I → I → I → ℝ) (i j k : I) :
    sweepZ βz α fluxZ i j k = α i j k - βz * (fluxZ i j k - fluxZ i j (k - 1)) := by rfl
/-- Three-step directional splitting update composing `sweepX`, `sweepY`, and `sweepZ`. -/
def splitStep3D (βx βy βz : ℝ) (α fluxX fluxY fluxZ : I → I → I → ℝ) : I → I → I → ℝ :=
  sweepZ βz (sweepY βy (sweepX βx α fluxX) fluxY) fluxZ
lemma splitStep3D_def (βx βy βz : ℝ) (α fluxX fluxY fluxZ : I → I → I → ℝ) :
    splitStep3D βx βy βz α fluxX fluxY fluxZ =
      sweepZ βz (sweepY βy (sweepX βx α fluxX) fluxY) fluxZ := by rfl
@[simp, grind =] lemma splitStep3D_apply (βx βy βz : ℝ) (α fluxX fluxY fluxZ : I → I → I → ℝ)
    (i j k : I) : splitStep3D βx βy βz α fluxX fluxY fluxZ i j k =
      sweepZ βz (sweepY βy (sweepX βx α fluxX) fluxY) fluxZ i j k := by rfl

/-- Negative-velocity `x`-direction sweep with non-negative Courant magnitude `βx`. -/
def sweepXNeg (βx : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - βx * (fluxNeg i j k - fluxNeg (i + 1) j k)
lemma sweepXNeg_def (βx : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepXNeg βx α fluxNeg i j k = α i j k - βx * (fluxNeg i j k - fluxNeg (i + 1) j k) := by rfl
@[simp, grind =] lemma sweepXNeg_apply (βx : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepXNeg βx α fluxNeg i j k = α i j k - βx * (fluxNeg i j k - fluxNeg (i + 1) j k) := by rfl
/-- Negative-velocity `y`-direction sweep with non-negative Courant magnitude `βy`. -/
def sweepYNeg (βy : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - βy * (fluxNeg i j k - fluxNeg i (j + 1) k)
lemma sweepYNeg_def (βy : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepYNeg βy α fluxNeg i j k = α i j k - βy * (fluxNeg i j k - fluxNeg i (j + 1) k) := by rfl
@[simp, grind =] lemma sweepYNeg_apply (βy : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepYNeg βy α fluxNeg i j k = α i j k - βy * (fluxNeg i j k - fluxNeg i (j + 1) k) := by rfl
/-- Negative-velocity `z`-direction sweep with non-negative Courant magnitude `βz`. -/
def sweepZNeg (βz : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) : ℝ :=
  α i j k - βz * (fluxNeg i j k - fluxNeg i j (k + 1))
lemma sweepZNeg_def (βz : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepZNeg βz α fluxNeg i j k = α i j k - βz * (fluxNeg i j k - fluxNeg i j (k + 1)) := by rfl
@[simp, grind =] lemma sweepZNeg_apply (βz : ℝ) (α fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepZNeg βz α fluxNeg i j k = α i j k - βz * (fluxNeg i j k - fluxNeg i j (k + 1)) := by rfl

/-- Signed-velocity `x`-direction sweep dispatching to `sweepX cx` or `sweepXNeg (-cx)`. -/
noncomputable def sweepXSigned (cx : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) (i j k : I) : ℝ :=
  if 0 ≤ cx then sweepX cx α fluxPos i j k else sweepXNeg (-cx) α fluxNeg i j k
lemma sweepXSigned_def (cx : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepXSigned cx α fluxPos fluxNeg i j k =
      if 0 ≤ cx then sweepX cx α fluxPos i j k else sweepXNeg (-cx) α fluxNeg i j k := by rfl
lemma sweepXSigned_of_nonneg {cx : ℝ} (hcx : 0 ≤ cx) (α fluxPos fluxNeg : I → I → I → ℝ)
    (i j k : I) : sweepXSigned cx α fluxPos fluxNeg i j k = sweepX cx α fluxPos i j k := by
  rw [sweepXSigned_def]; split_ifs; rfl
lemma sweepXSigned_of_neg {cx : ℝ} (hcx : cx < 0) (α fluxPos fluxNeg : I → I → I → ℝ)
    (i j k : I) : sweepXSigned cx α fluxPos fluxNeg i j k = sweepXNeg (-cx) α fluxNeg i j k := by
  rw [sweepXSigned_def]; split_ifs with h <;> [exact absurd h hcx.not_ge; rfl]
/-- Signed-velocity `y`-direction sweep dispatching to `sweepY cy` or `sweepYNeg (-cy)`. -/
noncomputable def sweepYSigned (cy : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) (i j k : I) : ℝ :=
  if 0 ≤ cy then sweepY cy α fluxPos i j k else sweepYNeg (-cy) α fluxNeg i j k
lemma sweepYSigned_def (cy : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepYSigned cy α fluxPos fluxNeg i j k =
      if 0 ≤ cy then sweepY cy α fluxPos i j k else sweepYNeg (-cy) α fluxNeg i j k := by rfl
lemma sweepYSigned_of_nonneg {cy : ℝ} (hcy : 0 ≤ cy) (α fluxPos fluxNeg : I → I → I → ℝ)
    (i j k : I) : sweepYSigned cy α fluxPos fluxNeg i j k = sweepY cy α fluxPos i j k := by
  rw [sweepYSigned_def]; split_ifs; rfl
lemma sweepYSigned_of_neg {cy : ℝ} (hcy : cy < 0) (α fluxPos fluxNeg : I → I → I → ℝ)
    (i j k : I) : sweepYSigned cy α fluxPos fluxNeg i j k = sweepYNeg (-cy) α fluxNeg i j k := by
  rw [sweepYSigned_def]; split_ifs with h <;> [exact absurd h hcy.not_ge; rfl]
/-- Signed-velocity `z`-direction sweep dispatching to `sweepZ cz` or `sweepZNeg (-cz)`. -/
noncomputable def sweepZSigned (cz : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) (i j k : I) : ℝ :=
  if 0 ≤ cz then sweepZ cz α fluxPos i j k else sweepZNeg (-cz) α fluxNeg i j k
lemma sweepZSigned_def (cz : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) (i j k : I) :
    sweepZSigned cz α fluxPos fluxNeg i j k =
      if 0 ≤ cz then sweepZ cz α fluxPos i j k else sweepZNeg (-cz) α fluxNeg i j k := by rfl
lemma sweepZSigned_of_nonneg {cz : ℝ} (hcz : 0 ≤ cz) (α fluxPos fluxNeg : I → I → I → ℝ)
    (i j k : I) : sweepZSigned cz α fluxPos fluxNeg i j k = sweepZ cz α fluxPos i j k := by
  rw [sweepZSigned_def]; split_ifs; rfl
lemma sweepZSigned_of_neg {cz : ℝ} (hcz : cz < 0) (α fluxPos fluxNeg : I → I → I → ℝ)
    (i j k : I) : sweepZSigned cz α fluxPos fluxNeg i j k = sweepZNeg (-cz) α fluxNeg i j k := by
  rw [sweepZSigned_def]; split_ifs with h <;> [exact absurd h hcz.not_ge; rfl]

/-- Upwind-signed integer stencil offset centered at `m`. -/
def stencilOffset (m : ℕ) (positive : Bool) (a : Fin (2 * m + 1)) : ℤ :=
  if positive then (a.val : ℤ) - (m : ℤ) else (m : ℤ) - (a.val : ℤ)
lemma stencilOffset_def (m : ℕ) (positive : Bool) (a : Fin (2 * m + 1)) :
    stencilOffset m positive a =
      if positive then (a.val : ℤ) - (m : ℤ) else (m : ℤ) - (a.val : ℤ) := by rfl
@[simp, grind =] lemma stencilOffset_true (m : ℕ) (a : Fin (2 * m + 1)) :
    stencilOffset m true a = (a.val : ℤ) - (m : ℤ) := by rfl
@[simp, grind =] lemma stencilOffset_false (m : ℕ) (a : Fin (2 * m + 1)) :
    stencilOffset m false a = (m : ℤ) - (a.val : ℤ) := by rfl
@[simp, grind =] lemma stencilOffset_center (m : ℕ) (positive : Bool) :
    stencilOffset m positive ⟨m, by omega⟩ = 0 := by cases positive <;> simp

/-- Local `(2m + 1) × (2m + 1) × (2m + 1)` cubic stencil extraction centered at `(i, j, k)`. -/
def extractLocalStencil (m : ℕ) (α : I → I → I → ℝ) (i j k : I) :
    Stencil3D (2 * m + 1) := fun a b c ↦
  α (i + (((a.val : ℤ) - (m : ℤ)) • (1 : I))) (j + (((b.val : ℤ) - (m : ℤ)) • (1 : I)))
    (k + (((c.val : ℤ) - (m : ℤ)) • (1 : I)))
lemma extractLocalStencil_def (m : ℕ) (α : I → I → I → ℝ) (i j k : I) :
    extractLocalStencil m α i j k = fun a b c ↦
      α (i + (((a.val : ℤ) - (m : ℤ)) • (1 : I))) (j + (((b.val : ℤ) - (m : ℤ)) • (1 : I)))
        (k + (((c.val : ℤ) - (m : ℤ)) • (1 : I))) := by rfl
@[simp, grind =] lemma extractLocalStencil_apply (m : ℕ) (α : I → I → I → ℝ) (i j k : I)
    (a b c : Fin (2 * m + 1)) : extractLocalStencil m α i j k a b c =
      α (i + (((a.val : ℤ) - (m : ℤ)) • (1 : I))) (j + (((b.val : ℤ) - (m : ℤ)) • (1 : I)))
        (k + (((c.val : ℤ) - (m : ℤ)) • (1 : I))) := by rfl

/-- Directionally aligned and upwind-oriented local cubic stencil extraction at `(i, j, k)`. -/
def extractDirectionalStencil (m : ℕ) (dir : Fin 3) (positive : Bool) (α : I → I → I → ℝ)
    (i j k : I) : Stencil3D (2 * m + 1) :=
  fun a b c ↦ match dir with
    | 0 => α (i + (stencilOffset m positive a • (1 : I)))
             (j + (((b.val : ℤ) - (m : ℤ)) • (1 : I))) (k + (((c.val : ℤ) - (m : ℤ)) • (1 : I)))
    | 1 => α (i + (((c.val : ℤ) - (m : ℤ)) • (1 : I)))
             (j + (stencilOffset m positive a • (1 : I))) (k + (((b.val : ℤ) - (m : ℤ)) • (1 : I)))
    | 2 => α (i + (((b.val : ℤ) - (m : ℤ)) • (1 : I)))
             (j + (((c.val : ℤ) - (m : ℤ)) • (1 : I))) (k + (stencilOffset m positive a • (1 : I)))
lemma extractDirectionalStencil_def (m : ℕ) (dir : Fin 3) (positive : Bool) (α : I → I → I → ℝ)
    (i j k : I) (a b c : Fin (2 * m + 1)) :
    extractDirectionalStencil m dir positive α i j k a b c = match dir with
      | 0 => α (i + (stencilOffset m positive a • (1 : I)))
               (j + (((b.val : ℤ) - (m : ℤ)) • (1 : I))) (k + (((c.val : ℤ) - (m : ℤ)) • (1 : I)))
      | 1 => α (i + (((c.val : ℤ) - (m : ℤ)) • (1 : I)))
               (j + (stencilOffset m positive a • (1 : I)))
               (k + (((b.val : ℤ) - (m : ℤ)) • (1 : I)))
      | 2 => α (i + (((b.val : ℤ) - (m : ℤ)) • (1 : I)))
               (j + (((c.val : ℤ) - (m : ℤ)) • (1 : I)))
               (k + (stencilOffset m positive a • (1 : I))) := by rfl

/-- Cubic symmetry aligning the `(dir, positive)` upwind direction with the positive `x`-axis
orientation on `Stencil3D (2 * m + 1)`. -/
def upwindOrientationSymm (dir : Fin 3) (positive : Bool) : CubeSymmetry :=
  match dir, positive with
  | 0, true => 1
  | 0, false => reflX
  | 1, true => rotCyclicAxes⁻¹
  | 1, false => reflX * rotCyclicAxes⁻¹
  | 2, true => rotCyclicAxes
  | 2, false => reflX * rotCyclicAxes

lemma upwindOrientationSymm_def (dir : Fin 3) (positive : Bool) :
    upwindOrientationSymm dir positive = match dir, positive with
      | 0, true => 1
      | 0, false => reflX
      | 1, true => rotCyclicAxes⁻¹
      | 1, false => reflX * rotCyclicAxes⁻¹
      | 2, true => rotCyclicAxes
      | 2, false => reflX * rotCyclicAxes := by rfl

@[simp, grind =] lemma upwindOrientationSymm_zero_true :
    upwindOrientationSymm 0 true = 1 := by rfl
@[simp, grind =] lemma upwindOrientationSymm_zero_false :
    upwindOrientationSymm 0 false = reflX := by rfl
@[simp, grind =] lemma upwindOrientationSymm_one_true :
    upwindOrientationSymm 1 true = rotCyclicAxes⁻¹ := by rfl
@[simp, grind =] lemma upwindOrientationSymm_one_false :
    upwindOrientationSymm 1 false = reflX * rotCyclicAxes⁻¹ := by rfl
@[simp, grind =] lemma upwindOrientationSymm_two_true :
    upwindOrientationSymm 2 true = rotCyclicAxes := by rfl
@[simp, grind =] lemma upwindOrientationSymm_two_false :
    upwindOrientationSymm 2 false = reflX * rotCyclicAxes := by rfl

private lemma inv_rotCyclicAxes_eq_sq : rotCyclicAxes⁻¹ = rotCyclicAxes ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', rotCyclicAxes_cubed]

private lemma inv_reflX_mul_inv_rotCyclicAxes :
    (reflX * rotCyclicAxes⁻¹)⁻¹ = rotCyclicAxes * reflX := by
  rw [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right (by rw [← sq, reflX_sq])]

private lemma inv_reflX_mul_rotCyclicAxes :
    (reflX * rotCyclicAxes)⁻¹ = rotCyclicAxes ^ 2 * reflX := by
  rw [mul_inv_rev, inv_rotCyclicAxes_eq_sq, inv_eq_of_mul_eq_one_right (by rw [← sq, reflX_sq])]

/-- The inverse of every upwind orientation symmetry belongs to the 6-element signed-axis
transversal `fluxVaryingTransversal`. -/
theorem upwindOrientationSymm_inv_mem_fluxVaryingTransversal
    (dir : Fin 3) (positive : Bool) :
    (upwindOrientationSymm dir positive)⁻¹ ∈ fluxVaryingTransversal := by
  rw [mem_fluxVaryingTransversal_iff]
  fin_cases dir <;> cases positive
  · exact ⟨1, cyclicAxisSubgroup.one_mem, reflX,
      (mem_reflXSubgroup_iff reflX).mpr ⟨1, zpow_one _⟩, by
        change (1 : CubeSymmetry) * reflX = reflX⁻¹
        rw [one_mul]
        exact (inv_eq_of_mul_eq_one_right (by rw [← sq, reflX_sq])).symm⟩
  · exact ⟨1, cyclicAxisSubgroup.one_mem, 1, reflXSubgroup.one_mem, by simp⟩
  · exact ⟨rotCyclicAxes, (mem_cyclicAxisSubgroup_iff _).mpr ⟨1, zpow_one _⟩,
      reflX, (mem_reflXSubgroup_iff _).mpr ⟨1, zpow_one _⟩,
      inv_reflX_mul_inv_rotCyclicAxes.symm⟩
  · refine ⟨rotCyclicAxes, (mem_cyclicAxisSubgroup_iff _).mpr ⟨1, zpow_one _⟩,
      1, reflXSubgroup.one_mem, by simp⟩
  · exact ⟨rotCyclicAxes ^ 2, (mem_cyclicAxisSubgroup_iff _).mpr ⟨2, zpow_ofNat _ 2⟩,
      reflX, (mem_reflXSubgroup_iff _).mpr ⟨1, zpow_one _⟩,
      inv_reflX_mul_rotCyclicAxes.symm⟩
  · exact ⟨rotCyclicAxes ^ 2, (mem_cyclicAxisSubgroup_iff _).mpr ⟨2, zpow_ofNat _ 2⟩,
      1, reflXSubgroup.one_mem, by simp [inv_rotCyclicAxes_eq_sq]⟩

private lemma nat_sub_eq_int_sub (m : ℕ) (a : Fin (2 * m + 1)) :
    ((2 * m - a.val : ℕ) : ℤ) - (m : ℤ) = (m : ℤ) - (a.val : ℤ) := by
  have hlt : a.val < 2 * m + 1 := a.isLt
  omega

/-- Extracting an upwind directional stencil equals applying `upwindOrientationSymm dir positive`
to the unrotated local cubic stencil `extractLocalStencil m α i j k`. -/
theorem extractDirectionalStencil_eq_smul (m : ℕ) (dir : Fin 3) (positive : Bool)
    (α : I → I → I → ℝ) (i j k : I) :
    extractDirectionalStencil m dir positive α i j k =
      upwindOrientationSymm dir positive • extractLocalStencil m α i j k := by
  ext a b c
  fin_cases dir <;> cases positive
  · simp [extractDirectionalStencil_def, smul_stencil3D_reflX, nat_sub_eq_int_sub]
  · simp [extractDirectionalStencil_def, one_smul]
  · change extractDirectionalStencil m 1 false α i j k a b c =
      ((reflX * rotCyclicAxes⁻¹) • extractLocalStencil m α i j k) a b c
    rw [mul_smul, smul_stencil3D_reflX, inv_rotCyclicAxes_eq_sq, sq, mul_smul,
      smul_stencil3D_rotCyclicAxes, smul_stencil3D_rotCyclicAxes]
    simp [extractDirectionalStencil_def, nat_sub_eq_int_sub]
  · change extractDirectionalStencil m 1 true α i j k a b c =
      (rotCyclicAxes⁻¹ • extractLocalStencil m α i j k) a b c
    rw [inv_rotCyclicAxes_eq_sq, sq, mul_smul, smul_stencil3D_rotCyclicAxes,
      smul_stencil3D_rotCyclicAxes]
    simp [extractDirectionalStencil_def]
  · change extractDirectionalStencil m 2 false α i j k a b c =
      ((reflX * rotCyclicAxes) • extractLocalStencil m α i j k) a b c
    rw [mul_smul, smul_stencil3D_reflX, smul_stencil3D_rotCyclicAxes]
    simp [extractDirectionalStencil_def, nat_sub_eq_int_sub]
  · change extractDirectionalStencil m 2 true α i j k a b c =
      (rotCyclicAxes • extractLocalStencil m α i j k) a b c
    rw [smul_stencil3D_rotCyclicAxes]
    simp [extractDirectionalStencil_def]

/-- Along the positive `x`-axis, `extractDirectionalStencil` equals `extractLocalStencil`. -/
@[simp, grind =] theorem extractDirectionalStencil_zero_true (m : ℕ) (α : I → I → I → ℝ)
    (i j k : I) : extractDirectionalStencil m 0 true α i j k = extractLocalStencil m α i j k := by
  ext a b c; simp [extractDirectionalStencil_def]
/-- The central stencil entry `(m, m, m)` of `extractDirectionalStencil` equals `α i j k`. -/
@[simp, grind =] theorem extractDirectionalStencil_center (m : ℕ) (dir : Fin 3) (positive : Bool)
    (α : I → I → I → ℝ) (i j k : I) :
    extractDirectionalStencil m dir positive α i j k ⟨m, by omega⟩ ⟨m, by omega⟩ ⟨m, by omega⟩ =
      α i j k := by fin_cases dir <;> simp [extractDirectionalStencil_def]
/-- Extracting a directional stencil from `complementField α` subtracts each entry from `1`. -/
@[simp, grind =] theorem extractDirectionalStencil_complementField (m : ℕ) (dir : Fin 3)
    (positive : Bool) (α : I → I → I → ℝ) (i j k : I) :
    extractDirectionalStencil m dir positive (complementField α) i j k =
      fun a b c ↦ 1 - extractDirectionalStencil m dir positive α i j k a b c := by
  ext a b c; fin_cases dir <;> simp [extractDirectionalStencil_def]
end GridAndSplitting

/-! ### 3. Flattened Cubic Stencil and Raw VOF-ML Neural-Network Flux -/

section StencilANN

/-- Flatten a 3D cubic stencil into a vector in `Fin ((2 * m + 1) ^ 3) → ℝ` using
`stencilEquivVec (2 * m + 1)`. -/
def flattenStencil (m : ℕ) (s : Stencil3D (2 * m + 1)) : Fin ((2 * m + 1) ^ 3) → ℝ :=
  stencilEquivVec (2 * m + 1) s
lemma flattenStencil_def (m : ℕ) (s : Stencil3D (2 * m + 1)) :
    flattenStencil m s = stencilEquivVec (2 * m + 1) s := by rfl
/-- Evaluating `flattenStencil` at `stencilFin3Equiv (2 * m + 1) (a, b, c)` recovers `s a b c`. -/
@[simp, grind =] theorem flattenStencil_stencilFin3Equiv (m : ℕ) (s : Stencil3D (2 * m + 1))
    (a b c : Fin (2 * m + 1)) :
    flattenStencil m s (stencilFin3Equiv (2 * m + 1) (a, b, c)) = s a b c := by
  rw [flattenStencil_def, stencilEquivVec_apply]
/-- Flattening a pointwise complementary stencil `1 - s` yields `1 - flattenStencil m s`. -/
theorem flattenStencil_one_sub (m : ℕ) (s : Stencil3D (2 * m + 1)) :
    flattenStencil m (fun a b c ↦ 1 - s a b c) = fun idx ↦ 1 - flattenStencil m s idx := by
  rw [flattenStencil_def, stencilEquivVec_one_sub]; rfl
/-- Flattening the pointwise complementary stencil yields `1 - flattenStencil m s`. -/
theorem flattenStencil_fluidSwitch (m : ℕ) (s : Stencil3D (2 * m + 1)) :
    flattenStencil m (fun a b c ↦ 1 - s a b c) = fun idx ↦ 1 - flattenStencil m s idx :=
  flattenStencil_one_sub m s
/-- Flattening a 3D stencil is equivariant under the `CubeSymmetry` action. -/
@[simp, grind =] theorem flattenStencil_smul (m : ℕ) (g : CubeSymmetry)
    (s : Stencil3D (2 * m + 1)) :
    flattenStencil m (g • s) = g • flattenStencil m s := by
  rw [flattenStencil_def, flattenStencil_def, stencilEquivVec_smul]

/-- Neural-network input vector concatenating the flattened `(2 * m + 1)^3` stencil with `β`. -/
def vofmlNetworkInput (m : ℕ) (s : Stencil3D (2 * m + 1)) (β : ℝ) :
    Fin ((2 * m + 1) ^ 3 + 1) → ℝ := Fin.snoc (flattenStencil m s) β
lemma vofmlNetworkInput_def (m : ℕ) (s : Stencil3D (2 * m + 1)) (β : ℝ) :
    vofmlNetworkInput m s β = Fin.snoc (flattenStencil m s) β := by rfl
@[simp, grind =] lemma vofmlNetworkInput_castSucc (m : ℕ) (s : Stencil3D (2 * m + 1)) (β : ℝ)
    (idx : Fin ((2 * m + 1) ^ 3)) :
    vofmlNetworkInput m s β idx.castSucc = flattenStencil m s idx := Fin.snoc_castSucc _ _ _
@[simp, grind =] lemma vofmlNetworkInput_last (m : ℕ) (s : Stencil3D (2 * m + 1)) (β : ℝ) :
    vofmlNetworkInput m s β (Fin.last ((2 * m + 1) ^ 3)) = β := Fin.snoc_last _ _

/-- Evaluate a scalar-output `NeuralNetwork.ANN` on a 3D cubic stencil and Courant number `β`. -/
def evalFluxANN (m : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1)
    (hout : Φ.outDim = 1) (act : ℝ → ℝ) (s : Stencil3D (2 * m + 1)) (β : ℝ) : ℝ :=
  Φ.realizeAt act hin hout (vofmlNetworkInput m s β) 0
lemma evalFluxANN_def (m : ℕ) (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1)
    (hout : Φ.outDim = 1) (act : ℝ → ℝ) (s : Stencil3D (2 * m + 1)) (β : ℝ) :
    evalFluxANN m Φ hin hout act s β =
      Φ.realizeAt act hin hout (vofmlNetworkInput m s β) 0 := by rfl

/-- Raw directional VOF-ML numerical flux evaluated at cell `(i, j, k)`. -/
def vofmlRawFlux {I : Type*} [AddCommGroup I] [One I] (m : ℕ)
    (net : Stencil3D (2 * m + 1) → ℝ → ℝ) (dir : Fin 3) (positive : Bool) (β : ℝ)
    (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  net (extractDirectionalStencil m dir positive α i j k) β
lemma vofmlRawFlux_def {I : Type*} [AddCommGroup I] [One I] (m : ℕ)
    (net : Stencil3D (2 * m + 1) → ℝ → ℝ) (dir : Fin 3) (positive : Bool) (β : ℝ)
    (α : I → I → I → ℝ) (i j k : I) :
    vofmlRawFlux m net dir positive β α i j k =
      net (extractDirectionalStencil m dir positive α i j k) β := by rfl
@[simp, grind =] lemma vofmlRawFlux_x_pos {I : Type*} [AddCommGroup I] [One I] (m : ℕ)
    (net : Stencil3D (2 * m + 1) → ℝ → ℝ) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlRawFlux m net 0 true β α i j k = net (extractLocalStencil m α i j k) β := by
  rw [vofmlRawFlux_def, extractDirectionalStencil_zero_true]

/-- Raw directional VOF-ML numerical flux evaluated by a concrete `NeuralNetwork.ANN`. -/
def vofmlRawFluxANN {I : Type*} [AddCommGroup I] [One I] (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) : ℝ :=
  vofmlRawFlux m (evalFluxANN m Φ hin hout act) dir positive β α i j k
lemma vofmlRawFluxANN_def {I : Type*} [AddCommGroup I] [One I] (m : ℕ) (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = (2 * m + 1) ^ 3 + 1) (hout : Φ.outDim = 1) (act : ℝ → ℝ)
    (dir : Fin 3) (positive : Bool) (β : ℝ) (α : I → I → I → ℝ) (i j k : I) :
    vofmlRawFluxANN m Φ hin hout act dir positive β α i j k =
      vofmlRawFlux m (evalFluxANN m Φ hin hout act) dir positive β α i j k := by rfl
end StencilANN

/-! ### 4. Discrete Volume Conservation and Complementary Fluid Evolution -/

section Conservation
variable {I : Type*} [AddCommGroup I] [One I] [Fintype I]

omit [One I] in
private lemma sum_shift (s : I) (f : I → ℝ) : ∑ i : I, (f i - f (i + s)) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]; symm
  exact Fintype.sum_equiv (Equiv.addRight s) (fun i ↦ f (i + s)) f fun _ ↦ rfl
omit [One I] in
private lemma sum_ijk_1 (s : I) (c : ℝ) (F : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, c * (F i j k - F (i + s) j k) = 0 := by
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.mul_sum, sum_shift, mul_zero]
omit [One I] in
private lemma sum_ijk_2 (s : I) (c : ℝ) (F : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, c * (F i j k - F i (j + s) k) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← Finset.mul_sum, sum_shift, mul_zero]
omit [One I] in
private lemma sum_ijk_3 (s : I) (c : ℝ) (F : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, c * (F i j k - F i j (k + s)) = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.mul_sum, sum_shift, mul_zero]

/-- Discrete volume conservation for `sweepX` on any finite periodic grid. -/
theorem sum_sweepX (βx : ℝ) (α fluxX : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, sweepX βx α fluxX i j k = ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  simp only [sweepX_apply, sub_eq_add_neg (b := (1 : I)), Finset.sum_sub_distrib, sum_ijk_1,
    sub_zero]
/-- Discrete volume conservation for `sweepY` on any finite periodic grid. -/
theorem sum_sweepY (βy : ℝ) (α fluxY : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, sweepY βy α fluxY i j k = ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  simp only [sweepY_apply, sub_eq_add_neg (b := (1 : I)), Finset.sum_sub_distrib, sum_ijk_2,
    sub_zero]
/-- Discrete volume conservation for `sweepZ` on any finite periodic grid. -/
theorem sum_sweepZ (βz : ℝ) (α fluxZ : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, sweepZ βz α fluxZ i j k = ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  simp only [sweepZ_apply, sub_eq_add_neg (b := (1 : I)), Finset.sum_sub_distrib, sum_ijk_3,
    sub_zero]
/-- Exact discrete volume conservation for `splitStep3D` on any finite periodic grid. -/
theorem sum_splitStep3D (βx βy βz : ℝ) (α fluxX fluxY fluxZ : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, splitStep3D βx βy βz α fluxX fluxY fluxZ i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  rw [splitStep3D_def, sum_sweepZ, sum_sweepY, sum_sweepX]
/-- Exact discrete volume conservation for `fvStep6Faces` under conservative directional fluxes. -/
theorem sum_fvStep6Faces_of_conservative (βx βy βz : ℝ) (α fx fy fz : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, fvStep6Faces α (conservativeFaceOutFlux βx βy βz fx fy fz) i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  simp only [fvStep6Faces_eq_conservative, sub_eq_add_neg (b := (1 : I)), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, sum_ijk_1, sum_ijk_2, sum_ijk_3, add_zero, sub_zero]
/-- Discrete volume conservation for `sweepXSigned` on any finite periodic grid. -/
theorem sum_sweepXSigned (cx : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, sweepXSigned cx α fluxPos fluxNeg i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  rcases le_or_gt 0 cx with hcx | hcx
  · simp_rw [sweepXSigned_of_nonneg hcx]; exact sum_sweepX cx α fluxPos
  · simp_rw [sweepXSigned_of_neg hcx, sweepXNeg_apply, Finset.sum_sub_distrib, sum_ijk_1, sub_zero]
/-- Discrete volume conservation for `sweepYSigned` on any finite periodic grid. -/
theorem sum_sweepYSigned (cy : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, sweepYSigned cy α fluxPos fluxNeg i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  rcases le_or_gt 0 cy with hcy | hcy
  · simp_rw [sweepYSigned_of_nonneg hcy]; exact sum_sweepY cy α fluxPos
  · simp_rw [sweepYSigned_of_neg hcy, sweepYNeg_apply, Finset.sum_sub_distrib, sum_ijk_2, sub_zero]
/-- Discrete volume conservation for `sweepZSigned` on any finite periodic grid. -/
theorem sum_sweepZSigned (cz : ℝ) (α fluxPos fluxNeg : I → I → I → ℝ) :
    ∑ i : I, ∑ j : I, ∑ k : I, sweepZSigned cz α fluxPos fluxNeg i j k =
      ∑ i : I, ∑ j : I, ∑ k : I, α i j k := by
  rcases le_or_gt 0 cz with hcz | hcz
  · simp_rw [sweepZSigned_of_nonneg hcz]; exact sum_sweepZ cz α fluxPos
  · simp_rw [sweepZSigned_of_neg hcz, sweepZNeg_apply, Finset.sum_sub_distrib, sum_ijk_3, sub_zero]
end Conservation

section ComplementFluid
variable {I : Type*} [AddCommGroup I] [One I]

/-- Under complementary face fluxes `fluxB = 1 - fluxA`, `complementField` commutes with
`sweepX`. -/
theorem complementField_sweepX (βx : ℝ) (α fluxA fluxB : I → I → I → ℝ)
    (hflux : ∀ i j k, fluxB i j k = 1 - fluxA i j k) :
    complementField (sweepX βx α fluxA) = sweepX βx (complementField α) fluxB := by
  ext i j k; simp only [complementField_apply, sweepX_apply, hflux]; ring
/-- Under complementary face fluxes `fluxB = 1 - fluxA`, `complementField` commutes with
`sweepY`. -/
theorem complementField_sweepY (βy : ℝ) (α fluxA fluxB : I → I → I → ℝ)
    (hflux : ∀ i j k, fluxB i j k = 1 - fluxA i j k) :
    complementField (sweepY βy α fluxA) = sweepY βy (complementField α) fluxB := by
  ext i j k; simp only [complementField_apply, sweepY_apply, hflux]; ring
/-- Under complementary face fluxes `fluxB = 1 - fluxA`, `complementField` commutes with
`sweepZ`. -/
theorem complementField_sweepZ (βz : ℝ) (α fluxA fluxB : I → I → I → ℝ)
    (hflux : ∀ i j k, fluxB i j k = 1 - fluxA i j k) :
    complementField (sweepZ βz α fluxA) = sweepZ βz (complementField α) fluxB := by
  ext i j k; simp only [complementField_apply, sweepZ_apply, hflux]; ring
/-- Equivalence between `[0, 1]` bounds on `sweepX βx α fluxA` and simultaneous non-negativity of
`sweepX βx α fluxA` and `sweepX βx (complementField α) fluxB`. -/
theorem sweepX_mem_Icc_iff_nonneg_complement (βx : ℝ) (α fluxA fluxB : I → I → I → ℝ)
    (hflux : ∀ i j k, fluxB i j k = 1 - fluxA i j k) (i j k : I) :
    (0 ≤ sweepX βx α fluxA i j k ∧ sweepX βx α fluxA i j k ≤ 1) ↔
      (0 ≤ sweepX βx α fluxA i j k ∧ 0 ≤ sweepX βx (complementField α) fluxB i j k) := by
  have hcomp :=
    congrFun (congrFun (congrFun (complementField_sweepX βx α fluxA fluxB hflux) i) j) k
  rw [← hcomp, complementField_apply]
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
end ComplementFluid

/-! ### 5. Flux Admissibility Bounds and Metric Interval Clamping -/

section AdmissibilityBounds

/-- Lower flux-admissibility bound `max(0, 1 - (1 - α) / β)`, guarded to `0` when `β = 0`. -/
noncomputable def fluxLowerBound (β α : ℝ) : ℝ := if β = 0 then 0 else max 0 (1 - (1 - α) / β)
/-- Upper flux-admissibility bound `min(1, α / β)`, guarded to `1` when `β = 0`. -/
noncomputable def fluxUpperBound (β α : ℝ) : ℝ := if β = 0 then 1 else min 1 (α / β)
lemma fluxLowerBound_def (β α : ℝ) :
    fluxLowerBound β α = if β = 0 then 0 else max 0 (1 - (1 - α) / β) := by rfl
lemma fluxUpperBound_def (β α : ℝ) :
    fluxUpperBound β α = if β = 0 then 1 else min 1 (α / β) := by rfl
@[simp, grind =] lemma fluxLowerBound_zero (α : ℝ) : fluxLowerBound 0 α = 0 := by
  rw [fluxLowerBound_def]; simp
@[simp, grind =] lemma fluxUpperBound_zero (α : ℝ) : fluxUpperBound 0 α = 1 := by
  rw [fluxUpperBound_def]; simp
lemma fluxLowerBound_of_pos {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    fluxLowerBound β α = max 0 (1 - (1 - α) / β) := by
  rw [fluxLowerBound_def]; split_ifs with h <;> [exact absurd h hβ.ne'; rfl]
lemma fluxUpperBound_of_pos {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    fluxUpperBound β α = min 1 (α / β) := by
  rw [fluxUpperBound_def]; split_ifs with h <;> [exact absurd h hβ.ne'; rfl]

/-- Equivalence between membership in `[fluxLowerBound β α, fluxUpperBound β α]` and the four
flux-admissibility inequalities `0 ≤ f ≤ (1 / β) * α` and `0 ≤ 1 - f ≤ (1 / β) * (1 - α)`. -/
theorem mem_fluxBounds_iff_nm4 {β α f : ℝ} (hβ : 0 < β) :
    f ∈ Set.Icc (fluxLowerBound β α) (fluxUpperBound β α) ↔
      (0 ≤ f ∧ f ≤ (1 / β) * α) ∧ (0 ≤ 1 - f ∧ 1 - f ≤ (1 / β) * (1 - α)) := by
  rw [fluxLowerBound_of_pos hβ, fluxUpperBound_of_pos hβ, Set.mem_Icc, max_le_iff, le_min_iff,
    one_div, inv_mul_eq_div, inv_mul_eq_div]
  constructor
  · rintro ⟨⟨hf0, hm⟩, hf1, hM⟩; exact ⟨⟨hf0, hM⟩, sub_nonneg.mpr hf1, by linarith⟩
  · rintro ⟨⟨hf0, hM⟩, hf1, h1m⟩; exact ⟨⟨hf0, by linarith⟩, sub_nonneg.mp hf1, hM⟩

lemma fluxLowerBound_nonneg (β α : ℝ) : 0 ≤ fluxLowerBound β α := by
  rw [fluxLowerBound_def]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
lemma fluxUpperBound_le_one (β α : ℝ) : fluxUpperBound β α ≤ 1 := by
  rw [fluxUpperBound_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]

/-- Under `0 ≤ β ≤ 1` and `0 ≤ α ≤ 1`, `fluxLowerBound β α ≤ α`. -/
theorem fluxLowerBound_le_self {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : fluxLowerBound β α ≤ α := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ
  · simp [hα0]
  · rw [fluxLowerBound_of_pos hβ]; refine max_le hα0 ?_
    have hdiv : 1 - α ≤ (1 - α) / β := le_div_self (sub_nonneg.mpr hα1) hβ hβ1
    linarith
/-- Under `0 ≤ β ≤ 1` and `0 ≤ α ≤ 1`, `α ≤ fluxUpperBound β α`. -/
theorem self_le_fluxUpperBound {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : α ≤ fluxUpperBound β α := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ
  · simp [hα1]
  · rw [fluxUpperBound_of_pos hβ]; exact le_min hα1 (le_div_self hα0 hβ hβ1)
/-- The upwind flux choice `f = α` lies in `[fluxLowerBound β α, fluxUpperBound β α]` under CFL. -/
theorem self_mem_fluxBounds {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    α ∈ Set.Icc (fluxLowerBound β α) (fluxUpperBound β α) :=
  ⟨fluxLowerBound_le_self hβ0 hβ1 hα0 hα1, self_le_fluxUpperBound hβ0 hβ1 hα0 hα1⟩
/-- Compatibility `fluxLowerBound β α ≤ fluxUpperBound β α` under `0 ≤ β ≤ 1` and `0 ≤ α ≤ 1`. -/
theorem fluxLowerBound_le_fluxUpperBound {β α : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : fluxLowerBound β α ≤ fluxUpperBound β α :=
  (fluxLowerBound_le_self hβ0 hβ1 hα0 hα1).trans (self_le_fluxUpperBound hβ0 hβ1 hα0 hα1)
/-- Every admissible flux interval is contained in `[0, 1]`. -/
theorem fluxBounds_subset_Icc_zero_one (β α : ℝ) :
    Set.Icc (fluxLowerBound β α) (fluxUpperBound β α) ⊆ Set.Icc 0 1 := fun _ hx ↦
  ⟨(fluxLowerBound_nonneg β α).trans hx.1, hx.2.trans (fluxUpperBound_le_one β α)⟩

lemma fluxLowerBound_zero_eq_zero {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : fluxLowerBound β 0 = 0 :=
  le_antisymm (fluxLowerBound_le_self hβ0 hβ1 le_rfl zero_le_one) (fluxLowerBound_nonneg β 0)
lemma fluxUpperBound_zero_eq_zero {β : ℝ} (hβ : 0 < β) : fluxUpperBound β 0 = 0 := by
  rw [fluxUpperBound_of_pos hβ, zero_div]; exact min_eq_right zero_le_one
lemma fluxLowerBound_one_eq_one {β : ℝ} (hβ : 0 < β) : fluxLowerBound β 1 = 1 := by
  rw [fluxLowerBound_of_pos hβ, sub_self, zero_div, sub_zero]; exact max_eq_right zero_le_one
lemma fluxUpperBound_one_eq_one {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : fluxUpperBound β 1 = 1 :=
  le_antisymm (fluxUpperBound_le_one β 1) (self_le_fluxUpperBound hβ0 hβ1 zero_le_one le_rfl)

/-- Complementary symmetry between `fluxLowerBound` at `1 - α` and `1 - fluxUpperBound` at `α`. -/
theorem fluxLowerBound_one_sub (β α : ℝ) :
    fluxLowerBound β (1 - α) = 1 - fluxUpperBound β α := by
  rw [fluxLowerBound_def, fluxUpperBound_def]; split_ifs with hβ
  · ring
  · rw [sub_sub_cancel]; rcases le_total 1 (α / β) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), sub_self]
    · rw [min_eq_right h, max_eq_right (by linarith)]
/-- Complementary symmetry between `fluxUpperBound` at `1 - α` and `1 - fluxLowerBound` at `α`. -/
theorem fluxUpperBound_one_sub (β α : ℝ) :
    fluxUpperBound β (1 - α) = 1 - fluxLowerBound β α := by
  have h := fluxLowerBound_one_sub β (1 - α); rw [sub_sub_cancel] at h; linarith

/-- Metric interval clamping `max lo (min hi x)` onto `[lo, hi]`. -/
def clampIcc (lo hi x : ℝ) : ℝ := max lo (min hi x)
lemma clampIcc_def (lo hi x : ℝ) : clampIcc lo hi x = max lo (min hi x) := by rfl
/-- `clampIcc lo hi x` agrees with the canonical `Mathlib` interval projection `Set.projIcc`. -/
theorem clampIcc_eq_coe_projIcc {lo hi : ℝ} (hle : lo ≤ hi) (x : ℝ) :
    clampIcc lo hi x = (Set.projIcc lo hi hle x : ℝ) := by
  rw [clampIcc_def, Set.coe_projIcc]
@[simp, grind =] lemma clampIcc_self (a x : ℝ) : clampIcc a a x = a := by
  rw [clampIcc_def, max_eq_left (min_le_left a x)]
/-- Whenever `lo ≤ hi`, `clampIcc lo hi x` belongs to `Set.Icc lo hi`. -/
theorem clampIcc_mem_Icc {lo hi : ℝ} (hle : lo ≤ hi) (x : ℝ) :
    clampIcc lo hi x ∈ Set.Icc lo hi := ⟨le_max_left _ _, max_le hle (min_le_left _ _)⟩
/-- `clampIcc lo hi` fixes every point already belonging to `Set.Icc lo hi`. -/
theorem clampIcc_eq_self {lo hi x : ℝ} (hx : x ∈ Set.Icc lo hi) : clampIcc lo hi x = x := by
  rw [clampIcc_def, min_eq_right hx.2, max_eq_right hx.1]
lemma clampIcc_eq_lo {lo hi x : ℝ} (hle : lo ≤ hi) (hx : x ≤ lo) : clampIcc lo hi x = lo := by
  rw [clampIcc_def, min_eq_right (hx.trans hle), max_eq_left hx]
lemma clampIcc_eq_hi {lo hi x : ℝ} (hle : lo ≤ hi) (hx : hi ≤ x) : clampIcc lo hi x = hi := by
  rw [clampIcc_def, min_eq_left hx, max_eq_right hle]

/-- Nearest-point metric optimality: `clampIcc lo hi x` minimizes distance to `x` over all points
in `Set.Icc lo hi`. -/
theorem abs_clampIcc_sub_le {lo hi x y : ℝ} (hy : y ∈ Set.Icc lo hi) :
    |clampIcc lo hi x - x| ≤ |y - x| := by
  have hle : lo ≤ hi := hy.1.trans hy.2
  rcases le_total x lo with hxlo | hlox
  · rw [clampIcc_eq_lo hle hxlo, abs_of_nonneg (sub_nonneg.mpr hxlo),
      abs_of_nonneg (sub_nonneg.mpr (hxlo.trans hy.1))]; linarith [hy.1]
  · rcases le_total x hi with hxhi | hhix
    · rw [clampIcc_eq_self ⟨hlox, hxhi⟩, sub_self, abs_zero]; exact abs_nonneg _
    · rw [clampIcc_eq_hi hle hhix, abs_of_nonpos (sub_nonpos.mpr hhix),
        abs_of_nonpos (sub_nonpos.mpr (hy.2.trans hhix))]; linarith [hy.2]

/-- Nearest-point metric optimality stated directly for `Set.projIcc`. -/
theorem projIcc_sub_dist_le {lo hi : ℝ} (hle : lo ≤ hi) (x : ℝ) (y : Set.Icc lo hi) :
    |(Set.projIcc lo hi hle x : ℝ) - x| ≤ |(y : ℝ) - x| := by
  rw [← clampIcc_eq_coe_projIcc hle x]; exact abs_clampIcc_sub_le y.2

/-- Complementary reflection equivariance of `clampIcc`: for `lo ≤ hi`, clamping `1 - x` onto
`[1 - hi, 1 - lo]` equals `1 - clampIcc lo hi x`. -/
theorem clampIcc_one_sub {lo hi : ℝ} (hle : lo ≤ hi) (x : ℝ) :
    clampIcc (1 - hi) (1 - lo) (1 - x) = 1 - clampIcc lo hi x := by
  have hle' : 1 - hi ≤ 1 - lo := by linarith
  rcases le_total x lo with hxlo | hlox
  · rw [clampIcc_eq_lo hle hxlo, clampIcc_eq_hi hle' (by linarith)]
  · rcases le_total x hi with hxhi | hhix
    · rw [clampIcc_eq_self ⟨hlox, hxhi⟩, clampIcc_eq_self ⟨by linarith, by linarith⟩]
    · rw [clampIcc_eq_hi hle hhix, clampIcc_eq_lo hle' (by linarith)]

end AdmissibilityBounds

end Papers.arxiv_2507_05218
