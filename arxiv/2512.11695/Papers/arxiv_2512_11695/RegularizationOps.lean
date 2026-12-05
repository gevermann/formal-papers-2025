module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2512_11695.Basic

import PaperLib.Optimization.FirstOrder.LinearOperatorQuadratic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Spatial Operators and Regularizers for PIV Refinement

Discrete spatial differential and valid `3 × 3` convolutional operators evaluated on the cropped
interior pixel grid (excluding the one-pixel boundary, `sections/method.tex`, L153), quadratic
smoothness (`R_s`), second-order spatial variation / curvature (`R_curv`, modeled as `accelReg`
with the discrete `3 × 3` Laplacian-of-Gaussian stencil `discreteLoG3x3`), and incompressibility
(`R_div`) regularizers, together with their exact Hilbert-adjoint gradients, `L`-smoothness,
convexity, continuity, constant-field annihilation, and positive-semidefinite quadratic-form
operator `pivRegLinOp` from *Particle Image Velocimetry Refinement via Consensus ADMM for Active
Fluid Control* (`arXiv:2512.11695v3`).

## Main declarations

- **Linear-quadratic helpers**: `Papers.arxiv_2512_11695.convexOn_norm_sq_clm`,
  `Papers.arxiv_2512_11695.hasFDerivAt_norm_sq_clm`,
  `Papers.arxiv_2512_11695.hasLipschitzGrad_norm_sq_clm`.
- **Grid and cropped interior spatial operators**: `Papers.arxiv_2512_11695.Grid`,
  `Papers.arxiv_2512_11695.InteriorGrid`, `Papers.arxiv_2512_11695.gridCoord`,
  `Papers.arxiv_2512_11695.centralDiffX`, `Papers.arxiv_2512_11695.centralDiffX_interior`,
  `Papers.arxiv_2512_11695.centralDiffX_const`, `Papers.arxiv_2512_11695.centralDiffY`,
  `Papers.arxiv_2512_11695.centralDiffY_interior`,
  `Papers.arxiv_2512_11695.centralDiffY_const`, `Papers.arxiv_2512_11695.conv2D3x3`,
  `Papers.arxiv_2512_11695.discreteLoG3x3`,
  `Papers.arxiv_2512_11695.conv2D3x3_const_of_sum_eq_zero`,
  `Papers.arxiv_2512_11695.conv2D3x3_discreteLoG3x3_const`,
  `Papers.arxiv_2512_11695.divOp`, `Papers.arxiv_2512_11695.divOp_interior`,
  `Papers.arxiv_2512_11695.divOp_constFlowField`.
- **Regularization functionals**: `Papers.arxiv_2512_11695.smoothnessReg`,
  `Papers.arxiv_2512_11695.smoothnessReg_constFlowField`, `Papers.arxiv_2512_11695.accelReg`,
  `Papers.arxiv_2512_11695.accelReg_discreteLoG3x3_constFlowField`,
  `Papers.arxiv_2512_11695.divReg`, `Papers.arxiv_2512_11695.divReg_constFlowField`,
  `Papers.arxiv_2512_11695.pivReg`,
  `Papers.arxiv_2512_11695.pivReg_discreteLoG3x3_constFlowField`.
- **Regularizer gradients, smoothness, and quadratic operator**:
  `Papers.arxiv_2512_11695.smoothnessRegGrad`, `Papers.arxiv_2512_11695.smoothnessRegLip`,
  `Papers.arxiv_2512_11695.accelRegGrad`, `Papers.arxiv_2512_11695.accelRegLip`,
  `Papers.arxiv_2512_11695.divRegGrad`, `Papers.arxiv_2512_11695.divRegLip`,
  `Papers.arxiv_2512_11695.pivRegGrad`, `Papers.arxiv_2512_11695.pivRegLip`,
  `Papers.arxiv_2512_11695.convexOn_pivReg`, `Papers.arxiv_2512_11695.hasLipschitzGrad_pivReg`,
  `Papers.arxiv_2512_11695.continuous_pivReg`, `Papers.arxiv_2512_11695.pivRegLinOp`,
  `Papers.arxiv_2512_11695.pivReg_eq_half_inner`,
  `Papers.arxiv_2512_11695.inner_pivRegLinOp_self_nonneg`.

## Source correspondence

Anchored to `sections/method.tex` (`arXiv:2512.11695v3`):

- `sections/method.tex` (`\label{subsec:regularization}` L134--175, `eq:reg_sum` L138--142,
  `eq:smooth` L146--153, `eq:log_acc` L156--160, `eq:div` L162--167): `Grid`, `InteriorGrid`,
  `gridCoord`, `centralDiffX`, `centralDiffX_interior`, `centralDiffX_const`, `centralDiffY`,
  `centralDiffY_interior`, `centralDiffY_const`, `conv2D3x3`, `discreteLoG3x3`,
  `conv2D3x3_const_of_sum_eq_zero`, `conv2D3x3_discreteLoG3x3_const`, `divOp`, `divOp_interior`,
  `divOp_constFlowField`, `smoothnessReg`, `accelReg` (`R_curv`), `divReg`, `pivReg`,
  `pivRegGrad`, `pivRegLinOp`, `pivReg_eq_half_inner`, `inner_pivRegLinOp_self_nonneg`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### Reusable calculus, convexity, and `L`-smoothness helpers -/

section QuadraticCLM

section Convexity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The squared norm of any bounded linear operator `T : E →L[ℝ] F` is globally convex on `E`. -/
theorem convexOn_norm_sq_clm (T : E →L[ℝ] F) :
    ConvexOn ℝ Set.univ (fun x : E ↦ ‖T x‖ ^ 2) :=
  Optimization.convexOn_norm_sq_clm T

end Convexity

section Hilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

/-- Exact Fréchet derivative of `x ↦ ‖T x‖ ^ 2` for a bounded linear operator `T : E →L[ℝ] F`
between real Hilbert spaces: its gradient at `x` is `2 • T.adjoint (T x)`. -/
theorem hasFDerivAt_norm_sq_clm (T : E →L[ℝ] F) (x : E) :
    HasFDerivAt (fun y : E ↦ ‖T y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • T.adjoint (T x))) x :=
  Optimization.hasFDerivAt_norm_sq_clm T x

/-- Coordinate-free `L`-smoothness of `x ↦ ‖T x‖ ^ 2` with Lipschitz constant `2 * ‖T‖ ^ 2` and
gradient `x ↦ 2 • T.adjoint (T x)`. -/
theorem hasLipschitzGrad_norm_sq_clm (T : E →L[ℝ] F) :
    TauCeti.HasLipschitzGrad (2 * ‖T‖ ^ 2) (fun x : E ↦ ‖T x‖ ^ 2)
      (fun x : E ↦ (2 : ℝ) • T.adjoint (T x)) :=
  Optimization.hasLipschitzGrad_norm_sq_clm T

end Hilbert

section SmoothnessComb

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasLipschitzGrad_add {L₁ L₂ : ℝ} {f₁ f₂ : E → ℝ} {g₁ g₂ : E → E}
    (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁) (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (h₁.hasFDerivAt x).add (h₂.hasFDerivAt x)
    refine hd.congr_fderiv ?_
    ext v
    simp
  · have hsub : (g₁ x + g₂ x) - (g₁ y + g₂ y) = (g₁ x - g₁ y) + (g₂ x - g₂ y) := by abel
    rw [hsub]
    calc
      ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
      _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
      _ = (L₁ + L₂) * ‖x - y‖ := by ring

private lemma hasLipschitzGrad_const_mul {c L : ℝ} {f : E → ℝ} {g : E → E}
    (hc : 0 ≤ c) (h : TauCeti.HasLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad (c * L) (fun x ↦ c * f x) (fun x ↦ c • g x) := by
  refine ⟨mul_nonneg hc h.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd := (h.hasFDerivAt x).const_smul c
    refine hd.congr_fderiv ?_
    ext v
    simp
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc]
    calc
      c * ‖g x - g y‖ ≤ c * (L * ‖x - y‖) := mul_le_mul_of_nonneg_left (h.lipschitz x y) hc
      _ = c * L * ‖x - y‖ := by ring

end SmoothnessComb

end QuadraticCLM

/-! ### Finite two-dimensional pixel grid and spatial operators -/

section SpatialOperators

/-- Two-dimensional pixel grid of height `H` and width `W`, indexed by `(x, y) : Fin W × Fin H`.
-/
abbrev Grid (H W : ℕ) := Fin W × Fin H

/-- Cropped interior pixel grid of an `H × W` grid obtained by excluding the one-pixel
boundary. An interior coordinate `(x, y) : InteriorGrid H W` represents the pixel
`(x + 1, y + 1)` in `Grid H W`. -/
abbrev InteriorGrid (H W : ℕ) := Grid (H - 2) (W - 2)

/-- Euclidean plane coordinate `![(p.1 : ℝ), (p.2 : ℝ)]` of pixel `p : Grid H W`. -/
noncomputable def gridCoord (H W : ℕ) (p : Grid H W) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional unfolding of `gridCoord`. -/
theorem gridCoord_def (H W : ℕ) (p : Grid H W) :
    gridCoord H W p = WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] := by rfl

@[simp, grind =]
theorem gridCoord_apply_zero (H W : ℕ) (p : Grid H W) :
    gridCoord H W p 0 = (p.1 : ℝ) := by rfl

@[simp, grind =]
theorem gridCoord_apply_one (H W : ℕ) (p : Grid H W) :
    gridCoord H W p 1 = (p.2 : ℝ) := by rfl

/-- First-order central finite-difference operator `D_x` along the horizontal (`x`) coordinate
evaluated on the cropped interior pixel grid `InteriorGrid H W`. -/
noncomputable def centralDiffX (H W : ℕ) :
    EuclideanSpace ℝ (Grid H W) →L[ℝ] EuclideanSpace ℝ (InteriorGrid H W) where
  toFun f := WithLp.toLp 2 fun p : InteriorGrid H W ↦
    (f (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) -
      f (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) / 2
  map_add' f g := by ext p; dsimp only; simp only [PiLp.add_apply]; ring
  map_smul' a f := by
    ext p; dsimp only; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := (PiLp.continuous_toLp 2 (fun _ : InteriorGrid H W ↦ ℝ)).comp <| continuous_pi fun p ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) :
        EuclideanSpace ℝ (Grid H W) →L[ℝ] ℝ).continuous.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) :
        EuclideanSpace ℝ (Grid H W) →L[ℝ] ℝ).continuous).div_const 2

@[grind =]
theorem centralDiffX_apply (H W : ℕ) (f : EuclideanSpace ℝ (Grid H W)) (p : InteriorGrid H W) :
    centralDiffX H W f p =
      (f (⟨p.1.1 + 2, by omega⟩, ⟨p.2.1 + 1, by omega⟩) -
        f (⟨p.1.1, by omega⟩, ⟨p.2.1 + 1, by omega⟩)) / 2 := by rfl

/-- Interior central difference formula for `centralDiffX` at any interior pixel `(x, y)`
satisfying `0 < x`, `x + 1 < W`, `0 < y`, and `y + 1 < H`. -/
theorem centralDiffX_interior {H W : ℕ} (f : EuclideanSpace ℝ (Grid H W)) {x : Fin W} {y : Fin H}
    (hx0 : 0 < x.1) (hx1 : x.1 + 1 < W) (hy0 : 0 < y.1) (hy1 : y.1 + 1 < H) :
    centralDiffX H W f (⟨x.1 - 1, by omega⟩, ⟨y.1 - 1, by omega⟩) =
      (f (⟨x.1 + 1, hx1⟩, y) - f (⟨x.1 - 1, by omega⟩, y)) / 2 := by
  rw [centralDiffX_apply]
  dsimp only
  have h1 : (⟨x.1 - 1 + 2, by omega⟩ : Fin W) = ⟨x.1 + 1, hx1⟩ := Fin.ext (by simp; omega)
  have h2 : (⟨y.1 - 1 + 1, by omega⟩ : Fin H) = y := Fin.ext (by simp; omega)
  rw [h1, h2]

/-- `centralDiffX` annihilates spatially constant fields on the entire cropped interior grid. -/
theorem centralDiffX_const {H W : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Grid H W)}
    (hf : ∀ p : Grid H W, f p = c) :
    centralDiffX H W f = 0 := by
  ext p
  simp only [centralDiffX_apply, hf, sub_self, zero_div, PiLp.zero_apply]

/-- First-order central finite-difference operator `D_y` along the vertical (`y`) coordinate
evaluated on the cropped interior pixel grid `InteriorGrid H W`. -/
noncomputable def centralDiffY (H W : ℕ) :
    EuclideanSpace ℝ (Grid H W) →L[ℝ] EuclideanSpace ℝ (InteriorGrid H W) where
  toFun f := WithLp.toLp 2 fun p : InteriorGrid H W ↦
    (f (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) -
      f (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩)) / 2
  map_add' f g := by ext p; dsimp only; simp only [PiLp.add_apply]; ring
  map_smul' a f := by
    ext p; dsimp only; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  cont := (PiLp.continuous_toLp 2 (fun _ : InteriorGrid H W ↦ ℝ)).comp <| continuous_pi fun p ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) :
        EuclideanSpace ℝ (Grid H W) →L[ℝ] ℝ).continuous.sub
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩) :
        EuclideanSpace ℝ (Grid H W) →L[ℝ] ℝ).continuous).div_const 2

@[grind =]
theorem centralDiffY_apply (H W : ℕ) (f : EuclideanSpace ℝ (Grid H W)) (p : InteriorGrid H W) :
    centralDiffY H W f p =
      (f (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 2, by omega⟩) -
        f (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1, by omega⟩)) / 2 := by rfl

/-- Interior central difference formula for `centralDiffY` at any interior pixel `(x, y)`
satisfying `0 < x`, `x + 1 < W`, `0 < y`, and `y + 1 < H`. -/
theorem centralDiffY_interior {H W : ℕ} (f : EuclideanSpace ℝ (Grid H W)) {x : Fin W} {y : Fin H}
    (hx0 : 0 < x.1) (hx1 : x.1 + 1 < W) (hy0 : 0 < y.1) (hy1 : y.1 + 1 < H) :
    centralDiffY H W f (⟨x.1 - 1, by omega⟩, ⟨y.1 - 1, by omega⟩) =
      (f (x, ⟨y.1 + 1, hy1⟩) - f (x, ⟨y.1 - 1, by omega⟩)) / 2 := by
  rw [centralDiffY_apply]
  dsimp only
  have h1 : (⟨x.1 - 1 + 1, by omega⟩ : Fin W) = x := Fin.ext (by simp; omega)
  have h2 : (⟨y.1 - 1 + 2, by omega⟩ : Fin H) = ⟨y.1 + 1, hy1⟩ := Fin.ext (by simp; omega)
  rw [h1, h2]

/-- `centralDiffY` annihilates spatially constant fields on the entire cropped interior grid. -/
theorem centralDiffY_const {H W : ℕ} (c : ℝ) {f : EuclideanSpace ℝ (Grid H W)}
    (hf : ∀ p : Grid H W, f p = c) :
    centralDiffY H W f = 0 := by
  ext p
  simp only [centralDiffY_apply, hf, sub_self, zero_div, PiLp.zero_apply]

/-- Valid two-dimensional `3 × 3` spatial convolution operator with kernel weights
`K : Fin 3 × Fin 3 → ℝ` evaluated on the cropped interior pixel grid `InteriorGrid H W`. -/
noncomputable def conv2D3x3 (H W : ℕ) (K : Fin 3 × Fin 3 → ℝ) :
    EuclideanSpace ℝ (Grid H W) →L[ℝ] EuclideanSpace ℝ (InteriorGrid H W) where
  toFun f := WithLp.toLp 2 fun p : InteriorGrid H W ↦
    ∑ k : Fin 3 × Fin 3, K k *
      f (⟨p.1.1 + 2 - k.1.1, by omega⟩, ⟨p.2.1 + 2 - k.2.1, by omega⟩)
  map_add' f g := by
    ext p; dsimp only; simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  map_smul' a f := by
    ext p; dsimp only
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  cont := by
    refine (PiLp.continuous_toLp 2 (fun _ : InteriorGrid H W ↦ ℝ)).comp (continuous_pi fun p ↦ ?_)
    refine continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ)
      (⟨p.1.1 + 2 - k.1.1, by omega⟩, ⟨p.2.1 + 2 - k.2.1, by omega⟩) :
        EuclideanSpace ℝ (Grid H W) →L[ℝ] ℝ).continuous

@[grind =]
theorem conv2D3x3_apply (H W : ℕ) (K : Fin 3 × Fin 3 → ℝ)
    (f : EuclideanSpace ℝ (Grid H W)) (p : InteriorGrid H W) :
    conv2D3x3 H W K f p =
      ∑ k : Fin 3 × Fin 3, K k *
        f (⟨p.1.1 + 2 - k.1.1, by omega⟩, ⟨p.2.1 + 2 - k.2.1, by omega⟩) := by rfl

/-- Standard `3 × 3` discrete Laplacian-of-Gaussian (`LoG`) stencil with center weight `-4` and
unit axial neighbor weights. -/
def discreteLoG3x3 : Fin 3 × Fin 3 → ℝ :=
  fun p ↦ if p = (1, 1) then -4 else
    if p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 2) ∨ p = (2, 1) then 1 else 0

/-- Definitional unfolding of `discreteLoG3x3`. -/
theorem discreteLoG3x3_def :
    discreteLoG3x3 = fun p : Fin 3 × Fin 3 ↦ if p = (1, 1) then -4 else
      if p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 2) ∨ p = (2, 1) then 1 else 0 := by rfl

/-- The weights of `discreteLoG3x3` sum to zero. -/
theorem sum_discreteLoG3x3 : ∑ p : Fin 3 × Fin 3, discreteLoG3x3 p = 0 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, discreteLoG3x3]
  norm_num

/-- Any zero-sum `3 × 3` convolution annihilates spatially constant fields on the entire cropped
interior grid. -/
theorem conv2D3x3_const_of_sum_eq_zero {H W : ℕ} {K : Fin 3 × Fin 3 → ℝ}
    (hK : ∑ k : Fin 3 × Fin 3, K k = 0) (c : ℝ) {f : EuclideanSpace ℝ (Grid H W)}
    (hf : ∀ p : Grid H W, f p = c) :
    conv2D3x3 H W K f = 0 := by
  ext p
  rw [conv2D3x3_apply]
  simp only [PiLp.zero_apply, hf, ← Finset.sum_mul, hK, zero_mul]

/-- The discrete `3 × 3` LoG filter annihilates spatially constant fields on the entire cropped
interior grid. -/
theorem conv2D3x3_discreteLoG3x3_const {H W : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Grid H W)} (hf : ∀ p : Grid H W, f p = c) :
    conv2D3x3 H W discreteLoG3x3 f = 0 :=
  conv2D3x3_const_of_sum_eq_zero sum_discreteLoG3x3 c hf

/-- Discrete divergence operator `∇ · z = D_x z_x + D_y z_y` on `FlowField (Grid H W)`,
evaluated on the cropped interior pixel grid `InteriorGrid H W`. -/
noncomputable def divOp (H W : ℕ) :
    FlowField (Grid H W) →L[ℝ] EuclideanSpace ℝ (InteriorGrid H W) :=
  centralDiffX H W ∘L flowFieldXCLM (Grid H W) + centralDiffY H W ∘L flowFieldYCLM (Grid H W)

/-- Definitional unfolding of `divOp`. -/
theorem divOp_def (H W : ℕ) :
    divOp H W =
      centralDiffX H W ∘L flowFieldXCLM (Grid H W) +
        centralDiffY H W ∘L flowFieldYCLM (Grid H W) := by rfl

@[grind =]
theorem divOp_apply (H W : ℕ) (z : FlowField (Grid H W)) (p : InteriorGrid H W) :
    divOp H W z p =
      centralDiffX H W (flowFieldXCLM (Grid H W) z) p +
        centralDiffY H W (flowFieldYCLM (Grid H W) z) p := by rfl

/-- Interior central-difference divergence formula for `divOp` at any interior pixel `(x, y)`
satisfying `0 < x`, `x + 1 < W`, `0 < y`, and `y + 1 < H`. -/
theorem divOp_interior {H W : ℕ} (z : FlowField (Grid H W)) {x : Fin W} {y : Fin H}
    (hx0 : 0 < x.1) (hx1 : x.1 + 1 < W) (hy0 : 0 < y.1) (hy1 : y.1 + 1 < H) :
    divOp H W z (⟨x.1 - 1, by omega⟩, ⟨y.1 - 1, by omega⟩) =
      (flowFieldX z (⟨x.1 + 1, hx1⟩, y) - flowFieldX z (⟨x.1 - 1, by omega⟩, y)) / 2 +
        (flowFieldY z (x, ⟨y.1 + 1, hy1⟩) - flowFieldY z (x, ⟨y.1 - 1, by omega⟩)) / 2 := by
  rw [divOp_apply, centralDiffX_interior _ hx0 hx1 hy0 hy1,
    centralDiffY_interior _ hx0 hx1 hy0 hy1]
  rfl

/-- `divOp` annihilates any spatially constant flow field on the entire cropped interior grid. -/
theorem divOp_constFlowField {H W : ℕ} (v : EuclideanSpace ℝ (Fin 2)) :
    divOp H W (constFlowField (Ω := Grid H W) v) = 0 := by
  rw [divOp_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    centralDiffX_const (f := flowFieldXCLM (Grid H W) (constFlowField v)) (v 0) (fun _ ↦ rfl),
    centralDiffY_const (f := flowFieldYCLM (Grid H W) (constFlowField v)) (v 1) (fun _ ↦ rfl),
    add_zero]

end SpatialOperators

/-! ### Smoothness, second-order spatial variation, and divergence regularizers -/

section Regularizers

/-- Spatial smoothness regularizer
`R_s(z) = ‖D_x z_x‖₂² + ‖D_y z_x‖₂² + ‖D_x z_y‖₂² + ‖D_y z_y‖₂²`. -/
noncomputable def smoothnessReg {H W : ℕ} (z : FlowField (Grid H W)) : ℝ :=
  ‖centralDiffX H W (flowFieldXCLM (Grid H W) z)‖ ^ 2 +
    ‖centralDiffY H W (flowFieldXCLM (Grid H W) z)‖ ^ 2 +
    ‖centralDiffX H W (flowFieldYCLM (Grid H W) z)‖ ^ 2 +
    ‖centralDiffY H W (flowFieldYCLM (Grid H W) z)‖ ^ 2

/-- Definitional unfolding of `smoothnessReg`. -/
theorem smoothnessReg_def {H W : ℕ} (z : FlowField (Grid H W)) :
    smoothnessReg z =
      ‖centralDiffX H W (flowFieldXCLM (Grid H W) z)‖ ^ 2 +
        ‖centralDiffY H W (flowFieldXCLM (Grid H W) z)‖ ^ 2 +
        ‖centralDiffX H W (flowFieldYCLM (Grid H W) z)‖ ^ 2 +
        ‖centralDiffY H W (flowFieldYCLM (Grid H W) z)‖ ^ 2 := by rfl

/-- Nonnegativity of `smoothnessReg`. -/
theorem smoothnessReg_nonneg {H W : ℕ} (z : FlowField (Grid H W)) : 0 ≤ smoothnessReg z := by
  rw [smoothnessReg_def]; positivity

/-- `smoothnessReg` vanishes identically on any spatially constant flow field. -/
theorem smoothnessReg_constFlowField {H W : ℕ} (v : EuclideanSpace ℝ (Fin 2)) :
    smoothnessReg (constFlowField (Ω := Grid H W) v) = 0 := by
  rw [smoothnessReg_def,
    centralDiffX_const (f := flowFieldXCLM (Grid H W) (constFlowField v)) (v 0) (fun _ ↦ rfl),
    centralDiffY_const (f := flowFieldXCLM (Grid H W) (constFlowField v)) (v 0) (fun _ ↦ rfl),
    centralDiffX_const (f := flowFieldYCLM (Grid H W) (constFlowField v)) (v 1) (fun _ ↦ rfl),
    centralDiffY_const (f := flowFieldYCLM (Grid H W) (constFlowField v)) (v 1) (fun _ ↦ rfl)]
  simp

/-- Second-order spatial variation / curvature regularizer
`R_curv(z) = ‖K * z_x‖₂² + ‖K * z_y‖₂²`. -/
noncomputable def accelReg {H W : ℕ} (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) : ℝ :=
  ‖conv2D3x3 H W K (flowFieldXCLM (Grid H W) z)‖ ^ 2 +
    ‖conv2D3x3 H W K (flowFieldYCLM (Grid H W) z)‖ ^ 2

/-- Definitional unfolding of `accelReg`. -/
theorem accelReg_def {H W : ℕ} (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    accelReg K z =
      ‖conv2D3x3 H W K (flowFieldXCLM (Grid H W) z)‖ ^ 2 +
        ‖conv2D3x3 H W K (flowFieldYCLM (Grid H W) z)‖ ^ 2 := by rfl

/-- Nonnegativity of `accelReg`. -/
theorem accelReg_nonneg {H W : ℕ} (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    0 ≤ accelReg K z := by
  rw [accelReg_def]; positivity

/-- `accelReg discreteLoG3x3` vanishes identically on any spatially constant flow field. -/
theorem accelReg_discreteLoG3x3_constFlowField {H W : ℕ} (v : EuclideanSpace ℝ (Fin 2)) :
    accelReg discreteLoG3x3 (constFlowField (Ω := Grid H W) v) = 0 := by
  rw [accelReg_def,
    conv2D3x3_discreteLoG3x3_const (f := flowFieldXCLM (Grid H W) (constFlowField v)) (v 0)
      (fun _ ↦ rfl),
    conv2D3x3_discreteLoG3x3_const (f := flowFieldYCLM (Grid H W) (constFlowField v)) (v 1)
      (fun _ ↦ rfl)]
  simp

/-- Incompressibility (divergence) regularizer `R_div(z) = ‖∇ · z‖₂²`. -/
noncomputable def divReg {H W : ℕ} (z : FlowField (Grid H W)) : ℝ :=
  ‖divOp H W z‖ ^ 2

/-- Definitional unfolding of `divReg`. -/
theorem divReg_def {H W : ℕ} (z : FlowField (Grid H W)) :
    divReg z = ‖divOp H W z‖ ^ 2 := by rfl

/-- Nonnegativity of `divReg`. -/
theorem divReg_nonneg {H W : ℕ} (z : FlowField (Grid H W)) : 0 ≤ divReg z := by
  rw [divReg_def]; positivity

/-- `divReg` vanishes identically on any spatially constant flow field. -/
theorem divReg_constFlowField {H W : ℕ} (v : EuclideanSpace ℝ (Fin 2)) :
    divReg (constFlowField (Ω := Grid H W) v) = 0 := by
  rw [divReg_def, divOp_constFlowField]
  simp

/-- Combined PIV regularization penalty
`g(z) = λ_s R_s(z) + λ_curv R_curv(z) + λ_div R_div(z)`. -/
noncomputable def pivReg {H W : ℕ} (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) : ℝ :=
  lamS * smoothnessReg z + lamAcc * accelReg K z + lamDiv * divReg z

/-- Definitional unfolding of `pivReg`. -/
theorem pivReg_def {H W : ℕ} (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) :
    pivReg lamS lamAcc lamDiv K z =
      lamS * smoothnessReg z + lamAcc * accelReg K z + lamDiv * divReg z := by rfl

/-- Nonnegativity of `pivReg` when `λ_s, λ_curv, λ_div ≥ 0`. -/
theorem pivReg_nonneg {H W : ℕ} {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS) (hAcc : 0 ≤ lamAcc)
    (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    0 ≤ pivReg lamS lamAcc lamDiv K z := by
  rw [pivReg_def]
  exact add_nonneg (add_nonneg (mul_nonneg hS (smoothnessReg_nonneg z))
    (mul_nonneg hAcc (accelReg_nonneg K z))) (mul_nonneg hDiv (divReg_nonneg z))

/-- `pivReg` with `discreteLoG3x3` vanishes identically on any spatially constant flow field. -/
theorem pivReg_discreteLoG3x3_constFlowField {H W : ℕ} (lamS lamAcc lamDiv : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    pivReg lamS lamAcc lamDiv discreteLoG3x3 (constFlowField (Ω := Grid H W) v) = 0 := by
  rw [pivReg_def, smoothnessReg_constFlowField, accelReg_discreteLoG3x3_constFlowField,
    divReg_constFlowField]
  ring

/-! ### Exact regularizer gradients, `L`-smoothness, convexity, and quadratic operator -/

/-- Exact gradient of `smoothnessReg`. -/
noncomputable def smoothnessRegGrad {H W : ℕ} (z : FlowField (Grid H W)) :
    FlowField (Grid H W) :=
  (2 : ℝ) • (centralDiffX H W ∘L flowFieldXCLM (Grid H W)).adjoint
      ((centralDiffX H W ∘L flowFieldXCLM (Grid H W)) z) +
    (2 : ℝ) • (centralDiffY H W ∘L flowFieldXCLM (Grid H W)).adjoint
      ((centralDiffY H W ∘L flowFieldXCLM (Grid H W)) z) +
    (2 : ℝ) • (centralDiffX H W ∘L flowFieldYCLM (Grid H W)).adjoint
      ((centralDiffX H W ∘L flowFieldYCLM (Grid H W)) z) +
    (2 : ℝ) • (centralDiffY H W ∘L flowFieldYCLM (Grid H W)).adjoint
      ((centralDiffY H W ∘L flowFieldYCLM (Grid H W)) z)

/-- Definitional unfolding of `smoothnessRegGrad`. -/
theorem smoothnessRegGrad_def {H W : ℕ} (z : FlowField (Grid H W)) :
    smoothnessRegGrad z =
      (2 : ℝ) • (centralDiffX H W ∘L flowFieldXCLM (Grid H W)).adjoint
          ((centralDiffX H W ∘L flowFieldXCLM (Grid H W)) z) +
        (2 : ℝ) • (centralDiffY H W ∘L flowFieldXCLM (Grid H W)).adjoint
          ((centralDiffY H W ∘L flowFieldXCLM (Grid H W)) z) +
        (2 : ℝ) • (centralDiffX H W ∘L flowFieldYCLM (Grid H W)).adjoint
          ((centralDiffX H W ∘L flowFieldYCLM (Grid H W)) z) +
        (2 : ℝ) • (centralDiffY H W ∘L flowFieldYCLM (Grid H W)).adjoint
          ((centralDiffY H W ∘L flowFieldYCLM (Grid H W)) z) := by rfl

/-- Gradient Lipschitz constant of `smoothnessReg`. -/
noncomputable def smoothnessRegLip (H W : ℕ) : ℝ :=
  2 * ‖centralDiffX H W ∘L flowFieldXCLM (Grid H W)‖ ^ 2 +
    2 * ‖centralDiffY H W ∘L flowFieldXCLM (Grid H W)‖ ^ 2 +
    2 * ‖centralDiffX H W ∘L flowFieldYCLM (Grid H W)‖ ^ 2 +
    2 * ‖centralDiffY H W ∘L flowFieldYCLM (Grid H W)‖ ^ 2

/-- Definitional unfolding of `smoothnessRegLip`. -/
theorem smoothnessRegLip_def (H W : ℕ) :
    smoothnessRegLip H W =
      2 * ‖centralDiffX H W ∘L flowFieldXCLM (Grid H W)‖ ^ 2 +
        2 * ‖centralDiffY H W ∘L flowFieldXCLM (Grid H W)‖ ^ 2 +
        2 * ‖centralDiffX H W ∘L flowFieldYCLM (Grid H W)‖ ^ 2 +
        2 * ‖centralDiffY H W ∘L flowFieldYCLM (Grid H W)‖ ^ 2 := by rfl

/-- Exact gradient of `accelReg K`. -/
noncomputable def accelRegGrad {H W : ℕ} (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) : FlowField (Grid H W) :=
  (2 : ℝ) • (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)).adjoint
      ((conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)) z) +
    (2 : ℝ) • (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)).adjoint
      ((conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)) z)

/-- Definitional unfolding of `accelRegGrad`. -/
theorem accelRegGrad_def {H W : ℕ} (K : Fin 3 × Fin 3 → ℝ) (z : FlowField (Grid H W)) :
    accelRegGrad K z =
      (2 : ℝ) • (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)).adjoint
          ((conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)) z) +
        (2 : ℝ) • (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)).adjoint
          ((conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)) z) := by rfl

/-- Gradient Lipschitz constant of `accelReg K`. -/
noncomputable def accelRegLip (H W : ℕ) (K : Fin 3 × Fin 3 → ℝ) : ℝ :=
  2 * ‖conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)‖ ^ 2 +
    2 * ‖conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)‖ ^ 2

/-- Definitional unfolding of `accelRegLip`. -/
theorem accelRegLip_def (H W : ℕ) (K : Fin 3 × Fin 3 → ℝ) :
    accelRegLip H W K =
      2 * ‖conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)‖ ^ 2 +
        2 * ‖conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)‖ ^ 2 := by rfl

/-- Exact gradient of `divReg`. -/
noncomputable def divRegGrad {H W : ℕ} (z : FlowField (Grid H W)) : FlowField (Grid H W) :=
  (2 : ℝ) • (divOp H W).adjoint (divOp H W z)

/-- Definitional unfolding of `divRegGrad`. -/
theorem divRegGrad_def {H W : ℕ} (z : FlowField (Grid H W)) :
    divRegGrad z = (2 : ℝ) • (divOp H W).adjoint (divOp H W z) := by rfl

/-- Gradient Lipschitz constant of `divReg`. -/
noncomputable def divRegLip (H W : ℕ) : ℝ :=
  2 * ‖divOp H W‖ ^ 2

/-- Definitional unfolding of `divRegLip`. -/
theorem divRegLip_def (H W : ℕ) : divRegLip H W = 2 * ‖divOp H W‖ ^ 2 := by rfl

/-- Exact gradient of `pivReg`. -/
noncomputable def pivRegGrad {H W : ℕ} (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) : FlowField (Grid H W) :=
  lamS • smoothnessRegGrad z + lamAcc • accelRegGrad K z + lamDiv • divRegGrad z

/-- Definitional unfolding of `pivRegGrad`. -/
theorem pivRegGrad_def {H W : ℕ} (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) :
    pivRegGrad lamS lamAcc lamDiv K z =
      lamS • smoothnessRegGrad z + lamAcc • accelRegGrad K z + lamDiv • divRegGrad z := by rfl

/-- Gradient Lipschitz constant of `pivReg`. -/
noncomputable def pivRegLip (H W : ℕ) (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) : ℝ :=
  lamS * smoothnessRegLip H W + lamAcc * accelRegLip H W K + lamDiv * divRegLip H W

/-- Definitional unfolding of `pivRegLip`. -/
theorem pivRegLip_def (H W : ℕ) (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) :
    pivRegLip H W lamS lamAcc lamDiv K =
      lamS * smoothnessRegLip H W + lamAcc * accelRegLip H W K + lamDiv * divRegLip H W := by rfl

@[simp, grind =]
theorem smoothnessRegGrad_zero (H W : ℕ) : smoothnessRegGrad (0 : FlowField (Grid H W)) = 0 := by
  simp [smoothnessRegGrad_def]

@[simp, grind =]
theorem accelRegGrad_zero (H W : ℕ) (K : Fin 3 × Fin 3 → ℝ) :
    accelRegGrad K (0 : FlowField (Grid H W)) = 0 := by
  simp [accelRegGrad_def]

@[simp, grind =]
theorem divRegGrad_zero (H W : ℕ) : divRegGrad (0 : FlowField (Grid H W)) = 0 := by
  simp [divRegGrad_def]

@[simp, grind =]
theorem pivRegGrad_zero (H W : ℕ) (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) :
    pivRegGrad lamS lamAcc lamDiv K (0 : FlowField (Grid H W)) = 0 := by
  simp [pivRegGrad_def]

/-- `smoothnessReg` is globally convex. -/
theorem convexOn_smoothnessReg (H W : ℕ) :
    ConvexOn ℝ Set.univ (smoothnessReg (H := H) (W := W)) := by
  have h1 := convexOn_norm_sq_clm (centralDiffX H W ∘L flowFieldXCLM (Grid H W))
  have h2 := convexOn_norm_sq_clm (centralDiffY H W ∘L flowFieldXCLM (Grid H W))
  have h3 := convexOn_norm_sq_clm (centralDiffX H W ∘L flowFieldYCLM (Grid H W))
  have h4 := convexOn_norm_sq_clm (centralDiffY H W ∘L flowFieldYCLM (Grid H W))
  exact ((h1.add h2).add h3).add h4

/-- `accelReg K` is globally convex. -/
theorem convexOn_accelReg (H W : ℕ) (K : Fin 3 × Fin 3 → ℝ) :
    ConvexOn ℝ Set.univ (accelReg (H := H) (W := W) K) :=
  (convexOn_norm_sq_clm (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W))).add
    (convexOn_norm_sq_clm (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)))

/-- `divReg` is globally convex. -/
theorem convexOn_divReg (H W : ℕ) :
    ConvexOn ℝ Set.univ (divReg (H := H) (W := W)) :=
  convexOn_norm_sq_clm (divOp H W)

/-- `pivReg` is globally convex whenever `λ_s, λ_curv, λ_div ≥ 0`. -/
theorem convexOn_pivReg (H W : ℕ) {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    ConvexOn ℝ Set.univ (pivReg (H := H) (W := W) lamS lamAcc lamDiv K) :=
  (((convexOn_smoothnessReg H W).smul hS).add ((convexOn_accelReg H W K).smul hAcc)).add
    ((convexOn_divReg H W).smul hDiv)

/-- `L`-smoothness of `smoothnessReg` with gradient `smoothnessRegGrad`. -/
theorem hasLipschitzGrad_smoothnessReg (H W : ℕ) :
    TauCeti.HasLipschitzGrad (smoothnessRegLip H W)
      (smoothnessReg (H := H) (W := W)) (smoothnessRegGrad (H := H) (W := W)) :=
  hasLipschitzGrad_add
    (hasLipschitzGrad_add
      (hasLipschitzGrad_add
        (hasLipschitzGrad_norm_sq_clm (centralDiffX H W ∘L flowFieldXCLM (Grid H W)))
        (hasLipschitzGrad_norm_sq_clm (centralDiffY H W ∘L flowFieldXCLM (Grid H W))))
      (hasLipschitzGrad_norm_sq_clm (centralDiffX H W ∘L flowFieldYCLM (Grid H W))))
    (hasLipschitzGrad_norm_sq_clm (centralDiffY H W ∘L flowFieldYCLM (Grid H W)))

/-- `L`-smoothness of `accelReg K` with gradient `accelRegGrad K`. -/
theorem hasLipschitzGrad_accelReg (H W : ℕ) (K : Fin 3 × Fin 3 → ℝ) :
    TauCeti.HasLipschitzGrad (accelRegLip H W K)
      (accelReg (H := H) (W := W) K) (accelRegGrad (H := H) (W := W) K) :=
  hasLipschitzGrad_add
    (hasLipschitzGrad_norm_sq_clm (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)))
    (hasLipschitzGrad_norm_sq_clm (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)))

/-- `L`-smoothness of `divReg` with gradient `divRegGrad`. -/
theorem hasLipschitzGrad_divReg (H W : ℕ) :
    TauCeti.HasLipschitzGrad (divRegLip H W)
      (divReg (H := H) (W := W)) (divRegGrad (H := H) (W := W)) :=
  hasLipschitzGrad_norm_sq_clm (divOp H W)

/-- `L`-smoothness of `pivReg` with gradient `pivRegGrad` when `λ_s, λ_curv, λ_div ≥ 0`. -/
theorem hasLipschitzGrad_pivReg (H W : ℕ) {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ) :
    TauCeti.HasLipschitzGrad (pivRegLip H W lamS lamAcc lamDiv K)
      (pivReg (H := H) (W := W) lamS lamAcc lamDiv K)
      (pivRegGrad (H := H) (W := W) lamS lamAcc lamDiv K) :=
  hasLipschitzGrad_add
    (hasLipschitzGrad_add
      (hasLipschitzGrad_const_mul hS (hasLipschitzGrad_smoothnessReg H W))
      (hasLipschitzGrad_const_mul hAcc (hasLipschitzGrad_accelReg H W K)))
    (hasLipschitzGrad_const_mul hDiv (hasLipschitzGrad_divReg H W))

/-- Continuity of `pivReg` for all weights `λ_s, λ_curv, λ_div : ℝ`. -/
theorem continuous_pivReg (H W : ℕ) (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) :
    Continuous (pivReg (H := H) (W := W) lamS lamAcc lamDiv K) := by
  have hS : Continuous (smoothnessReg (H := H) (W := W)) :=
    (hasLipschitzGrad_smoothnessReg H W).continuous
  have hAcc : Continuous (accelReg (H := H) (W := W) K) :=
    (hasLipschitzGrad_accelReg H W K).continuous
  have hDiv : Continuous (divReg (H := H) (W := W)) :=
    (hasLipschitzGrad_divReg H W).continuous
  unfold pivReg
  fun_prop

/-- Symmetric positive-semidefinite linear operator `∇g` representing the gradient of `pivReg`:
`A_reg = 2 λ_s ∑ (T_i^* T_i) + 2 λ_curv ∑ (K_j^* K_j) + 2 λ_div (∇·)^* (∇·)`. -/
noncomputable def pivRegLinOp {H W : ℕ} (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ) :
    FlowField (Grid H W) →L[ℝ] FlowField (Grid H W) :=
  lamS •
      ((2 : ℝ) • ((centralDiffX H W ∘L flowFieldXCLM (Grid H W)).adjoint ∘L
          (centralDiffX H W ∘L flowFieldXCLM (Grid H W))) +
        (2 : ℝ) • ((centralDiffY H W ∘L flowFieldXCLM (Grid H W)).adjoint ∘L
          (centralDiffY H W ∘L flowFieldXCLM (Grid H W))) +
        (2 : ℝ) • ((centralDiffX H W ∘L flowFieldYCLM (Grid H W)).adjoint ∘L
          (centralDiffX H W ∘L flowFieldYCLM (Grid H W))) +
        (2 : ℝ) • ((centralDiffY H W ∘L flowFieldYCLM (Grid H W)).adjoint ∘L
          (centralDiffY H W ∘L flowFieldYCLM (Grid H W)))) +
    lamAcc •
      ((2 : ℝ) • ((conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)).adjoint ∘L
          (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W))) +
        (2 : ℝ) • ((conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)).adjoint ∘L
          (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)))) +
    lamDiv • ((2 : ℝ) • ((divOp H W).adjoint ∘L divOp H W))

@[simp, grind =]
theorem pivRegLinOp_apply {H W : ℕ} (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) :
    pivRegLinOp lamS lamAcc lamDiv K z = pivRegGrad lamS lamAcc lamDiv K z := by
  simp [pivRegLinOp, pivRegGrad_def, smoothnessRegGrad_def, accelRegGrad_def, divRegGrad_def]

/-- Exact quadratic form representation `pivReg ... z = (1 / 2) * ⟪pivRegLinOp ... z, z⟫`. -/
theorem pivReg_eq_half_inner {H W : ℕ} (lamS lamAcc lamDiv : ℝ) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) :
    pivReg lamS lamAcc lamDiv K z = (1 / 2 : ℝ) * ⟪pivRegLinOp lamS lamAcc lamDiv K z, z⟫_ℝ := by
  rw [pivReg_def, smoothnessReg_def, accelReg_def, divReg_def]
  simp only [← ContinuousLinearMap.comp_apply]
  rw [Optimization.norm_sq_clm_eq_inner_adjoint (centralDiffX H W ∘L flowFieldXCLM (Grid H W)) z,
    Optimization.norm_sq_clm_eq_inner_adjoint (centralDiffY H W ∘L flowFieldXCLM (Grid H W)) z,
    Optimization.norm_sq_clm_eq_inner_adjoint (centralDiffX H W ∘L flowFieldYCLM (Grid H W)) z,
    Optimization.norm_sq_clm_eq_inner_adjoint (centralDiffY H W ∘L flowFieldYCLM (Grid H W)) z,
    Optimization.norm_sq_clm_eq_inner_adjoint (conv2D3x3 H W K ∘L flowFieldXCLM (Grid H W)) z,
    Optimization.norm_sq_clm_eq_inner_adjoint (conv2D3x3 H W K ∘L flowFieldYCLM (Grid H W)) z,
    Optimization.norm_sq_clm_eq_inner_adjoint (divOp H W) z]
  simp only [pivRegLinOp, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, inner_add_left, real_inner_smul_left]
  ring

/-- Positive semidefiniteness `0 ≤ ⟪pivRegLinOp ... z, z⟫` for nonnegative weights
`λ_s, λ_curv, λ_div ≥ 0`. -/
theorem inner_pivRegLinOp_self_nonneg {H W : ℕ} {lamS lamAcc lamDiv : ℝ} (hS : 0 ≤ lamS)
    (hAcc : 0 ≤ lamAcc) (hDiv : 0 ≤ lamDiv) (K : Fin 3 × Fin 3 → ℝ)
    (z : FlowField (Grid H W)) :
    0 ≤ ⟪pivRegLinOp lamS lamAcc lamDiv K z, z⟫_ℝ := by
  have h1 := pivReg_nonneg hS hAcc hDiv K z
  rw [pivReg_eq_half_inner] at h1
  linarith

end Regularizers

end Papers.arxiv_2512_11695
