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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Flow Fields, Brightness Constancy, and PIV Evaluation Metrics

Foundational carriers, image bounds, brightness constancy conditions, pixel-average endpoint error
metrics, the parameter-sensitivity pixel mask classification, and the general optical-flow and
consensus PIV optimization objectives from *Particle Image Velocimetry Refinement via Consensus
ADMM for Active Fluid Control* (`arXiv:2512.11695v3`).

## Main declarations

- **Flow-field carrier and component maps**: `Papers.arxiv_2512_11695.FlowField`,
  `Papers.arxiv_2512_11695.flowFieldMk`, `Papers.arxiv_2512_11695.flowFieldX`,
  `Papers.arxiv_2512_11695.flowFieldY`, `Papers.arxiv_2512_11695.flowFieldXCLM`,
  `Papers.arxiv_2512_11695.flowFieldYCLM`, `Papers.arxiv_2512_11695.pixelVec`,
  `Papers.arxiv_2512_11695.norm_sq_flowField_eq_sum_pixelVec`,
  `Papers.arxiv_2512_11695.finrank_flowField`.
- **Image bounds and brightness constancy**: `Papers.arxiv_2512_11695.IsBoundedImage`,
  `Papers.arxiv_2512_11695.IsBrightnessConstancy`,
  `Papers.arxiv_2512_11695.IsSpatialBrightnessConstancy`,
  `Papers.arxiv_2512_11695.IsSpatialBrightnessConstancy.isBrightnessConstancy`.
- **Evaluation metrics**: `Papers.arxiv_2512_11695.pixelEPE`, `Papers.arxiv_2512_11695.epe`,
  `Papers.arxiv_2512_11695.epe_le_of_forall_pixelEPE_le`, `Papers.arxiv_2512_11695.rAEPE`,
  `Papers.arxiv_2512_11695.rAEPE_nonpos_of_forall_epe_le`.
- **Tuning-mask classification**: `Papers.arxiv_2512_11695.TuningMaskColor`,
  `Papers.arxiv_2512_11695.classifyTuningPixel`.
- **Optical-flow and consensus objectives**: `Papers.arxiv_2512_11695.opticalFlowObj`,
  `Papers.arxiv_2512_11695.opticalFlowObj_def`,
  `Papers.arxiv_2512_11695.opticalFlowObj_nonneg`,
  `Papers.arxiv_2512_11695.generalConsensusObj`,
  `Papers.arxiv_2512_11695.generalConsensusObj_def`,
  `Papers.arxiv_2512_11695.generalConsensusObj_nonneg`,
  `Papers.arxiv_2512_11695.isMinOn_generalConsensusObj_iff`.
- **Concrete witnesses**:
  `Papers.arxiv_2512_11695.exists_brightnessConstancy_and_four_mask_colors`,
  `Papers.arxiv_2512_11695.rAEPE_improvement_witness`.

## Source correspondence

Anchored to `sections/introduction.tex`,
`sections/method.tex`, and `sections/numerical_results.tex` (`arXiv:2512.11695v3`):

- `sections/introduction.tex` (L3; Notation, L45--46): `FlowField`, `flowFieldMk`, `flowFieldX`,
  `flowFieldY`, `pixelVec`, `finrank_flowField`, `IsBoundedImage`, `pixelEPE`, `epe`.
- `sections/introduction.tex` (`fig:dep-parameters`, L15--33): `TuningMaskColor`,
  `classifyTuningPixel`.
- `sections/numerical_results.tex` (`eq:average-epe-relative`, L17--27): `rAEPE`,
  `rAEPE_nonpos_of_forall_epe_le`.
- `sections/method.tex` (L3, `eq:optical_flow_objective` L4--10): `IsBrightnessConstancy`,
  `IsSpatialBrightnessConstancy`, `opticalFlowObj`, `opticalFlowObj_def`,
  `opticalFlowObj_nonneg`.
- `sections/method.tex` (`eq:optimization_framework`, `eq:distributed_optimization_framework`,
  L13--34): `generalConsensusObj`, `generalConsensusObj_def`, `generalConsensusObj_nonneg`,
  `isMinOn_generalConsensusObj_iff`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2512_11695

/-! ### Flow-field carrier and coordinate projections -/

/-- A two-dimensional flow field over a pixel index domain `Ω`, modeled in `EuclideanSpace ℝ`
indexed by `Fin 2 × Ω` (`0` for horizontal displacement `u_x`, `1` for vertical displacement
`u_y`). -/
abbrev FlowField (Ω : Type*) := EuclideanSpace ℝ (Fin 2 × Ω)

section FlowFieldAPI

/-- Construct a `FlowField Ω` from horizontal (`ux`) and vertical (`uy`) component functions. -/
noncomputable def flowFieldMk {Ω : Type*} (ux uy : Ω → ℝ) : FlowField Ω :=
  WithLp.toLp 2 (fun p ↦ if p.1 = 0 then ux p.2 else uy p.2)

/-- Definitional unfolding of `flowFieldMk`. -/
theorem flowFieldMk_def {Ω : Type*} (ux uy : Ω → ℝ) :
    flowFieldMk ux uy = WithLp.toLp 2 (fun p ↦ if p.1 = 0 then ux p.2 else uy p.2) := by
  rfl

/-- Horizontal displacement `(u_x)(p)` at pixel `p : Ω`. -/
@[expose]
noncomputable def flowFieldX {Ω : Type*} (u : FlowField Ω) (p : Ω) : ℝ := u (0, p)

/-- Vertical displacement `(u_y)(p)` at pixel `p : Ω`. -/
@[expose]
noncomputable def flowFieldY {Ω : Type*} (u : FlowField Ω) (p : Ω) : ℝ := u (1, p)

/-- Definitional unfolding of `flowFieldX`. -/
theorem flowFieldX_def {Ω : Type*} (u : FlowField Ω) :
    flowFieldX u = fun p ↦ u (0, p) := rfl

/-- Definitional unfolding of `flowFieldY`. -/
theorem flowFieldY_def {Ω : Type*} (u : FlowField Ω) :
    flowFieldY u = fun p ↦ u (1, p) := rfl

@[simp, grind =]
theorem flowFieldMk_zero {Ω : Type*} (ux uy : Ω → ℝ) (p : Ω) :
    flowFieldMk ux uy (0, p) = ux p := by rfl

@[simp, grind =]
theorem flowFieldMk_one {Ω : Type*} (ux uy : Ω → ℝ) (p : Ω) :
    flowFieldMk ux uy (1, p) = uy p := by rfl

@[simp, grind =]
theorem flowFieldX_flowFieldMk {Ω : Type*} (ux uy : Ω → ℝ) :
    flowFieldX (flowFieldMk ux uy) = ux := by rfl

@[simp, grind =]
theorem flowFieldY_flowFieldMk {Ω : Type*} (ux uy : Ω → ℝ) :
    flowFieldY (flowFieldMk ux uy) = uy := by rfl

@[simp, grind =]
theorem flowFieldMk_flowFieldX_flowFieldY {Ω : Type*} (u : FlowField Ω) :
    flowFieldMk (flowFieldX u) (flowFieldY u) = u := by
  ext ⟨c, p⟩
  fin_cases c <;> rfl

/-- Two-dimensional velocity vector `(u_x(p), u_y(p))` at pixel `p : Ω`. -/
@[expose]
noncomputable def pixelVec {Ω : Type*} (u : FlowField Ω) (p : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun c ↦ u (c, p))

/-- Definitional unfolding of `pixelVec`. -/
theorem pixelVec_def {Ω : Type*} (u : FlowField Ω) (p : Ω) :
    pixelVec u p = WithLp.toLp 2 (fun c ↦ u (c, p)) := rfl

@[simp, grind =]
theorem pixelVec_apply {Ω : Type*} (u : FlowField Ω) (p : Ω) (c : Fin 2) :
    pixelVec u p c = u (c, p) := rfl

@[simp, grind =]
theorem pixelVec_zero {Ω : Type*} (p : Ω) : pixelVec (0 : FlowField Ω) p = 0 := by
  ext c; rfl

@[simp, grind =]
theorem pixelVec_add {Ω : Type*} (u v : FlowField Ω) (p : Ω) :
    pixelVec (u + v) p = pixelVec u p + pixelVec v p := by
  ext c; rfl

@[simp, grind =]
theorem pixelVec_sub {Ω : Type*} (u v : FlowField Ω) (p : Ω) :
    pixelVec (u - v) p = pixelVec u p - pixelVec v p := by
  ext c; rfl

@[simp, grind =]
theorem pixelVec_smul {Ω : Type*} (a : ℝ) (u : FlowField Ω) (p : Ω) :
    pixelVec (a • u) p = a • pixelVec u p := by
  ext c; rfl

@[simp, grind =]
theorem pixelVec_neg {Ω : Type*} (u : FlowField Ω) (p : Ω) :
    pixelVec (-u) p = -pixelVec u p := by
  ext c; rfl

/-- Constant spatial flow field with uniform two-dimensional vector `v` at every pixel. -/
@[expose]
noncomputable def constFlowField {Ω : Type*} (v : EuclideanSpace ℝ (Fin 2)) : FlowField Ω :=
  WithLp.toLp 2 (fun c ↦ v c.1)

/-- Definitional unfolding of `constFlowField`. -/
theorem constFlowField_def {Ω : Type*} (v : EuclideanSpace ℝ (Fin 2)) :
    constFlowField (Ω := Ω) v = WithLp.toLp 2 (fun c ↦ v c.1) := rfl

@[simp, grind =]
theorem constFlowField_apply {Ω : Type*} (v : EuclideanSpace ℝ (Fin 2)) (c : Fin 2 × Ω) :
    constFlowField (Ω := Ω) v c = v c.1 := rfl

@[simp, grind =]
theorem pixelVec_constFlowField {Ω : Type*} (v : EuclideanSpace ℝ (Fin 2)) (p : Ω) :
    pixelVec (constFlowField (Ω := Ω) v) p = v := by
  ext c; rfl

section FiniteDomain

/-- Bounded linear projection extracting the horizontal component field `u_x` as a Euclidean vector
over `Ω`. -/
@[expose]
noncomputable def flowFieldXCLM (Ω : Type*) : FlowField Ω →L[ℝ] EuclideanSpace ℝ Ω :=
  { toFun := fun u ↦ WithLp.toLp 2 (flowFieldX u)
    map_add' := fun u v ↦ by ext p; rfl
    map_smul' := fun a u ↦ by ext p; rfl
    cont := (PiLp.continuous_toLp 2 (fun _ : Ω ↦ ℝ)).comp
      (continuous_pi fun p ↦
        (continuous_apply (0, p)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 × Ω ↦ ℝ))) }

/-- Bounded linear projection extracting the vertical component field `u_y` as a Euclidean vector
over `Ω`. -/
@[expose]
noncomputable def flowFieldYCLM (Ω : Type*) : FlowField Ω →L[ℝ] EuclideanSpace ℝ Ω :=
  { toFun := fun u ↦ WithLp.toLp 2 (flowFieldY u)
    map_add' := fun u v ↦ by ext p; rfl
    map_smul' := fun a u ↦ by ext p; rfl
    cont := (PiLp.continuous_toLp 2 (fun _ : Ω ↦ ℝ)).comp
      (continuous_pi fun p ↦
        (continuous_apply (1, p)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 × Ω ↦ ℝ))) }

@[simp, grind =]
theorem flowFieldXCLM_apply {Ω : Type*} (u : FlowField Ω) (p : Ω) :
    flowFieldXCLM Ω u p = u (0, p) := rfl

@[simp, grind =]
theorem flowFieldYCLM_apply {Ω : Type*} (u : FlowField Ω) (p : Ω) :
    flowFieldYCLM Ω u p = u (1, p) := rfl

/-- Decomposition of the squared Euclidean norm of a flow field into horizontal and vertical
components. -/
theorem norm_sq_flowField_eq_add {Ω : Type*} [Fintype Ω] (u : FlowField Ω) :
    ‖u‖ ^ 2 = ‖flowFieldXCLM Ω u‖ ^ 2 + ‖flowFieldYCLM Ω u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, flowFieldXCLM_apply, flowFieldYCLM_apply]

/-- Decomposition of the squared Euclidean norm of a flow field as the sum of squared pixelwise
two-dimensional vector norms. -/
theorem norm_sq_flowField_eq_sum_pixelVec {Ω : Type*} [Fintype Ω] (u : FlowField Ω) :
    ‖u‖ ^ 2 = ∑ p : Ω, ‖pixelVec u p‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]
  rfl

/-- Orthogonal decomposition of the inner product on `FlowField Ω` into horizontal and vertical
components. -/
theorem inner_flowField_eq_add {Ω : Type*} [Fintype Ω] (u v : FlowField Ω) :
    ⟪u, v⟫_ℝ = ⟪flowFieldXCLM Ω u, flowFieldXCLM Ω v⟫_ℝ +
      ⟪flowFieldYCLM Ω u, flowFieldYCLM Ω v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type,
    Fin.sum_univ_two, flowFieldXCLM_apply, flowFieldYCLM_apply]

end FiniteDomain

end FlowFieldAPI

/-! ### Image bounds and brightness constancy -/

section BrightnessConstancy

/-- Intensity range condition for an `8`-bit grayscale image `I : Ω → [0, 255]`. -/
def IsBoundedImage {Ω : Type*} (I : Ω → ℝ) : Prop :=
  ∀ p : Ω, 0 ≤ I p ∧ I p ≤ 255

/-- Definitional unfolding of `IsBoundedImage`. -/
theorem isBoundedImage_def {Ω : Type*} (I : Ω → ℝ) :
    IsBoundedImage I ↔ ∀ p : Ω, 0 ≤ I p ∧ I p ≤ 255 := Iff.rfl

@[grind =]
theorem isBoundedImage_iff {Ω : Type*} {I : Ω → ℝ} :
    IsBoundedImage I ↔ ∀ p : Ω, 0 ≤ I p ∧ I p ≤ 255 := Iff.rfl

/-- Discrete brightness constancy across consecutive images `(I₀, I₁)` at pixel coordinates
`coord : Ω → EuclideanSpace ℝ (Fin 2)` for displacement field `u`:
`I₀(x, y) - I₁(x + u_x, y + u_y) = 0` for all `(x, y) ∈ Ω`. -/
@[expose]
def IsBrightnessConstancy {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (u : FlowField Ω) : Prop :=
  ∀ p : Ω, I₀ (coord p) - I₁ (coord p + pixelVec u p) = 0

/-- Definitional unfolding of `IsBrightnessConstancy`. -/
theorem isBrightnessConstancy_def {Ω : Type*} (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (coord : Ω → EuclideanSpace ℝ (Fin 2)) (u : FlowField Ω) :
    IsBrightnessConstancy I₀ I₁ coord u ↔
      ∀ p : Ω, I₀ (coord p) - I₁ (coord p + pixelVec u p) = 0 := Iff.rfl

@[grind =]
theorem isBrightnessConstancy_iff {Ω : Type*} {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {coord : Ω → EuclideanSpace ℝ (Fin 2)} {u : FlowField Ω} :
    IsBrightnessConstancy I₀ I₁ coord u ↔
      ∀ p : Ω, I₀ (coord p) - I₁ (coord p + pixelVec u p) = 0 := Iff.rfl

/-- Spatial brightness constancy for a uniform ground-truth displacement `uStar` across the
continuous image plane: `I₀(q) - I₁(q + uStar) = 0` for all `q ∈ EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
def IsSpatialBrightnessConstancy (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (uStar : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ q : EuclideanSpace ℝ (Fin 2), I₀ q - I₁ (q + uStar) = 0

/-- Definitional unfolding of `IsSpatialBrightnessConstancy`. -/
theorem isSpatialBrightnessConstancy_def (I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (uStar : EuclideanSpace ℝ (Fin 2)) :
    IsSpatialBrightnessConstancy I₀ I₁ uStar ↔
      ∀ q : EuclideanSpace ℝ (Fin 2), I₀ q - I₁ (q + uStar) = 0 := Iff.rfl

@[grind =]
theorem isSpatialBrightnessConstancy_iff {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {uStar : EuclideanSpace ℝ (Fin 2)} :
    IsSpatialBrightnessConstancy I₀ I₁ uStar ↔
      ∀ q : EuclideanSpace ℝ (Fin 2), I₀ q - I₁ (q + uStar) = 0 := Iff.rfl

/-- Spatial brightness constancy at constant flow `uStar` implies pixelwise brightness constancy on
any embedded pixel domain `coord : Ω → EuclideanSpace ℝ (Fin 2)`. -/
theorem IsSpatialBrightnessConstancy.isBrightnessConstancy {Ω : Type*}
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    (h : IsSpatialBrightnessConstancy I₀ I₁ uStar) (coord : Ω → EuclideanSpace ℝ (Fin 2)) :
    IsBrightnessConstancy I₀ I₁ coord (constFlowField uStar) := by
  intro p
  simpa using h (coord p)

/-- Spatial brightness constancy expresses shifted second-frame intensities in terms of `I₀`:
`I₁(q + w) = I₀(q + (w - uStar))`. -/
theorem IsSpatialBrightnessConstancy.imageOne_add_eq
    {I₀ I₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {uStar : EuclideanSpace ℝ (Fin 2)}
    (h : IsSpatialBrightnessConstancy I₀ I₁ uStar) (q w : EuclideanSpace ℝ (Fin 2)) :
    I₁ (q + w) = I₀ (q + (w - uStar)) := by
  have hsub := sub_eq_zero.mp (h (q + (w - uStar)))
  have harg : q + (w - uStar) + uStar = q + w := by abel
  rw [harg] at hsub
  exact hsub.symm

end BrightnessConstancy

/-! ### Endpoint error and relative average EPE -/

section Metrics

/-- Pixelwise End-Point Error `(EPE)_p(u, uStar) = ‖pixelVec u p - pixelVec uStar p‖₂` at pixel
`p : Ω`. -/
noncomputable def pixelEPE {Ω : Type*} (u uStar : FlowField Ω) (p : Ω) : ℝ :=
  ‖pixelVec u p - pixelVec uStar p‖

/-- Definitional unfolding of `pixelEPE`. -/
theorem pixelEPE_def {Ω : Type*} (u uStar : FlowField Ω) (p : Ω) :
    pixelEPE u uStar p = ‖pixelVec u p - pixelVec uStar p‖ := by rfl

/-- Nonnegativity of `pixelEPE`. -/
theorem pixelEPE_nonneg {Ω : Type*} (u uStar : FlowField Ω) (p : Ω) :
    0 ≤ pixelEPE u uStar p :=
  norm_nonneg _

@[simp, grind =]
theorem pixelEPE_self {Ω : Type*} (u : FlowField Ω) (p : Ω) :
    pixelEPE u u p = 0 := by
  simp [pixelEPE_def]

/-- Symmetry of `pixelEPE`. -/
theorem pixelEPE_comm {Ω : Type*} (u v : FlowField Ω) (p : Ω) :
    pixelEPE u v p = pixelEPE v u p :=
  norm_sub_rev _ _

@[simp, grind =]
theorem pixelEPE_eq_zero_iff {Ω : Type*} {u uStar : FlowField Ω} {p : Ω} :
    pixelEPE u uStar p = 0 ↔ pixelVec u p = pixelVec uStar p := by
  simp [pixelEPE_def, sub_eq_zero]

/-- End-Point Error (EPE) between an estimated flow field `u` and ground truth `uStar`: the
pixel-average `ℓ₂` norm `(|Ω| : ℝ)⁻¹ * ∑ p : Ω, pixelEPE u uStar p` (`sections/introduction.tex`,
L3). -/
noncomputable def epe {Ω : Type*} [Fintype Ω] (u uStar : FlowField Ω) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ p : Ω, pixelEPE u uStar p

/-- Definitional unfolding of `epe`. -/
theorem epe_def {Ω : Type*} [Fintype Ω] (u uStar : FlowField Ω) :
    epe u uStar = (Fintype.card Ω : ℝ)⁻¹ * ∑ p : Ω, pixelEPE u uStar p := by rfl

/-- Nonnegativity of `epe`. -/
theorem epe_nonneg {Ω : Type*} [Fintype Ω] (u uStar : FlowField Ω) : 0 ≤ epe u uStar :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun p _ ↦ pixelEPE_nonneg u uStar p)

@[simp, grind =]
theorem epe_self {Ω : Type*} [Fintype Ω] (u : FlowField Ω) : epe u u = 0 := by
  simp [epe_def]

/-- Symmetry of `epe`. -/
theorem epe_comm {Ω : Type*} [Fintype Ω] (u v : FlowField Ω) : epe u v = epe v u := by
  rw [epe_def, epe_def]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ pixelEPE_comm u v p

@[simp, grind =]
theorem epe_eq_zero_iff {Ω : Type*} [Fintype Ω] {u uStar : FlowField Ω} :
    epe u uStar = 0 ↔ u = uStar := by
  by_cases hΩ : IsEmpty Ω
  · constructor
    · intro _
      ext ⟨c, p⟩
      exact isEmptyElim p
    · intro _
      simp [epe_def]
  · rw [not_isEmpty_iff] at hΩ
    have hcard : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.2 Fintype.card_pos
    rw [epe_def, mul_eq_zero, inv_eq_zero, or_iff_right hcard.ne',
      Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ pixelEPE_nonneg u uStar p]
    constructor
    · intro h
      ext ⟨c, p⟩
      have hp : pixelVec u p = pixelVec uStar p :=
        pixelEPE_eq_zero_iff.1 (h p (Finset.mem_univ p))
      have hpc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v c) hp
      simpa only [pixelVec_apply] using hpc
    · rintro rfl p _
      exact pixelEPE_self u p

/-- Monotonicity of pixel-average `epe` under pointwise pixelwise EPE domination. -/
theorem epe_le_of_forall_pixelEPE_le {Ω : Type*} [Fintype Ω] {u v uStar : FlowField Ω}
    (hle : ∀ p : Ω, pixelEPE u uStar p ≤ pixelEPE v uStar p) :
    epe u uStar ≤ epe v uStar := by
  rw [epe_def, epe_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hle p)
    (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Relative percentage change in average End-Point Error (`rAEPE`, in `%`) of algorithm `A` over
baseline `AStar` across a test set `Dtest` of image pairs `(I₀, I₁)` with ground truth `uStar`. -/
noncomputable def rAEPE {Ω ι : Type*} [Fintype Ω] (Dtest : Finset ι)
    (I₀ I₁ : ι → Ω → ℝ) (uStar : ι → FlowField Ω)
    (A AStar : (Ω → ℝ) → (Ω → ℝ) → FlowField Ω) : ℝ :=
  ((∑ k ∈ Dtest, (epe (A (I₀ k) (I₁ k)) (uStar k) - epe (AStar (I₀ k) (I₁ k)) (uStar k))) /
    ∑ k ∈ Dtest, epe (AStar (I₀ k) (I₁ k)) (uStar k)) * 100

/-- Definitional unfolding of `rAEPE`. -/
theorem rAEPE_def {Ω ι : Type*} [Fintype Ω] (Dtest : Finset ι)
    (I₀ I₁ : ι → Ω → ℝ) (uStar : ι → FlowField Ω)
    (A AStar : (Ω → ℝ) → (Ω → ℝ) → FlowField Ω) :
    rAEPE Dtest I₀ I₁ uStar A AStar =
      ((∑ k ∈ Dtest, (epe (A (I₀ k) (I₁ k)) (uStar k) - epe (AStar (I₀ k) (I₁ k)) (uStar k))) /
        ∑ k ∈ Dtest, epe (AStar (I₀ k) (I₁ k)) (uStar k)) * 100 := by
  rfl

@[simp, grind =]
theorem rAEPE_self {Ω ι : Type*} [Fintype Ω] (Dtest : Finset ι)
    (I₀ I₁ : ι → Ω → ℝ) (uStar : ι → FlowField Ω)
    (A : (Ω → ℝ) → (Ω → ℝ) → FlowField Ω) :
    rAEPE Dtest I₀ I₁ uStar A A = 0 := by
  simp [rAEPE_def]

/-- Whenever `A` achieves pointwise no larger EPE than `AStar` on every test sample in `Dtest`
and the baseline total EPE is strictly positive, `rAEPE ≤ 0` (lower is better). -/
theorem rAEPE_nonpos_of_forall_epe_le {Ω ι : Type*} [Fintype Ω] (Dtest : Finset ι)
    (I₀ I₁ : ι → Ω → ℝ) (uStar : ι → FlowField Ω)
    (A AStar : (Ω → ℝ) → (Ω → ℝ) → FlowField Ω)
    (hden : 0 < ∑ k ∈ Dtest, epe (AStar (I₀ k) (I₁ k)) (uStar k))
    (hle : ∀ k ∈ Dtest, epe (A (I₀ k) (I₁ k)) (uStar k) ≤ epe (AStar (I₀ k) (I₁ k)) (uStar k)) :
    rAEPE Dtest I₀ I₁ uStar A AStar ≤ 0 := by
  rw [rAEPE_def]
  have hnum :
      ∑ k ∈ Dtest, (epe (A (I₀ k) (I₁ k)) (uStar k) - epe (AStar (I₀ k) (I₁ k)) (uStar k)) ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦ sub_nonpos.mpr (hle k hk)
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden.le) (by norm_num)

end Metrics

/-! ### Four-color tuning-sensitivity pixel classification -/

section TuningMask

/-- Four pixel colors indicating success (`pixelEPE < 0.1 px`) or failure (`0.1 px ≤ pixelEPE`)
of two parameter tunings on a pixel (`sections/introduction.tex`, `fig:dep-parameters`, L30):
`green` (both succeed), `lightBlue` (only the first tuning succeeds), `orange` (only the second
tuning succeeds), and `black` (both fail). -/
inductive TuningMaskColor
  | green
  | lightBlue
  | orange
  | black
  deriving DecidableEq, Repr

/-- Classify a pixel `p : Ω` into one of the four `TuningMaskColor` classes using the `0.1 px`
(`1 / 10`) pixelwise EPE threshold for estimates `u₁` and `u₂` relative to ground truth `uStar`:
`green` if both are `< 0.1`, `lightBlue` if only `u₁` is `< 0.1`, `orange` if only `u₂` is `< 0.1`,
and `black` if neither is `< 0.1`. -/
noncomputable def classifyTuningPixel {Ω : Type*}
    (u₁ u₂ uStar : FlowField Ω) (p : Ω) : TuningMaskColor := by
  classical
  exact if pixelEPE u₁ uStar p < (1 / 10 : ℝ) then
    if pixelEPE u₂ uStar p < (1 / 10 : ℝ) then .green else .lightBlue
  else
    if pixelEPE u₂ uStar p < (1 / 10 : ℝ) then .orange else .black

/-- Definitional unfolding of `classifyTuningPixel`. -/
theorem classifyTuningPixel_def {Ω : Type*}
    (u₁ u₂ uStar : FlowField Ω) (p : Ω) :
    classifyTuningPixel u₁ u₂ uStar p =
      (by
        classical
        exact if pixelEPE u₁ uStar p < (1 / 10 : ℝ) then
          if pixelEPE u₂ uStar p < (1 / 10 : ℝ) then .green else .lightBlue
        else
          if pixelEPE u₂ uStar p < (1 / 10 : ℝ) then .orange else .black) := by rfl

@[grind =]
theorem classifyTuningPixel_eq_green_iff {Ω : Type*}
    {u₁ u₂ uStar : FlowField Ω} {p : Ω} :
    classifyTuningPixel u₁ u₂ uStar p = .green ↔
      pixelEPE u₁ uStar p < (1 / 10 : ℝ) ∧ pixelEPE u₂ uStar p < (1 / 10 : ℝ) := by
  rw [classifyTuningPixel_def]
  split_ifs <;> simp_all

@[grind =]
theorem classifyTuningPixel_eq_lightBlue_iff {Ω : Type*}
    {u₁ u₂ uStar : FlowField Ω} {p : Ω} :
    classifyTuningPixel u₁ u₂ uStar p = .lightBlue ↔
      pixelEPE u₁ uStar p < (1 / 10 : ℝ) ∧ (1 / 10 : ℝ) ≤ pixelEPE u₂ uStar p := by
  rw [classifyTuningPixel_def]
  split_ifs <;> simp_all

@[grind =]
theorem classifyTuningPixel_eq_orange_iff {Ω : Type*}
    {u₁ u₂ uStar : FlowField Ω} {p : Ω} :
    classifyTuningPixel u₁ u₂ uStar p = .orange ↔
      (1 / 10 : ℝ) ≤ pixelEPE u₁ uStar p ∧ pixelEPE u₂ uStar p < (1 / 10 : ℝ) := by
  rw [classifyTuningPixel_def]
  split_ifs <;> simp_all

@[grind =]
theorem classifyTuningPixel_eq_black_iff {Ω : Type*}
    {u₁ u₂ uStar : FlowField Ω} {p : Ω} :
    classifyTuningPixel u₁ u₂ uStar p = .black ↔
      (1 / 10 : ℝ) ≤ pixelEPE u₁ uStar p ∧ (1 / 10 : ℝ) ≤ pixelEPE u₂ uStar p := by
  rw [classifyTuningPixel_def]
  split_ifs <;> simp_all

end TuningMask

/-! ### Non-vacuity and benchmark sanity witnesses -/

section Witnesses

/-- Concrete `2 × 2` image-pair and flow-field witness demonstrating nontrivial bounded images,
exact spatial and discrete brightness constancy at a nonzero displacement `(1, 1/2)`, and all four
`TuningMaskColor` classes simultaneously present across the four pixels of `Fin 2 × Fin 2`. -/
theorem exists_brightnessConstancy_and_four_mask_colors :
    let Ω := Fin 2 × Fin 2
    let coord : Ω → EuclideanSpace ℝ (Fin 2) := fun p ↦ WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]
    let uStarVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let I₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ 128 + 50 * Real.sin (q 0 + q 1)
    let I₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦ I₀ (q - uStarVec)
    let uStar : FlowField Ω := constFlowField uStarVec
    let u₁ : FlowField Ω := flowFieldMk (fun p ↦ if p.1 = 0 then 1 else 2) (fun _ ↦ 1 / 2)
    let u₂ : FlowField Ω := flowFieldMk (fun p ↦ if p.2 = 0 then 1 else 2) (fun _ ↦ 1 / 2)
    IsBoundedImage (fun p ↦ I₀ (coord p)) ∧
      IsBoundedImage (fun p ↦ I₁ (coord p)) ∧
      IsSpatialBrightnessConstancy I₀ I₁ uStarVec ∧
      IsBrightnessConstancy I₀ I₁ coord uStar ∧
      classifyTuningPixel u₁ u₂ uStar (0, 0) = .green ∧
      classifyTuningPixel u₁ u₂ uStar (0, 1) = .lightBlue ∧
      classifyTuningPixel u₁ u₂ uStar (1, 0) = .orange ∧
      classifyTuningPixel u₁ u₂ uStar (1, 1) = .black := by
  intro Ω coord uStarVec I₀ I₁ uStar u₁ u₂
  have hbd : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ I₀ q ∧ I₀ q ≤ 255 := fun q ↦ by
    have hsin : -1 ≤ Real.sin (q 0 + q 1) ∧ Real.sin (q 0 + q 1) ≤ 1 :=
      ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    dsimp only [I₀]; constructor <;> linarith
  have hspatial : IsSpatialBrightnessConstancy I₀ I₁ uStarVec := fun q ↦ by
    simp [I₁]
  have hpx : ∀ u : FlowField Ω, ∀ p : Ω,
      pixelEPE u uStar p = √((u (0, p) - 1) ^ 2 + (u (1, p) - 1 / 2) ^ 2) := fun u p ↦ by
    rw [pixelEPE_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, pixelVec_apply, uStar, pixelVec_constFlowField, Real.norm_eq_abs,
      sq_abs, uStarVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun p ↦ hbd (coord p), fun p ↦ hbd (coord p - uStarVec), hspatial,
    hspatial.isBrightnessConstancy coord, ?_, ?_, ?_, ?_⟩
  · rw [classifyTuningPixel_eq_green_iff, hpx u₁ (0, 0), hpx u₂ (0, 0)]
    norm_num [u₁, u₂]
  · rw [classifyTuningPixel_eq_lightBlue_iff, hpx u₁ (0, 1), hpx u₂ (0, 1)]
    norm_num [u₁, u₂]
  · rw [classifyTuningPixel_eq_orange_iff, hpx u₁ (1, 0), hpx u₂ (1, 0)]
    norm_num [u₁, u₂]
  · rw [classifyTuningPixel_eq_black_iff, hpx u₁ (1, 1), hpx u₂ (1, 1)]
    norm_num [u₁, u₂]

/-- Concrete multi-pixel (`Fin 2`) benchmark witness for pixel-average `epe` and `rAEPE`: `A` has
per-pixel errors `(1, 1)` (mean EPE `1`) while `AStar` has per-pixel errors `(0, 4)` (mean EPE `2`),
yielding `rAEPE = -50` (`-50%` change in average EPE). -/
theorem rAEPE_improvement_witness :
    let uStar : Unit → FlowField (Fin 2) := fun _ ↦ 0
    let I₀ : Unit → Fin 2 → ℝ := fun _ _ ↦ 128
    let I₁ : Unit → Fin 2 → ℝ := fun _ _ ↦ 128
    let A : (Fin 2 → ℝ) → (Fin 2 → ℝ) → FlowField (Fin 2) :=
      fun _ _ ↦ flowFieldMk (fun _ ↦ 1) (fun _ ↦ 0)
    let AStar : (Fin 2 → ℝ) → (Fin 2 → ℝ) → FlowField (Fin 2) :=
      fun _ _ ↦ flowFieldMk (fun p ↦ if p = 0 then 0 else 4) (fun _ ↦ 0)
    epe (A (I₀ ()) (I₁ ())) (uStar ()) = 1 ∧
      epe (AStar (I₀ ()) (I₁ ())) (uStar ()) = 2 ∧
      rAEPE Finset.univ I₀ I₁ uStar A AStar = -50 := by
  intro uStar I₀ I₁ A AStar
  have hpx : ∀ (u : FlowField (Fin 2)) (p : Fin 2),
      pixelEPE u (uStar ()) p = √(u (0, p) ^ 2 + u (1, p) ^ 2) := fun u p ↦ by
    rw [pixelEPE_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [uStar, pixelVec_zero, sub_zero, pixelVec_apply, Real.norm_eq_abs, sq_abs]
  have hepe1 : epe (A (I₀ ()) (I₁ ())) (uStar ()) = 1 := by
    rw [epe_def, Fintype.card_fin, Fin.sum_univ_two, hpx, hpx]
    norm_num [A, flowFieldMk_zero, flowFieldMk_one]
  have hepe2 : epe (AStar (I₀ ()) (I₁ ())) (uStar ()) = 2 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [epe_def, Fintype.card_fin, Fin.sum_univ_two, hpx, hpx]
    simp only [AStar, flowFieldMk_zero, flowFieldMk_one, ↓reduceIte, h10]
    rw [show (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hepe1, hepe2, ?_⟩
  rw [rAEPE_def]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hepe1, hepe2]
  norm_num

end Witnesses

/-! ### Flow-field dimension and general consensus optimization objectives -/

section ConsensusFormulation

/-- The real vector space dimension of `FlowField Ω` over a finite pixel domain `Ω` is
`2 * |Ω|`, matching `u = (u_x, u_y) ∈ ℝ^{2n}` with `n = |Ω|`. -/
theorem finrank_flowField (Ω : Type*) [Fintype Ω] :
    Module.finrank ℝ (FlowField Ω) = 2 * Fintype.card Ω := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin]

/-- Parametric optical-flow objective functional `J(u) = J_d(u) + λ J_r(u)` balancing a data
fidelity term `J_d` against a regularization term `J_r` with weight `λ`. -/
noncomputable def opticalFlowObj {Ω : Type*} (Jd Jr : FlowField Ω → ℝ) (lam : ℝ)
    (u : FlowField Ω) : ℝ :=
  Jd u + lam * Jr u

/-- Definitional unfolding of `opticalFlowObj`. -/
theorem opticalFlowObj_def {Ω : Type*} (Jd Jr : FlowField Ω → ℝ) (lam : ℝ) (u : FlowField Ω) :
    opticalFlowObj Jd Jr lam u = Jd u + lam * Jr u := by rfl

/-- Nonnegativity of `opticalFlowObj` when both terms and the regularization weight `λ` are
nonnegative. -/
theorem opticalFlowObj_nonneg {Ω : Type*} {Jd Jr : FlowField Ω → ℝ} {lam : ℝ}
    (hJd : ∀ u, 0 ≤ Jd u) (hJr : ∀ u, 0 ≤ Jr u) (hlam : 0 ≤ lam) (u : FlowField Ω) :
    0 ≤ opticalFlowObj Jd Jr lam u :=
  add_nonneg (hJd u) (mul_nonneg hlam (hJr u))

/-- Consensus PIV refinement objective `∑_{i=1}^N f_i(u) + g(u)` combining `N` algorithm-specific
data terms `f_i` with a global prior penalty `g`. -/
noncomputable def generalConsensusObj {N : ℕ} {Ω : Type*} (f : Fin N → FlowField Ω → ℝ)
    (g : FlowField Ω → ℝ) (u : FlowField Ω) : ℝ :=
  (∑ i : Fin N, f i u) + g u

/-- Definitional unfolding of `generalConsensusObj`. -/
theorem generalConsensusObj_def {N : ℕ} {Ω : Type*} (f : Fin N → FlowField Ω → ℝ)
    (g : FlowField Ω → ℝ) (u : FlowField Ω) :
    generalConsensusObj f g u = (∑ i : Fin N, f i u) + g u := by rfl

/-- Nonnegativity of `generalConsensusObj` when each local objective `f_i` and the global prior
objective `g` are nonnegative. -/
theorem generalConsensusObj_nonneg {N : ℕ} {Ω : Type*} {f : Fin N → FlowField Ω → ℝ}
    {g : FlowField Ω → ℝ} (hf : ∀ i u, 0 ≤ f i u) (hg : ∀ u, 0 ≤ g u) (u : FlowField Ω) :
    0 ≤ generalConsensusObj f g u :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ hf i u) (hg u)

/-- Equivalence between unconstrained minimization of `generalConsensusObj f g` over `FlowField Ω`
and constrained minimization of `∑ i, f_i(u_i) + g(z)` subject to the consensus constraints
`u_i - z = 0` for all `i : Fin N`. -/
theorem isMinOn_generalConsensusObj_iff {N : ℕ} {Ω : Type*} (f : Fin N → FlowField Ω → ℝ)
    (g : FlowField Ω → ℝ) (z : FlowField Ω) :
    IsMinOn (generalConsensusObj f g) Set.univ z ↔
      IsMinOn (fun p : (Fin N → FlowField Ω) × FlowField Ω ↦ (∑ i : Fin N, f i (p.1 i)) + g p.2)
        {p | ∀ i : Fin N, p.1 i - p.2 = 0} (fun _ ↦ z, z) := by
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq,
    generalConsensusObj_def]
  constructor
  · intro hz p hp
    have hp_eq : ∀ i : Fin N, p.1 i = p.2 := fun i ↦ sub_eq_zero.mp (hp i)
    calc
      (∑ i : Fin N, f i z) + g z ≤ (∑ i : Fin N, f i p.2) + g p.2 := hz p.2
      _ = (∑ i : Fin N, f i (p.1 i)) + g p.2 := by simp only [hp_eq]
  · intro hp u
    exact hp (fun _ ↦ u, u) (fun _ ↦ sub_self u)

end ConsensusFormulation

end Papers.arxiv_2512_11695

