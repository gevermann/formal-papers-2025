module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, S. M.
   Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
   strain-limiting material", arXiv:2508.07175, https://arxiv.org/abs/2508.07175. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dambaru Bhatta, Saugata Ghosh, and
S. M. Mallikarjunaiah, "Computational investigation of crack-tip fields in a compressed nonlinear
strain-limiting material", arXiv:2508.07175 (v1), https://arxiv.org/abs/2508.07175. Original paper
copyright (c) 2025 the author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2508_07175/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Benchmark Edge-Cracked Plate Domain and Francfort–Marigo Fracture Energy

Planar geometric, topological, boundary-value, and variational fracture-energy formalization on
`EuclideanSpace ℝ (Fin 2)` for the compressed edge-cracked plate benchmark and the quasistatic
Francfort–Marigo fracture functional of Bhatta, Ghosh, and Mallikarjunaiah (`arXiv:2508.07175v1`).

## Main declarations

- `Papers.arxiv_2508_07175.pt2`, `Papers.arxiv_2508_07175.pt2Equiv`,
  `Papers.arxiv_2508_07175.measurePreserving_pt2Equiv`: planar coordinate constructor on
  `EuclideanSpace ℝ (Fin 2)` and volume-preserving linear isometry from `WithLp 2 (ℝ × ℝ)`.
- `Papers.arxiv_2508_07175.closedUnitPlate`, `Papers.arxiv_2508_07175.openUnitPlate`,
  `Papers.arxiv_2508_07175.horizCrackSeg`, `Papers.arxiv_2508_07175.benchmarkCrack`,
  `Papers.arxiv_2508_07175.benchmarkCrackTip`, `Papers.arxiv_2508_07175.crackedPlateDomain`:
  closed and open unit plates, horizontal crack segments, benchmark edge crack
  `[1 / 2, 1] × {1 / 2}`, crack tip `(1 / 2, 1 / 2)`, and open cracked plate domain.
- `Papers.arxiv_2508_07175.isBounded_crackedPlateDomain`,
  `Papers.arxiv_2508_07175.isPathConnected_crackedPlateDomain`,
  `Papers.arxiv_2508_07175.isConnected_crackedPlateDomain`,
  `Papers.arxiv_2508_07175.volume_horizCrackSeg`,
  `Papers.arxiv_2508_07175.volume_crackedPlateDomain`,
  `Papers.arxiv_2508_07175.closure_crackedPlateDomain`,
  `Papers.arxiv_2508_07175.benchmarkCrack_subset_frontier_crackedPlateDomain`,
  `Papers.arxiv_2508_07175.pt2_mem_frontier_crackedPlateDomain_inter_openUnitPlate`:
  boundedness, path-connectedness, connectedness, zero planar Lebesgue crack measure, unit domain
  area, closure identity, and interior slit-frontier phenomenon.
- `Papers.arxiv_2508_07175.bottomBoundaryΓ1`, `Papers.arxiv_2508_07175.bottomBoundaryΓ1_def`,
  `Papers.arxiv_2508_07175.rightBoundaryΓ2`, `Papers.arxiv_2508_07175.rightBoundaryΓ2_def`,
  `Papers.arxiv_2508_07175.topBoundaryΓ3`, `Papers.arxiv_2508_07175.topBoundaryΓ3_def`,
  `Papers.arxiv_2508_07175.leftBoundaryΓ4`, `Papers.arxiv_2508_07175.leftBoundaryΓ4_def`,
  `Papers.arxiv_2508_07175.crackBoundaryΓc`, `Papers.arxiv_2508_07175.crackBoundaryΓc_def`,
  `Papers.arxiv_2508_07175.frontier_crackedPlateDomain`,
  `Papers.arxiv_2508_07175.disjoint_bottomBoundaryΓ1_topBoundaryΓ3`,
  `Papers.arxiv_2508_07175.disjoint_leftBoundaryΓ4_rightBoundaryΓ2`: five boundary indicators and
  exact frontier decomposition of the cracked plate domain.
- `Papers.arxiv_2508_07175.SatisfiesCompressiveRollerBC`,
  `Papers.arxiv_2508_07175.uniformCompressionDisp`,
  `Papers.arxiv_2508_07175.crackSlidingDisp`: compressive roller Dirichlet boundary condition,
  smooth uniform compression family with horizontal roller freedom and linear load scaling, and
  explicit `C²`-on-`crackedPlateDomain` displacement witness exhibiting tangential crack-face
  sliding across `(3 / 4, 1 / 2)`.
- `Papers.arxiv_2508_07175.hausdorffMeasure_horizCrackSeg`,
  `Papers.arxiv_2508_07175.hausdorffMeasure_benchmarkCrack`,
  `Papers.arxiv_2508_07175.francfortMarigoEnergyENNReal`,
  `Papers.arxiv_2508_07175.francfortMarigoEnergy`,
  `Papers.arxiv_2508_07175.ofReal_francfortMarigoEnergy`,
  `Papers.arxiv_2508_07175.volume_eq_zero_of_hausdorffMeasure_one_ne_top`,
  `Papers.arxiv_2508_07175.setIntegral_diff_eq_of_hausdorffMeasure_one_ne_top`,
  `Papers.arxiv_2508_07175.francfortMarigoEnergy_lt_of_crack_growth`,
  `Papers.arxiv_2508_07175.francfortMarigoEnergy_openUnitPlate_benchmarkCrack_const`:
  exact one-dimensional Hausdorff length of horizontal cracks and Francfort–Marigo total energy
  properties.

## Source correspondence

- `compression_draft.tex`, Section 5.1 (`Setup of domain and
  boundary conditions`, lines 459–484): `closedUnitPlate`, `openUnitPlate`,
  `horizCrackSeg`, `benchmarkCrack`, `benchmarkCrackTip`, `crackedPlateDomain`,
  `bottomBoundaryΓ1`, `rightBoundaryΓ2`, `topBoundaryΓ3`, `leftBoundaryΓ4`, `crackBoundaryΓc`,
  `frontier_crackedPlateDomain`, and `SatisfiesCompressiveRollerBC`.
- `compression_draft.tex`, Section 5.2 (`Isotropic solid under
  compressive load`, lines 485–486 and 558–583): `uniformCompressionDisp`,
  `uniformCompressionDisp_mul_load`, `uniformCompressionDisp_bottom_roller_freedom`,
  `crackSlidingDisp`, `contDiffOn_crackSlidingDisp`, `tendsto_crackSlidingDisp_upper_face`,
  `tendsto_crackSlidingDisp_lower_face`, and `satisfiesCompressiveRollerBC_add_crackSlidingDisp`.
- `compression_draft.tex`, Section 6 (`\label{sec:conclusion}`,
  item 4, lines 699–705): `hausdorffMeasure_horizCrackSeg`,
  `hausdorffMeasure_benchmarkCrack`, `francfortMarigoEnergyENNReal`, `francfortMarigoEnergy`,
  `francfortMarigoEnergy_empty`, `francfortMarigoEnergy_nonneg`, `ofReal_francfortMarigoEnergy`,
  `volume_eq_zero_of_hausdorffMeasure_one_ne_top`,
  `setIntegral_diff_eq_of_hausdorffMeasure_one_ne_top`,
  `francfortMarigoEnergy_lt_of_crack_growth`, and
  `francfortMarigoEnergy_openUnitPlate_benchmarkCrack_const`.

## Formalization Notes

Formalization notes on `arXiv:2508.07175v1`:
- In Section 5.1 (line 465), the prose refers to a horizontal crack "extending from the left edge"
  while specifying the explicit coordinates $y = 0.5$, $0.5 \le x \le 1$, which meet the right
  boundary $x = 1$. Below, `horizCrackSeg` formalizes arbitrary horizontal crack segments
  $[a, b] \times \{y_0\}$ and `benchmarkCrack` follows the explicit coordinate specification
  $[1 / 2, 1] \times \{1 / 2\}$.
- In Section 6, item 4 (`\label{eq:tenergy}`, lines 701–703), the crack set is written
  interchangeably as $\Gamma_c$ and $\Lambda_c$ within the energy display and accompanying text;
  `francfortMarigoEnergyENNReal` and `francfortMarigoEnergy` take a single crack-set argument `Γc`.
-/

public section

namespace Papers.arxiv_2508_07175

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convex ENNReal MeasureTheory NNReal Topology

/-! ### Planar coordinate constructor and volume-preserving linear isometry -/

/-- Planar point `(x, y)` in the canonical Euclidean space `EuclideanSpace ℝ (Fin 2)`. -/
def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
theorem pt2_def (x y : ℝ) : pt2 x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp, grind =] theorem pt2_zero_apply (x y : ℝ) : pt2 x y 0 = x := by rfl
@[simp, grind =] theorem pt2_one_apply (x y : ℝ) : pt2 x y 1 = y := by rfl
@[simp] theorem pt2_zero_zero : pt2 0 0 = 0 := by ext i; fin_cases i <;> rfl
@[simp] theorem pt2_eta (p : EuclideanSpace ℝ (Fin 2)) : pt2 (p 0) (p 1) = p := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem pt2_inj {x₁ y₁ x₂ y₂ : ℝ} :
    pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h⟩,
    fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ rfl⟩

/-- Coordinatewise addition for `pt2`. -/
theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) : pt2 (x₁ + x₂) (y₁ + y₂) = pt2 x₁ y₁ + pt2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise subtraction for `pt2`. -/
theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) : pt2 (x₁ - x₂) (y₁ - y₂) = pt2 x₁ y₁ - pt2 x₂ y₂ := by
  ext i; fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication for `pt2`. -/
theorem pt2_smul (c x y : ℝ) : pt2 (c * x) (c * y) = c • pt2 x y := by
  ext i; fin_cases i <;> rfl

/-- Expansion of `pt2 x y` along the standard orthonormal basis of `EuclideanSpace ℝ (Fin 2)`. -/
theorem pt2_eq_smul_single (x y : ℝ) :
    pt2 x y = x • EuclideanSpace.single 0 (1 : ℝ) + y • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

/-- Squared Euclidean norm of `pt2 x y`. -/
theorem norm_sq_pt2 (x y : ℝ) : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Squared Euclidean distance between two planar points constructed by `pt2`. -/
theorem dist_sq_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, ← pt2_sub, norm_sq_pt2]

/-- Embedding the horizontal line `t ↦ pt2 t y₀` at fixed ordinate `y₀` is an isometry. -/
theorem isometry_pt2_left (y₀ : ℝ) : Isometry (fun t : ℝ ↦ pt2 t y₀) := by
  refine Isometry.of_dist_eq fun s t ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_sq_pt2, Real.dist_eq, sq_abs]; ring

/-- Smoothness of a planar map assembled via `pt2` from smooth coordinate functions. -/
theorem contDiff_pt2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ pt2 (f x) (g x)) := by
  have heq : (fun x ↦ pt2 (f x) (g x)) =
      fun x ↦ f x • EuclideanSpace.single 0 (1 : ℝ) + g x • EuclideanSpace.single 1 (1 : ℝ) := by
    ext x i; rw [pt2_eq_smul_single]
  exact heq ▸ (hf.smul contDiff_const).add (hg.smul contDiff_const)

/-- Linear isometric equivalence between `WithLp 2 (ℝ × ℝ)` and `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2Equiv : WithLp 2 (ℝ × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := pt2 q.fst q.snd
  map_add' q₁ q₂ := by cases q₁; cases q₂; exact pt2_add _ _ _ _
  map_smul' c q := by cases q; exact pt2_smul _ _ _
  invFun p := WithLp.toLp 2 (p 0, p 1)
  left_inv q := by cases q; rfl
  right_inv p := pt2_eta p
  norm_map' q := by
    cases q with | toLp xy =>
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖pt2 xy.1 xy.2‖ ^ 2 = ‖WithLp.toLp 2 xy‖ ^ 2
    rw [norm_sq_pt2, WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
@[simp, grind =] theorem pt2Equiv_apply (q : WithLp 2 (ℝ × ℝ)) : pt2Equiv q = pt2 q.fst q.snd := by
  rfl
/-- Evaluates `pt2Equiv` on an explicit `WithLp.toLp 2` pair. -/
@[grind =] theorem pt2Equiv_apply_toLp (x y : ℝ) :
    pt2Equiv (WithLp.toLp 2 (x, y)) = pt2 x y := by rfl
@[simp, grind =] theorem pt2Equiv_symm_apply (p : EuclideanSpace ℝ (Fin 2)) :
    pt2Equiv.symm p = WithLp.toLp 2 (p 0, p 1) := by rfl

/-- The canonical linear isometry `pt2Equiv` preserves two-dimensional Lebesgue volume. -/
theorem measurePreserving_pt2Equiv : MeasurePreserving pt2Equiv volume volume :=
  pt2Equiv.measurePreserving

private noncomputable def planeHomeomorphProd : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
  pt2Equiv.symm.toHomeomorph.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toHomeomorph

private lemma planeHomeomorphProd_preimage_prod (s t : Set ℝ) :
    planeHomeomorphProd ⁻¹' (s ×ˢ t) = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s ∧ p 1 ∈ t} := by
  ext p; simp [planeHomeomorphProd]

private lemma volume_prod_rect (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s ∧ p 1 ∈ t} = volume s * volume t := by
  have hmp : MeasurePreserving (fun q : ℝ × ℝ ↦ pt2 q.1 q.2) volume volume :=
    measurePreserving_pt2Equiv.comp (WithLp.volume_preserving_toLp ℝ ℝ)
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s ∧ p 1 ∈ t} :=
    (hs.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable).inter
      (ht.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable)
  have hpre : (fun q : ℝ × ℝ ↦ pt2 q.1 q.2) ⁻¹'
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ s ∧ p 1 ∈ t} = s ×ˢ t := by ext ⟨x, y⟩; simp
  rw [← hmp.measure_preimage hS.nullMeasurableSet, hpre, Measure.volume_eq_prod, Measure.prod_prod]

/-! ### Rectangular plate, horizontal crack segments, and cracked plate domain -/

/-- The closed unit square plate `[0, 1] × [0, 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def closedUnitPlate : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1}
theorem closedUnitPlate_def :
    closedUnitPlate = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} := by
  rfl
@[simp, grind =] theorem mem_closedUnitPlate_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ closedUnitPlate ↔ p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1 := by rfl

/-- The closed unit square plate is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_closedUnitPlate : IsClosed closedUnitPlate :=
  (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- The closed unit square plate is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_closedUnitPlate : Bornology.IsBounded closedUnitPlate := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2, fun p ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ mem_closedBall_zero_iff.mpr ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← pt2_eta p, norm_sq_pt2]; nlinarith

/-- The closed unit square plate has unit planar Lebesgue measure. -/
@[simp] theorem volume_closedUnitPlate : volume closedUnitPlate = 1 := by
  rw [closedUnitPlate_def, volume_prod_rect _ _ measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc]; norm_num

/-- The open uncracked unit square interior `(0, 1) × (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def openUnitPlate : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1}
theorem openUnitPlate_def :
    openUnitPlate = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1} := by
  rfl
@[simp, grind =] theorem mem_openUnitPlate_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ openUnitPlate ↔ p 0 ∈ Set.Ioo 0 1 ∧ p 1 ∈ Set.Ioo 0 1 := by rfl

/-- The uncracked plate interior `openUnitPlate` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_openUnitPlate : IsOpen openUnitPlate :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- The open unit plate is contained in the closed unit plate. -/
theorem openUnitPlate_subset_closedUnitPlate : openUnitPlate ⊆ closedUnitPlate :=
  fun _ ⟨hx, hy⟩ ↦ ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy⟩

/-- The open unit plate has unit planar Lebesgue measure. -/
@[simp] theorem volume_openUnitPlate : volume openUnitPlate = 1 := by
  rw [openUnitPlate_def, volume_prod_rect _ _ measurableSet_Ioo measurableSet_Ioo,
    Real.volume_Ioo]; norm_num

/-- The topological closure of `openUnitPlate` is `closedUnitPlate`. -/
@[simp] theorem closure_openUnitPlate : closure openUnitPlate = closedUnitPlate := by
  rw [openUnitPlate_def, closedUnitPlate_def, ← planeHomeomorphProd_preimage_prod,
    ← planeHomeomorphProd_preimage_prod, ← planeHomeomorphProd.preimage_closure,
    closure_prod_eq, closure_Ioo zero_ne_one]

/-- The topological interior of `closedUnitPlate` is `openUnitPlate`. -/
@[simp] theorem interior_closedUnitPlate : interior closedUnitPlate = openUnitPlate := by
  rw [closedUnitPlate_def, openUnitPlate_def, ← planeHomeomorphProd_preimage_prod,
    ← planeHomeomorphProd_preimage_prod, ← planeHomeomorphProd.preimage_interior,
    interior_prod_eq, interior_Icc]

/-- Horizontal line-segment crack `[a, b] × {y₀}` in `EuclideanSpace ℝ (Fin 2)`. -/
def horizCrackSeg (a b y₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc a b ∧ p 1 = y₀}
theorem horizCrackSeg_def (a b y₀ : ℝ) :
    horizCrackSeg a b y₀ = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a b ∧ p 1 = y₀} := by rfl
@[simp, grind =] theorem mem_horizCrackSeg_iff {a b y₀ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizCrackSeg a b y₀ ↔ p 0 ∈ Set.Icc a b ∧ p 1 = y₀ := by rfl

/-- Parameterized image representation of `horizCrackSeg a b y₀`. -/
theorem horizCrackSeg_eq_image (a b y₀ : ℝ) :
    horizCrackSeg a b y₀ = (fun t : ℝ ↦ pt2 t y₀) '' Set.Icc a b := by
  ext p
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨p 0, hx, ?_⟩, fun ⟨t, ht, hp⟩ ↦ hp ▸ ⟨ht, rfl⟩⟩
  dsimp only; rw [← hy, pt2_eta]

/-- Every horizontal crack segment is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_horizCrackSeg (a b y₀ : ℝ) : IsClosed (horizCrackSeg a b y₀) :=
  (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isClosed_singleton.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- Every horizontal crack segment has empty planar interior. -/
@[simp] theorem interior_horizCrackSeg (a b y₀ : ℝ) : interior (horizCrackSeg a b y₀) = ∅ := by
  have heq : horizCrackSeg a b y₀ = planeHomeomorphProd ⁻¹' (Set.Icc a b ×ˢ ({y₀} : Set ℝ)) := by
    rw [planeHomeomorphProd_preimage_prod]; ext p; simp
  rw [heq, ← planeHomeomorphProd.preimage_interior, interior_prod_eq, interior_singleton,
    prod_empty, preimage_empty]

/-- Every horizontal crack segment has zero two-dimensional Lebesgue measure. -/
@[simp] theorem volume_horizCrackSeg (a b y₀ : ℝ) : volume (horizCrackSeg a b y₀) = 0 := by
  have heq : horizCrackSeg a b y₀ =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a b ∧ p 1 ∈ ({y₀} : Set ℝ)} := by ext p; simp
  rw [heq, volume_prod_rect _ _ measurableSet_Icc (measurableSet_singleton y₀),
    Real.volume_singleton, mul_zero]

/-- The benchmark horizontal edge crack `[1 / 2, 1] × {1 / 2}` in the unit square plate. -/
noncomputable def benchmarkCrack : Set (EuclideanSpace ℝ (Fin 2)) :=
  horizCrackSeg (1 / 2) 1 (1 / 2)
theorem benchmarkCrack_def : benchmarkCrack = horizCrackSeg (1 / 2) 1 (1 / 2) := by rfl
@[simp, grind =] theorem mem_benchmarkCrack_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ benchmarkCrack ↔ p 0 ∈ Set.Icc (1 / 2) 1 ∧ p 1 = 1 / 2 := by rfl

/-- The benchmark crack is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_benchmarkCrack : IsClosed benchmarkCrack :=
  isClosed_horizCrackSeg (1 / 2) 1 (1 / 2)

/-- The benchmark crack is contained in `closedUnitPlate`. -/
theorem benchmarkCrack_subset_closedUnitPlate : benchmarkCrack ⊆ closedUnitPlate := by
  rintro p ⟨⟨hx0, hx1⟩, hy⟩; exact ⟨⟨by linarith, hx1⟩, ⟨by linarith, by linarith⟩⟩

/-- The benchmark crack has zero planar Lebesgue measure. -/
@[simp] theorem volume_benchmarkCrack : volume benchmarkCrack = 0 :=
  volume_horizCrackSeg (1 / 2) 1 (1 / 2)

/-- The benchmark crack tip `(1 / 2, 1 / 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def benchmarkCrackTip : EuclideanSpace ℝ (Fin 2) := pt2 (1 / 2) (1 / 2)
theorem benchmarkCrackTip_def : benchmarkCrackTip = pt2 (1 / 2) (1 / 2) := by rfl
@[simp] theorem benchmarkCrackTip_zero : benchmarkCrackTip 0 = 1 / 2 := by rfl
@[simp] theorem benchmarkCrackTip_one : benchmarkCrackTip 1 = 1 / 2 := by rfl

/-- The crack tip `(1 / 2, 1 / 2)` belongs to `benchmarkCrack`. -/
theorem benchmarkCrackTip_mem_benchmarkCrack : benchmarkCrackTip ∈ benchmarkCrack := by
  rw [benchmarkCrackTip_def, mem_benchmarkCrack_iff]; norm_num

/-- The crack tip `(1 / 2, 1 / 2)` lies inside `openUnitPlate`. -/
theorem benchmarkCrackTip_mem_openUnitPlate : benchmarkCrackTip ∈ openUnitPlate := by
  rw [benchmarkCrackTip_def, mem_openUnitPlate_iff]; norm_num

/-- The open cracked plate domain `(0, 1)² \ ([1 / 2, 1] × {1 / 2})` as a bundled open set in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def crackedPlateDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨openUnitPlate \ benchmarkCrack, isOpen_openUnitPlate.sdiff isClosed_benchmarkCrack⟩

theorem crackedPlateDomain_def :
    crackedPlateDomain =
      ⟨openUnitPlate \ benchmarkCrack, isOpen_openUnitPlate.sdiff isClosed_benchmarkCrack⟩ := by
  rfl
@[simp] theorem coe_crackedPlateDomain :
    (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) = openUnitPlate \ benchmarkCrack := by
  rfl
@[simp, grind =] theorem mem_crackedPlateDomain_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ crackedPlateDomain ↔ p ∈ openUnitPlate ∧ p ∉ benchmarkCrack := by rfl

/-- The interior point `(1 / 4, 1 / 2)` left of the crack tip belongs to `crackedPlateDomain`. -/
theorem pt2_quarter_half_mem_crackedPlateDomain : pt2 (1 / 4) (1 / 2) ∈ crackedPlateDomain := by
  simp only [mem_crackedPlateDomain_iff, mem_openUnitPlate_iff, mem_benchmarkCrack_iff,
    pt2_zero_apply, pt2_one_apply, mem_Ioo, mem_Icc]; norm_num

/-- The crack tip `(1 / 2, 1 / 2)` is excluded from `crackedPlateDomain`. -/
theorem benchmarkCrackTip_notMem_crackedPlateDomain :
    benchmarkCrackTip ∉ crackedPlateDomain :=
  fun h ↦ h.2 benchmarkCrackTip_mem_benchmarkCrack

/-- Inhabitation of `crackedPlateDomain` witnessed by `(1 / 4, 1 / 2)`. -/
instance instNonemptyCrackedPlateDomain : Nonempty crackedPlateDomain :=
  ⟨⟨pt2 (1 / 4) (1 / 2), pt2_quarter_half_mem_crackedPlateDomain⟩⟩

/-- The open cracked plate domain is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_crackedPlateDomain :
    Bornology.IsBounded (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBounded_closedUnitPlate.subset (Set.sdiff_subset.trans openUnitPlate_subset_closedUnitPlate)

/-- The open cracked plate domain `(0, 1)² \ ([1 / 2, 1] × {1 / 2})` is path-connected: every
point `(x, y)` in the domain connects to `(1 / 4, y)` horizontally and then to `(1 / 4, 1 / 2)`
vertically inside the uncracked left half-plate. -/
theorem isPathConnected_crackedPlateDomain :
    IsPathConnected (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨pt2 (1 / 4) (1 / 2), pt2_quarter_half_mem_crackedPlateDomain, fun p hp ↦ ?_⟩
  rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hp_not_crack⟩
  let q : EuclideanSpace ℝ (Fin 2) := pt2 (1 / 4) (p 1)
  have hseg1 : [pt2 (1 / 4) (1 / 2) -[ℝ] q] ⊆
      (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [q, SetLike.mem_coe, mem_crackedPlateDomain_iff, mem_openUnitPlate_iff,
      mem_benchmarkCrack_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_zero_apply,
      pt2_one_apply, mem_Ioo, mem_Icc]
    exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, fun ⟨hge, _⟩ ↦ by linarith⟩
  have hseg2 : [q -[ℝ] p] ⊆ (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    simp only [q, SetLike.mem_coe, mem_crackedPlateDomain_iff, mem_openUnitPlate_iff,
      mem_benchmarkCrack_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_zero_apply,
      pt2_one_apply, mem_Ioo, mem_Icc]
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, fun ⟨hge, hy_eq⟩ ↦ ?_⟩
    have hpx_lt : p 0 < 1 / 2 := by
      by_contra hge_p; push Not at hge_p
      exact hp_not_crack ⟨⟨hge_p, hx1.le⟩, by nlinarith⟩
    nlinarith
  exact (JoinedIn.of_segment_subset hseg1).trans (JoinedIn.of_segment_subset hseg2)

/-- The open cracked plate domain is connected. -/
theorem isConnected_crackedPlateDomain :
    IsConnected (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  isPathConnected_crackedPlateDomain.isConnected

/-- Removing the zero-measure crack slit preserves the unit planar Lebesgue area of the plate. -/
theorem volume_crackedPlateDomain :
    volume (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  rw [coe_crackedPlateDomain, measure_sdiff_null volume_benchmarkCrack, volume_openUnitPlate]

/-- The closure of `crackedPlateDomain` is `closedUnitPlate`. -/
theorem closure_crackedPlateDomain :
    closure (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) = closedUnitPlate := by
  refine Subset.antisymm
    (closure_minimal (Set.sdiff_subset.trans openUnitPlate_subset_closedUnitPlate)
      isClosed_closedUnitPlate) ?_
  rw [← closure_openUnitPlate]
  refine closure_minimal (fun p hp ↦ ?_) isClosed_closure
  by_cases hcrack : p ∈ benchmarkCrack
  · rcases hp with ⟨hx, ⟨hy0, hy1⟩⟩
    have hpy : p 1 = 1 / 2 := hcrack.2
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ pt2 (p 0) (1 / 2 + t)
    have hcont : Continuous γ :=
      (contDiff_pt2 (n := ⊤) contDiff_const (contDiff_const.add contDiff_id)).continuous
    have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have h0 : γ 0 = p := by simp [γ, ← hpy]
      exact h0 ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ⟨ht0, ht1⟩
    simp only [γ, SetLike.mem_coe, mem_crackedPlateDomain_iff, mem_openUnitPlate_iff,
      mem_benchmarkCrack_iff, pt2_zero_apply, pt2_one_apply, mem_Ioo]
    exact ⟨⟨hx, ⟨by linarith, by linarith⟩⟩, fun ⟨_, hyeq⟩ ↦ by linarith⟩
  · exact subset_closure ⟨hp, hcrack⟩

/-- The interior of the closure of `crackedPlateDomain` is `openUnitPlate`, strictly larger than
`crackedPlateDomain` itself because the slit `benchmarkCrack` has empty interior. -/
theorem interior_closure_crackedPlateDomain :
    interior (closure (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2)))) = openUnitPlate := by
  rw [closure_crackedPlateDomain, interior_closedUnitPlate]

/-- Every point of `benchmarkCrack` lies on the topological frontier of `crackedPlateDomain`. -/
theorem benchmarkCrack_subset_frontier_crackedPlateDomain :
    benchmarkCrack ⊆ frontier (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro p hp
  rw [frontier, Set.mem_sdiff, closure_crackedPlateDomain, crackedPlateDomain.isOpen.interior_eq]
  exact ⟨benchmarkCrack_subset_closedUnitPlate hp, fun ⟨_, hnot⟩ ↦ hnot hp⟩

/-- Every interior crack-face point `(x, 1 / 2)` with `1 / 2 < x < 1` simultaneously belongs to
`frontier crackedPlateDomain` and to `openUnitPlate = interior (closure crackedPlateDomain)`,
exhibiting the two-sided slit geometry that distinguishes `crackedPlateDomain` from a manifold with
boundary. -/
theorem pt2_mem_frontier_crackedPlateDomain_inter_openUnitPlate {x : ℝ}
    (hx : x ∈ Set.Ioo (1 / 2) 1) :
    pt2 x (1 / 2) ∈
      frontier (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) ∩ openUnitPlate := by
  rcases hx with ⟨hx0, hx1⟩
  refine ⟨benchmarkCrack_subset_frontier_crackedPlateDomain ⟨⟨hx0.le, hx1.le⟩, rfl⟩, ?_⟩
  simp only [mem_openUnitPlate_iff, pt2_zero_apply, pt2_one_apply, mem_Ioo]
  exact ⟨⟨by linarith, hx1⟩, ⟨by norm_num, by norm_num⟩⟩

/-! ### Five boundary parts and exact frontier decomposition -/

/-- Bottom roller boundary `Γ₁ = [0, 1] × {0}`. -/
def bottomBoundaryΓ1 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 = 0}
theorem bottomBoundaryΓ1_def :
    bottomBoundaryΓ1 = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 = 0} := by rfl
@[simp, grind =] theorem mem_bottomBoundaryΓ1_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ bottomBoundaryΓ1 ↔ p 0 ∈ Set.Icc 0 1 ∧ p 1 = 0 := by rfl

/-- Right traction-free boundary `Γ₂ = {1} × [0, 1]`. -/
def rightBoundaryΓ2 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 1 ∧ p 1 ∈ Set.Icc 0 1}
theorem rightBoundaryΓ2_def :
    rightBoundaryΓ2 = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 1 ∧ p 1 ∈ Set.Icc 0 1} := by rfl
@[simp, grind =] theorem mem_rightBoundaryΓ2_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rightBoundaryΓ2 ↔ p 0 = 1 ∧ p 1 ∈ Set.Icc 0 1 := by rfl

/-- Top compressive-load boundary `Γ₃ = [0, 1] × {1}`. -/
def topBoundaryΓ3 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 = 1}
theorem topBoundaryΓ3_def :
    topBoundaryΓ3 = {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc 0 1 ∧ p 1 = 1} := by rfl
@[simp, grind =] theorem mem_topBoundaryΓ3_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ topBoundaryΓ3 ↔ p 0 ∈ Set.Icc 0 1 ∧ p 1 = 1 := by rfl

/-- Left traction-free boundary `Γ₄ = {0} × [0, 1]`. -/
def leftBoundaryΓ4 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0 ∧ p 1 ∈ Set.Icc 0 1}
theorem leftBoundaryΓ4_def :
    leftBoundaryΓ4 = {p : EuclideanSpace ℝ (Fin 2) | p 0 = 0 ∧ p 1 ∈ Set.Icc 0 1} := by rfl
@[simp, grind =] theorem mem_leftBoundaryΓ4_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ leftBoundaryΓ4 ↔ p 0 = 0 ∧ p 1 ∈ Set.Icc 0 1 := by rfl

/-- Traction-free crack boundary `Γ_c = benchmarkCrack = [1 / 2, 1] × {1 / 2}`. -/
noncomputable def crackBoundaryΓc : Set (EuclideanSpace ℝ (Fin 2)) := benchmarkCrack
theorem crackBoundaryΓc_def : crackBoundaryΓc = benchmarkCrack := by rfl
@[simp, grind =] theorem mem_crackBoundaryΓc_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ crackBoundaryΓc ↔ p ∈ benchmarkCrack := by rfl

/-- The bottom roller boundary `Γ₁` and top compressed boundary `Γ₃` are disjoint. -/
theorem disjoint_bottomBoundaryΓ1_topBoundaryΓ3 : Disjoint bottomBoundaryΓ1 topBoundaryΓ3 := by
  rw [Set.disjoint_left]; rintro p ⟨-, hy0⟩ ⟨-, hy1⟩; linarith

/-- The left boundary `Γ₄` and right boundary `Γ₂` are disjoint. -/
theorem disjoint_leftBoundaryΓ4_rightBoundaryΓ2 : Disjoint leftBoundaryΓ4 rightBoundaryΓ2 := by
  rw [Set.disjoint_left]; rintro p ⟨hx0, -⟩ ⟨hx1, -⟩; linarith

/-- Exact decomposition of the topological frontier of `crackedPlateDomain` into the four outer
edges `Γ₁, Γ₂, Γ₃, Γ₄` together with the crack slit `Γ_c`. -/
theorem frontier_crackedPlateDomain :
    frontier (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      bottomBoundaryΓ1 ∪ rightBoundaryΓ2 ∪ topBoundaryΓ3 ∪ leftBoundaryΓ4 ∪ crackBoundaryΓc := by
  ext p
  rw [frontier, Set.mem_sdiff, closure_crackedPlateDomain, crackedPlateDomain.isOpen.interior_eq,
    coe_crackedPlateDomain]
  simp only [mem_closedUnitPlate_iff, Set.mem_sdiff, mem_openUnitPlate_iff, mem_union,
    mem_bottomBoundaryΓ1_iff, mem_rightBoundaryΓ2_iff, mem_topBoundaryΓ3_iff,
    mem_leftBoundaryΓ4_iff, mem_crackBoundaryΓc_iff, mem_Icc, mem_Ioo]
  constructor
  · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hnot⟩
    by_cases hcrack : p ∈ benchmarkCrack
    · exact Or.inr hcrack
    · have hout : ¬ ((0 < p 0 ∧ p 0 < 1) ∧ 0 < p 1 ∧ p 1 < 1) := fun hopen ↦ hnot ⟨hopen, hcrack⟩
      rcases eq_or_lt_of_le hy0 with hy_eq0 | hy_gt0
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨hx0, hx1⟩, hy_eq0.symm⟩)))
      · rcases eq_or_lt_of_le hx1 with hx_eq1 | hx_lt1
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hx_eq1, ⟨hy0, hy1⟩⟩)))
        · rcases eq_or_lt_of_le hy1 with hy_eq1 | hy_lt1
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hx0, hx1⟩, hy_eq1⟩))
          · rcases eq_or_lt_of_le hx0 with hx_eq0 | hx_gt0
            · exact Or.inl (Or.inr ⟨hx_eq0.symm, ⟨hy0, hy1⟩⟩)
            · exact (hout ⟨⟨hx_gt0, hx_lt1⟩, hy_gt0, hy_lt1⟩).elim
  · rintro ((((⟨⟨hx0, hx1⟩, hy0⟩ | ⟨hx1, ⟨hy0, hy1⟩⟩) | ⟨⟨hx0, hx1⟩, hy1⟩) |
        ⟨hx0, ⟨hy0, hy1⟩⟩) | hcrack)
    · exact ⟨⟨⟨hx0, hx1⟩, ⟨by linarith, by linarith⟩⟩, fun ⟨⟨_, hy_gt0, _⟩, _⟩ ↦ by linarith⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hy0, hy1⟩⟩, fun ⟨⟨⟨_, hx_lt1⟩, _⟩, _⟩ ↦ by linarith⟩
    · exact ⟨⟨⟨hx0, hx1⟩, ⟨by linarith, by linarith⟩⟩, fun ⟨⟨_, _, hy_lt1⟩, _⟩ ↦ by linarith⟩
    · exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hy0, hy1⟩⟩, fun ⟨⟨⟨hx_gt0, _⟩, _⟩, _⟩ ↦ by linarith⟩
    · exact ⟨benchmarkCrack_subset_closedUnitPlate hcrack, fun ⟨_, hnot⟩ ↦ hnot hcrack⟩

/-! ### Compressive roller boundary conditions, uniform compression, and crack-face sliding -/

/-- Essential Dirichlet boundary conditions for the compressive edge-cracked benchmark: vertical
compressive displacement `u₂ = -c` on `Γ₃` and vertical roller constraint `u₂ = 0` on `Γ₁`. -/
def SatisfiesCompressiveRollerBC (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ p ∈ topBoundaryΓ3, u p 1 = -c) ∧ (∀ p ∈ bottomBoundaryΓ1, u p 1 = 0)

theorem satisfiesCompressiveRollerBC_def (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesCompressiveRollerBC c u =
      ((∀ p ∈ topBoundaryΓ3, u p 1 = -c) ∧ (∀ p ∈ bottomBoundaryΓ1, u p 1 = 0)) := by rfl
@[simp, grind =] theorem satisfiesCompressiveRollerBC_iff {c : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} :
    SatisfiesCompressiveRollerBC c u ↔
      (∀ p ∈ topBoundaryΓ3, u p 1 = -c) ∧ (∀ p ∈ bottomBoundaryΓ1, u p 1 = 0) := by rfl

/-- Adding a homogeneous-roller perturbation preserves `SatisfiesCompressiveRollerBC c`. -/
theorem SatisfiesCompressiveRollerBC.add_zero {c : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : SatisfiesCompressiveRollerBC c u) (hv : SatisfiesCompressiveRollerBC 0 v) :
    SatisfiesCompressiveRollerBC c (u + v) :=
  ⟨fun p hp ↦ by simp [Pi.add_apply, hu.1 p hp, hv.1 p hp],
    fun p hp ↦ by simp [Pi.add_apply, hu.2 p hp, hv.2 p hp]⟩

/-- Linear displacement field `(x, y) ↦ (ν c x, -c y)` representing uniform vertical compression of
magnitude `c` with lateral expansion ratio `ν`. -/
def uniformCompressionDisp (c ν : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pt2 (ν * c * p 0) (-c * p 1)

theorem uniformCompressionDisp_def (c ν : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    uniformCompressionDisp c ν p = pt2 (ν * c * p 0) (-c * p 1) := by rfl
@[simp, grind =] theorem uniformCompressionDisp_apply (c ν : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    uniformCompressionDisp c ν p = pt2 (ν * c * p 0) (-c * p 1) := by rfl

/-- Every `uniformCompressionDisp c ν` satisfies `SatisfiesCompressiveRollerBC c`. -/
theorem satisfiesCompressiveRollerBC_uniformCompressionDisp (c ν : ℝ) :
    SatisfiesCompressiveRollerBC c (uniformCompressionDisp c ν) :=
  ⟨fun p hp ↦ by simp [hp.2], fun p hp ↦ by simp [hp.2]⟩

/-- Smoothness (`C^ω`, hence `C^∞`) of `uniformCompressionDisp c ν` on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem contDiff_uniformCompressionDisp (c ν : ℝ) :
    ContDiff ℝ ⊤ (uniformCompressionDisp c ν) :=
  contDiff_pt2 (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- Linear load scaling of `uniformCompressionDisp` with respect to `c`. -/
theorem uniformCompressionDisp_mul_load (k c ν : ℝ) :
    uniformCompressionDisp (k * c) ν = k • uniformCompressionDisp c ν := by
  ext p i; fin_cases i <;> simp <;> ring

/-- Horizontal roller freedom on `Γ₁`: for any `c ≠ 0` and prescribed horizontal shift `u₁ ∈ ℝ` at
`(1, 0) ∈ Γ₁`, setting `ν = u₁ / c` achieves `u (1, 0) 0 = u₁` while satisfying the roller BC. -/
theorem uniformCompressionDisp_bottom_roller_freedom {c : ℝ} (hc : c ≠ 0) (u₁ : ℝ) :
    pt2 1 0 ∈ bottomBoundaryΓ1 ∧
      SatisfiesCompressiveRollerBC c (uniformCompressionDisp c (u₁ / c)) ∧
      uniformCompressionDisp c (u₁ / c) (pt2 1 0) 0 = u₁ :=
  ⟨by simp, satisfiesCompressiveRollerBC_uniformCompressionDisp c (u₁ / c),
    by simp [div_mul_cancel₀ u₁ hc]⟩

private noncomputable def cubicRamp (x : ℝ) : ℝ := if 1 / 2 < x then (x - 1 / 2) ^ 3 else 0
private noncomputable def cubicRampDeriv1 (x : ℝ) : ℝ :=
  if 1 / 2 < x then 3 * (x - 1 / 2) ^ 2 else 0
private noncomputable def cubicRampDeriv2 (x : ℝ) : ℝ := max (6 * (x - 1 / 2)) 0

private lemma hasDerivAt_cubicRamp (x : ℝ) : HasDerivAt cubicRamp (cubicRampDeriv1 x) x := by
  rcases lt_trichotomy (1 / 2) x with hgt | rfl | hlt
  · have hp : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3)
        ((3 : ℝ) * (x - 1 / 2) ^ (3 - 1) * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2 : ℝ))).pow 3
    have hbase : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 3) (3 * (x - 1 / 2) ^ 2) x := by
      convert hp using 1; ring
    have heq : cubicRamp =ᶠ[𝓝 x] fun t : ℝ ↦ (t - 1 / 2) ^ 3 := by
      filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 / 2 < t)
      dsimp only [cubicRamp]; split_ifs with h <;> [rfl; exact (h ht).elim]
    have hval : cubicRampDeriv1 x = 3 * (x - 1 / 2) ^ 2 := by
      dsimp only [cubicRampDeriv1]; split_ifs with h <;> [rfl; exact (h hgt).elim]
    exact hval ▸ hbase.congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto_slope_zero,
      show cubicRampDeriv1 (1 / 2) = 0 by simp [cubicRampDeriv1]]
    have ht0 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using
        ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) ht0
    simp only [cubicRamp, smul_eq_mul]; split_ifs with ht hself
    · exfalso; linarith
    · have htne : t ≠ 0 := by linarith
      rw [show t⁻¹ * ((1 / 2 + t - 1 / 2) ^ 3 - 0) = t ^ 2 by field_simp [htne]; ring,
        Real.norm_of_nonneg (sq_nonneg t)]
    · exfalso; linarith
    · simp [sq_nonneg t]
  · have heq : cubicRamp =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1 / 2)
      dsimp only [cubicRamp]; split_ifs with h <;> [linarith; rfl]
    have hval : cubicRampDeriv1 x = 0 := by
      dsimp only [cubicRampDeriv1]; split_ifs with h <;> [linarith; rfl]
    exact hval ▸ (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

private lemma hasDerivAt_cubicRampDeriv1 (x : ℝ) :
    HasDerivAt cubicRampDeriv1 (cubicRampDeriv2 x) x := by
  rcases lt_trichotomy (1 / 2) x with hgt | rfl | hlt
  · have hp : HasDerivAt (fun t : ℝ ↦ 3 * (t - 1 / 2) ^ 2)
        (3 * ((2 : ℝ) * (x - 1 / 2) ^ (2 - 1) * (1 - 0))) x :=
      (((hasDerivAt_id x).sub (hasDerivAt_const x (1 / 2 : ℝ))).pow 2).const_mul 3
    have hbase : HasDerivAt (fun t : ℝ ↦ 3 * (t - 1 / 2) ^ 2) (6 * (x - 1 / 2)) x := by
      convert hp using 1; ring
    have heq : cubicRampDeriv1 =ᶠ[𝓝 x] fun t : ℝ ↦ 3 * (t - 1 / 2) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 / 2 < t)
      dsimp only [cubicRampDeriv1]; split_ifs with h <;> [rfl; exact (h ht).elim]
    rw [show cubicRampDeriv2 x = 6 * (x - 1 / 2) from max_eq_left (by linarith)]
    exact hbase.congr_of_eventuallyEq heq
  · rw [hasDerivAt_iff_tendsto_slope_zero,
      show cubicRampDeriv2 (1 / 2) = 0 by simp [cubicRampDeriv2]]
    have ht0 : Tendsto (fun t : ℝ ↦ 3 * ‖t‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ 3 * ‖t‖ := continuous_const.mul continuous_norm
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) ht0
    simp only [cubicRampDeriv1, smul_eq_mul]; split_ifs with ht hself
    · exfalso; linarith
    · have htne : t ≠ 0 := by linarith
      rw [show t⁻¹ * (3 * (1 / 2 + t - 1 / 2) ^ 2 - 0) = 3 * t by field_simp [htne]; ring,
        norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3)]
    · exfalso; linarith
    · simp
  · have heq : cubicRampDeriv1 =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1 / 2)
      dsimp only [cubicRampDeriv1]; split_ifs with h <;> [linarith; rfl]
    rw [show cubicRampDeriv2 x = 0 from max_eq_right (by linarith)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq

private lemma contDiff_two_cubicRamp : ContDiff ℝ 2 cubicRamp := by
  have hd1 : Differentiable ℝ cubicRamp := fun x ↦ (hasDerivAt_cubicRamp x).differentiableAt
  have hderiv1 : deriv cubicRamp = cubicRampDeriv1 :=
    funext fun x ↦ (hasDerivAt_cubicRamp x).deriv
  have hd2 : Differentiable ℝ cubicRampDeriv1 :=
    fun x ↦ (hasDerivAt_cubicRampDeriv1 x).differentiableAt
  have hderiv2 : deriv cubicRampDeriv1 = cubicRampDeriv2 :=
    funext fun x ↦ (hasDerivAt_cubicRampDeriv1 x).deriv
  have hc2 : Continuous cubicRampDeriv2 := by
    unfold cubicRampDeriv2
    exact (continuous_const.mul (continuous_id.sub continuous_const)).max continuous_const
  have hc1 : ContDiff ℝ 1 cubicRampDeriv1 := contDiff_one_iff_deriv.mpr ⟨hd2, hderiv2 ▸ hc2⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, hderiv1]
  exact ⟨hd1, by simp, hc1⟩

/-- Explicit displacement field exhibiting tangential (Mode II) crack-face sliding above
`benchmarkCrack`, given by `((x - 1 / 2)³, 0)` for `x > 1 / 2, y > 1 / 2` and `0` elsewhere. -/
noncomputable def crackSlidingDisp (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if 1 / 2 < p 1 ∧ 1 / 2 < p 0 then pt2 ((p 0 - 1 / 2) ^ 3) 0 else 0
theorem crackSlidingDisp_def (p : EuclideanSpace ℝ (Fin 2)) :
    crackSlidingDisp p =
      if 1 / 2 < p 1 ∧ 1 / 2 < p 0 then pt2 ((p 0 - 1 / 2) ^ 3) 0 else 0 := by rfl
@[simp, grind =] theorem crackSlidingDisp_apply (p : EuclideanSpace ℝ (Fin 2)) :
    crackSlidingDisp p =
      if 1 / 2 < p 1 ∧ 1 / 2 < p 0 then pt2 ((p 0 - 1 / 2) ^ 3) 0 else 0 := by rfl

/-- `crackSlidingDisp` vanishes identically on the uncracked left region `x ≤ 1 / 2`. -/
theorem crackSlidingDisp_eq_zero_of_le_half {p : EuclideanSpace ℝ (Fin 2)} (hp : p 0 ≤ 1 / 2) :
    crackSlidingDisp p = 0 := by
  rw [crackSlidingDisp_apply]; split_ifs with h <;> [linarith [h.2]; rfl]

/-- `crackSlidingDisp` has zero vertical component and satisfies `SatisfiesCompressiveRollerBC 0`.
-/
theorem satisfiesCompressiveRollerBC_zero_crackSlidingDisp :
    SatisfiesCompressiveRollerBC 0 crackSlidingDisp := by
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_⟩ <;>
  · simp only [crackSlidingDisp_apply, neg_zero]; split_ifs <;> simp

/-- `crackSlidingDisp` is `C²`-smooth throughout the open cracked domain `crackedPlateDomain`. -/
theorem contDiffOn_crackSlidingDisp :
    ContDiffOn ℝ 2 crackSlidingDisp (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro p hp
  rcases lt_trichotomy (1 / 2) (p 1) with hy_gt | hy_eq | hy_lt
  · have hglob : ContDiff ℝ 2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ pt2 (cubicRamp (q 0)) 0) :=
      contDiff_pt2
        (contDiff_two_cubicRamp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))
        contDiff_const
    have heq : crackSlidingDisp =ᶠ[𝓝 p]
        fun q : EuclideanSpace ℝ (Fin 2) ↦ pt2 (cubicRamp (q 0)) 0 := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | 1 / 2 < q 1} :=
        isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      filter_upwards [hopen.mem_nhds hy_gt] with q (hq : 1 / 2 < q 1)
      rw [crackSlidingDisp_apply]; dsimp only [cubicRamp]
      split_ifs <;> first | rfl | exact pt2_zero_zero.symm | (exfalso; tauto)
    exact (hglob.contDiffAt.congr_of_eventuallyEq heq).contDiffWithinAt
  · rcases hp with ⟨⟨⟨_, hx1⟩, _⟩, hnot_crack⟩
    have hx_lt : p 0 < 1 / 2 := by
      by_contra hge; push Not at hge; exact hnot_crack ⟨⟨hge, hx1.le⟩, hy_eq.symm⟩
    have heq : crackSlidingDisp =ᶠ[𝓝 p] fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : _) := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 0 < 1 / 2} :=
        isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      filter_upwards [hopen.mem_nhds hx_lt] with q (hq : q 0 < 1 / 2)
      exact crackSlidingDisp_eq_zero_of_le_half hq.le
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · have heq : crackSlidingDisp =ᶠ[𝓝 p] fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : _) := by
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin 2) | q 1 < 1 / 2} :=
        isOpen_Iio.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      filter_upwards [hopen.mem_nhds hy_lt] with q (hq : q 1 < 1 / 2)
      rw [crackSlidingDisp_apply]; split_ifs with h <;> [linarith [h.1]; rfl]
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Upper crack-face limit `(1 / 64, 0)` of `crackSlidingDisp` at `(3 / 4, 1 / 2)` as
`y → (1 / 2)⁺`. -/
theorem tendsto_crackSlidingDisp_upper_face :
    Tendsto (fun y : ℝ ↦ crackSlidingDisp (pt2 (3 / 4) y))
      (𝓝[>] (1 / 2 : ℝ)) (𝓝 (pt2 (1 / 64) 0)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 1 / 2 < y)
  rw [crackSlidingDisp_apply, pt2_zero_apply, pt2_one_apply]
  split_ifs with h <;> [ (congr 1; norm_num); exact (h ⟨hy, by norm_num⟩).elim ]

/-- Lower crack-face limit `(0, 0)` of `crackSlidingDisp` at `(3 / 4, 1 / 2)` as `y → (1 / 2)⁻`. -/
theorem tendsto_crackSlidingDisp_lower_face :
    Tendsto (fun y : ℝ ↦ crackSlidingDisp (pt2 (3 / 4) y)) (𝓝[<] (1 / 2 : ℝ)) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1 / 2)
  rw [crackSlidingDisp_apply, pt2_zero_apply, pt2_one_apply]
  split_ifs with h <;> [linarith [h.1]; rfl]

/-- Superposing `uniformCompressionDisp c ν` with `crackSlidingDisp` yields a `C²` displacement
field on `crackedPlateDomain` satisfying `SatisfiesCompressiveRollerBC c` for any load `c`. -/
theorem satisfiesCompressiveRollerBC_add_crackSlidingDisp (c ν : ℝ) :
    SatisfiesCompressiveRollerBC c (uniformCompressionDisp c ν + crackSlidingDisp) ∧
      ContDiffOn ℝ 2 (uniformCompressionDisp c ν + crackSlidingDisp)
        (crackedPlateDomain : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨(satisfiesCompressiveRollerBC_uniformCompressionDisp c ν).add_zero
      satisfiesCompressiveRollerBC_zero_crackSlidingDisp,
    ContDiffOn.add (((contDiff_uniformCompressionDisp c ν).of_le le_top).contDiffOn)
      contDiffOn_crackSlidingDisp⟩

/-! ### One-dimensional Hausdorff measure of crack segments and Francfort–Marigo energy -/

/-- Exact one-dimensional Hausdorff measure of `horizCrackSeg a b y₀`. -/
@[simp] theorem hausdorffMeasure_horizCrackSeg (a b y₀ : ℝ) :
    μH[1] (horizCrackSeg a b y₀) = ENNReal.ofReal (b - a) := by
  rw [horizCrackSeg_eq_image,
    (isometry_pt2_left y₀).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc]

/-- Real-valued one-dimensional Hausdorff length `b - a` of `horizCrackSeg a b y₀` for `a ≤ b`. -/
theorem toReal_hausdorffMeasure_horizCrackSeg {a b : ℝ} (hab : a ≤ b) (y₀ : ℝ) :
    (μH[1] (horizCrackSeg a b y₀)).toReal = b - a := by
  rw [hausdorffMeasure_horizCrackSeg, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Exact one-dimensional Hausdorff measure of `benchmarkCrack = [1 / 2, 1] × {1 / 2}`. -/
@[simp] theorem hausdorffMeasure_benchmarkCrack :
    μH[1] benchmarkCrack = ENNReal.ofReal (1 / 2) := by
  rw [benchmarkCrack_def, hausdorffMeasure_horizCrackSeg]; norm_num

/-- Real-valued one-dimensional Hausdorff length `1 / 2` of `benchmarkCrack`. -/
theorem toReal_hausdorffMeasure_benchmarkCrack :
    (μH[1] benchmarkCrack).toReal = 1 / 2 := by
  rw [hausdorffMeasure_benchmarkCrack, ENNReal.toReal_ofReal (by positivity)]

/-- The benchmark crack has finite one-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_benchmarkCrack_ne_top : μH[1] benchmarkCrack ≠ ⊤ := by
  rw [hausdorffMeasure_benchmarkCrack]; exact ENNReal.ofReal_ne_top

/-- Any subset `Γc` of `EuclideanSpace ℝ (Fin 2)` with finite one-dimensional Hausdorff measure has
zero two-dimensional Lebesgue measure. -/
theorem volume_eq_zero_of_hausdorffMeasure_one_ne_top
    {Γc : Set (EuclideanSpace ℝ (Fin 2))} (hΓc : μH[1] Γc ≠ ⊤) :
    volume Γc = 0 := by
  have h2 : (μH[2] : Measure (EuclideanSpace ℝ (Fin 2))) Γc = 0 :=
    (Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2) Γc).resolve_right hΓc
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hHaar : (μH[2] : Measure (EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure := by
    rw [← hfin]; exact isAddHaarMeasure_hausdorffMeasure
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (μH[2] : Measure (EuclideanSpace ℝ (Fin 2))) •
        (μH[2] : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [hvol, smul_apply, h2, smul_zero]

private lemma sdiff_ae_eq_self_of_hausdorffMeasure_one_ne_top
    {Λ Γc : Set (EuclideanSpace ℝ (Fin 2))} (hΓc : μH[1] Γc ≠ ⊤) :
    (Λ \ Γc : Set (EuclideanSpace ℝ (Fin 2))) =ᵐ[volume] Λ := by
  rw [ae_eq_set]
  exact ⟨measure_mono_null (fun x ⟨⟨hx, _⟩, hnot⟩ ↦ (hnot hx).elim) measure_empty,
    measure_mono_null (fun x ⟨hxΛ, hnot⟩ ↦ by_contra fun hxΓ ↦ hnot ⟨hxΛ, hxΓ⟩)
      (volume_eq_zero_of_hausdorffMeasure_one_ne_top hΓc)⟩

/-- Excising a crack `Γc` of finite `μH[1]` leaves the lower Lebesgue integral on `Λ` unchanged. -/
theorem setLIntegral_diff_eq_of_hausdorffMeasure_one_ne_top
    {Λ Γc : Set (EuclideanSpace ℝ (Fin 2))} (hΓc : μH[1] Γc ≠ ⊤)
    (W : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    ∫⁻ x in Λ \ Γc, W x ∂volume = ∫⁻ x in Λ, W x ∂volume :=
  setLIntegral_congr (sdiff_ae_eq_self_of_hausdorffMeasure_one_ne_top hΓc)

/-- Excising a crack `Γc` of finite `μH[1]` leaves the Bochner bulk integral on `Λ` unchanged. -/
theorem setIntegral_diff_eq_of_hausdorffMeasure_one_ne_top
    {Λ Γc : Set (EuclideanSpace ℝ (Fin 2))} (hΓc : μH[1] Γc ≠ ⊤)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x in Λ \ Γc, w x ∂volume = ∫ x in Λ, w x ∂volume :=
  setIntegral_congr_set (sdiff_ae_eq_self_of_hausdorffMeasure_one_ne_top hΓc)

/-- Extended-nonnegative Francfort–Marigo total fracture energy
`(∫⁻ x in Λ \ Γc, W x ∂volume) + Gc * μH[1] Γc`. -/
noncomputable def francfortMarigoEnergyENNReal
    (Λ Γc : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ≥0)
    (W : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x in Λ \ Γc, W x ∂volume) + (Gc : ℝ≥0∞) * μH[1] Γc
theorem francfortMarigoEnergyENNReal_def (Λ Γc : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ≥0)
    (W : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    francfortMarigoEnergyENNReal Λ Γc Gc W =
      (∫⁻ x in Λ \ Γc, W x ∂volume) + (Gc : ℝ≥0∞) * μH[1] Γc := by rfl
@[simp, grind =] theorem francfortMarigoEnergyENNReal_apply
    (Λ Γc : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ≥0)
    (W : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    francfortMarigoEnergyENNReal Λ Γc Gc W =
      (∫⁻ x in Λ \ Γc, W x ∂volume) + (Gc : ℝ≥0∞) * μH[1] Γc := by rfl
/-- Without a crack (`Γc = ∅`), `francfortMarigoEnergyENNReal` reduces to the bulk integral. -/
theorem francfortMarigoEnergyENNReal_empty (Λ : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ≥0)
    (W : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    francfortMarigoEnergyENNReal Λ ∅ Gc W = ∫⁻ x in Λ, W x ∂volume := by
  rw [francfortMarigoEnergyENNReal_def]; simp

/-- Real-valued Francfort–Marigo total fracture energy
`(∫ x in Λ \ Γc, w x ∂volume) + Gc * (μH[1] Γc).toReal`. -/
noncomputable def francfortMarigoEnergy (Λ Γc : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∫ x in Λ \ Γc, w x ∂volume) + Gc * (μH[1] Γc).toReal
theorem francfortMarigoEnergy_def (Λ Γc : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoEnergy Λ Γc Gc w =
      (∫ x in Λ \ Γc, w x ∂volume) + Gc * (μH[1] Γc).toReal := by rfl
@[simp, grind =] theorem francfortMarigoEnergy_apply
    (Λ Γc : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoEnergy Λ Γc Gc w =
      (∫ x in Λ \ Γc, w x ∂volume) + Gc * (μH[1] Γc).toReal := by rfl

/-- Without a crack (`Γc = ∅`), `francfortMarigoEnergy` reduces to the uncracked bulk integral. -/
theorem francfortMarigoEnergy_empty (Λ : Set (EuclideanSpace ℝ (Fin 2))) (Gc : ℝ)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoEnergy Λ ∅ Gc w = ∫ x in Λ, w x ∂volume := by
  rw [francfortMarigoEnergy_def]; simp

private lemma ae_restrict_nonneg_of_forall_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {w : X → ℝ} (hwInt : IntegrableOn w s μ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    0 ≤ᵐ[μ.restrict s] w := by
  let g : X → ℝ := hwInt.1.mk w
  have hg_meas : Measurable g := hwInt.1.stronglyMeasurable_mk.measurable
  have hfg : w =ᵐ[μ.restrict s] g := hwInt.1.ae_eq_mk
  obtain ⟨M, hN_sub, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.mp hfg)
  let A : Set X := {x | g x < 0} \ M
  have hAm : MeasurableSet A := (measurableSet_lt hg_meas measurable_const).diff hMm
  have hAs : A ∩ s = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨⟨hgx, hxM⟩, hxs⟩
    have hlt : g x < 0 := hgx
    have hwx_eq : w x = g x := by by_contra hne; exact hxM (hN_sub hne)
    linarith [hw x hxs]
  have hA0 : (μ.restrict s) A = 0 := by rw [Measure.restrict_apply hAm, hAs, measure_empty]
  have hg_nonneg : 0 ≤ᵐ[μ.restrict s] g := by
    rw [EventuallyLE, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hA0 hM0)
    simp only [Pi.zero_apply, not_le] at hx
    by_cases hxM : x ∈ M <;> [exact Or.inr hxM; exact Or.inl ⟨hx, hxM⟩]
  exact hg_nonneg.trans_eq hfg.symm

/-- Nonnegativity of `francfortMarigoEnergy` when `0 ≤ Gc` and `0 ≤ w` on `Λ \ Γc`. -/
theorem francfortMarigoEnergy_nonneg {Λ Γc : Set (EuclideanSpace ℝ (Fin 2))} {Gc : ℝ}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hGc : 0 ≤ Gc) (hw : ∀ x ∈ Λ \ Γc, 0 ≤ w x) :
    0 ≤ francfortMarigoEnergy Λ Γc Gc w := by
  rw [francfortMarigoEnergy_def]
  have hbulk : 0 ≤ ∫ x in Λ \ Γc, w x ∂volume := by
    by_cases hInt : IntegrableOn w (Λ \ Γc) volume
    · exact setIntegral_nonneg_of_ae_restrict (ae_restrict_nonneg_of_forall_mem hInt hw)
    · rw [IntegrableOn] at hInt; rw [integral_undef hInt]
  exact add_nonneg hbulk (mul_nonneg hGc ENNReal.toReal_nonneg)

/-- Bridge from `francfortMarigoEnergy` to `francfortMarigoEnergyENNReal` for integrable nonnegative
bulk energy density and finite-length crack `μH[1] Γc ≠ ⊤`. -/
theorem ofReal_francfortMarigoEnergy {Λ Γc : Set (EuclideanSpace ℝ (Fin 2))} {Gc : ℝ}
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hGc : 0 ≤ Gc) (hw : ∀ x ∈ Λ \ Γc, 0 ≤ w x)
    (hwInt : IntegrableOn w (Λ \ Γc) volume) (hΓc : μH[1] Γc ≠ ⊤) :
    ENNReal.ofReal (francfortMarigoEnergy Λ Γc Gc w) =
      francfortMarigoEnergyENNReal Λ Γc Gc.toNNReal (fun x ↦ ENNReal.ofReal (w x)) := by
  have hae : 0 ≤ᵐ[volume.restrict (Λ \ Γc)] w := ae_restrict_nonneg_of_forall_mem hwInt hw
  have hbulk_nn : 0 ≤ ∫ x in Λ \ Γc, w x ∂volume := setIntegral_nonneg_of_ae_restrict hae
  have hsurf_nn : 0 ≤ Gc * (μH[1] Γc).toReal := mul_nonneg hGc ENNReal.toReal_nonneg
  have hGc_coe : ENNReal.ofReal Gc = (Gc.toNNReal : ℝ≥0∞) := by
    conv_lhs => rw [← Real.coe_toNNReal Gc hGc]
    exact ENNReal.ofReal_coe_nnreal
  rw [francfortMarigoEnergy_def, francfortMarigoEnergyENNReal_def,
    ENNReal.ofReal_add hbulk_nn hsurf_nn, ofReal_integral_eq_lintegral_ofReal hwInt hae,
    ENNReal.ofReal_mul hGc, hGc_coe, ENNReal.ofReal_toReal hΓc]

/-- For any crack `Γc` of finite `μH[1]`, the bulk term in `francfortMarigoEnergy` equals the
uncracked integral over `Λ`. -/
theorem francfortMarigoEnergy_eq_bulk_add_surface {Λ Γc : Set (EuclideanSpace ℝ (Fin 2))}
    (hΓc : μH[1] Γc ≠ ⊤) (Gc : ℝ) (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoEnergy Λ Γc Gc w = (∫ x in Λ, w x ∂volume) + Gc * (μH[1] Γc).toReal := by
  rw [francfortMarigoEnergy_def, setIntegral_diff_eq_of_hausdorffMeasure_one_ne_top hΓc]

/-- Monotonicity of `francfortMarigoEnergy` under crack extension `Γ₁ ⊆ Γ₂` (`μH[1] Γ₂ ≠ ⊤`). -/
theorem francfortMarigoEnergy_mono_crack {Λ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2))} {Gc : ℝ}
    (hGc : 0 ≤ Gc) (hSub : Γ₁ ⊆ Γ₂) (hΓ₂ : μH[1] Γ₂ ≠ ⊤) (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoEnergy Λ Γ₁ Gc w ≤ francfortMarigoEnergy Λ Γ₂ Gc w := by
  have hle : μH[1] Γ₁ ≤ μH[1] Γ₂ := measure_mono hSub
  have hΓ₁ : μH[1] Γ₁ ≠ ⊤ := ne_top_of_le_ne_top hΓ₂ hle
  rw [francfortMarigoEnergy_eq_bulk_add_surface hΓ₁, francfortMarigoEnergy_eq_bulk_add_surface hΓ₂]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hΓ₂ hle) hGc) _

/-- Strict energy cost of crack growth: for `0 < Gc`, `μH[1] Γ₂ ≠ ⊤`, and `μH[1] Γ₁ < μH[1] Γ₂`,
`francfortMarigoEnergy` strictly increases. -/
theorem francfortMarigoEnergy_lt_of_crack_growth {Λ Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin 2))}
    {Gc : ℝ} (hGc : 0 < Gc) (hΓ₂ : μH[1] Γ₂ ≠ ⊤) (hLt : μH[1] Γ₁ < μH[1] Γ₂)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoEnergy Λ Γ₁ Gc w < francfortMarigoEnergy Λ Γ₂ Gc w := by
  have hΓ₁ : μH[1] Γ₁ ≠ ⊤ := (lt_of_lt_of_le hLt le_top).ne
  rw [francfortMarigoEnergy_eq_bulk_add_surface hΓ₁, francfortMarigoEnergy_eq_bulk_add_surface hΓ₂]
  have htoReal : (μH[1] Γ₁).toReal < (μH[1] Γ₂).toReal :=
    (ENNReal.toReal_lt_toReal hΓ₁ hΓ₂).mpr hLt
  linarith [mul_lt_mul_of_pos_left htoReal hGc]

/-- Closed-form evaluation of `francfortMarigoEnergy` on `openUnitPlate` with `benchmarkCrack` and
constant bulk density `w₀`, yielding `w₀ + Gc / 2`. -/
theorem francfortMarigoEnergy_openUnitPlate_benchmarkCrack_const (Gc w₀ : ℝ) :
    francfortMarigoEnergy openUnitPlate benchmarkCrack Gc (fun _ ↦ w₀) = w₀ + Gc / 2 := by
  rw [francfortMarigoEnergy_eq_bulk_add_surface hausdorffMeasure_benchmarkCrack_ne_top,
    setIntegral_const, Measure.real, volume_openUnitPlate, ENNReal.toReal_one, one_smul,
    toReal_hausdorffMeasure_benchmarkCrack]
  ring

/-- Propagating a horizontal crack segment from `[a, b₁]` to `[a, b₂]` (`a ≤ b₁ < b₂`) at `0 < Gc`
strictly increases `francfortMarigoEnergy` by `Gc * (b₂ - b₁)`. -/
theorem francfortMarigoEnergy_horizCrackSeg_growth (Λ : Set (EuclideanSpace ℝ (Fin 2)))
    {a b₁ b₂ : ℝ} (hab₁ : a ≤ b₁) (hb : b₁ < b₂) (y₀ : ℝ) {Gc : ℝ} (hGc : 0 < Gc)
    (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    francfortMarigoEnergy Λ (horizCrackSeg a b₂ y₀) Gc w -
        francfortMarigoEnergy Λ (horizCrackSeg a b₁ y₀) Gc w = Gc * (b₂ - b₁) ∧
      francfortMarigoEnergy Λ (horizCrackSeg a b₁ y₀) Gc w <
        francfortMarigoEnergy Λ (horizCrackSeg a b₂ y₀) Gc w := by
  have hfin₁ : μH[1] (horizCrackSeg a b₁ y₀) ≠ ⊤ := by
    rw [hausdorffMeasure_horizCrackSeg]; exact ENNReal.ofReal_ne_top
  have hfin₂ : μH[1] (horizCrackSeg a b₂ y₀) ≠ ⊤ := by
    rw [hausdorffMeasure_horizCrackSeg]; exact ENNReal.ofReal_ne_top
  have hdiff : francfortMarigoEnergy Λ (horizCrackSeg a b₂ y₀) Gc w -
      francfortMarigoEnergy Λ (horizCrackSeg a b₁ y₀) Gc w = Gc * (b₂ - b₁) := by
    rw [francfortMarigoEnergy_eq_bulk_add_surface hfin₁,
      francfortMarigoEnergy_eq_bulk_add_surface hfin₂,
      toReal_hausdorffMeasure_horizCrackSeg hab₁,
      toReal_hausdorffMeasure_horizCrackSeg (hab₁.trans hb.le)]
    ring
  exact ⟨hdiff, by linarith [mul_pos hGc (sub_pos.mpr hb)]⟩

end Papers.arxiv_2508_07175
