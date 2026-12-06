module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karen Habermann, Emmanuel Hartman,
   "Brownian motion on spaces of discrete regular curves", arXiv:2510.24593,
   https://arxiv.org/abs/2510.24593v1, DOI: https://doi.org/10.1214/26-ECP768. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24593.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Case Study: Planar Triangles Modulo Translation, Rotation, and Scaling

This module formalizes Section 4 of Habermann and Hartman, *Brownian motion on spaces of discrete
regular curves* (`arXiv:2510.24593v1`, DOI `10.1214/26-ECP768`), studying the restriction of the
$m$-th order discrete Sobolev Riemannian metric $g^m$ to the normalized planar triangle submanifold
$\overline{\mathbb{R}}_*^{2 \times 3} = \mathbb{R}^2 \setminus \{(1, 0), (-1, 0)\}$. All
declarations in this module are proved under standard Lean axioms.

## Main declarations

- `triangleVertexZero`, `triangleVertexTwo`, `normalizedTrianglesOpens`, `NormalizedTriangles`,
  `triangleEmbedAmbient`, `triangleEmbed`, and `triangleTangentLift`: the normalized vertex slice
  $v = ((1, 0), w, (-1, 0))$ in $\mathbb{R}_*^{2 \times 3}$ and its smooth immersion structure.
- `triangleDerivCoeff`, `triangleConformalFactor`, `sobolevForm_triangleEmbedAmbient`, and
  `pullback_sobolevMetric_triangleEmbed`: conformal representation $g_v^m(\tilde{h}, \tilde{k}) =
  f_m(w) \langle h, k \rangle_{\mathbb{R}}$ for all $m \ge 0$, positivity and smoothness of $f_m$,
  pullback-metric conformal rescaling, closed-form expressions for $f_0$, $f_1$, and $f_2$, and
  negation/reflection symmetries swapping $(1, 0)$ and $(-1, 0)$.
- `tendsto_edgeLength_one_at_vertexZero`, `tendsto_triangleConformalFactor_zero`,
  `tendsto_mul_triangleConformalFactor_one`, `tendsto_sq_mul_triangleConformalFactor_two`,
  `tendsto_pow_mul_triangleConformalFactor`, and
  `exists_pos_tendsto_pow_mul_triangleConformalFactor`: exact singularity asymptotics of $f_0$,
  $f_1$, $f_2$, and $r^m f_m(w) \to C_m > 0$ for all $m \in \mathbb{N}$ as $r = |e_0(v)| \to 0^+$.

## Source correspondence

Informal source: `main.tex` (`arXiv:2510.24593v1`):

- Section 4 (`main.tex:389-429`): `NormalizedTriangles`, `triangleEmbed`,
  `triangleConformalFactor`, `sobolevForm_triangleEmbedAmbient`,
  `pullback_sobolevMetric_triangleEmbed`, `triangleConformalFactor_zero`,
  `triangleConformalFactor_one`, `triangleConformalFactor_two`,
  `tendsto_edgeLength_one_at_vertexZero`, `tendsto_triangleConformalFactor_zero`,
  `tendsto_mul_triangleConformalFactor_one`, `tendsto_sq_mul_triangleConformalFactor_two`,
  `tendsto_pow_mul_triangleConformalFactor`, `exists_pos_tendsto_pow_mul_triangleConformalFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_24593

open Bundle Filter Manifold Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

/-! ### 1. Normalized Triangle Space $\overline{\mathbb{R}}_*^{2 \times 3}$ and Smooth Immersion -/

private theorem forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

@[simp] private theorem cyclicNext_zero_fin3 : cyclicNext (0 : Fin 3) = 1 := by
  ext; simp [val_cyclicNext]

@[simp] private theorem cyclicNext_one_fin3 : cyclicNext (1 : Fin 3) = 2 := by
  ext; simp [val_cyclicNext]

@[simp] private theorem cyclicNext_two_fin3 : cyclicNext (2 : Fin 3) = 0 := by
  ext; simp [val_cyclicNext]

@[simp] private theorem cyclicPrev_zero_fin3 : cyclicPrev (0 : Fin 3) = 2 := by
  ext; simp [val_cyclicPrev]

@[simp] private theorem cyclicPrev_one_fin3 : cyclicPrev (1 : Fin 3) = 0 := by
  ext; simp [val_cyclicPrev]

@[simp] private theorem cyclicPrev_two_fin3 : cyclicPrev (2 : Fin 3) = 1 := by
  ext; simp [val_cyclicPrev]

/-- First pinned vertex $v_0 = (1, 0) \in \mathbb{R}^2$ of a normalized planar triangle. -/
@[nolint defsWithUnderscore]
def triangleVertexZero : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

theorem triangleVertexZero_def :
    triangleVertexZero = EuclideanSpace.single 0 1 := by rfl

@[simp] theorem triangleVertexZero_zero : triangleVertexZero 0 = 1 := by
  simp [triangleVertexZero_def]

@[simp] theorem triangleVertexZero_one : triangleVertexZero 1 = 0 := by
  simp [triangleVertexZero_def]

@[simp] theorem norm_triangleVertexZero : ‖triangleVertexZero‖ = 1 := by
  simp [triangleVertexZero_def]

/-- Third pinned vertex $v_2 = (-1, 0) \in \mathbb{R}^2$ of a normalized planar triangle. -/
@[nolint defsWithUnderscore]
def triangleVertexTwo : EuclideanSpace ℝ (Fin 2) :=
  -EuclideanSpace.single 0 1

theorem triangleVertexTwo_def :
    triangleVertexTwo = -EuclideanSpace.single 0 1 := by rfl

theorem triangleVertexTwo_eq_neg_vertexZero :
    triangleVertexTwo = -triangleVertexZero := by rfl

@[simp] theorem triangleVertexTwo_zero : triangleVertexTwo 0 = -1 := by
  simp [triangleVertexTwo_def]

@[simp] theorem triangleVertexTwo_one : triangleVertexTwo 1 = 0 := by
  simp [triangleVertexTwo_def]

@[simp] theorem norm_triangleVertexTwo : ‖triangleVertexTwo‖ = 1 := by
  simp [triangleVertexTwo_def]

@[simp] theorem norm_triangleVertexZero_sub_vertexTwo :
    ‖triangleVertexZero - triangleVertexTwo‖ = 2 := by
  have hsub : triangleVertexZero - triangleVertexTwo = (2 : ℝ) • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [triangleVertexZero_def, triangleVertexTwo_def]; norm_num
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  simp

@[simp] theorem norm_triangleVertexTwo_sub_vertexZero :
    ‖triangleVertexTwo - triangleVertexZero‖ = 2 := by
  rw [norm_sub_rev, norm_triangleVertexZero_sub_vertexTwo]

theorem triangleVertexZero_ne_vertexTwo : triangleVertexZero ≠ triangleVertexTwo := by
  intro h
  have hnorm : ‖triangleVertexZero - triangleVertexTwo‖ = 0 := by simp [h]
  linarith [norm_triangleVertexZero_sub_vertexTwo]

/-- Open subset $\mathbb{R}^2 \setminus \{(1, 0), (-1, 0)\}$ parametrizing planar triangles modulo
translation, rotation, and scaling. -/
@[nolint defsWithUnderscore]
def normalizedTrianglesOpens : Opens (EuclideanSpace ℝ (Fin 2)) where
  carrier := {w : EuclideanSpace ℝ (Fin 2) | w ≠ triangleVertexZero ∧ w ≠ triangleVertexTwo}
  is_open' :=
    (isOpen_ne_fun continuous_id continuous_const).inter
      (isOpen_ne_fun continuous_id continuous_const)

@[simp] theorem coe_normalizedTrianglesOpens :
    (normalizedTrianglesOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      {w : EuclideanSpace ℝ (Fin 2) | w ≠ triangleVertexZero ∧ w ≠ triangleVertexTwo} := by rfl

@[simp] theorem mem_normalizedTrianglesOpens {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ normalizedTrianglesOpens ↔ w ≠ triangleVertexZero ∧ w ≠ triangleVertexTwo := Iff.rfl

/-- Manifold $\overline{\mathbb{R}}_*^{2 \times 3} = \mathbb{R}^2 \setminus \{(1, 0), (-1, 0)\}$ of
normalized planar triangles with free middle vertex $w$. -/
@[nolint defsWithUnderscore]
def NormalizedTriangles : Type := normalizedTrianglesOpens

namespace NormalizedTriangles

@[nolint defsWithUnderscore]
instance instTopologicalSpace : TopologicalSpace NormalizedTriangles :=
  inferInstanceAs (TopologicalSpace normalizedTrianglesOpens)

instance instT3Space : T3Space NormalizedTriangles :=
  inferInstanceAs (T3Space normalizedTrianglesOpens)

instance instSecondCountableTopology : SecondCountableTopology NormalizedTriangles :=
  inferInstanceAs (SecondCountableTopology normalizedTrianglesOpens)

@[nolint defsWithUnderscore]
instance instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) NormalizedTriangles :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) normalizedTrianglesOpens)

instance instIsManifold {k : ℕ∞ω} :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) k NormalizedTriangles :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) k normalizedTrianglesOpens)

/-- Underlying vector in $\mathbb{R}^2$ representing the free vertex of a normalized triangle. -/
@[coe, nolint defsWithUnderscore] def coe (w : NormalizedTriangles) : EuclideanSpace ℝ (Fin 2) :=
  (show normalizedTrianglesOpens from w).1

@[nolint defsWithUnderscore]
instance instCoeOut : CoeOut NormalizedTriangles (EuclideanSpace ℝ (Fin 2)) := ⟨coe⟩

/-- Construct a point of `NormalizedTriangles` from a point of $\mathbb{R}^2$ distinct from
$(1, 0)$ and $(-1, 0)$. -/
@[nolint defsWithUnderscore]
def mk (w : EuclideanSpace ℝ (Fin 2)) (hw₀ : w ≠ triangleVertexZero)
    (hw₂ : w ≠ triangleVertexTwo) : NormalizedTriangles :=
  (⟨w, hw₀, hw₂⟩ : normalizedTrianglesOpens)

@[simp] theorem coe_mk (w : EuclideanSpace ℝ (Fin 2)) (hw₀ : w ≠ triangleVertexZero)
    (hw₂ : w ≠ triangleVertexTwo) : (mk w hw₀ hw₂ : EuclideanSpace ℝ (Fin 2)) = w := by rfl

theorem coe_injective : Function.Injective (coe : NormalizedTriangles → EuclideanSpace ℝ (Fin 2)) :=
  Subtype.val_injective

@[simp] theorem coe_inj {x y : NormalizedTriangles} :
    (x : EuclideanSpace ℝ (Fin 2)) = (y : EuclideanSpace ℝ (Fin 2)) ↔ x = y :=
  coe_injective.eq_iff

@[ext] theorem ext {x y : NormalizedTriangles}
    (h : (x : EuclideanSpace ℝ (Fin 2)) = (y : EuclideanSpace ℝ (Fin 2))) : x = y :=
  coe_injective h

theorem ne_vertexZero (w : NormalizedTriangles) :
    (w : EuclideanSpace ℝ (Fin 2)) ≠ triangleVertexZero :=
  (show normalizedTrianglesOpens from w).2.1

theorem ne_vertexTwo (w : NormalizedTriangles) :
    (w : EuclideanSpace ℝ (Fin 2)) ≠ triangleVertexTwo :=
  (show normalizedTrianglesOpens from w).2.2

@[simp] theorem mk_coe (w : NormalizedTriangles) :
    mk (w : EuclideanSpace ℝ (Fin 2)) w.ne_vertexZero w.ne_vertexTwo = w := by rfl

theorem isOpenEmbedding_coe :
    Topology.IsOpenEmbedding (coe : NormalizedTriangles → EuclideanSpace ℝ (Fin 2)) :=
  normalizedTrianglesOpens.2.isOpenEmbedding_subtypeVal

theorem contMDiff_coe {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) k
      (coe : NormalizedTriangles → EuclideanSpace ℝ (Fin 2)) :=
  contMDiff_subtype_val (U := normalizedTrianglesOpens)

@[simp] theorem contMDiff_coe_comp_iff {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    {f : M → NormalizedTriangles} :
    ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) k (coe ∘ f) ↔
      ContMDiff IM 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) k f :=
  TauCeti.ContMDiff.subtypeVal_comp_iff normalizedTrianglesOpens (f : M → normalizedTrianglesOpens)

/-- Canonical right-isosceles witness $(0, 1) \in \overline{\mathbb{R}}_*^{2 \times 3}$. -/
@[nolint defsWithUnderscore]
def basePoint : NormalizedTriangles :=
  mk (EuclideanSpace.single 1 1)
    (fun h ↦ by have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h; simp at this)
    (fun h ↦ by have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h; simp at this)

instance instNonempty : Nonempty NormalizedTriangles := ⟨basePoint⟩

end NormalizedTriangles

/-- Ambient vertex configuration $((1, 0), w, (-1, 0)) \in \mathbb{R}^{2 \times 3}$ associated with
$w \in \mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def triangleEmbedAmbient (w : EuclideanSpace ℝ (Fin 2)) : CurveAmbient 2 3 :=
  WithLp.toLp 2 ![triangleVertexZero, w, triangleVertexTwo]

theorem triangleEmbedAmbient_def (w : EuclideanSpace ℝ (Fin 2)) :
    triangleEmbedAmbient w = WithLp.toLp 2 ![triangleVertexZero, w, triangleVertexTwo] := by rfl

@[simp] theorem triangleEmbedAmbient_zero (w : EuclideanSpace ℝ (Fin 2)) :
    triangleEmbedAmbient w 0 = triangleVertexZero := by rfl

@[simp] theorem triangleEmbedAmbient_one (w : EuclideanSpace ℝ (Fin 2)) :
    triangleEmbedAmbient w 1 = w := by rfl

@[simp] theorem triangleEmbedAmbient_two (w : EuclideanSpace ℝ (Fin 2)) :
    triangleEmbedAmbient w 2 = triangleVertexTwo := by rfl

/-- First edge length $|e_0(v)| = \|w - (1, 0)\|$ of `triangleEmbedAmbient w`. -/
theorem edgeLength_triangleEmbedAmbient_zero (w : EuclideanSpace ℝ (Fin 2)) :
    edgeLength (triangleEmbedAmbient w) 0 = ‖w - triangleVertexZero‖ := by
  simp

/-- Second edge length $|e_1(v)| = \|(-1, 0) - w\|$ of `triangleEmbedAmbient w`. -/
theorem edgeLength_triangleEmbedAmbient_one (w : EuclideanSpace ℝ (Fin 2)) :
    edgeLength (triangleEmbedAmbient w) 1 = ‖triangleVertexTwo - w‖ := by
  simp

/-- Third edge length $|e_2(v)| = 2$ between the pinned vertices $(-1, 0)$ and $(1, 0)$. -/
theorem edgeLength_triangleEmbedAmbient_two (w : EuclideanSpace ℝ (Fin 2)) :
    edgeLength (triangleEmbedAmbient w) 2 = 2 := by
  simp

/-- Total perimeter $l(v) = \|w - (1, 0)\| + \|(-1, 0) - w\| + 2$ of `triangleEmbedAmbient w`. -/
theorem curveLength_triangleEmbedAmbient (w : EuclideanSpace ℝ (Fin 2)) :
    curveLength (triangleEmbedAmbient w) =
      ‖w - triangleVertexZero‖ + ‖triangleVertexTwo - w‖ + 2 := by
  rw [curveLength_apply, Fin.sum_univ_three, edgeLength_triangleEmbedAmbient_zero,
    edgeLength_triangleEmbedAmbient_one, edgeLength_triangleEmbedAmbient_two]

theorem two_le_edgeLength_zero_add_one (w : EuclideanSpace ℝ (Fin 2)) :
    2 ≤ edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1 := by
  rw [edgeLength_triangleEmbedAmbient_zero, edgeLength_triangleEmbedAmbient_one]
  calc
    (2 : ℝ) = ‖triangleVertexTwo - triangleVertexZero‖ := norm_triangleVertexTwo_sub_vertexZero.symm
    _ = ‖(w - triangleVertexZero) + (triangleVertexTwo - w)‖ := by congr 1; abel
    _ ≤ ‖w - triangleVertexZero‖ + ‖triangleVertexTwo - w‖ := norm_add_le _ _

theorem four_le_curveLength_triangleEmbedAmbient (w : EuclideanSpace ℝ (Fin 2)) :
    4 ≤ curveLength (triangleEmbedAmbient w) := by
  have h := two_le_edgeLength_zero_add_one w
  rw [curveLength_triangleEmbedAmbient]
  rw [edgeLength_triangleEmbedAmbient_zero, edgeLength_triangleEmbedAmbient_one] at h
  linarith

theorem curveLength_triangleEmbedAmbient_pos (w : EuclideanSpace ℝ (Fin 2)) :
    0 < curveLength (triangleEmbedAmbient w) :=
  lt_of_lt_of_le (by norm_num) (four_le_curveLength_triangleEmbedAmbient w)

theorem triangleEmbedAmbient_vertex_ne_next (w : NormalizedTriangles) (i : Fin 3) :
    triangleEmbedAmbient w i ≠ triangleEmbedAmbient w (cyclicNext i) := by
  refine forall_fin3 (P := fun j ↦ triangleEmbedAmbient w j ≠ triangleEmbedAmbient w (cyclicNext j))
    ?_ ?_ ?_ i
  · simp [w.ne_vertexZero.symm]
  · simp [w.ne_vertexTwo]
  · simp [triangleVertexZero_ne_vertexTwo.symm]

/-- Smooth embedding of normalized triangles into `DiscreteRegularCurves 2 3` sending $w$ to
$((1, 0), w, (-1, 0))$. -/
@[nolint defsWithUnderscore]
def triangleEmbed (w : NormalizedTriangles) : DiscreteRegularCurves 2 3 :=
  DiscreteRegularCurves.mk (triangleEmbedAmbient w) (triangleEmbedAmbient_vertex_ne_next w)

theorem triangleEmbed_def (w : NormalizedTriangles) :
    triangleEmbed w =
      DiscreteRegularCurves.mk (triangleEmbedAmbient w)
        (triangleEmbedAmbient_vertex_ne_next w) := by rfl

@[simp] theorem coe_triangleEmbed (w : NormalizedTriangles) :
    (triangleEmbed w : CurveAmbient 2 3) = triangleEmbedAmbient w :=
  DiscreteRegularCurves.coe_mk _ _

theorem edgeLength_triangleEmbed_zero_pos (w : NormalizedTriangles) :
    0 < edgeLength (triangleEmbedAmbient w) 0 := by
  simpa only [coe_triangleEmbed] using edgeLength_pos (triangleEmbed w) 0

theorem edgeLength_triangleEmbed_one_pos (w : NormalizedTriangles) :
    0 < edgeLength (triangleEmbedAmbient w) 1 := by
  simpa only [coe_triangleEmbed] using edgeLength_pos (triangleEmbed w) 1

/-- Tangent lift $h \mapsto (0, h, 0) \in \mathbb{R}^{2 \times 3}$ identifying
$T_w \overline{\mathbb{R}}_*^{2 \times 3} = \mathbb{R}^2$ with horizontal variations of the free
middle vertex. -/
@[nolint defsWithUnderscore]
def triangleTangentLift (h : EuclideanSpace ℝ (Fin 2)) : CurveAmbient 2 3 :=
  WithLp.toLp 2 ![0, h, 0]

theorem triangleTangentLift_def (h : EuclideanSpace ℝ (Fin 2)) :
    triangleTangentLift h = WithLp.toLp 2 ![0, h, 0] := by rfl

@[simp] theorem triangleTangentLift_zero (h : EuclideanSpace ℝ (Fin 2)) :
    triangleTangentLift h 0 = 0 := by rfl

@[simp] theorem triangleTangentLift_one (h : EuclideanSpace ℝ (Fin 2)) :
    triangleTangentLift h 1 = h := by rfl

@[simp] theorem triangleTangentLift_two (h : EuclideanSpace ℝ (Fin 2)) :
    triangleTangentLift h 2 = 0 := by rfl

theorem triangleTangentLift_injective : Function.Injective triangleTangentLift := by
  intro h k heq
  simpa using congrArg (fun v : CurveAmbient 2 3 ↦ v 1) heq

/-- Continuous linear map packaging `triangleTangentLift`. -/
@[nolint defsWithUnderscore]
def triangleTangentLiftCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] CurveAmbient 2 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := triangleTangentLift
      map_add' := fun x y ↦ by ext i j; fin_cases i <;> simp [triangleTangentLift_def]
      map_smul' := fun c x ↦ by ext i j; fin_cases i <;> simp [triangleTangentLift_def] }

@[simp] theorem triangleTangentLiftCLM_apply (h : EuclideanSpace ℝ (Fin 2)) :
    triangleTangentLiftCLM h = triangleTangentLift h := by rfl

private theorem triangleEmbedAmbient_eq_add_lift (w : EuclideanSpace ℝ (Fin 2)) :
    triangleEmbedAmbient w = triangleEmbedAmbient 0 + triangleTangentLiftCLM w := by
  ext i j
  fin_cases i <;> simp [triangleEmbedAmbient_def, triangleTangentLift_def]

theorem hasFDerivAt_triangleEmbedAmbient (w : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt triangleEmbedAmbient triangleTangentLiftCLM w := by
  rw [funext triangleEmbedAmbient_eq_add_lift]
  simpa using (triangleTangentLiftCLM.hasFDerivAt (x := w)).const_add (triangleEmbedAmbient 0)

theorem contDiff_triangleEmbedAmbient {k : ℕ∞ω} : ContDiff ℝ k triangleEmbedAmbient := by
  rw [funext triangleEmbedAmbient_eq_add_lift]
  exact contDiff_const.add triangleTangentLiftCLM.contDiff

theorem contMDiff_triangleEmbed {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, CurveAmbient 2 3) k triangleEmbed := by
  rw [← DiscreteRegularCurves.contMDiff_coe_comp_iff,
    show DiscreteRegularCurves.coe ∘ triangleEmbed = triangleEmbedAmbient ∘ NormalizedTriangles.coe
      from funext coe_triangleEmbed]
  exact contDiff_triangleEmbedAmbient.contMDiff.comp NormalizedTriangles.contMDiff_coe

/-- The manifold differential of `triangleEmbed` sends every tangent vector $h$ to
`triangleTangentLift h = (0, h, 0)`. -/
@[simp] theorem tangentSpaceCastModel_mfderiv_triangleEmbed (w : NormalizedTriangles)
    (h : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w) :
    tangentSpaceCastModel 𝓘(ℝ, CurveAmbient 2 3) (triangleEmbed w)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, CurveAmbient 2 3) triangleEmbed w h) =
      triangleTangentLift (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w h) := by
  have hf : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, CurveAmbient 2 3)
      triangleEmbed w :=
    (contMDiff_triangleEmbed (k := ∞)).mdifferentiableAt (by simp)
  rw [hf.tangentSpaceCastModel_mfderiv_apply]
  let y : normalizedTrianglesOpens := w
  have hpt : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w w = (w : EuclideanSpace ℝ (Fin 2)) := rfl
  rw [hpt]
  have hev : writtenInExtChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, CurveAmbient 2 3)
      w triangleEmbed =ᶠ[𝓝 (w : EuclideanSpace ℝ (Fin 2))] triangleEmbedAmbient := by
    filter_upwards [normalizedTrianglesOpens.2.mem_nhds y.2] with z hz
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq,
      DiscreteRegularCurves.chartAt_apply, coe_triangleEmbed]
    change triangleEmbedAmbient (((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm z :
      normalizedTrianglesOpens) : EuclideanSpace ℝ (Fin 2)) = triangleEmbedAmbient z
    congr 1
    change chartAt (EuclideanSpace ℝ (Fin 2)) y
      ((chartAt (EuclideanSpace ℝ (Fin 2)) y).symm z) = z
    exact (chartAt (EuclideanSpace ℝ (Fin 2)) y).right_inv
      (by simpa [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr] using hz)
  rw [hev.fderiv_eq, (hasFDerivAt_triangleEmbedAmbient (w : EuclideanSpace ℝ (Fin 2))).fderiv,
    triangleTangentLiftCLM_apply]

theorem mfderiv_triangleEmbed_injective (w : NormalizedTriangles) :
    Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, CurveAmbient 2 3) triangleEmbed w) := by
  intro u v huv
  apply (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w).injective
  apply triangleTangentLift_injective
  have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, CurveAmbient 2 3) (triangleEmbed w)) huv
  simpa [tangentSpaceCastModel_mfderiv_triangleEmbed] using hcast

/-! ### 2. Conformal Restriction of $g^m$, Closed Forms for $m \in \{0, 1, 2\}$, and Symmetry -/

/-- Scalar coefficient $c_{m, i}(w)$ such that
$(\mathrm{D}_s^m (0, h, 0))_i = c_{m, i}(w) \cdot h$ along $v = ((1, 0), w, (-1, 0))$. -/
@[nolint defsWithUnderscore]
def triangleDerivCoeff : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 3 → ℝ
  | 0, _, i => if i = 1 then 1 else 0
  | m + 1, w, i =>
      let v := triangleEmbedAmbient w
      if Odd (m + 1) then
        (edgeLength v i)⁻¹ *
          (triangleDerivCoeff m w (cyclicNext i) - triangleDerivCoeff m w i)
      else
        (((edgeLength v i + edgeLength v (cyclicPrev i)) / 2)⁻¹) *
          (triangleDerivCoeff m w i - triangleDerivCoeff m w (cyclicPrev i))

@[simp] theorem triangleDerivCoeff_zero (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triangleDerivCoeff 0 w i = if i = 1 then 1 else 0 := by rfl

theorem triangleDerivCoeff_succ (m : ℕ) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triangleDerivCoeff (m + 1) w i =
      if Odd (m + 1) then
        (edgeLength (triangleEmbedAmbient w) i)⁻¹ *
          (triangleDerivCoeff m w (cyclicNext i) - triangleDerivCoeff m w i)
      else
        (((edgeLength (triangleEmbedAmbient w) i +
            edgeLength (triangleEmbedAmbient w) (cyclicPrev i)) / 2)⁻¹) *
          (triangleDerivCoeff m w i - triangleDerivCoeff m w (cyclicPrev i)) := by rfl

theorem triangleDerivCoeff_succ_of_odd {m : ℕ} (hm : Odd (m + 1))
    (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triangleDerivCoeff (m + 1) w i =
      (edgeLength (triangleEmbedAmbient w) i)⁻¹ *
        (triangleDerivCoeff m w (cyclicNext i) - triangleDerivCoeff m w i) := by
  rw [triangleDerivCoeff_succ, ite_eq_left_iff.mpr fun hno ↦ absurd hm hno]

theorem triangleDerivCoeff_succ_of_even {m : ℕ} (hm : Even (m + 1))
    (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    triangleDerivCoeff (m + 1) w i =
      (((edgeLength (triangleEmbedAmbient w) i +
          edgeLength (triangleEmbedAmbient w) (cyclicPrev i)) / 2)⁻¹) *
        (triangleDerivCoeff m w i - triangleDerivCoeff m w (cyclicPrev i)) := by
  rw [triangleDerivCoeff_succ,
    ite_eq_right_iff.mpr fun hodd ↦ absurd hm (Nat.not_even_iff_odd.mpr hodd)]

/-- Along any normalized triangle configuration, the discrete $m$-th order arc-length derivative of
`triangleTangentLift h` at vertex $i$ is a scalar multiple of $h$. -/
@[simp] theorem arcLengthDeriv_triangleEmbedAmbient (m : ℕ)
    (w h : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    arcLengthDeriv m (triangleEmbedAmbient w) (triangleTangentLift h) i =
      triangleDerivCoeff m w i • h := by
  induction m generalizing i with
  | zero =>
    fin_cases i <;> simp
  | succ m ih =>
    rw [arcLengthDeriv_succ_apply, triangleDerivCoeff_succ]
    split_ifs <;> rw [ih, ih, ← sub_smul, smul_smul]

/-- Conformal factor $f_m(w)$ of the restriction of the $m$-th order discrete Sobolev metric $g^m$
to normalized planar triangles. -/
@[nolint defsWithUnderscore]
def triangleConformalFactor (m : ℕ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let v := triangleEmbedAmbient w
  (edgeLength v 0 + edgeLength v 1) / (2 * curveLength v ^ 3) +
    ∑ i : Fin 3,
      triangleDerivCoeff m w i ^ 2 / curveLength v ^ ((3 : ℤ) - 2 * (m : ℤ)) *
        sobolevWeight m v i

theorem triangleConformalFactor_def (m : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    triangleConformalFactor m w =
      (edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1) /
          (2 * curveLength (triangleEmbedAmbient w) ^ 3) +
        ∑ i : Fin 3,
          triangleDerivCoeff m w i ^ 2 /
              curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) *
            sobolevWeight m (triangleEmbedAmbient w) i := by rfl

/-- Conformal identity $g_v^m((0, h, 0), (0, k, 0)) = f_m(w) \langle h, k \rangle_{\mathbb{R}}$
for all $m \in \mathbb{N}$ and $w, h, k \in \mathbb{R}^2$. -/
theorem sobolevForm_triangleEmbedAmbient (m : ℕ) (w h k : EuclideanSpace ℝ (Fin 2)) :
    sobolevForm m (triangleEmbedAmbient w) (triangleTangentLift h) (triangleTangentLift k) =
      triangleConformalFactor m w * ⟪h, k⟫_ℝ := by
  rw [sobolevForm_apply, triangleConformalFactor_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [triangleTangentLift_zero, triangleTangentLift_one, triangleTangentLift_two,
    inner_zero_left, zero_div, zero_mul, zero_add, cyclicPrev_one_fin3,
    arcLengthDeriv_triangleEmbedAmbient, real_inner_smul_left, real_inner_smul_right]
  ring

theorem triangleConformalFactor_eq_sobolevForm_single (m : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    triangleConformalFactor m w =
      sobolevForm m (triangleEmbedAmbient w)
        (triangleTangentLift triangleVertexZero) (triangleTangentLift triangleVertexZero) := by
  rw [sobolevForm_triangleEmbedAmbient, real_inner_self_eq_norm_sq, norm_triangleVertexZero]
  ring

/-- Global strict positivity $f_m(w) > 0$ for all $m \in \mathbb{N}$ and $w \in \mathbb{R}^2$. -/
theorem triangleConformalFactor_pos (m : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    0 < triangleConformalFactor m w := by
  rw [triangleConformalFactor_def]
  have he : 2 ≤ edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1 :=
    two_le_edgeLength_zero_add_one w
  have hL : 0 < curveLength (triangleEmbedAmbient w) :=
    curveLength_triangleEmbedAmbient_pos w
  have hl2 : 0 < (edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1) /
      (2 * curveLength (triangleEmbedAmbient w) ^ 3) :=
    div_pos (by linarith) (by positivity)
  have hsum : 0 ≤ ∑ i : Fin 3,
      triangleDerivCoeff m w i ^ 2 /
          curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) *
        sobolevWeight m (triangleEmbedAmbient w) i :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (div_nonneg (sq_nonneg _) (zpow_nonneg hL.le _))
        (sobolevWeight_nonneg m (triangleEmbedAmbient w) i)
  linarith

/-- Smoothness of the conformal factor $f_m$ on `NormalizedTriangles`. -/
theorem contMDiff_triangleConformalFactor {k : ℕ∞ω} (m : ℕ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) k
      (fun w : NormalizedTriangles ↦ triangleConformalFactor m (w : EuclideanSpace ℝ (Fin 2))) := by
  intro w
  have hform : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, CurveAmbient 2 3 →L[ℝ] CurveAmbient 2 3 →L[ℝ] ℝ) k
      (fun x : NormalizedTriangles ↦ sobolevFormCLM m (triangleEmbed x : CurveAmbient 2 3)) w :=
    (contDiffAt_sobolevFormCLM (k := k) m (triangleEmbed w).vertex_ne_next).contMDiffAt.comp w
      ((DiscreteRegularCurves.contMDiff_coe.comp contMDiff_triangleEmbed) w)
  let u₀ : CurveAmbient 2 3 := triangleTangentLift triangleVertexZero
  have heval1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, CurveAmbient 2 3 →L[ℝ] ℝ) k
      (fun x : NormalizedTriangles ↦ sobolevFormCLM m (triangleEmbed x : CurveAmbient 2 3) u₀) w :=
    hform.clm_apply contMDiffAt_const
  have heval2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) k
      (fun x : NormalizedTriangles ↦
        sobolevFormCLM m (triangleEmbed x : CurveAmbient 2 3) u₀ u₀) w :=
    heval1.clm_apply contMDiffAt_const
  refine heval2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [u₀, triangleConformalFactor_eq_sobolevForm_single]

/-- Standard Euclidean Riemannian metric restricted to the open submanifold
`NormalizedTriangles`. -/
@[nolint defsWithUnderscore]
def normalizedTrianglesEuclideanMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun w : NormalizedTriangles ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w) :=
  TauCeti.Manifold.contMDiffRiemannianMetricOpen
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞) normalizedTrianglesOpens

@[simp] theorem normalizedTrianglesEuclideanMetric_inner (w : NormalizedTriangles)
    (h k : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w) :
    normalizedTrianglesEuclideanMetric.inner w h k =
      ⟪tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w h,
        tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) w k⟫_ℝ := by
  let y : normalizedTrianglesOpens := w
  have hr := TauCeti.Manifold.contMDiffRiemannianMetricOpen_inner
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞) normalizedTrianglesOpens y h k
  have eh := TauCeti.Manifold.tangentSpaceOpenEquiv_apply
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) y h
  have ek := TauCeti.Manifold.tangentSpaceOpenEquiv_apply
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) y k
  rw [eh, ek] at hr
  exact hr

/-- Pulling back the $m$-th order Sobolev metric $g^m$ along `triangleEmbed` yields the Euclidean
metric on `NormalizedTriangles` conformally rescaled by `triangleConformalFactor m`. -/
theorem pullback_sobolevMetric_triangleEmbed (m : ℕ) :
    (sobolevMetric 2 3 m).pullback triangleEmbed
        (contMDiff_triangleEmbed (k := (∞ : ℕ∞ω) + 1)) mfderiv_triangleEmbed_injective =
      normalizedTrianglesEuclideanMetric.rescale
        (fun w : NormalizedTriangles ↦ triangleConformalFactor m (w : EuclideanSpace ℝ (Fin 2)))
        (contMDiff_triangleConformalFactor m)
        (fun w ↦ triangleConformalFactor_pos m (w : EuclideanSpace ℝ (Fin 2))) := by
  ext w h k
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
    Bundle.ContMDiffRiemannianMetric.rescale_inner, sobolevMetric_inner,
    normalizedTrianglesEuclideanMetric_inner, tangentSpaceCastModel_mfderiv_triangleEmbed,
    tangentSpaceCastModel_mfderiv_triangleEmbed, coe_triangleEmbed,
    sobolevForm_triangleEmbedAmbient]

theorem pullback_sobolevMetric_mem_conformalClass (m : ℕ) :
    (sobolevMetric 2 3 m).pullback triangleEmbed
        (contMDiff_triangleEmbed (k := (∞ : ℕ∞ω) + 1)) mfderiv_triangleEmbed_injective ∈
      normalizedTrianglesEuclideanMetric.conformalClass := by
  rw [pullback_sobolevMetric_triangleEmbed]
  exact Bundle.ContMDiffRiemannianMetric.rescale_mem_conformalClass
    (g := normalizedTrianglesEuclideanMetric)

/-- Ambient closed-form expression for $f_0(w)$, valid for every $w \in \mathbb{R}^2$. -/
theorem triangleConformalFactor_zero_ambient (w : EuclideanSpace ℝ (Fin 2)) :
    triangleConformalFactor 0 w =
      (edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1) /
        curveLength (triangleEmbedAmbient w) ^ 3 := by
  rw [triangleConformalFactor_def, Fin.sum_univ_three]
  have heven : Even (0 : ℕ) := Even.zero
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [triangleDerivCoeff_zero, ite_eq_right_iff.mpr fun h ↦ absurd h h01,
    triangleDerivCoeff_zero, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    triangleDerivCoeff_zero, ite_eq_right_iff.mpr fun h ↦ absurd h h21,
    sobolevWeight_of_even heven, sobolevWeight_of_even heven, cyclicPrev_one_fin3]
  have hz : curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * ((0 : ℕ) : ℤ)) =
      curveLength (triangleEmbedAmbient w) ^ 3 := by norm_num
  rw [hz]
  ring

/-- Closed-form expression for the zeroth-order conformal factor:
$f_0(w) = \frac{|e_0(v)| + |e_1(v)|}{l(v)^3}$. -/
theorem triangleConformalFactor_zero (w : NormalizedTriangles) :
    triangleConformalFactor 0 w =
      (edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1) /
        curveLength (triangleEmbedAmbient w) ^ 3 :=
  triangleConformalFactor_zero_ambient w

private theorem triangleDerivCoeff_one_zero (w : EuclideanSpace ℝ (Fin 2)) :
    triangleDerivCoeff 1 w 0 = (edgeLength (triangleEmbedAmbient w) 0)⁻¹ := by
  rw [triangleDerivCoeff_succ_of_odd odd_one, cyclicNext_zero_fin3, triangleDerivCoeff_zero,
    triangleDerivCoeff_zero]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr fun h ↦ absurd h h01]
  ring

private theorem triangleDerivCoeff_one_one (w : EuclideanSpace ℝ (Fin 2)) :
    triangleDerivCoeff 1 w 1 = -(edgeLength (triangleEmbedAmbient w) 1)⁻¹ := by
  rw [triangleDerivCoeff_succ_of_odd odd_one, cyclicNext_one_fin3, triangleDerivCoeff_zero,
    triangleDerivCoeff_zero]
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h21, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  ring

private theorem triangleDerivCoeff_one_two (w : EuclideanSpace ℝ (Fin 2)) :
    triangleDerivCoeff 1 w 2 = 0 := by
  rw [triangleDerivCoeff_succ_of_odd odd_one, cyclicNext_two_fin3, triangleDerivCoeff_zero,
    triangleDerivCoeff_zero]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01, ite_eq_right_iff.mpr fun h ↦ absurd h h21]
  ring

/-- Closed-form expression for the first-order conformal factor on `NormalizedTriangles`:
$f_1(w) = \frac{|e_0(v)| + |e_1(v)|}{2 l(v)^3} +
\left(\frac{1}{|e_0(v)|} + \frac{1}{|e_1(v)|}\right)\frac{1}{l(v)}$. -/
theorem triangleConformalFactor_one (w : NormalizedTriangles) :
    triangleConformalFactor 1 w =
      (edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1) /
          (2 * curveLength (triangleEmbedAmbient w) ^ 3) +
        (1 / edgeLength (triangleEmbedAmbient w) 0 +
            1 / edgeLength (triangleEmbedAmbient w) 1) *
          (1 / curveLength (triangleEmbedAmbient w)) := by
  have he₀ : edgeLength (triangleEmbedAmbient w) 0 ≠ 0 :=
    (edgeLength_triangleEmbed_zero_pos w).ne'
  have he₁ : edgeLength (triangleEmbedAmbient w) 1 ≠ 0 :=
    (edgeLength_triangleEmbed_one_pos w).ne'
  have hL : curveLength (triangleEmbedAmbient w) ≠ 0 :=
    (curveLength_triangleEmbedAmbient_pos w).ne'
  rw [triangleConformalFactor_def, Fin.sum_univ_three, triangleDerivCoeff_one_zero,
    triangleDerivCoeff_one_one, triangleDerivCoeff_one_two, sobolevWeight_of_odd odd_one,
    sobolevWeight_of_odd odd_one, sobolevWeight_of_odd odd_one]
  have hzpow : curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * ((1 : ℕ) : ℤ)) =
      curveLength (triangleEmbedAmbient w) := by norm_num
  rw [hzpow]
  field_simp [he₀, he₁, hL]
  ring

/-- Closed-form expression for the second-order conformal factor on `NormalizedTriangles`:
$f_2(w) = \frac{|e_0| + |e_1|}{2 l^3} + \left(\frac{2}{|e_0|^2(|e_0| + 2)} +
\frac{2(|e_0| + |e_1|)}{|e_0|^2 |e_1|^2} + \frac{2}{|e_1|^2(|e_1| + 2)}\right) l$. -/
theorem triangleConformalFactor_two (w : NormalizedTriangles) :
    triangleConformalFactor 2 w =
      (edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1) /
          (2 * curveLength (triangleEmbedAmbient w) ^ 3) +
        (2 / (edgeLength (triangleEmbedAmbient w) 0 ^ 2 *
              (edgeLength (triangleEmbedAmbient w) 0 + 2)) +
            2 * (edgeLength (triangleEmbedAmbient w) 0 +
                edgeLength (triangleEmbedAmbient w) 1) /
              (edgeLength (triangleEmbedAmbient w) 0 ^ 2 *
                edgeLength (triangleEmbedAmbient w) 1 ^ 2) +
            2 / (edgeLength (triangleEmbedAmbient w) 1 ^ 2 *
              (edgeLength (triangleEmbedAmbient w) 1 + 2))) *
          curveLength (triangleEmbedAmbient w) := by
  let e₀ := edgeLength (triangleEmbedAmbient w) 0
  let e₁ := edgeLength (triangleEmbedAmbient w) 1
  let L := curveLength (triangleEmbedAmbient w)
  have he₀_pos : 0 < e₀ := edgeLength_triangleEmbed_zero_pos w
  have he₁_pos : 0 < e₁ := edgeLength_triangleEmbed_one_pos w
  have hL_pos : 0 < L := curveLength_triangleEmbedAmbient_pos w
  have heven2 : Even (1 + 1) := by decide
  have hc0 : triangleDerivCoeff 2 w 0 = 2 / (e₀ * (e₀ + 2)) := by
    rw [triangleDerivCoeff_succ_of_even (m := 1) heven2, cyclicPrev_zero_fin3,
      edgeLength_triangleEmbedAmbient_two, triangleDerivCoeff_one_zero,
      triangleDerivCoeff_one_two]
    change ((e₀ + 2) / 2)⁻¹ * (e₀⁻¹ - 0) = 2 / (e₀ * (e₀ + 2))
    field_simp [he₀_pos.ne', (show e₀ + 2 ≠ 0 by linarith)]; ring
  have hc1 : triangleDerivCoeff 2 w 1 = -(2 / (e₀ * e₁)) := by
    rw [triangleDerivCoeff_succ_of_even (m := 1) heven2, cyclicPrev_one_fin3,
      triangleDerivCoeff_one_one, triangleDerivCoeff_one_zero]
    change ((e₁ + e₀) / 2)⁻¹ * (-e₁⁻¹ - e₀⁻¹) = -(2 / (e₀ * e₁))
    field_simp [he₀_pos.ne', he₁_pos.ne', (show e₁ + e₀ ≠ 0 by linarith)]
    ring
  have hc2 : triangleDerivCoeff 2 w 2 = 2 / (e₁ * (e₁ + 2)) := by
    rw [triangleDerivCoeff_succ_of_even (m := 1) heven2, cyclicPrev_two_fin3,
      edgeLength_triangleEmbedAmbient_two, triangleDerivCoeff_one_two,
      triangleDerivCoeff_one_one]
    change ((2 + e₁) / 2)⁻¹ * (0 - -e₁⁻¹) = 2 / (e₁ * (e₁ + 2))
    field_simp [he₁_pos.ne', (show e₁ + 2 ≠ 0 by linarith), (show 2 + e₁ ≠ 0 by linarith)]
    ring
  rw [triangleConformalFactor_def, Fin.sum_univ_three, hc0, hc1, hc2,
    sobolevWeight_of_even heven2, sobolevWeight_of_even heven2, sobolevWeight_of_even heven2,
    cyclicPrev_zero_fin3, cyclicPrev_one_fin3, cyclicPrev_two_fin3,
    edgeLength_triangleEmbedAmbient_two]
  change (e₀ + e₁) / (2 * L ^ 3) +
      ((2 / (e₀ * (e₀ + 2))) ^ 2 / L ^ ((3 : ℤ) - 2 * ((2 : ℕ) : ℤ)) * ((e₀ + 2) / 2) +
        (-(2 / (e₀ * e₁))) ^ 2 / L ^ ((3 : ℤ) - 2 * ((2 : ℕ) : ℤ)) * ((e₁ + e₀) / 2) +
        (2 / (e₁ * (e₁ + 2))) ^ 2 / L ^ ((3 : ℤ) - 2 * ((2 : ℕ) : ℤ)) * ((2 + e₁) / 2)) =
    (e₀ + e₁) / (2 * L ^ 3) +
      (2 / (e₀ ^ 2 * (e₀ + 2)) + 2 * (e₀ + e₁) / (e₀ ^ 2 * e₁ ^ 2) +
        2 / (e₁ ^ 2 * (e₁ + 2))) * L
  have hzpow : L ^ ((3 : ℤ) - 2 * ((2 : ℕ) : ℤ)) = L⁻¹ := by simp
  rw [hzpow]
  field_simp [he₀_pos.ne', he₁_pos.ne', hL_pos.ne',
    (show e₀ + 2 ≠ 0 by linarith), (show e₁ + 2 ≠ 0 by linarith)]
  ring

private def tauOdd : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

private def tauEven : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

private theorem triangleDerivCoeff_of_swap_edges {w w' : EuclideanSpace ℝ (Fin 2)}
    (he0 : edgeLength (triangleEmbedAmbient w') 0 = edgeLength (triangleEmbedAmbient w) 1)
    (he1 : edgeLength (triangleEmbedAmbient w') 1 = edgeLength (triangleEmbedAmbient w) 0) :
    ∀ (m : ℕ) (i : Fin 3),
      triangleDerivCoeff m w' i =
        if Odd m then -triangleDerivCoeff m w (tauOdd i)
        else triangleDerivCoeff m w (tauEven i) := by
  intro m
  induction m with
  | zero =>
    refine forall_fin3 ?_ ?_ ?_ <;> simp [tauEven]
  | succ m ih =>
    by_cases hm1 : Odd (m + 1)
    · have hm_even : Even m := Nat.Odd.sub_odd hm1 odd_one
      have hm_nodd : ¬ Odd m := Nat.not_odd_iff_even.mpr hm_even
      refine forall_fin3 ?_ ?_ ?_
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h, triangleDerivCoeff_succ_of_odd hm1,
          cyclicNext_zero_fin3, ih 1, ih 0, ite_eq_right_iff.mpr fun h ↦ absurd h hm_nodd,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm_nodd, he0]
        change _ = -triangleDerivCoeff (m + 1) w 1
        rw [triangleDerivCoeff_succ_of_odd hm1, cyclicNext_one_fin3]
        dsimp [tauEven]; ring
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h, triangleDerivCoeff_succ_of_odd hm1,
          cyclicNext_one_fin3, ih 2, ih 1, ite_eq_right_iff.mpr fun h ↦ absurd h hm_nodd,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm_nodd, he1]
        change _ = -triangleDerivCoeff (m + 1) w 0
        rw [triangleDerivCoeff_succ_of_odd hm1, cyclicNext_zero_fin3]
        dsimp [tauEven]; ring
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h, triangleDerivCoeff_succ_of_odd hm1,
          cyclicNext_two_fin3, ih 0, ih 2, ite_eq_right_iff.mpr fun h ↦ absurd h hm_nodd,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm_nodd, edgeLength_triangleEmbedAmbient_two]
        change _ = -triangleDerivCoeff (m + 1) w 2
        rw [triangleDerivCoeff_succ_of_odd hm1, cyclicNext_two_fin3,
          edgeLength_triangleEmbedAmbient_two]
        dsimp [tauEven]; ring
    · have hm1_even : Even (m + 1) := Nat.not_odd_iff_even.mp hm1
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with hev | hod
        · exact absurd hev.add_one hm1
        · exact hod
      refine forall_fin3 ?_ ?_ ?_
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1, triangleDerivCoeff_succ_of_even hm1_even,
          cyclicPrev_zero_fin3, ih 0, ih 2, ite_eq_left_iff.mpr fun h ↦ absurd hm_odd h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm_odd h, he0, edgeLength_triangleEmbedAmbient_two]
        change _ = triangleDerivCoeff (m + 1) w 2
        rw [triangleDerivCoeff_succ_of_even hm1_even, cyclicPrev_two_fin3,
          edgeLength_triangleEmbedAmbient_two]
        dsimp [tauOdd]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1, triangleDerivCoeff_succ_of_even hm1_even,
          cyclicPrev_one_fin3, ih 1, ih 0, ite_eq_left_iff.mpr fun h ↦ absurd hm_odd h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm_odd h, he1, he0]
        change _ = triangleDerivCoeff (m + 1) w 1
        rw [triangleDerivCoeff_succ_of_even hm1_even, cyclicPrev_one_fin3]
        dsimp [tauOdd]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm1, triangleDerivCoeff_succ_of_even hm1_even,
          cyclicPrev_two_fin3, ih 2, ih 1, ite_eq_left_iff.mpr fun h ↦ absurd hm_odd h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm_odd h, he1, edgeLength_triangleEmbedAmbient_two]
        change _ = triangleDerivCoeff (m + 1) w 0
        rw [triangleDerivCoeff_succ_of_even hm1_even, cyclicPrev_zero_fin3,
          edgeLength_triangleEmbedAmbient_two]
        dsimp [tauOdd]; ring

private theorem triangleConformalFactor_eq_of_swap_edges {w w' : EuclideanSpace ℝ (Fin 2)}
    (he0 : edgeLength (triangleEmbedAmbient w') 0 = edgeLength (triangleEmbedAmbient w) 1)
    (he1 : edgeLength (triangleEmbedAmbient w') 1 = edgeLength (triangleEmbedAmbient w) 0)
    (m : ℕ) :
    triangleConformalFactor m w' = triangleConformalFactor m w := by
  have hL : curveLength (triangleEmbedAmbient w') = curveLength (triangleEmbedAmbient w) := by
    rw [curveLength_apply, curveLength_apply, Fin.sum_univ_three, Fin.sum_univ_three, he0, he1,
      edgeLength_triangleEmbedAmbient_two, edgeLength_triangleEmbedAmbient_two]
    ring
  have hc := triangleDerivCoeff_of_swap_edges he0 he1 m
  rw [triangleConformalFactor_def, triangleConformalFactor_def, Fin.sum_univ_three,
    Fin.sum_univ_three, he0, he1, hL, hc 0, hc 1, hc 2]
  by_cases hm : Odd m
  · simp only [hm, ↓reduceIte, sobolevWeight_of_odd hm, he0, he1,
      edgeLength_triangleEmbedAmbient_two]
    dsimp [tauOdd]; ring
  · have hev : Even m := Nat.not_odd_iff_even.mp hm
    simp only [hm, ↓reduceIte, sobolevWeight_of_even hev, cyclicPrev_zero_fin3,
      cyclicPrev_one_fin3, cyclicPrev_two_fin3, he0, he1, edgeLength_triangleEmbedAmbient_two]
    dsimp [tauEven]; ring

/-- Point reflection $w \mapsto -w$ swaps the pinned vertices $(1, 0)$ and $(-1, 0)$ and preserves
`triangleConformalFactor m` for every $m \in \mathbb{N}$. -/
@[simp] theorem triangleConformalFactor_neg (m : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    triangleConformalFactor m (-w) = triangleConformalFactor m w := by
  refine triangleConformalFactor_eq_of_swap_edges ?_ ?_ m
  · rw [edgeLength_triangleEmbedAmbient_zero, edgeLength_triangleEmbedAmbient_one,
      triangleVertexTwo_eq_neg_vertexZero]
    congr 1; abel
  · rw [edgeLength_triangleEmbedAmbient_one, edgeLength_triangleEmbedAmbient_zero,
      triangleVertexTwo_eq_neg_vertexZero]
    congr 1; abel

/-- Reflection $(w_0, w_1) \mapsto (-w_0, w_1)$ across the vertical axis in $\mathbb{R}^2$. -/
@[nolint defsWithUnderscore]
def triangleReflectX (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-w 0, w 1]

theorem triangleReflectX_def (w : EuclideanSpace ℝ (Fin 2)) :
    triangleReflectX w = WithLp.toLp 2 ![-w 0, w 1] := by rfl

@[simp] theorem triangleReflectX_zero (w : EuclideanSpace ℝ (Fin 2)) :
    triangleReflectX w 0 = -w 0 := by rfl

@[simp] theorem triangleReflectX_one (w : EuclideanSpace ℝ (Fin 2)) :
    triangleReflectX w 1 = w 1 := by rfl

/-- Reflection across the vertical axis swaps $|e_0|$ and $|e_1|$ and preserves
`triangleConformalFactor m` for every $m \in \mathbb{N}$. -/
@[simp] theorem triangleConformalFactor_reflectX (m : ℕ) (w : EuclideanSpace ℝ (Fin 2)) :
    triangleConformalFactor m (triangleReflectX w) = triangleConformalFactor m w := by
  have hnorm_sq : ∀ u v : EuclideanSpace ℝ (Fin 2),
      u 0 ^ 2 + u 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 → ‖u‖ = ‖v‖ := by
    intro u v hsq
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hsq]
  refine triangleConformalFactor_eq_of_swap_edges ?_ ?_ m
  · rw [edgeLength_triangleEmbedAmbient_zero, edgeLength_triangleEmbedAmbient_one]
    apply hnorm_sq; simp; ring
  · rw [edgeLength_triangleEmbedAmbient_one, edgeLength_triangleEmbedAmbient_zero]
    apply hnorm_sq; simp; ring

/-! ### 3. Singularity Asymptotics as $r = |e_0(v)| \to 0^+$ -/

/-- As $w \to (1, 0)$ with $w \ne (1, 0)$, the first edge length $|e_0(v)| = \|w - (1, 0)\|$
tends to $0$. -/
theorem tendsto_edgeLength_zero_at_vertexZero :
    Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ edgeLength (triangleEmbedAmbient w) 0)
      (𝓝[≠] triangleVertexZero) (𝓝 0) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - triangleVertexZero‖) :=
    (continuous_id.sub continuous_const).norm
  have hc : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖w - triangleVertexZero‖)
      (𝓝 triangleVertexZero) (𝓝 ‖triangleVertexZero - triangleVertexZero‖) := hcont.continuousAt
  rw [sub_self, norm_zero] at hc
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr fun w ↦
    (edgeLength_triangleEmbedAmbient_zero w).symm

/-- As $w \to (1, 0)$ with $w \ne (1, 0)$, the second edge length $|e_1(v)| = \|(-1, 0) - w\|$
satisfies $|e_1(v)| = 2 + o(1)$. -/
theorem tendsto_edgeLength_one_at_vertexZero :
    Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ edgeLength (triangleEmbedAmbient w) 1)
      (𝓝[≠] triangleVertexZero) (𝓝 2) := by
  have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖triangleVertexTwo - w‖) :=
    (continuous_const.sub continuous_id).norm
  have hc : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖triangleVertexTwo - w‖)
      (𝓝 triangleVertexZero) (𝓝 ‖triangleVertexTwo - triangleVertexZero‖) := hcont.continuousAt
  rw [norm_triangleVertexTwo_sub_vertexZero] at hc
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr fun w ↦
    (edgeLength_triangleEmbedAmbient_one w).symm

/-- As $w \to (1, 0)$ with $w \ne (1, 0)$, the total perimeter $l(v)$ tends to $4$. -/
theorem tendsto_curveLength_at_vertexZero :
    Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ curveLength (triangleEmbedAmbient w))
      (𝓝[≠] triangleVertexZero) (𝓝 4) := by
  have h := (tendsto_edgeLength_zero_at_vertexZero.add tendsto_edgeLength_one_at_vertexZero).add
    (tendsto_const_nhds (x := (2 : ℝ)))
  rw [show ((0 : ℝ) + 2 + 2) = 4 by norm_num] at h
  exact h.congr fun w ↦ by
    rw [curveLength_triangleEmbedAmbient, edgeLength_triangleEmbedAmbient_zero,
      edgeLength_triangleEmbedAmbient_one]

/-- Exact asymptotic constant $C_m > 0$ in $f_m(w) = (C_m + o(1)) / r^m$ as $r = |e_0(v)| \to 0^+$:
$C_0 = 1 / 32$ and $C_m = 2^{5m - 7}$ for all $m \ge 1$ ($C_1 = 1 / 4$, $C_2 = 8$). -/
@[nolint defsWithUnderscore]
def triangleSingularityConst (m : ℕ) : ℝ :=
  if m = 0 then 1 / 32 else (2 : ℝ) ^ ((5 : ℤ) * (m : ℤ) - 7)

theorem triangleSingularityConst_def (m : ℕ) :
    triangleSingularityConst m =
      if m = 0 then 1 / 32 else (2 : ℝ) ^ ((5 : ℤ) * (m : ℤ) - 7) := by rfl

@[simp] theorem triangleSingularityConst_zero : triangleSingularityConst 0 = 1 / 32 := by rfl

@[simp] theorem triangleSingularityConst_one : triangleSingularityConst 1 = 1 / 4 := by
  rw [triangleSingularityConst_def]; norm_num

@[simp] theorem triangleSingularityConst_two : triangleSingularityConst 2 = 8 := by
  rw [triangleSingularityConst_def]; norm_num

theorem triangleSingularityConst_pos (m : ℕ) : 0 < triangleSingularityConst m := by
  rw [triangleSingularityConst_def]
  split_ifs
  · norm_num
  · positivity

private theorem eventually_edgeLength_zero_ne_zero :
    ∀ᶠ w : EuclideanSpace ℝ (Fin 2) in 𝓝[≠] triangleVertexZero,
      edgeLength (triangleEmbedAmbient w) 0 ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [edgeLength_triangleEmbedAmbient_zero]
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw)

private theorem tendsto_scaled_even_of_odd (j : ℕ)
    (ih0 : Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 1) w 0)
      (𝓝[≠] triangleVertexZero) (𝓝 ((-2 : ℝ) ^ j)))
    (ih1 : ∃ b₁ : ℝ, Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ j * triangleDerivCoeff (2 * j + 1) w 1)
      (𝓝[≠] triangleVertexZero) (𝓝 b₁))
    (ih2 : ∃ b₂ : ℝ, Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ j * triangleDerivCoeff (2 * j + 1) w 2)
      (𝓝[≠] triangleVertexZero) (𝓝 b₂)) :
    Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 2) w 0)
        (𝓝[≠] triangleVertexZero) (𝓝 ((-2 : ℝ) ^ j)) ∧
      Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 2) w 1)
        (𝓝[≠] triangleVertexZero) (𝓝 (-((-2 : ℝ) ^ j))) ∧
      Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 2) w 2)
        (𝓝[≠] triangleVertexZero) (𝓝 0) := by
  obtain ⟨b₁, hb₁⟩ := ih1
  obtain ⟨b₂, hb₂⟩ := ih2
  have ih1' : Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 1) w 1)
      (𝓝[≠] triangleVertexZero) (𝓝 0) := by
    have h := tendsto_edgeLength_zero_at_vertexZero.mul hb₁
    rw [zero_mul] at h
    exact h.congr fun w ↦ by rw [pow_succ']; ring
  have ih2' : Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 1) w 2)
      (𝓝[≠] triangleVertexZero) (𝓝 0) := by
    have h := tendsto_edgeLength_zero_at_vertexZero.mul hb₂
    rw [zero_mul] at h
    exact h.congr fun w ↦ by rw [pow_succ']; ring
  have heven : Even ((2 * j + 1) + 1) := ⟨j + 1, by ring⟩
  refine ⟨?_, ?_, ?_⟩
  · have hden : Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          ((edgeLength (triangleEmbedAmbient w) 0 + 2) / 2)⁻¹)
        (𝓝[≠] triangleVertexZero) (𝓝 1) := by
      have h := ((tendsto_edgeLength_zero_at_vertexZero.add
        (tendsto_const_nhds (x := (2 : ℝ)))).div_const 2).inv₀ (by norm_num)
      rwa [show (((0 : ℝ) + 2) / 2)⁻¹ = 1 by norm_num] at h
    have h := hden.mul (ih0.sub ih2')
    rw [sub_zero, one_mul] at h
    exact h.congr fun w ↦ by
      rw [triangleDerivCoeff_succ_of_even (m := 2 * j + 1) heven, cyclicPrev_zero_fin3,
        edgeLength_triangleEmbedAmbient_two]
      ring
  · have hden : Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          ((edgeLength (triangleEmbedAmbient w) 1 +
            edgeLength (triangleEmbedAmbient w) 0) / 2)⁻¹)
        (𝓝[≠] triangleVertexZero) (𝓝 1) := by
      have h := ((tendsto_edgeLength_one_at_vertexZero.add
        tendsto_edgeLength_zero_at_vertexZero).div_const 2).inv₀ (by norm_num)
      rwa [show (((2 : ℝ) + 0) / 2)⁻¹ = 1 by norm_num] at h
    have h := hden.mul (ih1'.sub ih0)
    rw [zero_sub, one_mul] at h
    exact h.congr fun w ↦ by
      rw [triangleDerivCoeff_succ_of_even (m := 2 * j + 1) heven, cyclicPrev_one_fin3]
      ring
  · have hden : Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          ((2 + edgeLength (triangleEmbedAmbient w) 1) / 2)⁻¹)
        (𝓝[≠] triangleVertexZero) (𝓝 ((2 : ℝ)⁻¹)) := by
      have h := (((tendsto_const_nhds (x := (2 : ℝ))).add
        tendsto_edgeLength_one_at_vertexZero).div_const 2).inv₀ (by norm_num)
      rwa [show (((2 : ℝ) + 2) / 2)⁻¹ = (2 : ℝ)⁻¹ by norm_num] at h
    have h := hden.mul (ih2'.sub ih1')
    rw [sub_self, mul_zero] at h
    exact h.congr fun w ↦ by
      rw [triangleDerivCoeff_succ_of_even (m := 2 * j + 1) heven, cyclicPrev_two_fin3,
        edgeLength_triangleEmbedAmbient_two]
      ring

private theorem tendsto_scaled_triangleDerivCoeff_odd (j : ℕ) :
    Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 1) w 0)
        (𝓝[≠] triangleVertexZero) (𝓝 ((-2 : ℝ) ^ j)) ∧
      (∃ b₁ : ℝ, Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ j * triangleDerivCoeff (2 * j + 1) w 1)
        (𝓝[≠] triangleVertexZero) (𝓝 b₁)) ∧
      (∃ b₂ : ℝ, Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ j * triangleDerivCoeff (2 * j + 1) w 2)
        (𝓝[≠] triangleVertexZero) (𝓝 b₂)) := by
  induction j with
  | zero =>
    refine ⟨?_, ⟨-2⁻¹, ?_⟩, ⟨0, ?_⟩⟩
    · refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [eventually_edgeLength_zero_ne_zero] with w hr0
      change (1 : ℝ) = edgeLength (triangleEmbedAmbient w) 0 ^ 1 * triangleDerivCoeff 1 w 0
      rw [pow_one, triangleDerivCoeff_one_zero, mul_inv_cancel₀ hr0]
    · have h := (tendsto_edgeLength_one_at_vertexZero.inv₀ (by norm_num)).neg
      exact h.congr fun w ↦ by rw [pow_zero, one_mul, triangleDerivCoeff_one_one]
    · exact (tendsto_const_nhds (x := (0 : ℝ))).congr fun w ↦ by
        rw [pow_zero, one_mul, triangleDerivCoeff_one_two]
  | succ j ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    obtain ⟨hev0, hev1, hev2⟩ := tendsto_scaled_even_of_odd j ih0 ih1 ih2
    have hodd3 : Odd ((2 * j + 2) + 1) := ⟨j + 1, by ring⟩
    have hm3 : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by ring
    refine ⟨?_, ⟨2⁻¹ * (-2 : ℝ) ^ j, ?_⟩, ⟨2⁻¹ * (-2 : ℝ) ^ j, ?_⟩⟩
    · have h := hev1.sub hev0
      have hlim : -(-2 : ℝ) ^ j - (-2 : ℝ) ^ j = (-2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
      rw [hlim] at h
      refine h.congr' ?_
      filter_upwards [eventually_edgeLength_zero_ne_zero] with w hr0
      rw [hm3, triangleDerivCoeff_succ_of_odd (m := 2 * j + 2) hodd3, cyclicNext_zero_fin3,
        pow_succ]
      field_simp [hr0]; ring
    · have h := (tendsto_edgeLength_one_at_vertexZero.inv₀ (by norm_num)).mul (hev2.sub hev1)
      rw [zero_sub, neg_neg] at h
      exact h.congr fun w ↦ by
        rw [hm3, triangleDerivCoeff_succ_of_odd (m := 2 * j + 2) hodd3, cyclicNext_one_fin3]
        ring
    · have h := (tendsto_const_nhds (x := (2 : ℝ)⁻¹)).mul (hev0.sub hev2)
      rw [sub_zero] at h
      exact h.congr fun w ↦ by
        rw [hm3, triangleDerivCoeff_succ_of_odd (m := 2 * j + 2) hodd3, cyclicNext_two_fin3,
          edgeLength_triangleEmbedAmbient_two]
        ring

private theorem tendsto_scaled_triangleDerivCoeff_even (j : ℕ) :
    Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 2) w 0)
        (𝓝[≠] triangleVertexZero) (𝓝 ((-2 : ℝ) ^ j)) ∧
      Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 2) w 1)
        (𝓝[≠] triangleVertexZero) (𝓝 (-((-2 : ℝ) ^ j))) ∧
      Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1) * triangleDerivCoeff (2 * j + 2) w 2)
        (𝓝[≠] triangleVertexZero) (𝓝 0) := by
  obtain ⟨ih0, ih1, ih2⟩ := tendsto_scaled_triangleDerivCoeff_odd j
  exact tendsto_scaled_even_of_odd j ih0 ih1 ih2

/-- Zeroth-order conformal factor limit: $f_0(w) \to \frac{1}{32}$ as $w \to (1, 0)$ with
$w \ne (1, 0)$. -/
theorem tendsto_triangleConformalFactor_zero :
    Tendsto (triangleConformalFactor 0) (𝓝[≠] triangleVertexZero) (𝓝 (1 / 32 : ℝ)) := by
  have h := (tendsto_edgeLength_zero_at_vertexZero.add tendsto_edgeLength_one_at_vertexZero).div
    (tendsto_curveLength_at_vertexZero.pow 3) (by norm_num)
  rw [show ((0 : ℝ) + 2) / 4 ^ 3 = 1 / 32 by norm_num] at h
  exact h.congr fun w ↦ (triangleConformalFactor_zero_ambient w).symm

private theorem neg_two_pow_sq_eq_zpow (j : ℕ) :
    ((-2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ ((2 : ℤ) * (j : ℤ)) := by
  calc
    ((-2 : ℝ) ^ j) ^ 2 = (-2 : ℝ) ^ (j * 2) := (pow_mul (-2 : ℝ) j 2).symm
    _ = ((-2 : ℝ) ^ 2) ^ j := by rw [mul_comm j 2, pow_mul]
    _ = ((2 : ℝ) ^ 2) ^ j := by norm_num
    _ = (2 : ℝ) ^ (2 * j) := (pow_mul (2 : ℝ) 2 j).symm
    _ = (2 : ℝ) ^ ((2 : ℤ) * (j : ℤ)) := by rw [← zpow_natCast]; push_cast; rfl

/-- General $m$-th order singularity law: as $w \to (1, 0)$ with $w \ne (1, 0)$,
$|e_0(v)|^m f_m(w) \to C_m$ where $C_m = \mathrm{triangleSingularityConst}\, m > 0$. -/
theorem tendsto_pow_mul_triangleConformalFactor (m : ℕ) :
    Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ m * triangleConformalFactor m w)
      (𝓝[≠] triangleVertexZero) (𝓝 (triangleSingularityConst m)) := by
  rcases m with _ | m'
  · simpa [triangleSingularityConst_zero] using tendsto_triangleConformalFactor_zero
  · set m := m' + 1
    have hm_ne : m ≠ 0 := Nat.succ_ne_zero m'
    have hl2 : Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          edgeLength (triangleEmbedAmbient w) 0 ^ m *
            ((edgeLength (triangleEmbedAmbient w) 0 + edgeLength (triangleEmbedAmbient w) 1) /
              (2 * curveLength (triangleEmbedAmbient w) ^ 3)))
        (𝓝[≠] triangleVertexZero) (𝓝 0) := by
      have hr_pow : Tendsto
          (fun w : EuclideanSpace ℝ (Fin 2) ↦ edgeLength (triangleEmbedAmbient w) 0 ^ m)
          (𝓝[≠] triangleVertexZero) (𝓝 0) := by
        simpa [zero_pow hm_ne] using tendsto_edgeLength_zero_at_vertexZero.pow m
      have hfrac := (tendsto_edgeLength_zero_at_vertexZero.add
        tendsto_edgeLength_one_at_vertexZero).div
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_curveLength_at_vertexZero.pow 3))
        (by norm_num)
      simpa using hr_pow.mul hfrac
    have hLzpow : ∀ p : ℤ, Tendsto
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ curveLength (triangleEmbedAmbient w) ^ p)
        (𝓝[≠] triangleVertexZero) (𝓝 ((4 : ℝ) ^ p)) := fun p ↦
      tendsto_curveLength_at_vertexZero.zpow₀ p (Or.inl (by norm_num))
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨j, hj⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hm_eq : m = 2 * j + 2 := by omega
      obtain ⟨hc0, hc1, hc2⟩ := tendsto_scaled_triangleDerivCoeff_even j
      have heven : Even m := ⟨j + 1, hk⟩
      set p : ℤ := (3 : ℤ) - 2 * (m : ℤ)
      have hLp_ne : (4 : ℝ) ^ p ≠ 0 := zpow_ne_zero p (by norm_num)
      have hs0 := ((hc0.pow 2).div (hLzpow p) hLp_ne).mul
        (((tendsto_edgeLength_zero_at_vertexZero.add
          (tendsto_const_nhds (x := (2 : ℝ)))).div_const 2))
      have hs1 := ((hc1.pow 2).div (hLzpow p) hLp_ne).mul
        (((tendsto_edgeLength_one_at_vertexZero.add
          tendsto_edgeLength_zero_at_vertexZero).div_const 2))
      have hs2 := ((hc2.pow 2).div (hLzpow p) hLp_ne).mul
        ((((tendsto_const_nhds (x := (2 : ℝ))).add
          tendsto_edgeLength_one_at_vertexZero).div_const 2))
      have htot := hl2.add ((hs0.add hs1).add hs2)
      have hval : (0 : ℝ) +
          (((((-2 : ℝ) ^ j) ^ 2 / (4 : ℝ) ^ p * ((0 + 2) / 2) +
              (-(-2 : ℝ) ^ j) ^ 2 / (4 : ℝ) ^ p * ((2 + 0) / 2)) +
            0 ^ 2 / (4 : ℝ) ^ p * ((2 + 2) / 2))) =
          triangleSingularityConst m := by
        rw [triangleSingularityConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne]
        have h4p : (4 : ℝ) ^ p = (2 : ℝ) ^ ((2 : ℤ) * p) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        rw [neg_sq, neg_two_pow_sq_eq_zpow, h4p]
        simp only [zero_add, add_zero, zero_pow two_ne_zero, zero_div, zero_mul]
        calc
          (2 : ℝ) ^ ((2 : ℤ) * (j : ℤ)) / (2 : ℝ) ^ ((2 : ℤ) * p) * (2 / 2) +
              (2 : ℝ) ^ ((2 : ℤ) * (j : ℤ)) / (2 : ℝ) ^ ((2 : ℤ) * p) * (2 / 2)
            = (2 : ℝ) ^ (1 : ℤ) *
                ((2 : ℝ) ^ ((2 : ℤ) * (j : ℤ)) / (2 : ℝ) ^ ((2 : ℤ) * p)) := by norm_num; ring
          _ = (2 : ℝ) ^ ((1 : ℤ) + ((2 : ℤ) * (j : ℤ) - (2 : ℤ) * p)) := by
              rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
                ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          _ = (2 : ℝ) ^ ((5 : ℤ) * (m : ℤ) - 7) := by
              congr 1; dsimp [p]; rw [hm_eq]; push_cast; ring
      rw [hval] at htot
      refine htot.congr fun w ↦ ?_
      rw [triangleConformalFactor_def, Fin.sum_univ_three, sobolevWeight_of_even heven,
        sobolevWeight_of_even heven, sobolevWeight_of_even heven, cyclicPrev_zero_fin3,
        cyclicPrev_one_fin3, cyclicPrev_two_fin3, edgeLength_triangleEmbedAmbient_two]
      have hpow : edgeLength (triangleEmbedAmbient w) 0 ^ m =
          (edgeLength (triangleEmbedAmbient w) 0 ^ (j + 1)) ^ 2 := by
        rw [hm_eq, ← pow_mul]; ring_nf
      dsimp only [Pi.div_apply, p]
      rw [hpow]
      conv_rhs =>
        rw [show triangleDerivCoeff m w 0 = triangleDerivCoeff (2 * j + 2) w 0 by rw [hm_eq],
          show triangleDerivCoeff m w 1 = triangleDerivCoeff (2 * j + 2) w 1 by rw [hm_eq],
          show triangleDerivCoeff m w 2 = triangleDerivCoeff (2 * j + 2) w 2 by rw [hm_eq]]
      ring
    · have hm_eq : m = 2 * j + 1 := hj
      obtain ⟨hc0, ⟨b₁, hc1⟩, ⟨b₂, hc2⟩⟩ := tendsto_scaled_triangleDerivCoeff_odd j
      have hodd : Odd m := ⟨j, hm_eq⟩
      set p : ℤ := (3 : ℤ) - 2 * (m : ℤ)
      have hLp_ne : (4 : ℝ) ^ p ≠ 0 := zpow_ne_zero p (by norm_num)
      have hs0 := (hc0.pow 2).div (hLzpow p) hLp_ne
      have hs1 := (tendsto_edgeLength_zero_at_vertexZero.mul
        ((hc1.pow 2).div (hLzpow p) hLp_ne)).mul tendsto_edgeLength_one_at_vertexZero
      have hs2 := (tendsto_edgeLength_zero_at_vertexZero.mul
        ((hc2.pow 2).div (hLzpow p) hLp_ne)).mul (tendsto_const_nhds (x := (2 : ℝ)))
      have htot := hl2.add ((hs0.add hs1).add hs2)
      have hval : (0 : ℝ) +
          (((((-2 : ℝ) ^ j) ^ 2 / (4 : ℝ) ^ p + 0 * (b₁ ^ 2 / (4 : ℝ) ^ p) * 2) +
            0 * (b₂ ^ 2 / (4 : ℝ) ^ p) * 2)) =
          triangleSingularityConst m := by
        rw [triangleSingularityConst_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm_ne]
        have h4p : (4 : ℝ) ^ p = (2 : ℝ) ^ ((2 : ℤ) * p) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
        rw [neg_two_pow_sq_eq_zpow, h4p]
        simp only [zero_mul, add_zero, zero_add]
        rw [← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; dsimp [p]; rw [hm_eq]; push_cast; ring
      rw [hval] at htot
      refine htot.congr fun w ↦ ?_
      rw [triangleConformalFactor_def, Fin.sum_univ_three, sobolevWeight_of_odd hodd,
        sobolevWeight_of_odd hodd, sobolevWeight_of_odd hodd, edgeLength_triangleEmbedAmbient_two]
      set r := edgeLength (triangleEmbedAmbient w) 0
      have hr0 : (r ^ (j + 1)) ^ 2 = r ^ m * r := by
        rw [hm_eq, ← pow_succ, ← pow_mul]; ring_nf
      have hr1 : r * (r ^ j) ^ 2 = r ^ m := by
        rw [hm_eq, ← pow_mul, ← pow_succ']; ring_nf
      dsimp only [Pi.div_apply, p]
      conv_rhs =>
        rw [show triangleDerivCoeff m w 0 = triangleDerivCoeff (2 * j + 1) w 0 by rw [hm_eq],
          show triangleDerivCoeff m w 1 = triangleDerivCoeff (2 * j + 1) w 1 by rw [hm_eq],
          show triangleDerivCoeff m w 2 = triangleDerivCoeff (2 * j + 1) w 2 by rw [hm_eq]]
      calc
        r ^ m * ((r + edgeLength (triangleEmbedAmbient w) 1) /
            (2 * curveLength (triangleEmbedAmbient w) ^ 3)) +
          (((r ^ (j + 1) * triangleDerivCoeff (2 * j + 1) w 0) ^ 2 /
              curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) +
            r * ((r ^ j * triangleDerivCoeff (2 * j + 1) w 1) ^ 2 /
              curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ))) *
              edgeLength (triangleEmbedAmbient w) 1) +
            r * ((r ^ j * triangleDerivCoeff (2 * j + 1) w 2) ^ 2 /
              curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ))) * 2)
          = r ^ m * ((r + edgeLength (triangleEmbedAmbient w) 1) /
                (2 * curveLength (triangleEmbedAmbient w) ^ 3)) +
              (((r ^ (j + 1)) ^ 2 * triangleDerivCoeff (2 * j + 1) w 0 ^ 2 /
                  curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) +
                (r * (r ^ j) ^ 2) * triangleDerivCoeff (2 * j + 1) w 1 ^ 2 /
                  curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) *
                  edgeLength (triangleEmbedAmbient w) 1) +
                (r * (r ^ j) ^ 2) * triangleDerivCoeff (2 * j + 1) w 2 ^ 2 /
                  curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) * 2) := by
            ring
        _ = r ^ m * ((r + edgeLength (triangleEmbedAmbient w) 1) /
              (2 * curveLength (triangleEmbedAmbient w) ^ 3) +
              (triangleDerivCoeff (2 * j + 1) w 0 ^ 2 /
                  curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) * r +
                triangleDerivCoeff (2 * j + 1) w 1 ^ 2 /
                  curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) *
                  edgeLength (triangleEmbedAmbient w) 1 +
                triangleDerivCoeff (2 * j + 1) w 2 ^ 2 /
                  curveLength (triangleEmbedAmbient w) ^ ((3 : ℤ) - 2 * (m : ℤ)) * 2)) := by
            rw [hr0, hr1]; ring

/-- First-order cone singularity law: $|e_0(v)| f_1(w) \to \frac{1}{4}$ as $w \to (1, 0)$ with
$w \ne (1, 0)$. -/
theorem tendsto_mul_triangleConformalFactor_one :
    Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 * triangleConformalFactor 1 w)
      (𝓝[≠] triangleVertexZero) (𝓝 (1 / 4 : ℝ)) := by
  simpa using tendsto_pow_mul_triangleConformalFactor 1

/-- Second-order cylindrical singularity law: $|e_0(v)|^2 f_2(w) \to 8$ as $w \to (1, 0)$ with
$w \ne (1, 0)$. -/
theorem tendsto_sq_mul_triangleConformalFactor_two :
    Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ 2 * triangleConformalFactor 2 w)
      (𝓝[≠] triangleVertexZero) (𝓝 (8 : ℝ)) := by
  simpa using tendsto_pow_mul_triangleConformalFactor 2

/-- For every order $m \in \mathbb{N}$, there exists a positive constant $C_m > 0$ such that
$|e_0(v)|^m f_m(w) \to C_m$ as $w \to (1, 0)$ with $w \ne (1, 0)$. -/
theorem exists_pos_tendsto_pow_mul_triangleConformalFactor (m : ℕ) :
    ∃ C > 0, Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 0 ^ m * triangleConformalFactor m w)
      (𝓝[≠] triangleVertexZero) (𝓝 C) :=
  ⟨triangleSingularityConst m, triangleSingularityConst_pos m,
    tendsto_pow_mul_triangleConformalFactor m⟩

/-- Symmetric singularity law at the second pinned vertex $v_2 = (-1, 0)$: for every
$m \in \mathbb{N}$, $|e_1(v)|^m f_m(w) \to C_m > 0$ as $w \to (-1, 0)$ with $w \ne (-1, 0)$. -/
theorem tendsto_pow_mul_triangleConformalFactor_at_vertexTwo (m : ℕ) :
    Tendsto
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        edgeLength (triangleEmbedAmbient w) 1 ^ m * triangleConformalFactor m w)
      (𝓝[≠] triangleVertexTwo) (𝓝 (triangleSingularityConst m)) := by
  have hneg : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ↦ -w)
      (𝓝[≠] triangleVertexTwo) (𝓝[≠] triangleVertexZero) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hlim : -triangleVertexTwo = triangleVertexZero := by
        rw [triangleVertexTwo_eq_neg_vertexZero, neg_neg]
      exact tendsto_nhdsWithin_of_tendsto_nhds (hlim ▸ continuous_neg.continuousAt)
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
      intro heq
      apply hw
      rw [triangleVertexTwo_eq_neg_vertexZero, ← heq, neg_neg]
  refine ((tendsto_pow_mul_triangleConformalFactor m).comp hneg).congr fun w ↦ ?_
  dsimp only [Function.comp_apply]
  rw [triangleConformalFactor_neg]
  congr 2
  rw [edgeLength_triangleEmbedAmbient_zero, edgeLength_triangleEmbedAmbient_one,
    triangleVertexTwo_eq_neg_vertexZero]
  congr 1; abel

end

end Papers.arxiv_2510_24593
