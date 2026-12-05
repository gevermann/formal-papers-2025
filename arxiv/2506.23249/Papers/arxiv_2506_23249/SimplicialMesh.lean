/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria P. Fernando, S. M. Mallikarjunaiah,
   "An \textsf{AT1} phase-field framework for quasi-static anti-plane shear fracture: Unifying
   $\xi$-based adaptivity and nonlinear strain energy density function", arXiv:2506.23249 (v1),
   https://arxiv.org/abs/2506.23249. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.PlanarTriangle
public import PaperLib.NumericalAnalysis.FiniteElement.SimplexTriangulation.Basic
public import Papers.arxiv_2506_23249.ConstitutiveLaw

/-!
# Reference Simplex and Conforming Shape-Regular Simplicial Meshes

Formalization of the geometric triangulation framework of Section 3 (`\label{fem}`, lines 495–506)
of Fernando and Mallikarjunaiah (`arXiv:2506.23249v1`,
`P2-MPF-SMM.tex`).

## Main declarations

- **Reference simplex**: `refSimplex2D`, `refSimplex2DClosed`, `diam_refSimplex2D`,
  `refSimplexEquivStdSimplex`.
- **Planar triangles and shape-regular simplicial meshes**: `triangleHull`, `triangleArea`,
  `trianglePerim`, `triangleDiam`, `triangleInradiusDiam`, `triangleAffineEquiv`,
  `PlanarSimplicialMesh`, `PlanarSimplicialMesh.cellDiam`,
  `PlanarSimplicialMesh.cellInradiusDiam`, `PlanarSimplicialMesh.meshSize`,
  `PlanarSimplicialMesh.refAffineEquiv`, `PlanarSimplicialMesh.disjoint_cellInterior`.

## Source correspondence

Read against `P2-MPF-SMM.tex`, Section 3 (`\label{fem}`,
lines 495–506):
- Reference simplex `\hat{\tau}` and affine element map `M_\tau` (lines 499–502): `refSimplex2D`,
  `refSimplex2DClosed`, `triangleAffineEquiv`, `PlanarSimplicialMesh.refAffineEquiv` (written as
  `\hat{\tau} \to \tau`, with inverse `.symm : \tau \to \hat{\tau}`).
- Conforming planar triangulation `\mathscr{T}_h` of `\Lambda \subset \mathbb{R}^2`, diameter
  `h_\tau`, inradius `\rho_\tau`, mesh size `h`, and shape-regularity ratio `h_\tau / \rho_\tau`
  (lines 495–506): `PlanarSimplicialMesh`, `cellDiam`, `cellInradiusDiam`, `meshSize`.

## Formalization notes

None.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2506_23249
open MeasureTheory Set TopologicalSpace
open scoped NNReal

private lemma cont_sum {ι X : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma contOn_sum {ι X : Type*} [TopologicalSpace X] {s : Set X} (t : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert i t hi ih =>
    rw [show (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x from
      funext fun _ ↦ Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma continuous_affineMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ᵃ[ℝ] F) :
    Continuous a := by
  have h : (a : E → F) = fun x ↦ a.linear.toContinuousLinearMap x + a 0 := funext fun x ↦ by
    simpa [vadd_eq_add, add_comm] using a.map_vadd (0 : E) x
  rw [h]; exact a.linear.toContinuousLinearMap.continuous.add continuous_const

/-! ### 1. Reference Simplex $\hat{\tau}$ -/

section ReferenceSimplex
/-- Open 2D reference simplex `\{z \in \mathbb{R}^2 \mid 0 < z_0, 0 < z_1, z_0 + z_1 < 1\}`. -/
def refSimplex2D : Set (EuclideanSpace ℝ (Fin 2)) := {z | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1}
/-- Definitional formula for `refSimplex2D`. -/
theorem refSimplex2D_def :
    refSimplex2D = {z : EuclideanSpace ℝ (Fin 2) | 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1} := rfl
/-- Membership characterization for `refSimplex2D`. -/
@[simp, grind =] theorem mem_refSimplex2D_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ refSimplex2D ↔ 0 < z 0 ∧ 0 < z 1 ∧ z 0 + z 1 < 1 := Iff.rfl
/-- Closed 2D reference simplex `\{z \mid 0 \le z_0, 0 \le z_1, z_0 + z_1 \le 1\}`. -/
def refSimplex2DClosed : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1}
/-- Definitional formula for `refSimplex2DClosed`. -/
theorem refSimplex2DClosed_def :
    refSimplex2DClosed = {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1} := rfl
/-- Membership characterization for `refSimplex2DClosed`. -/
@[simp, grind =] theorem mem_refSimplex2DClosed_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ refSimplex2DClosed ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0 + z 1 ≤ 1 := Iff.rfl
/-- `refSimplex2D` is open and measurable. -/
theorem isOpen_measurable_refSimplex2D : IsOpen refSimplex2D ∧ MeasurableSet refSimplex2D :=
  have ho : IsOpen refSimplex2D :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
          continuous_const))
  ⟨ho, ho.measurableSet⟩
/-- `refSimplex2DClosed` is closed and measurable. -/
theorem isClosed_measurable_refSimplex2DClosed :
    IsClosed refSimplex2DClosed ∧ MeasurableSet refSimplex2DClosed :=
  have hc : IsClosed refSimplex2DClosed :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isClosed_le ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
          continuous_const))
  ⟨hc, hc.measurableSet⟩
/-- `refSimplex2D` and `refSimplex2DClosed` are convex. -/
theorem convex_refSimplices : Convex ℝ refSimplex2D ∧ Convex ℝ refSimplex2DClosed := by
  refine ⟨fun _ hx _ hy a b ha _ hab ↦ ?_, fun _ hx _ hy a b ha hb _ ↦ ?_⟩
  · rcases eq_or_lt_of_le ha with rfl | _
    · simp only [zero_add] at hab; subst hab; simpa using hy
    · simp only [mem_refSimplex2D_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
        by nlinarith [hx.2.2, hy.2.2]⟩
  · simp only [mem_refSimplex2DClosed_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1), by nlinarith [hx.2.2, hy.2.2]⟩
/-- The closure of `refSimplex2D` equals `refSimplex2DClosed`. -/
@[simp] theorem closure_refSimplex2D : closure refSimplex2D = refSimplex2DClosed := by
  refine Subset.antisymm (isClosed_measurable_refSimplex2DClosed.1.closure_subset_iff.mpr
    fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) fun z hz ↦ ?_
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    (1 - (1 : ℝ) / (n + 2)) • z + ((1 : ℝ) / (n + 2)) • c
  have ht : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun n ↦ by simp; ring
  have hlim : Filter.Tendsto u Filter.atTop (nhds z) := by
    simpa [u] using (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).smul
      (tendsto_const_nhds (x := z))).add (ht.smul (tendsto_const_nhds (x := c)))
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
  have hlt : (1 : ℝ) / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hc0 : c 0 = 1 / 4 := rfl; have hc1 : c 1 = 1 / 4 := rfl
  simp only [u, mem_refSimplex2D_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1]
  exact ⟨by nlinarith [hz.1], by nlinarith [hz.2.1], by nlinarith [hz.2.2]⟩
/-- The topological interior of `refSimplex2DClosed` equals `refSimplex2D`. -/
@[simp] theorem interior_refSimplex2DClosed : interior refSimplex2DClosed = refSimplex2D := by
  refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal
    (fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) isOpen_measurable_refSimplex2D.1)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hs : ∀ a b : ℝ, a ^ 2 + b ^ 2 < r ^ 2 → z + WithLp.toLp 2 ![a, b] ∈ refSimplex2DClosed :=
    fun a b hab ↦ interior_subset <| hball <| by
      have hsq : ‖WithLp.toLp 2 ![a, b]‖ ^ 2 < r ^ 2 := by
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using hab
      simpa [Metric.mem_ball, dist_eq_norm] using
        (by nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b])] : ‖WithLp.toLp 2 ![a, b]‖ < r)
  have h0 := hs (-(r / 2)) 0 (by nlinarith); have h1 := hs 0 (-(r / 2)) (by nlinarith)
  have h2 := hs (r / 2) 0 (by nlinarith)
  simp only [mem_refSimplex2DClosed_iff, PiLp.add_apply] at h0 h1 h2
  have : (WithLp.toLp 2 ![-(r / 2), 0] : EuclideanSpace ℝ (Fin 2)) 0 = -(r / 2) := rfl
  have : (WithLp.toLp 2 ![0, -(r / 2)] : EuclideanSpace ℝ (Fin 2)) 1 = -(r / 2) := rfl
  have : (WithLp.toLp 2 ![r / 2, 0] : EuclideanSpace ℝ (Fin 2)) 0 = r / 2 := rfl
  have : (WithLp.toLp 2 ![r / 2, 0] : EuclideanSpace ℝ (Fin 2)) 1 = 0 := rfl
  exact ⟨by linarith, by linarith, by linarith⟩
private lemma dist_le_sqrt_two_ref {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ refSimplex2DClosed) (hy : y ∈ refSimplex2DClosed) : dist x y ≤ Real.sqrt 2 := by
  have hsq : dist x y ^ 2 ≤ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1, hy.1, hx.2.1, hy.2.1, hx.2.2, hy.2.2]
  nlinarith [dist_nonneg (x := x) (y := y), Real.sqrt_nonneg 2,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
/-- `refSimplex2DClosed` is bounded and compact, and `refSimplex2D` is bounded. -/
theorem isCompact_bounded_refSimplex :
    Bornology.IsBounded refSimplex2DClosed ∧ IsCompact refSimplex2DClosed ∧
      Bornology.IsBounded refSimplex2D :=
  have hb : Bornology.IsBounded refSimplex2DClosed :=
    Metric.isBounded_iff.mpr ⟨Real.sqrt 2, fun _ hx _ hy ↦ dist_le_sqrt_two_ref hx hy⟩
  ⟨hb, Metric.isCompact_of_isClosed_isBounded isClosed_measurable_refSimplex2DClosed.1 hb,
    hb.subset fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩⟩
/-- Exact Euclidean diameter `Metric.diam refSimplex2DClosed = Real.sqrt 2`. -/
@[simp] theorem diam_refSimplex2DClosed : Metric.diam refSimplex2DClosed = Real.sqrt 2 := by
  apply le_antisymm (Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
    fun _ hx _ hy ↦ dist_le_sqrt_two_ref hx hy)
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hd : dist p q = Real.sqrt 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : (p - q) 0 = 1 := by norm_num [p, q]
    have h1 : (p - q) 1 = -1 := by norm_num [p, q]
    simp only [Real.norm_eq_abs, sq_abs]; rw [h0, h1]; norm_num
  exact hd ▸ Metric.dist_le_diam_of_mem isCompact_bounded_refSimplex.1
    (by rw [mem_refSimplex2DClosed_iff]; norm_num [p])
    (by rw [mem_refSimplex2DClosed_iff]; norm_num [q])
/-- Exact Euclidean diameter `Metric.diam refSimplex2D = Real.sqrt 2`. -/
@[simp] theorem diam_refSimplex2D : Metric.diam refSimplex2D = Real.sqrt 2 := by
  rw [← Metric.diam_closure, closure_refSimplex2D, diam_refSimplex2DClosed]
/-- Affine barycentric map `(z_0, z_1) \mapsto (z_0, z_1, 1 - z_0 - z_1)`. -/
def refBarycentricMap : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun z := WithLp.toLp 2 ![z 0, z 1, 1 - z 0 - z 1]
  linear :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, v 1, -v 0 - v 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul]; ring }
  map_vadd' _ _ := by ext i; fin_cases i <;> simp [vadd_eq_add, PiLp.add_apply]; ring
/-- Evaluation formula for `refBarycentricMap`. -/
@[simp, grind =] theorem refBarycentricMap_apply (z : EuclideanSpace ℝ (Fin 2)) :
    refBarycentricMap z = WithLp.toLp 2 ![z 0, z 1, 1 - z 0 - z 1] := rfl
/-- `refBarycentricMap` maps `refSimplex2DClosed` bijectively onto
`FiniteElement.stdSimplexSet 2`. -/
theorem bijOn_refBarycentricMap :
    Set.BijOn refBarycentricMap refSimplex2DClosed (FiniteElement.stdSimplexSet 2) := by
  refine ⟨fun z hz ↦ ?_, fun _ _ _ _ h ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [FiniteElement.mem_stdSimplexSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;>
      [exact hz.1; exact hz.2.1; (change 0 ≤ 1 - z 0 - z 1; linarith [hz.2.2])], ?_⟩
    rw [Fin.sum_univ_three]; simp only [refBarycentricMap_apply]
    change z 0 + z 1 + (1 - z 0 - z 1) = 1; ring
  · ext i; fin_cases i
    · simpa using congrArg (fun μ : EuclideanSpace ℝ (Fin 3) ↦ μ 0) h
    · simpa using congrArg (fun μ : EuclideanSpace ℝ (Fin 3) ↦ μ 1) h
  · rw [FiniteElement.mem_stdSimplexSet_iff] at hμ
    have hsum : μ 0 + μ 1 + μ 2 = 1 := by simpa [Fin.sum_univ_three] using hμ.2
    refine ⟨WithLp.toLp 2 ![μ 0, μ 1],
      ⟨hμ.1 0, hμ.1 1, by change μ 0 + μ 1 ≤ 1; linarith [hμ.1 2]⟩, ?_⟩
    ext i; fin_cases i <;> first | rfl | (change 1 - μ 0 - μ 1 = μ 2; linarith)
/-- Explicit affine bijection between `refSimplex2DClosed` and `FiniteElement.stdSimplexSet 2`. -/
def refSimplexEquivStdSimplex : refSimplex2DClosed ≃ FiniteElement.stdSimplexSet 2 :=
  bijOn_refBarycentricMap.equiv refBarycentricMap
/-- Forward evaluation of `refSimplexEquivStdSimplex`. -/
@[simp, grind =] theorem refSimplexEquivStdSimplex_apply (z : refSimplex2DClosed) :
    (refSimplexEquivStdSimplex z : EuclideanSpace ℝ (Fin 3)) = refBarycentricMap z.1 := rfl
/-- Inverse evaluation of `refSimplexEquivStdSimplex`. -/
@[simp, grind =] theorem refSimplexEquivStdSimplex_symm_apply (μ : FiniteElement.stdSimplexSet 2) :
    ((refSimplexEquivStdSimplex.symm μ : refSimplex2DClosed) : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![μ.1 0, μ.1 1] := by
  have heq : (refSimplexEquivStdSimplex (refSimplexEquivStdSimplex.symm μ) :
      EuclideanSpace ℝ (Fin 3)) = μ.1 := congrArg Subtype.val (Equiv.apply_symm_apply _ μ)
  rw [refSimplexEquivStdSimplex_apply] at heq
  ext i; fin_cases i <;> [simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq;
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq]
/-- `refSimplexEquivStdSimplex` preserves convex combinations. -/
theorem refSimplexEquivStdSimplex_convex_comb {z₁ z₂ : refSimplex2DClosed} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (refSimplexEquivStdSimplex ⟨a • z₁.1 + b • z₂.1,
        convex_refSimplices.2 z₁.2 z₂.2 ha hb hab⟩ : EuclideanSpace ℝ (Fin 3)) =
      a • (refSimplexEquivStdSimplex z₁ : EuclideanSpace ℝ (Fin 3)) +
        b • (refSimplexEquivStdSimplex z₂ : EuclideanSpace ℝ (Fin 3)) := by
  simp only [refSimplexEquivStdSimplex_apply, refBarycentricMap_apply]
  ext i; fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith

end ReferenceSimplex

/-! ### 2. Planar Triangle Geometry and Conforming Shape-Regular Meshes -/

section PlanarTriangles

/-- Closed triangle convex hull `\mathrm{conv}\{T_0, T_1, T_2\} \subset \mathbb{R}^2`. -/
def triangleHull (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range T)
/-- Definitional formula for `triangleHull`. -/
theorem triangleHull_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleHull T = convexHull ℝ (Set.range T) := rfl
/-- Barycentric characterization of `triangleHull`. -/
theorem mem_triangleHull_iff {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} : x ∈ triangleHull T ↔
      ∃ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • T j = x := by
  rw [triangleHull_def, convexHull_range_eq_exists_affineCombination]
  refine ⟨fun ⟨s, w, hw0, hw1, hc⟩ ↦ ⟨fun j ↦ if j ∈ s then w j else 0,
    fun j ↦ by by_cases hj : j ∈ s <;> simp [hj, hw0 j],
    by simpa [Finset.sum_ite_mem, Finset.univ_inter] using hw1,
    by rw [← hc, Finset.affineCombination_eq_linear_combination _ _ _ hw1]; simp⟩,
    fun ⟨w, hw0, hw1, hsum⟩ ↦ ⟨Finset.univ, w, fun j _ ↦ hw0 j, hw1,
      (Finset.affineCombination_eq_linear_combination _ _ _ hw1).trans hsum⟩⟩
/-- Compactness of `triangleHull T`. -/
theorem isCompact_triangleHull (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    IsCompact (triangleHull T) := (Set.finite_range _).isCompact_convexHull ℝ
/-- Signed area of a planar triangle in `EuclideanSpace ℝ (Fin 2)`. -/
def triangleArea (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  FiniteElement.PlanarTriangle.signedArea fun j ↦ (T j 0, T j 1)
/-- Definitional formula for `triangleArea`. -/
theorem triangleArea_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleArea T = FiniteElement.PlanarTriangle.signedArea fun j ↦ (T j 0, T j 1) := rfl
/-- Perimeter `d(T_0, T_1) + d(T_1, T_2) + d(T_2, T_0)` of a planar triangle. -/
def trianglePerim (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist (T 0) (T 1) + dist (T 1) (T 2) + dist (T 2) (T 0)
/-- Definitional formula for `trianglePerim`. -/
theorem trianglePerim_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    trianglePerim T = dist (T 0) (T 1) + dist (T 1) (T 2) + dist (T 2) (T 0) := rfl
/-- Euclidean diameter `\mathrm{diam}(\mathrm{conv}\{T_0, T_1, T_2\})`. -/
def triangleDiam (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ := Metric.diam (triangleHull T)
/-- Definitional formula for `triangleDiam`. -/
theorem triangleDiam_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleDiam T = Metric.diam (triangleHull T) := rfl
/-- Inscribed-circle diameter `\varrho_\tau = 4 |\tau| / \mathrm{perim}(\tau)`. -/
def triangleInradiusDiam (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * |triangleArea T| / trianglePerim T
/-- Definitional formula for `triangleInradiusDiam`. -/
theorem triangleInradiusDiam_def (T : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    triangleInradiusDiam T = 4 * |triangleArea T| / trianglePerim T := rfl
/-- Nondegeneracy of a planar triangle implies distinct vertices. -/
theorem injective_of_isNondegenerate {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hT : FiniteElement.PlanarTriangle.IsNondegenerate fun j ↦ (T j 0, T j 1)) :
    Function.Injective T := fun i j hij ↦ by
  by_contra hne
  exact (FiniteElement.PlanarTriangle.isNondegenerate_iff _).mp hT
    (FiniteElement.PlanarTriangle.signedArea_eq_zero_of_eq (T := fun k ↦ (T k 0, T k 1))
      hne (by rw [hij]))
/-- Nondegeneracy implies strictly positive perimeter, diameter, and incircle diameter. -/
theorem triangle_pos_of_isNondegenerate {T : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hT : FiniteElement.PlanarTriangle.IsNondegenerate fun j ↦ (T j 0, T j 1)) :
    0 < trianglePerim T ∧ 0 < triangleDiam T ∧ 0 < triangleInradiusDiam T := by
  have h01 : T 0 ≠ T 1 := fun h ↦ absurd (injective_of_isNondegenerate hT h) (by decide)
  have hp : 0 < trianglePerim T := by
    rw [trianglePerim_def]
    linarith [dist_pos.mpr h01, dist_nonneg (x := T 1) (y := T 2),
      dist_nonneg (x := T 2) (y := T 0)]
  have hd : 0 < triangleDiam T := (dist_pos.mpr h01).trans_le <|
    Metric.dist_le_diam_of_mem (isCompact_triangleHull T).isBounded
      (subset_convexHull ℝ _ ⟨0, rfl⟩) (subset_convexHull ℝ _ ⟨1, rfl⟩)
  exact ⟨hp, hd, div_pos (mul_pos (by norm_num) (abs_pos.mpr
    ((FiniteElement.PlanarTriangle.isNondegenerate_iff _).mp hT))) hp⟩
/-- Explicit invertible affine map `\mathbb{R}^2 \simeq^a \mathbb{R}^2` sending
`(0, 0) \mapsto T 0`, `(1, 0) \mapsto T 1`, and `(0, 1) \mapsto T 2`. -/
def triangleAffineEquiv (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hT : FiniteElement.PlanarTriangle.IsNondegenerate fun j ↦ (T j 0, T j 1)) :
    EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let u := T 1 - T 0; let v := T 2 - T 0; let D := u 0 * v 1 - v 0 * u 1
  have hD : D ≠ 0 := by
    have hA : triangleArea T ≠ 0 := (FiniteElement.PlanarTriangle.isNondegenerate_iff _).mp hT
    have h2A : D = 2 * triangleArea T := by
      rw [triangleArea_def, FiniteElement.PlanarTriangle.signedArea_def]
      dsimp only [D, u, v, PiLp.sub_apply]; ring
    exact h2A ▸ mul_ne_zero two_ne_zero hA
  let lin : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z ↦ z 0 • u + z 1 • v
      map_add' := fun _ _ ↦ by ext i; simp [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by ext i; simp [PiLp.smul_apply, smul_eq_mul]; ring
      invFun := fun w ↦ WithLp.toLp 2 ![(v 1 * w 0 - v 0 * w 1) / D, (-u 1 * w 0 + u 0 * w 1) / D]
      left_inv := fun z ↦ by
        ext i; fin_cases i <;> (simp [PiLp.smul_apply, smul_eq_mul]; field_simp [hD]; ring)
      right_inv := fun w ↦ by
        ext i; fin_cases i <;> (simp [PiLp.smul_apply, smul_eq_mul]; field_simp [hD]; ring) }
  lin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (T 0))
/-- Barycentric evaluation formula for `triangleAffineEquiv`. -/
theorem triangleAffineEquiv_apply (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hT : FiniteElement.PlanarTriangle.IsNondegenerate fun j ↦ (T j 0, T j 1))
    (z : EuclideanSpace ℝ (Fin 2)) :
    triangleAffineEquiv T hT z = (1 - z 0 - z 1) • T 0 + z 0 • T 1 + z 1 • T 2 := by
  change (z 0 • (T 1 - T 0) + z 1 • (T 2 - T 0)) +ᵥ T 0 = _
  rw [vadd_eq_add]; ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring
/-- `triangleAffineEquiv T hT` maps `0`, `(1, 0)`, and `(0, 1)` to `T 0`, `T 1`, and `T 2`. -/
@[simp] theorem triangleAffineEquiv_vertices (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hT : FiniteElement.PlanarTriangle.IsNondegenerate fun j ↦ (T j 0, T j 1)) :
    triangleAffineEquiv T hT 0 = T 0 ∧
    triangleAffineEquiv T hT (WithLp.toLp 2 ![1, 0]) = T 1 ∧
    triangleAffineEquiv T hT (WithLp.toLp 2 ![0, 1]) = T 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [triangleAffineEquiv_apply] <;> simp
/-- `triangleAffineEquiv T hT` maps `refSimplex2DClosed` bijectively onto `triangleHull T`. -/
theorem bijOn_triangleAffineEquiv_closed (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hT : FiniteElement.PlanarTriangle.IsNondegenerate fun j ↦ (T j 0, T j 1)) :
    Set.BijOn (triangleAffineEquiv T hT) refSimplex2DClosed (triangleHull T) := by
  refine ⟨fun z hz ↦ ?_, fun _ _ _ _ h ↦ (triangleAffineEquiv T hT).injective h, fun x hx ↦ ?_⟩
  · rw [triangleAffineEquiv_apply, mem_triangleHull_iff]
    refine ⟨![1 - z 0 - z 1, z 0, z 1],
      fun j ↦ by fin_cases j <;> simp <;> linarith [hz.1, hz.2.1, hz.2.2],
      by simp [Fin.sum_univ_three]; ring, by simp only [Fin.sum_univ_three]; rfl⟩
  · obtain ⟨w, hw0, hw1, rfl⟩ := mem_triangleHull_iff.mp hx
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w 1, w 2]
    have hsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
    refine ⟨z, ⟨hw0 1, hw0 2, by change w 1 + w 2 ≤ 1; linarith [hw0 0]⟩, ?_⟩
    rw [triangleAffineEquiv_apply]; have hz0 : z 0 = w 1 := rfl; have hz1 : z 1 = w 2 := rfl
    rw [hz0, hz1, show 1 - w 1 - w 2 = w 0 by linarith]; simp [Fin.sum_univ_three]
/-- `triangleAffineEquiv T hT` maps `refSimplex2D` bijectively onto `interior (triangleHull T)`. -/
theorem bijOn_triangleAffineEquiv_open (T : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (hT : FiniteElement.PlanarTriangle.IsNondegenerate fun j ↦ (T j 0, T j 1)) :
    Set.BijOn (triangleAffineEquiv T hT) refSimplex2D (interior (triangleHull T)) := by
  let H : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toEquiv := (triangleAffineEquiv T hT).toEquiv
      continuous_toFun := continuous_affineMap (triangleAffineEquiv T hT).toAffineMap
      continuous_invFun := by
        change Continuous ⇑(triangleAffineEquiv T hT).symm
        exact continuous_affineMap (triangleAffineEquiv T hT).symm.toAffineMap }
  have hint : triangleAffineEquiv T hT '' refSimplex2D = interior (triangleHull T) := by
    rw [← interior_refSimplex2DClosed, show triangleAffineEquiv T hT '' _ = H '' _ from rfl,
      H.image_interior, show H '' _ = triangleAffineEquiv T hT '' _ from rfl,
      (bijOn_triangleAffineEquiv_closed T hT).image_eq]
  refine ⟨fun z hz ↦ hint ▸ mem_image_of_mem _ hz,
    fun _ _ _ _ h ↦ (triangleAffineEquiv T hT).injective h, fun x hx ↦ hint ▸ hx⟩
end PlanarTriangles

/-- Conforming, shape-regular planar simplicial mesh `\mathscr{T}_h` covering
`\overline{\Lambda}`. -/
@[ext]
structure PlanarSimplicialMesh (ι κ ε : Type*) [Fintype ι] [Fintype κ] [Fintype ε] where
  /-- Open domain `\Lambda \subset \mathbb{R}^2`. -/
  domain : Opens (EuclideanSpace ℝ (Fin 2))
  /-- Vertex coordinates `\mathbf{z}_i \in \mathbb{R}^2`. -/
  vertices : ι → EuclideanSpace ℝ (Fin 2)
  /-- Distinct vertex indices map to distinct points. -/
  vertices_injective : Function.Injective vertices
  /-- Cell-to-vertex incidence `\kappa \to \mathrm{Fin}\, 3 \to \iota`. -/
  cellVertices : κ → Fin 3 → ι
  /-- Every triangle cell is geometrically nondegenerate. -/
  cell_nondegenerate : ∀ k : κ, FiniteElement.PlanarTriangle.IsNondegenerate
    fun j ↦ (vertices (cellVertices k j) 0, vertices (cellVertices k j) 1)
  /-- Edge endpoints `\varepsilon \to \mathrm{Fin}\, 2 \to \iota`. -/
  faces : ε → Fin 2 → ι
  /-- Every edge has distinct endpoints. -/
  face_distinct : ∀ e : ε, faces e 0 ≠ faces e 1
  /-- Every vertex belongs to at least one triangle cell. -/
  vertex_mem_cells : ∀ i : ι, ∃ k : κ, ∃ j : Fin 3, cellVertices k j = i
  /-- Every edge belongs to at least one triangle cell. -/
  face_mem_cells : ∀ e : ε, ∃ k : κ, ∃ a b : Fin 3,
    a ≠ b ∧ faces e 0 = cellVertices k a ∧ faces e 1 = cellVertices k b
  /-- Index set `\mathcal{I}_{D,h}` of Dirichlet boundary nodes. -/
  dirichletNodes : Finset ι
  /-- Dirichlet nodes lie on `\partial\Lambda`. -/
  dirichletNodes_subset_frontier :
    ∀ i ∈ dirichletNodes, vertices i ∈ frontier (domain : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Union of closed triangle cells equals `\overline{\Lambda}`. -/
  cover : (⋃ k : κ, triangleHull fun j ↦ vertices (cellVertices k j)) =
    closure (domain : Set (EuclideanSpace ℝ (Fin 2)))
  /-- Conformity of closed cell intersections. -/
  conforming : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    (triangleHull (fun j ↦ vertices (cellVertices k₁ j)) ∩
        triangleHull (fun j ↦ vertices (cellVertices k₂ j)) = ∅) ∨
    (∃ j₁ j₂ : Fin 3, cellVertices k₁ j₁ = cellVertices k₂ j₂ ∧
      triangleHull (fun j ↦ vertices (cellVertices k₁ j)) ∩
          triangleHull (fun j ↦ vertices (cellVertices k₂ j)) =
        {vertices (cellVertices k₁ j₁)}) ∨
    (∃ a₁ b₁ a₂ b₂ : Fin 3, a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧
      cellVertices k₁ a₁ = cellVertices k₂ a₂ ∧ cellVertices k₁ b₁ = cellVertices k₂ b₂ ∧
      triangleHull (fun j ↦ vertices (cellVertices k₁ j)) ∩
          triangleHull (fun j ↦ vertices (cellVertices k₂ j)) =
        segment ℝ (vertices (cellVertices k₁ a₁)) (vertices (cellVertices k₁ b₁)))
  /-- Uniform positive shape-regularity constant `c_\varrho > 0`. -/
  shapeRegularityConst : ℝ
  /-- Strict positivity of `shapeRegularityConst`. -/
  shapeRegularityConst_pos : 0 < shapeRegularityConst
  /-- Uniform shape-regularity bound `h_\tau / \varrho_\tau \le c_\varrho`. -/
  shape_regular : ∀ k : κ, triangleDiam (fun j ↦ vertices (cellVertices k j)) /
    triangleInradiusDiam (fun j ↦ vertices (cellVertices k j)) ≤ shapeRegularityConst

namespace PlanarSimplicialMesh

section MeshOps

variable {ι κ ε : Type*} [Fintype ι] [Fintype κ] [Fintype ε] (M : PlanarSimplicialMesh ι κ ε)

/-- Vertex coordinates `(T_0, T_1, T_2)` of cell `k`. -/
def cellCoords (k : κ) : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun j ↦ M.vertices (M.cellVertices k j)
/-- Definitional formula for `PlanarSimplicialMesh.cellCoords`. -/
theorem cellCoords_def (k : κ) : M.cellCoords k = fun j ↦ M.vertices (M.cellVertices k j) := rfl
/-- Evaluation formula for `PlanarSimplicialMesh.cellCoords`. -/
@[simp, grind =] theorem cellCoords_apply (k : κ) (j : Fin 3) :
    M.cellCoords k j = M.vertices (M.cellVertices k j) := rfl
/-- Closed triangle `\bar{\tau}` of cell `k`. -/
def cellClosed (k : κ) : Set (EuclideanSpace ℝ (Fin 2)) := triangleHull (M.cellCoords k)
/-- Definitional formula for `PlanarSimplicialMesh.cellClosed`. -/
theorem cellClosed_def (k : κ) : M.cellClosed k = triangleHull (M.cellCoords k) := rfl
/-- Closedness, compactness, convexity, and closure containment of `M.cellClosed k`. -/
theorem cellClosed_props (k : κ) : IsClosed (M.cellClosed k) ∧ IsCompact (M.cellClosed k) ∧
    Convex ℝ (M.cellClosed k) ∧
      M.cellClosed k ⊆ closure (M.domain : Set (EuclideanSpace ℝ (Fin 2))) :=
  ⟨(isCompact_triangleHull _).isClosed, isCompact_triangleHull _, convex_convexHull ℝ _,
    M.cover ▸ subset_iUnion (fun k' ↦ M.cellClosed k') k⟩
/-- Closed face (edge segment) `\bar{f}` of edge `e : ε`. -/
def faceClosed (e : ε) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (M.vertices (M.faces e 0)) (M.vertices (M.faces e 1))
/-- Definitional formula for `PlanarSimplicialMesh.faceClosed`. -/
theorem faceClosed_def (e : ε) :
    M.faceClosed e = segment ℝ (M.vertices (M.faces e 0)) (M.vertices (M.faces e 1)) := rfl
/-- Every closed face `M.faceClosed e` is closed inside `\overline{\Lambda}`. -/
theorem isClosed_faceClosed (e : ε) : IsClosed (M.faceClosed e) := by
  rw [faceClosed_def, segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop : Continuous fun θ : ℝ ↦
    (1 - θ) • M.vertices (M.faces e 0) + θ • M.vertices (M.faces e 1))).isClosed
/-- Every closed face `M.faceClosed e` lies inside `\overline{\Lambda}`. -/
theorem faceClosed_subset_closure (e : ε) :
    M.faceClosed e ⊆ closure (M.domain : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨k, a, b, _, ha, hb⟩ := M.face_mem_cells e
  refine Subset.trans ?_ (M.cellClosed_props k).2.2.2
  rw [faceClosed_def, ha, hb]
  exact (M.cellClosed_props k).2.2.1.segment_subset
    (subset_convexHull ℝ _ ⟨a, rfl⟩) (subset_convexHull ℝ _ ⟨b, rfl⟩)
/-- Every mesh vertex lies in `\overline{\Lambda}`. -/
theorem vertex_mem_closure (i : ι) :
    M.vertices i ∈ closure (M.domain : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨k, j, rfl⟩ := M.vertex_mem_cells i
  exact (M.cellClosed_props k).2.2.2 (subset_convexHull ℝ _ ⟨j, rfl⟩)
/-- Element diameter `h_\tau = \mathrm{diam}(\bar{\tau})` of cell `k`. -/
def cellDiam (k : κ) : ℝ := triangleDiam (M.cellCoords k)
/-- Definitional formula for `PlanarSimplicialMesh.cellDiam`. -/
theorem cellDiam_def (k : κ) : M.cellDiam k = triangleDiam (M.cellCoords k) := rfl
/-- Inscribed-circle diameter `\varrho_\tau = 4 |\tau| / \mathrm{perim}(\tau)` of cell `k`. -/
def cellInradiusDiam (k : κ) : ℝ := triangleInradiusDiam (M.cellCoords k)
/-- Definitional formula for `PlanarSimplicialMesh.cellInradiusDiam`. -/
theorem cellInradiusDiam_def (k : κ) :
    M.cellInradiusDiam k = triangleInradiusDiam (M.cellCoords k) := rfl
/-- Positivity of `cellDiam k` and `cellInradiusDiam k` and shape-regularity ratio bound. -/
theorem cell_geom_bounds (k : κ) : 0 < M.cellDiam k ∧ 0 < M.cellInradiusDiam k ∧
    M.cellDiam k / M.cellInradiusDiam k ≤ M.shapeRegularityConst :=
  ⟨(triangle_pos_of_isNondegenerate (M.cell_nondegenerate k)).2.1,
    (triangle_pos_of_isNondegenerate (M.cell_nondegenerate k)).2.2, M.shape_regular k⟩
/-- Global mesh size `h = \max_{\tau \in \mathscr{T}_h} h_\tau`. -/
def meshSize [Nonempty κ] : ℝ := Finset.univ.sup' Finset.univ_nonempty M.cellDiam
/-- Definitional formula for `PlanarSimplicialMesh.meshSize`. -/
theorem meshSize_def [Nonempty κ] :
    M.meshSize = Finset.univ.sup' Finset.univ_nonempty M.cellDiam := rfl
/-- Every element diameter is bounded above by `meshSize`. -/
theorem cellDiam_le_meshSize [Nonempty κ] (k : κ) : M.cellDiam k ≤ M.meshSize :=
  Finset.le_sup' M.cellDiam (Finset.mem_univ k)
/-- Global mesh size upper-bound equivalence `meshSize \le h \iff \forall k, cellDiam k \le h`. -/
@[simp, grind =] theorem meshSize_le_iff [Nonempty κ] {h : ℝ} :
    M.meshSize ≤ h ↔ ∀ k : κ, M.cellDiam k ≤ h := by simp [meshSize_def, Finset.sup'_le_iff]
/-- The global mesh size is strictly positive on any nonempty mesh. -/
theorem meshSize_pos [Nonempty κ] : 0 < M.meshSize := by
  obtain ⟨k⟩ := ‹Nonempty κ›; exact (M.cell_geom_bounds k).1.trans_le (M.cellDiam_le_meshSize k)
/-- Invertible affine reference map `M_\tau : \hat{\tau} \to \tau` for cell `k`. -/
def refAffineEquiv (k : κ) : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  triangleAffineEquiv (M.cellCoords k) (M.cell_nondegenerate k)
/-- Definitional formula for `PlanarSimplicialMesh.refAffineEquiv`. -/
theorem refAffineEquiv_def (k : κ) :
    M.refAffineEquiv k = triangleAffineEquiv (M.cellCoords k) (M.cell_nondegenerate k) := rfl
/-- Barycentric evaluation formula for `M.refAffineEquiv k`. -/
theorem refAffineEquiv_apply (k : κ) (z : EuclideanSpace ℝ (Fin 2)) :
    M.refAffineEquiv k z =
      (1 - z 0 - z 1) • M.cellCoords k 0 + z 0 • M.cellCoords k 1 + z 1 • M.cellCoords k 2 :=
  triangleAffineEquiv_apply (M.cellCoords k) (M.cell_nondegenerate k) z
/-- `M.refAffineEquiv k` maps `refSimplex2D` and `refSimplex2DClosed` bijectively onto the
interior and closure of cell `k`. -/
theorem bijOn_refAffineEquiv (k : κ) :
    Set.BijOn (M.refAffineEquiv k) refSimplex2D (interior (M.cellClosed k)) ∧
    Set.BijOn (M.refAffineEquiv k) refSimplex2DClosed (M.cellClosed k) :=
  ⟨bijOn_triangleAffineEquiv_open (M.cellCoords k) (M.cell_nondegenerate k),
    bijOn_triangleAffineEquiv_closed (M.cellCoords k) (M.cell_nondegenerate k)⟩
/-- Compactness of `\overline{\Lambda}` and finite measure of `\Lambda`. -/
theorem isCompact_closure_domain :
    IsCompact (closure (M.domain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  rw [← M.cover]; exact isCompact_iUnion fun k ↦ (M.cellClosed_props k).2.1
/-- The open mesh domain `\Lambda` has finite Lebesgue measure. -/
theorem isFiniteMeasure_domain :
    IsFiniteMeasure (volume.restrict (M.domain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  refine ⟨?_⟩
  simpa using (measure_mono (subset_closure : (M.domain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
    closure (M.domain : Set (EuclideanSpace ℝ (Fin 2))))).trans_lt
    M.isCompact_closure_domain.measure_lt_top
/-- Distinct cells have disjoint topological interiors. -/
theorem disjoint_cellInterior {k₁ k₂ : κ} (hne : k₁ ≠ k₂) :
    Disjoint (interior (M.cellClosed k₁)) (interior (M.cellClosed k₂)) := by
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.inter isOpen_interior) x ⟨hx₁, hx₂⟩
  have hsub : ∀ p, dist p x < r → p ∈ M.cellClosed k₁ ∩ M.cellClosed k₂ := fun p hp ↦
    ⟨interior_subset (hball hp).1, interior_subset (hball hp).2⟩
  have hnot_seg : ∀ p q : EuclideanSpace ℝ (Fin 2),
      M.cellClosed k₁ ∩ M.cellClosed k₂ ⊆ segment ℝ p q → False := fun p q hseg ↦ by
    let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r / 2, 0]
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, r / 2]
    have hdu : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 ^ 2 + u 1 ^ 2 = (r / 2) ^ 2 →
        dist (x + u) x < r := fun u hu ↦ by
      rw [dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, hu, Real.sqrt_sq (by linarith : 0 ≤ r / 2)]; linarith
    have hsx := hseg (hsub x (by simpa using hr)); rw [segment_eq_image] at hsx
    have hs₁ := hseg (hsub (x + u₁) (hdu u₁ (by simp [u₁]))); rw [segment_eq_image] at hs₁
    have hs₂ := hseg (hsub (x + u₂) (hdu u₂ (by simp [u₂]))); rw [segment_eq_image] at hs₂
    obtain ⟨tx, _, htx⟩ := hsx; obtain ⟨t₁, _, ht₁⟩ := hs₁; obtain ⟨t₂, _, ht₂⟩ := hs₂
    have e₁ : u₁ = (t₁ - tx) • (q - p) := by
      rw [← add_sub_cancel_left x u₁, ← ht₁, ← htx]; ext i; simp [PiLp.smul_apply]; ring
    have e₂ : u₂ = (t₂ - tx) • (q - p) := by
      rw [← add_sub_cancel_left x u₂, ← ht₂, ← htx]; ext i; simp [PiLp.smul_apply]; ring
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (by rw [e₁, e₂, smul_comm] : (t₂ - tx) • u₁ = (t₁ - tx) • u₂)
    have hu10 : u₁ 0 = r / 2 := rfl; have hu20 : u₂ 0 = 0 := rfl; have hu21 : u₂ 1 = r / 2 := rfl
    simp only [PiLp.smul_apply, smul_eq_mul, hu10, hu20, mul_zero] at h0
    have ht20 : t₂ - tx = 0 := (mul_eq_zero.mp h0).resolve_right (by linarith)
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) e₂
    simp only [PiLp.smul_apply, smul_eq_mul, hu21, ht20, zero_mul] at h1; linarith
  rcases M.conforming k₁ k₂ hne with hemp | ⟨j₁, _, _, hsing⟩ | ⟨_, _, _, _, _, _, _, _, hseg⟩
  · have hx' := hsub x (by simpa using hr); rw [cellClosed_def, cellCoords_def] at hx'
    change x ∈ triangleHull (fun j ↦ M.vertices (M.cellVertices k₁ j)) ∩
        triangleHull (fun j ↦ M.vertices (M.cellVertices k₂ j)) at hx'
    rw [hemp] at hx'; exact hx'
  · exact hnot_seg (M.vertices (M.cellVertices k₁ j₁)) (M.vertices (M.cellVertices k₁ j₁))
      fun y hy ↦ by
        rw [cellClosed_def, cellCoords_def] at hy
        have hy' : y ∈ triangleHull (fun j ↦ M.vertices (M.cellVertices k₁ j)) ∩
            triangleHull (fun j ↦ M.vertices (M.cellVertices k₂ j)) := hy
        rw [hsing, mem_singleton_iff] at hy'; simp [hy']
  · exact hnot_seg _ _ fun y hy ↦ by
      rw [cellClosed_def, cellCoords_def] at hy
      have hy' : y ∈ triangleHull (fun j ↦ M.vertices (M.cellVertices k₁ j)) ∩
          triangleHull (fun j ↦ M.vertices (M.cellVertices k₂ j)) := hy
      rw [hseg] at hy'; exact hy'
end MeshOps
end PlanarSimplicialMesh

end Papers.arxiv_2506_23249
end
