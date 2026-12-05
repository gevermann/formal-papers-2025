module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Aly Bouke, "Fractal Attractors in
   Random Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional
   Properties", arXiv:2505.18849 (v1), https://arxiv.org/abs/2505.18849v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2505_18849.Stability

/-!
# Case Study: Classical Sierpiński Triangle and Nonlinear RNIFS Extension

This module formalizes Section 6 and the explicit nonlinear map from
Section 4.2 of Mohamed Aly Bouke, *Fractal Attractors in Random
Nonlinear Iterated Function Systems: Existence, Stability, and Dimensional Properties*
(`arXiv:2505.18849v1`):

1. **Classical Sierpiński triangle IFS (`sierpinskiMaps`, `sierpinskiRNIFS`)**:
   The three contractive similitudes $f_1, f_2, f_3 : \mathbb{R}^2 \to \mathbb{R}^2$ with
   contraction factor $1/2$ and uniform probabilities $p_i = 1/3$ on
   `EuclideanSpace ℝ (Fin 2)`. We prove `Dynamics.IsContractingSimilarity`, the Open Set
   Condition `Dynamics.SatisfiesOSC` via the open equilateral triangle, existence and uniqueness
   of the invariant measure on the invariant closed ball $\overline{B}(0, 2)$, the similarity
   dimension value $\log 3 / \log 2$, and the Hausdorff dimension lower bound $1 \le \dim_H(A)$
   from the base segment $[0, 1] \times \{0\} \subseteq A$.
2. **Nonlinear RNIFS extension (`sierpinskiNonlinearMap4`, `sierpinskiExtendedRNIFS`)**:
   Adding $f_4(x, y) = (\sin(\pi x) \cdot y,\, \cos(\pi y) \cdot x)$ with uniform probabilities
   $p_i = 1/4$ ($i = 1, 2, 3, 4$). We prove $C^\infty$ smoothness, genuine non-affinity of $f_4$,
   forward invariance of $\overline{B}(0, 2)$, and average contractivity + existence/uniqueness of
   the invariant measure when $f_4$ is paired with $f_1, f_2, f_3$. We also formalize
   $f_8(x, y) = (\sin(xy) - \cos(y),\, \sin(y^2 + x))$ from Section 4.2.

## Main declarations

- `Papers.arxiv_2505_18849.sierpinskiMaps`, `Papers.arxiv_2505_18849.sierpinskiWeights`,
  `Papers.arxiv_2505_18849.sierpinskiRNIFS`: classical Sierpiński triangle IFS.
- `Papers.arxiv_2505_18849.isContractingSimilarity_sierpinskiMaps`,
  `Papers.arxiv_2505_18849.satisfiesOSC_sierpinskiMaps`,
  `Papers.arxiv_2505_18849.similarityDimRatio_sierpinski`,
  `Papers.arxiv_2505_18849.one_le_dimH_sierpinskiAttractor`: contractivity, Open Set Condition,
  and dimensional properties of the Sierpiński triangle.
- `Papers.arxiv_2505_18849.sierpinskiNonlinearMap4`,
  `Papers.arxiv_2505_18849.not_affine_sierpinskiNonlinearMap4`,
  `Papers.arxiv_2505_18849.sierpinskiExtendedRNIFS`,
  `Papers.arxiv_2505_18849.existsUnique_invariantMeasure_sierpinskiExtended`: nonlinear RNIFS
  extension and existence/uniqueness of its invariant measure.
- `Papers.arxiv_2505_18849.experimentMap8`,
  `Papers.arxiv_2505_18849.contDiff_experimentMap8`: nonlinear map $f_8$ from Section 4.2.

## Source correspondence

- `sec:case_study` (Section 6.1): `sierpinskiMaps`, `sierpinskiWeights`, `sierpinskiRNIFS`,
  `isContractingSimilarity_sierpinskiMaps`, `satisfiesOSC_sierpinskiMaps`,
  `similarityDimRatio_sierpinski`, `one_le_dimH_sierpinskiAttractor`.
- `sec:case_study` (Section 6.2): `sierpinskiNonlinearMap4`, `not_affine_sierpinskiNonlinearMap4`,
  `sierpinskiExtendedRNIFS`, `existsUnique_invariantMeasure_sierpinskiExtended`.
- `subsec:functions` (Section 4.2): `experimentMap8`, `contDiff_experimentMap8`.

## Formalization Notes

None in this module; see `Papers/arxiv_2505_18849/Errata.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_18849

section SierpinskiTriangle

/-- Coordinate constructor on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planeVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
lemma planeVec_apply_zero (x y : ℝ) : planeVec x y 0 = x := rfl

@[simp]
lemma planeVec_apply_one (x y : ℝ) : planeVec x y 1 = y := rfl

lemma planeVec_eta (v : EuclideanSpace ℝ (Fin 2)) : planeVec (v 0) (v 1) = v := by
  ext i
  fin_cases i <;> rfl

lemma norm_sq_planeVec (x y : ℝ) : ‖planeVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma dist_sq_planeVec (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planeVec x₁ y₁) (planeVec x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, show planeVec x₁ y₁ - planeVec x₂ y₂ = planeVec (x₁ - x₂) (y₁ - y₂) by
    ext i; fin_cases i <;> simp]
  exact norm_sq_planeVec (x₁ - x₂) (y₁ - y₂)

/-- First Sierpiński contraction $f_1(x, y) = (\frac{1}{2}x, \frac{1}{2}y)$. -/
noncomputable def sierpinskiMap0 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (v 0 / 2) (v 1 / 2)

/-- Second Sierpiński contraction $f_2(x, y) = (\frac{1}{2}x + \frac{1}{2}, \frac{1}{2}y)$. -/
noncomputable def sierpinskiMap1 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (v 0 / 2 + 1 / 2) (v 1 / 2)

/-- Third Sierpiński contraction
$f_3(x, y) = (\frac{1}{2}x + \frac{1}{4}, \frac{1}{2}y + \frac{\sqrt{3}}{4})$. -/
noncomputable def sierpinskiMap2 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (v 0 / 2 + 1 / 4) (v 1 / 2 + Real.sqrt 3 / 4)

/-- The three affine contractions of the classical Sierpiński triangle IFS on $\mathbb{R}^2$. -/
noncomputable def sierpinskiMaps :
    Fin 3 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => sierpinskiMap0
  | 1 => sierpinskiMap1
  | 2 => sierpinskiMap2

/-- Uniform probability vector $(1/3, 1/3, 1/3)$ for the Sierpiński triangle. -/
noncomputable def sierpinskiWeights : Fin 3 → ℝ := fun _ ↦ 1 / 3

@[simp]
lemma sierpinskiWeights_apply (i : Fin 3) : sierpinskiWeights i = 1 / 3 := rfl

/-- Each Sierpiński map is a contracting similarity with contraction ratio $1/2$. -/
theorem isContractingSimilarity_sierpinskiMaps (i : Fin 3) :
    Dynamics.IsContractingSimilarity (1 / 2) (sierpinskiMaps i) := by
  refine ⟨by norm_num, by norm_num, fun u v ↦ ?_⟩
  have hsq : dist (sierpinskiMaps i u) (sierpinskiMaps i v) ^ 2 =
      ((1 / 2 : ℝ) * dist u v) ^ 2 := by
    fin_cases i
    · simp only [sierpinskiMaps, sierpinskiMap0]
      rw [dist_sq_planeVec, mul_pow, ← planeVec_eta u, ← planeVec_eta v, dist_sq_planeVec]
      simp only [planeVec_apply_zero, planeVec_apply_one]
      ring
    · simp only [sierpinskiMaps, sierpinskiMap1]
      rw [dist_sq_planeVec, mul_pow, ← planeVec_eta u, ← planeVec_eta v, dist_sq_planeVec]
      simp only [planeVec_apply_zero, planeVec_apply_one]
      ring
    · simp only [sierpinskiMaps, sierpinskiMap2]
      rw [dist_sq_planeVec, mul_pow, ← planeVec_eta u, ← planeVec_eta v, dist_sq_planeVec]
      simp only [planeVec_apply_zero, planeVec_apply_one]
      ring
  have hnonneg1 : 0 ≤ dist (sierpinskiMaps i u) (sierpinskiMaps i v) := dist_nonneg
  have hnonneg2 : 0 ≤ (1 / 2 : ℝ) * dist u v := mul_nonneg (by norm_num) dist_nonneg
  nlinarith

/-- The open equilateral triangle witnessing the Open Set Condition for the Sierpiński IFS. -/
def sierpinskiOpenTriangle : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | 0 < v 1 ∧ v 1 < Real.sqrt 3 * v 0 ∧ v 1 < Real.sqrt 3 * (1 - v 0)}

/-- The open equilateral triangle is open, nonempty (containing $(1/2, 1/4)$), and bounded. -/
theorem isOpen_nonempty_isBounded_sierpinskiOpenTriangle :
    IsOpen sierpinskiOpenTriangle ∧ sierpinskiOpenTriangle.Nonempty ∧
      Bornology.IsBounded sierpinskiOpenTriangle := by
  have hcoord0 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (continuous_apply 0).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.continuous
  have hcoord1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (continuous_apply 1).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.continuous
  refine ⟨?_, ?_, ?_⟩
  · have h1 : IsOpen {v : EuclideanSpace ℝ (Fin 2) | 0 < v 1} :=
      isOpen_lt continuous_const hcoord1
    have h2 : IsOpen {v : EuclideanSpace ℝ (Fin 2) | v 1 < Real.sqrt 3 * v 0} :=
      isOpen_lt hcoord1 (continuous_const.mul hcoord0)
    have h3 : IsOpen {v : EuclideanSpace ℝ (Fin 2) | v 1 < Real.sqrt 3 * (1 - v 0)} :=
      isOpen_lt hcoord1 (continuous_const.mul (continuous_const.sub hcoord0))
    exact h1.inter (h2.inter h3)
  · refine ⟨planeVec (1 / 2) (1 / 4), ?_⟩
    have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    simp only [sierpinskiOpenTriangle, mem_ofPred_eq, planeVec_apply_zero, planeVec_apply_one]
    refine ⟨by norm_num, by nlinarith, by nlinarith⟩
  · refine isBounded_iff_forall_norm_le.2 ⟨2, fun v hv ↦ ?_⟩
    simp only [sierpinskiOpenTriangle, mem_ofPred_eq] at hv
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hx0 : 0 < v 0 := by nlinarith
    have hx1 : v 0 < 1 := by nlinarith
    have hy1 : v 1 < Real.sqrt 3 := by nlinarith
    have hsq : ‖v‖ ^ 2 ≤ 2 ^ 2 := by
      rw [← planeVec_eta v, norm_sq_planeVec]
      nlinarith
    nlinarith [norm_nonneg v]

/-- **Open Set Condition** for the Sierpiński triangle IFS (`Dynamics.SatisfiesOSC`). -/
theorem satisfiesOSC_sierpinskiMaps : Dynamics.SatisfiesOSC sierpinskiMaps := by
  refine ⟨sierpinskiOpenTriangle,
    isOpen_nonempty_isBounded_sierpinskiOpenTriangle.1,
    isOpen_nonempty_isBounded_sierpinskiOpenTriangle.2.2,
    isOpen_nonempty_isBounded_sierpinskiOpenTriangle.2.1, ?_, ?_⟩
  · intro i
    rintro _ ⟨v, hv, rfl⟩
    simp only [sierpinskiOpenTriangle, mem_ofPred_eq] at hv ⊢
    fin_cases i <;>
      simp only [sierpinskiMaps, sierpinskiMap0, sierpinskiMap1, sierpinskiMap2,
        planeVec_apply_zero, planeVec_apply_one] <;>
      refine ⟨?_, ?_, ?_⟩ <;>
      nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    simp only [sierpinskiOpenTriangle, mem_ofPred_eq] at hu hv
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    fin_cases i <;> fin_cases j
    all_goals try exact hij rfl
    · have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
      have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
      simp only [sierpinskiMaps, sierpinskiMap0, sierpinskiMap1,
        planeVec_apply_zero, planeVec_apply_one] at hx hy
      nlinarith
    · have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
      simp only [sierpinskiMaps, sierpinskiMap0, sierpinskiMap2, planeVec_apply_one] at hy
      nlinarith
    · have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
      have hx := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
      simp only [sierpinskiMaps, sierpinskiMap1, sierpinskiMap0,
        planeVec_apply_zero, planeVec_apply_one] at hx hy
      nlinarith
    · have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
      simp only [sierpinskiMaps, sierpinskiMap1, sierpinskiMap2, planeVec_apply_one] at hy
      nlinarith
    · have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
      simp only [sierpinskiMaps, sierpinskiMap2, sierpinskiMap0, planeVec_apply_one] at hy
      nlinarith
    · have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) heq
      simp only [sierpinskiMaps, sierpinskiMap2, sierpinskiMap1, planeVec_apply_one] at hy
      nlinarith

/-- The classical Sierpiński triangle formulated as an RNIFS on $\mathbb{R}^2$. -/
noncomputable def sierpinskiRNIFS : RNIFS (Fin 3) (EuclideanSpace ℝ (Fin 2)) where
  maps := sierpinskiMaps
  weights := sierpinskiWeights
  continuous_maps i := (isContractingSimilarity_sierpinskiMaps i).continuous
  weights_pos _ := by simp [sierpinskiWeights]
  sum_weights := by simp [sierpinskiWeights]

/-- Evaluation of the Lyapunov/similarity dimension ratio for the Sierpiński triangle with
uniform probability weights $p_i = 1/3$ and contraction ratios $s_i = 1/2$:
$$\frac{\sum_{i=1}^3 \frac{1}{3} \log(1/3)}{\sum_{i=1}^3 \frac{1}{3} \log(1/2)} =
\frac{\log 3}{\log 2}.$$ -/
theorem similarityDimRatio_sierpinski :
    (∑ i : Fin 3, sierpinskiWeights i * Real.log (sierpinskiWeights i)) /
      (∑ i : Fin 3, sierpinskiWeights i * Real.log (1 / 2 : ℝ)) =
      Real.log 3 / Real.log 2 := by
  simp only [sierpinskiWeights_apply, Fin.sum_univ_three]
  have hlog2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlog3 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  rw [hlog2, hlog3]
  have hne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hne]

/-- The closed ball $\overline{B}(0, 2) \subset \mathbb{R}^2$ is forward-invariant under the
Sierpiński maps. -/
theorem mapsTo_closedBall_two_sierpinski (i : Fin 3) :
    MapsTo (sierpinskiMaps i) (Metric.closedBall 0 2) (Metric.closedBall 0 2) := by
  intro v hv
  simp only [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≤ 4 := by
    have hsq : ‖v‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg v]
    rw [← planeVec_eta v, norm_sq_planeVec] at hsq
    exact hsq
  have hv0 : v 0 ^ 2 ≤ 4 := by nlinarith [sq_nonneg (v 1)]
  have hv1 : v 1 ^ 2 ≤ 4 := by nlinarith [sq_nonneg (v 0)]
  have hv0_le : v 0 ≤ 2 := by nlinarith
  have hv1_le : v 1 ≤ 2 := by nlinarith
  have hsqrt_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq_out : ‖sierpinskiMaps i v‖ ^ 2 ≤ 2 ^ 2 := by
    fin_cases i
    · simp only [sierpinskiMaps, sierpinskiMap0, norm_sq_planeVec]
      nlinarith
    · simp only [sierpinskiMaps, sierpinskiMap1, norm_sq_planeVec]
      nlinarith
    · simp only [sierpinskiMaps, sierpinskiMap2, norm_sq_planeVec]
      have hexp : (v 0 / 2 + 1 / 4) ^ 2 + (v 1 / 2 + Real.sqrt 3 / 4) ^ 2 =
          (v 0 ^ 2 + v 1 ^ 2) / 4 + v 0 / 4 + Real.sqrt 3 * v 1 / 4 + 1 / 4 := by
        nlinarith [hsqrt_sq]
      rw [hexp]
      nlinarith [Real.sqrt_nonneg 3]
  nlinarith [norm_nonneg (sierpinskiMaps i v)]

/-- Any nonempty closed subset $A \subseteq \overline{B}(0, 2) \subset \mathbb{R}^2$ satisfying
$\bigcup_{i=1}^3 f_i(A) = A$ for the Sierpiński contractions contains the horizontal base segment
$[0, 1] \times \{0\}$. -/
private lemma unitSegment_subset_of_sierpinski_invariant
    (A : Set (EuclideanSpace ℝ (Fin 2))) (hA_closed : IsClosed A) (hA_ne : A.Nonempty)
    (hA_sub : A ⊆ Metric.closedBall 0 2)
    (hA_cov : (⋃ i : Fin 3, sierpinskiMaps i '' A) = A) :
    segment ℝ (planeVec 0 0) (planeVec 1 0) ⊆ A := by
  have hmap_A : ∀ (i : Fin 3) (y : EuclideanSpace ℝ (Fin 2)),
      y ∈ A → sierpinskiMaps i y ∈ A := by
    intro i y hy
    rw [← hA_cov]
    exact mem_iUnion.2 ⟨i, mem_image_of_mem _ hy⟩
  have hstep_inf : ∀ (i : Fin 3) (x : EuclideanSpace ℝ (Fin 2)),
      Metric.infDist (sierpinskiMaps i x) A ≤ (1 / 2 : ℝ) * Metric.infDist x A := by
    intro i x
    suffices h2 : 2 * Metric.infDist (sierpinskiMaps i x) A ≤ Metric.infDist x A by linarith
    refine (Metric.le_infDist hA_ne).2 fun y hy ↦ ?_
    have hmem : sierpinskiMaps i y ∈ A := hmap_A i y hy
    have hle : Metric.infDist (sierpinskiMaps i x) A ≤
        dist (sierpinskiMaps i x) (sierpinskiMaps i y) :=
      Metric.infDist_le_dist_of_mem hmem
    rw [(isContractingSimilarity_sierpinskiMaps i).dist_eq x y] at hle
    linarith
  have hdist : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      Metric.infDist (planeVec t 0) A ≤ (1 / 2 : ℝ) ^ k * 4 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      obtain ⟨y₀, hy₀⟩ := hA_ne
      have ht_in : planeVec t 0 ∈ Metric.closedBall 0 2 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖planeVec t 0‖ ^ 2 ≤ 2 ^ 2 := by
          rw [norm_sq_planeVec]
          nlinarith [ht.1, ht.2]
        nlinarith [norm_nonneg (planeVec t 0)]
      have hy₀_in : y₀ ∈ Metric.closedBall 0 2 := hA_sub hy₀
      calc Metric.infDist (planeVec t 0) A
          ≤ dist (planeVec t 0) y₀ := Metric.infDist_le_dist_of_mem hy₀
        _ ≤ dist (planeVec t 0) 0 + dist 0 y₀ := dist_triangle _ _ _
        _ ≤ 2 + 2 := by
            rw [dist_comm 0 y₀]
            linarith [Metric.mem_closedBall.1 ht_in, Metric.mem_closedBall.1 hy₀_in]
        _ = (1 / 2 : ℝ) ^ 0 * 4 := by norm_num
    | succ k ih =>
      intro t ht
      by_cases hhalf : t ≤ 1 / 2
      · have ht' : 2 * t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
        have hstep : sierpinskiMaps 0 (planeVec (2 * t) 0) = planeVec t 0 := by
          simp only [sierpinskiMaps, sierpinskiMap0, planeVec_apply_zero, planeVec_apply_one]
          congr 1 <;> ring
        rw [← hstep]
        calc Metric.infDist (sierpinskiMaps 0 (planeVec (2 * t) 0)) A
            ≤ (1 / 2 : ℝ) * Metric.infDist (planeVec (2 * t) 0) A := hstep_inf 0 _
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * 4) :=
              mul_le_mul_of_nonneg_left (ih (2 * t) ht') (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * 4 := by ring
      · have ht' : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
        have hstep : sierpinskiMaps 1 (planeVec (2 * t - 1) 0) = planeVec t 0 := by
          simp only [sierpinskiMaps, sierpinskiMap1, planeVec_apply_zero, planeVec_apply_one]
          congr 1 <;> ring
        rw [← hstep]
        calc Metric.infDist (sierpinskiMaps 1 (planeVec (2 * t - 1) 0)) A
            ≤ (1 / 2 : ℝ) * Metric.infDist (planeVec (2 * t - 1) 0) A := hstep_inf 1 _
          _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * 4) :=
              mul_le_mul_of_nonneg_left (ih (2 * t - 1) ht') (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * 4 := by ring
  intro p hp
  rw [segment_eq_image] at hp
  rcases hp with ⟨t, ht, rfl⟩
  dsimp only
  have hline : (1 - t) • planeVec 0 0 + t • planeVec 1 0 = planeVec t 0 := by
    ext i
    fin_cases i <;> simp
  rw [hline]
  have hinf_zero : Metric.infDist (planeVec t 0) A = 0 := by
    refine le_antisymm ?_ Metric.infDist_nonneg
    have htlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * 4) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const 4
    exact ge_of_tendsto' htlim fun k ↦ hdist k t ht
  exact (hA_closed.mem_iff_infDist_zero hA_ne).2 hinf_zero

/-- The Sierpiński triangle compact attractor on $\overline{B}(0, 2)$ contains the horizontal
base segment $\mathrm{segment}\;\mathbb{R}\;(0, 0)\;(1, 0)$, hence has Hausdorff dimension
$\ge 1$. -/
theorem one_le_dimH_sierpinskiAttractor :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
    have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
    have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
      ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
    have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
    let sys := restrictRNIFS sierpinskiMaps sierpinskiWeights
      (fun i ↦ (isContractingSimilarity_sierpinskiMaps i).continuous)
      (fun _ ↦ by simp [sierpinskiWeights])
      (by simp [sierpinskiWeights])
      mapsTo_closedBall_two_sierpinski
    have hc : IsContractiveRNIFSWith (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) sys :=
      ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun i x y ↦ ((isContractingSimilarity_sierpinskiMaps i).dist_eq x.1 y.1).le⟩
    (1 : ℝ≥0∞) ≤
      dimH (Subtype.val '' RNIFS.attractor (sys.invariantMeasure hc.isContractiveOnAverage)) := by
  intro _ _ _ _ sys hc
  set A : Set (EuclideanSpace ℝ (Fin 2)) :=
    Subtype.val '' RNIFS.attractor (sys.invariantMeasure hc.isContractiveOnAverage)
  have hA_closed : IsClosed A :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).isClosed.isClosedMap_subtype_val _
      (RNIFS.isClosed_attractor _)
  have hA_nonempty : A.Nonempty :=
    (RNIFS.nonempty_attractor (sys.invariantMeasure hc.isContractiveOnAverage)).image Subtype.val
  have hA_sub : A ⊆ Metric.closedBall 0 2 := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have hA_cov : (⋃ i : Fin 3, sierpinskiMaps i '' A) = A := by
    have hsub := sys.iUnion_image_attractor_eq
      (sys.isInvariantMeasure_invariantMeasure hc.isContractiveOnAverage)
    ext y
    simp only [A, mem_iUnion, mem_image, Subtype.exists]
    constructor
    · rintro ⟨i, _, ⟨x, hxS, hxA, rfl⟩, rfl⟩
      have hmem : (⟨sierpinskiMaps i x, mapsTo_closedBall_two_sierpinski i hxS⟩ :
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∈
          ⋃ j : Fin 3, sys.maps j '' RNIFS.attractor
            (sys.invariantMeasure hc.isContractiveOnAverage) :=
        mem_iUnion.2 ⟨i, ⟨x, hxS⟩, hxA, rfl⟩
      rw [hsub] at hmem
      exact ⟨sierpinskiMaps i x, mapsTo_closedBall_two_sierpinski i hxS, hmem, rfl⟩
    · rintro ⟨x, hxS, hxA, rfl⟩
      rw [← hsub] at hxA
      rcases mem_iUnion.1 hxA with ⟨i, ⟨z, hzS⟩, hzA, hzeq⟩
      have hval := congrArg Subtype.val hzeq
      exact ⟨i, z, ⟨z, hzS, hzA, rfl⟩, hval⟩
  have hneq : planeVec 0 0 ≠ planeVec 1 0 := by
    intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) heq
    simp at h0
  calc (1 : ℝ≥0∞)
      = dimH (segment ℝ (planeVec 0 0) (planeVec 1 0)) := (Real.dimH_segment hneq).symm
    _ ≤ dimH A :=
        dimH_mono (unitSegment_subset_of_sierpinski_invariant A hA_closed hA_nonempty hA_sub hA_cov)

end SierpinskiTriangle

section NonlinearExtension

/-- Nonlinear perturbation $f_4(x, y) = (\sin(\pi x) \cdot y,\, \cos(\pi y) \cdot x)$ from
Section 6.2. -/
noncomputable def sierpinskiNonlinearMap4
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (Real.sin (Real.pi * v 0) * v 1) (Real.cos (Real.pi * v 1) * v 0)

/-- Nonlinear map $f_8(x, y) = (\sin(xy) - \cos(y),\, \sin(y^2 + x))$ from Section 4.2. -/
noncomputable def experimentMap8
    (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeVec (Real.sin (v 0 * v 1) - Real.cos (v 1)) (Real.sin (v 1 ^ 2 + v 0))

/-- `sierpinskiNonlinearMap4` is $C^\infty$ (in particular $C^1$). -/
theorem contDiff_sierpinskiNonlinearMap4 : ContDiff ℝ ⊤ sierpinskiNonlinearMap4 := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  have he : ContDiff ℝ ⊤ e := e.contDiff
  have he_symm : ContDiff ℝ ⊤ e.symm := e.symm.contDiff
  have h0 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (n := (⊤ : WithTop ℕ∞)) (0 : Fin 2)).comp he
  have h1 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (n := (⊤ : WithTop ℕ∞)) (1 : Fin 2)).comp he
  have hc0 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (Real.pi * v 0) * v 1) :=
    ((Real.contDiff_sin.comp (contDiff_const.mul h0)).mul h1)
  have hc1 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.cos (Real.pi * v 1) * v 0) :=
    ((Real.contDiff_cos.comp (contDiff_const.mul h1)).mul h0)
  have hpi : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (![Real.sin (Real.pi * v 0) * v 1, Real.cos (Real.pi * v 1) * v 0] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  exact he_symm.comp hpi

/-- `experimentMap8` is $C^\infty$ (in particular $C^1$). -/
theorem contDiff_experimentMap8 : ContDiff ℝ ⊤ experimentMap8 := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv
  have he : ContDiff ℝ ⊤ e := e.contDiff
  have he_symm : ContDiff ℝ ⊤ e.symm := e.symm.contDiff
  have h0 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (n := (⊤ : WithTop ℕ∞)) (0 : Fin 2)).comp he
  have h1 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
    (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 ↦ ℝ) (n := (⊤ : WithTop ℕ∞)) (1 : Fin 2)).comp he
  have hc0 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (v 0 * v 1) - Real.cos (v 1)) :=
    (Real.contDiff_sin.comp (h0.mul h1)).sub (Real.contDiff_cos.comp h1)
  have hc1 : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (v 1 ^ 2 + v 0)) :=
    Real.contDiff_sin.comp ((h1.pow 2).add h0)
  have hpi : ContDiff ℝ ⊤ (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (![Real.sin (v 0 * v 1) - Real.cos (v 1), Real.sin (v 1 ^ 2 + v 0)] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
  exact he_symm.comp hpi

/-- `sierpinskiNonlinearMap4` is genuinely nonlinear (not affine):
$f_4(1, 1) \neq f_4(1, 0) + f_4(0, 1) - f_4(0, 0)$. -/
theorem not_affine_sierpinskiNonlinearMap4 :
    sierpinskiNonlinearMap4 (planeVec 1 1) ≠
      sierpinskiNonlinearMap4 (planeVec 1 0) +
        sierpinskiNonlinearMap4 (planeVec 0 1) -
        sierpinskiNonlinearMap4 (planeVec 0 0) := by
  intro h
  have hy := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
  simp only [sierpinskiNonlinearMap4, PiLp.sub_apply, PiLp.add_apply,
    planeVec_apply_zero, planeVec_apply_one, mul_zero, mul_one, Real.cos_zero,
    Real.cos_pi] at hy
  norm_num at hy

/-- The extended four-map family $\{f_1, f_2, f_3, f_4\}$ from Section 6.2. -/
noncomputable def sierpinskiExtendedMaps :
    Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => sierpinskiMap0
  | 1 => sierpinskiMap1
  | 2 => sierpinskiMap2
  | 3 => sierpinskiNonlinearMap4

/-- Uniform probabilities $(1/4, 1/4, 1/4, 1/4)$ for the extended Sierpiński RNIFS. -/
noncomputable def sierpinskiExtendedWeights : Fin 4 → ℝ := fun _ ↦ 1 / 4

/-- The nonlinear Sierpiński RNIFS extension $\mathcal{F}' = \{f_1, f_2, f_3, f_4\}$ with uniform
weights $p_i = 1/4$ on $\mathbb{R}^2$. -/
noncomputable def sierpinskiExtendedRNIFS : RNIFS (Fin 4) (EuclideanSpace ℝ (Fin 2)) where
  maps := sierpinskiExtendedMaps
  weights := sierpinskiExtendedWeights
  continuous_maps i := by
    fin_cases i
    · exact (isContractingSimilarity_sierpinskiMaps 0).continuous
    · exact (isContractingSimilarity_sierpinskiMaps 1).continuous
    · exact (isContractingSimilarity_sierpinskiMaps 2).continuous
    · exact contDiff_sierpinskiNonlinearMap4.continuous
  weights_pos _ := by simp [sierpinskiExtendedWeights]
  sum_weights := by simp [sierpinskiExtendedWeights]

/-- `sierpinskiNonlinearMap4` maps every closed ball $\overline{B}(0, R)$ ($R \ge 0$) into
itself. -/
theorem mapsTo_closedBall_sierpinskiNonlinearMap4 {R : ℝ} :
    MapsTo sierpinskiNonlinearMap4 (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
  intro v hv
  simp only [Metric.mem_closedBall, dist_zero_right] at hv ⊢
  have hsin : (Real.sin (Real.pi * v 0)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hcos : (Real.cos (Real.pi * v 1)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hsq : ‖sierpinskiNonlinearMap4 v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sierpinskiNonlinearMap4, norm_sq_planeVec]
    conv_rhs => rw [← planeVec_eta v, norm_sq_planeVec]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hle_norm : ‖sierpinskiNonlinearMap4 v‖ ≤ ‖v‖ := by
    nlinarith [norm_nonneg (sierpinskiNonlinearMap4 v), norm_nonneg v]
  exact hle_norm.trans hv

/-- Lipschitz bound $\|f_4(u) - f_4(v)\| \le 13 \|u - v\|$ on $\overline{B}(0, 2)$. -/
theorem dist_sierpinskiNonlinearMap4_le_on_closedBall_two
    {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    (hv : v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :
    dist (sierpinskiNonlinearMap4 u) (sierpinskiNonlinearMap4 v) ≤ 13 * dist u v := by
  simp only [Metric.mem_closedBall, dist_zero_right] at hu hv
  have hu1 : |u 1| ≤ 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u (1 : Fin 2)).trans hu
  have hv0 : |v 0| ≤ 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv
  have hdx : |u 0 - v 0| ≤ dist u v := by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
    exact PiLp.norm_apply_le (u - v) (0 : Fin 2)
  have hdy : |u 1 - v 1| ≤ dist u v := by
    rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
    exact PiLp.norm_apply_le (u - v) (1 : Fin 2)
  have hsin_lip : |Real.sin (Real.pi * u 0) - Real.sin (Real.pi * v 0)| ≤
      Real.pi * |u 0 - v 0| := by
    have h1 : |Real.sin (Real.pi * u 0) - Real.sin (Real.pi * v 0)| ≤
        |Real.pi * u 0 - Real.pi * v 0| := by
      simpa [Real.dist_eq] using
        LipschitzWith.dist_le_mul Real.lipschitzWith_sin (Real.pi * u 0) (Real.pi * v 0)
    calc |Real.sin (Real.pi * u 0) - Real.sin (Real.pi * v 0)|
        ≤ |Real.pi * u 0 - Real.pi * v 0| := h1
      _ = Real.pi * |u 0 - v 0| := by
          rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  have hcos_lip : |Real.cos (Real.pi * u 1) - Real.cos (Real.pi * v 1)| ≤
      Real.pi * |u 1 - v 1| := by
    have h1 : |Real.cos (Real.pi * u 1) - Real.cos (Real.pi * v 1)| ≤
        |Real.pi * u 1 - Real.pi * v 1| := by
      simpa [Real.dist_eq] using
        LipschitzWith.dist_le_mul Real.lipschitzWith_cos (Real.pi * u 1) (Real.pi * v 1)
    calc |Real.cos (Real.pi * u 1) - Real.cos (Real.pi * v 1)|
        ≤ |Real.pi * u 1 - Real.pi * v 1| := h1
      _ = Real.pi * |u 1 - v 1| := by
          rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
  have hc0 : |Real.sin (Real.pi * u 0) * u 1 - Real.sin (Real.pi * v 0) * v 1| ≤
      (2 * Real.pi + 1) * dist u v := by
    have hsplit : Real.sin (Real.pi * u 0) * u 1 - Real.sin (Real.pi * v 0) * v 1 =
        (Real.sin (Real.pi * u 0) - Real.sin (Real.pi * v 0)) * u 1 +
          Real.sin (Real.pi * v 0) * (u 1 - v 1) := by ring
    rw [hsplit]
    calc |(Real.sin (Real.pi * u 0) - Real.sin (Real.pi * v 0)) * u 1 +
            Real.sin (Real.pi * v 0) * (u 1 - v 1)|
        ≤ |(Real.sin (Real.pi * u 0) - Real.sin (Real.pi * v 0)) * u 1| +
            |Real.sin (Real.pi * v 0) * (u 1 - v 1)| := abs_add_le _ _
      _ = |Real.sin (Real.pi * u 0) - Real.sin (Real.pi * v 0)| * |u 1| +
            |Real.sin (Real.pi * v 0)| * |u 1 - v 1| := by rw [abs_mul, abs_mul]
      _ ≤ (Real.pi * |u 0 - v 0|) * 2 + 1 * |u 1 - v 1| := by
          gcongr
          exact Real.abs_sin_le_one _
      _ ≤ (Real.pi * dist u v) * 2 + 1 * dist u v := by
          nlinarith [Real.pi_pos]
      _ = (2 * Real.pi + 1) * dist u v := by ring
  have hc1 : |Real.cos (Real.pi * u 1) * u 0 - Real.cos (Real.pi * v 1) * v 0| ≤
      (2 * Real.pi + 1) * dist u v := by
    have hsplit : Real.cos (Real.pi * u 1) * u 0 - Real.cos (Real.pi * v 1) * v 0 =
        Real.cos (Real.pi * u 1) * (u 0 - v 0) +
          (Real.cos (Real.pi * u 1) - Real.cos (Real.pi * v 1)) * v 0 := by ring
    rw [hsplit]
    calc |Real.cos (Real.pi * u 1) * (u 0 - v 0) +
            (Real.cos (Real.pi * u 1) - Real.cos (Real.pi * v 1)) * v 0|
        ≤ |Real.cos (Real.pi * u 1) * (u 0 - v 0)| +
            |(Real.cos (Real.pi * u 1) - Real.cos (Real.pi * v 1)) * v 0| := abs_add_le _ _
      _ = |Real.cos (Real.pi * u 1)| * |u 0 - v 0| +
            |Real.cos (Real.pi * u 1) - Real.cos (Real.pi * v 1)| * |v 0| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * |u 0 - v 0| + (Real.pi * |u 1 - v 1|) * 2 := by
          gcongr
          exact Real.abs_cos_le_one _
      _ ≤ 1 * dist u v + (Real.pi * dist u v) * 2 := by
          nlinarith [Real.pi_pos]
      _ = (2 * Real.pi + 1) * dist u v := by ring
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hc0' : |Real.sin (Real.pi * u 0) * u 1 - Real.sin (Real.pi * v 0) * v 1| ≤
      9 * dist u v := by
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hc1' : |Real.cos (Real.pi * u 1) * u 0 - Real.cos (Real.pi * v 1) * v 0| ≤
      9 * dist u v := by
    nlinarith [dist_nonneg (x := u) (y := v)]
  have hsq : dist (sierpinskiNonlinearMap4 u) (sierpinskiNonlinearMap4 v) ^ 2 ≤
      (13 * dist u v) ^ 2 := by
    simp only [sierpinskiNonlinearMap4]
    rw [dist_sq_planeVec]
    have hsq0 : (Real.sin (Real.pi * u 0) * u 1 - Real.sin (Real.pi * v 0) * v 1) ^ 2 ≤
        (9 * dist u v) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc0' 2
    have hsq1 : (Real.cos (Real.pi * u 1) * u 0 - Real.cos (Real.pi * v 1) * v 0) ^ 2 ≤
        (9 * dist u v) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hc1' 2
    nlinarith [sq_nonneg (dist u v)]
  nlinarith [dist_nonneg (x := sierpinskiNonlinearMap4 u) (y := sierpinskiNonlinearMap4 v),
    dist_nonneg (x := u) (y := v)]

/-- The four-map nonlinear Sierpiński family $\{f_1, f_2, f_3, f_4\}$ leaves $\overline{B}(0, 2)$
forward-invariant. -/
theorem mapsTo_closedBall_two_sierpinskiExtended (i : Fin 4) :
    MapsTo (sierpinskiExtendedMaps i) (Metric.closedBall 0 2) (Metric.closedBall 0 2) := by
  fin_cases i
  · exact mapsTo_closedBall_two_sierpinski 0
  · exact mapsTo_closedBall_two_sierpinski 1
  · exact mapsTo_closedBall_two_sierpinski 2
  · exact mapsTo_closedBall_sierpinskiNonlinearMap4

/-- Even though $f_4$ is non-contractive and nonlinear, pairing $\{f_1, f_2, f_3, f_4\}$ with
strictly positive weights $(27/84, 27/84, 27/84, 3/84)$ yields an average-contractive RNIFS on
$\overline{B}(0, 2)$ with a unique invariant probability measure and weak trajectory
convergence. -/
theorem existsUnique_invariantMeasure_sierpinskiExtended :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 2)) := borel _
    have : BorelSpace (EuclideanSpace ℝ (Fin 2)) := ⟨rfl⟩
    let p : Fin 4 → ℝ := ![27 / 84, 27 / 84, 27 / 84, 3 / 84]
    have : Nonempty (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
      ⟨⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
    have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 2)
    let sys := restrictRNIFS sierpinskiExtendedMaps p
      sierpinskiExtendedRNIFS.continuous_maps
      (fun i ↦ by fin_cases i <;> norm_num [p])
      (by simp [p, Fin.sum_univ_four]; norm_num)
      mapsTo_closedBall_two_sierpinskiExtended
    ∃! μStar : ProbabilityMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2),
      sys.IsInvariantMeasure μStar ∧
        ∀ x₀ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
          Tendsto (sys.orbitLaw x₀) atTop (𝓝 μStar) := by
  intro _ _ p _ _ sys
  let L : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 13]
  have hc : IsContractiveOnAverageRNIFSWith L sys := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [L], fun i x y ↦ ?_, ?_⟩
    · fin_cases i
      · exact ((isContractingSimilarity_sierpinskiMaps 0).dist_eq x.1 y.1).le
      · exact ((isContractingSimilarity_sierpinskiMaps 1).dist_eq x.1 y.1).le
      · exact ((isContractingSimilarity_sierpinskiMaps 2).dist_eq x.1 y.1).le
      · exact dist_sierpinskiNonlinearMap4_le_on_closedBall_two x.2 y.2
    · change ∑ i : Fin 4, p i * L i < 1
      simp only [p, L, Fin.sum_univ_four, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
      norm_num
  refine ⟨sys.invariantMeasure hc,
    ⟨sys.isInvariantMeasure_invariantMeasure hc,
      fun x₀ ↦ sys.tendsto_orbitLaw_of_contractiveOnAverage hc x₀⟩, ?_⟩
  rintro μ ⟨hμ, _⟩
  exact sys.eq_invariantMeasure_of_hutchinsonOp_eq hc hμ

end NonlinearExtension

end Papers.arxiv_2505_18849
