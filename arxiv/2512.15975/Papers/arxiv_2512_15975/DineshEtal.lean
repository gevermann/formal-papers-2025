module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 11", arXiv:2512.15975, https://arxiv.org/abs/2512.15975v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_15975.Preliminaries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Parametric Digital Metric Reductions and Corrected Fixed Point Theorems (Section 3)

This module formalizes Section 3 (`\section{\cite{DineshEtal}'s ``novel approach"}`, lines 413–778)
of Laurence Boxer, *"Remarks on Fixed Point Assertions in Digital Topology, 11"*
(`arXiv:2512.15975v1`), under standard Lean axioms.

## Main declarations

- **Subsection 3.1 (Parametric metrics and continuity notions)**:
  `IsParametricMetric`, `isParametricMetric_def`, `isParametricMetric_iff`,
  `metricSpaceOfParametricMetric`, `digitalMetricSpaceOfParametricMetric`,
  `isParametricMetric_const_dist`, `isParametricMetric_mul_dist`,
  `isParametricMetric_const_intLpDist_two`, `isParametricMetric_linear_intLpDist_two`,
  `boxerStaeckerSet`, `boxerStaeckerImage`, `boxerStaeckerSpace`, `boxerStaeckerMap`,
  `boxerStaeckerMap_contraction`, `continuous_boxerStaeckerMap`,
  `not_isImageContinuous_boxerStaeckerMap`, `not_isKappaContinuous_boxerStaeckerMap`,
  `boxerStaecker_continuous_not_digitalContinuous`, `intervalZeroTwoImage`,
  `intervalZeroTwoSpace`, `intervalJumpMap`, `intervalJumpMap_continuous_not_digitalContinuous`.
- **Subsection 3.2 (Ćirić quasi-contractions with $0 \le c < 1/2$)**:
  `div_one_sub_lt_one_iff`, `nonneg_and_div_one_sub_lt_one_iff`,
  `one_le_div_one_sub_of_half_le`, `exists_mem_Ico_zero_one_not_div_one_sub_lt_one`,
  `existsUnique_fixedPt_of_quasiContraction_lt_half_complete`,
  `existsUnique_fixedPt_of_quasiContraction_lt_half`.
- **Subsection 3.3 (Kannan–Chatterjea contractions with $a + b < 1/2$)**:
  `raySuccMap`, `dist_raySuccMap`, `isKappaContinuous_raySuccMap`, `continuous_raySuccMap`,
  `raySuccMap_kannanChatterjea_ineq`, `not_isFixedPt_raySuccMap`,
  `raySuccMap_counterexample_without_uniformDiscreteness`,
  `existsUnique_fixedPt_of_kannanChatterjea_complete`,
  `existsUnique_fixedPt_of_kannanChatterjea`, `exists_fixedPt_of_kannanChatterjea`.
- **Subsection 3.4 (Rational contractions and power-of-two counterexample)**:
  `powTwoSet`, `powTwoDigitalImage`, `powTwoDigitalMetricSpace`, `powTwoDoubleMap`,
  `isUniformlyDiscrete_powTwoDigitalMetricSpace`, `completeSpace_powTwoDigitalMetricSpace`,
  `dist_powTwoDoubleMap`, `three_halves_mul_dist_le_powTwoDoubleMap`,
  `powTwoDoubleMap_dinesh_reversed_rational_ineq`, `not_isFixedPt_powTwoDoubleMap`,
  `powTwoDoubleMap_counterexample`,
  `existsUnique_fixedPt_of_rationalContraction_complete`,
  `existsUnique_fixedPt_of_rationalContraction`.
- **Concrete 2D example for all three contraction classes**:
  `jointWitnessSet`, `jointWitnessImage`, `jointWitnessSpace`, `jointWitnessMap`,
  `jointWitnessMap_nonconstant`, `jointWitnessMap_quasiContraction`,
  `jointWitnessMap_kannanChatterjea`, `jointWitnessMap_rationalContraction`,
  `jointWitness_satisfies_all_section3_theorems`.

## Source correspondence

- Subsection 3.1 (lines 463–475; note that the $c_u$-adjacency critique on lines 434–441 is
  formalized as `exists_nonadjacent_satisfying_dinesh_cu_clause` in `Preliminaries.lean`):
  `IsParametricMetric`, `isParametricMetric_def`, `isParametricMetric_iff`,
  `metricSpaceOfParametricMetric`, `metricSpaceOfParametricMetric_dist`,
  `digitalMetricSpaceOfParametricMetric`, `digitalMetricSpaceOfParametricMetric_def`,
  `digitalMetricSpaceOfParametricMetric_carrier`, `digitalMetricSpaceOfParametricMetric_adj`,
  `digitalMetricSpaceOfParametricMetric_toDigitalImage`,
  `digitalMetricSpaceOfParametricMetric_dist`, `isParametricMetric_const_dist`,
  `isParametricMetric_mul_dist`, `IsParametricMetric.comp_injective`,
  `isParametricMetric_const_intLpDist_two`, `isParametricMetric_linear_intLpDist_two`,
  `boxerStaeckerSet`, `boxerStaeckerImage`, `boxerStaeckerImage_connected`, `boxerStaeckerSpace`,
  `boxerStaeckerMap`, `boxerStaeckerMap_contraction`, `continuous_boxerStaeckerMap`,
  `not_isImageContinuous_boxerStaeckerMap`, `not_isKappaContinuous_boxerStaeckerMap`,
  `boxerStaecker_continuous_not_digitalContinuous`, `intervalZeroTwoImage`,
  `intervalZeroTwoImage_connected`, `intervalZeroTwoSpace`, `intervalJumpMap`,
  `continuous_intervalJumpMap`, `not_isImageContinuous_intervalJumpMap`,
  `not_isKappaContinuous_intervalJumpMap`, `intervalJumpMap_continuous_not_digitalContinuous`.
- Subsection 3.2 (`\label{DineshEtal3.1corrected}`, lines 484–573):
  `div_one_sub_lt_one_iff`, `nonneg_and_div_one_sub_lt_one_iff`,
  `one_le_div_one_sub_of_half_le`, `exists_mem_Ico_zero_one_not_div_one_sub_lt_one`,
  `existsUnique_fixedPt_of_quasiContraction_lt_half_complete`,
  `existsUnique_fixedPt_of_quasiContraction_lt_half`.
- Subsection 3.3 (`\label{DineshEtal3.2corrected}`, lines 575–675):
  `raySuccMap`, `raySuccMap_def`, `raySuccMap_coe`, `dist_raySuccMap`,
  `isKappaContinuous_raySuccMap`, `isImageContinuous_raySuccMap`, `continuous_raySuccMap`,
  `raySuccMap_kannanChatterjea_ineq`, `not_isFixedPt_raySuccMap`,
  `raySuccMap_counterexample_without_uniformDiscreteness`,
  `existsUnique_fixedPt_of_kannanChatterjea_complete`,
  `existsUnique_fixedPt_of_kannanChatterjea`, `exists_fixedPt_of_kannanChatterjea`.
- Subsection 3.4 (Example 3.3 and Proposition 3.4, lines 677–778):
  `powTwoSet`, `powTwoSet_def`, `mem_powTwoSet_iff`, `powTwoSet_nonempty`, `powTwoDigitalImage`,
  `powTwoDigitalMetricSpace`, `powTwoDigitalMetricSpace_dist`, `powTwoDoubleMap`,
  `powTwoDoubleMap_def`, `powTwoDoubleMap_coe`, `isUniformlyDiscrete_powTwoDigitalMetricSpace`,
  `completeSpace_powTwoDigitalMetricSpace`, `continuous_powTwoDoubleMap`,
  `dist_powTwoDoubleMap`, `three_halves_mul_dist_le_powTwoDoubleMap`,
  `powTwoDoubleMap_dinesh_reversed_rational_ineq`, `not_isFixedPt_powTwoDoubleMap`,
  `powTwoDoubleMap_counterexample`,
  `existsUnique_fixedPt_of_rationalContraction_complete`,
  `existsUnique_fixedPt_of_rationalContraction`.
- Subsections 3.2–3.4 (concrete 2D example on $\mathbb{Z}^2$):
  `jointWitnessSet`, `jointWitnessImage`, `jointWitnessSpace`,
  `isUniformlyDiscrete_jointWitnessSpace`, `jointWitnessMap`, `jointWitnessMap_nonconstant`,
  `jointWitnessMap_quasiContraction`, `jointWitnessMap_kannanChatterjea`,
  `jointWitnessMap_rationalContraction`, `jointWitness_satisfies_all_section3_theorems`.

## Formalization Notes

- Subsection 3.3, Theorem 3.2 (`\label{DineshEtal3.2corrected}`, `arXiv:2512.15975v1`,
  lines 615–627): the bulleted discussion immediately preceding the theorem (lines 603–604) notes
  that uniform discreteness of $d$ is added, and the proof (line 661) invokes Proposition 2.7,
  which requires uniform discreteness. However, the formal theorem
  statement on line 617 writes "Let $(X, d, \kappa)$ be a digital image" without stating that
  $(X, d, \kappa)$ is a uniformly discrete digital metric space. Without uniform discreteness (or
  completeness), the conclusion fails on the $c_1$-connected digital metric space
  `nonUniformlyDiscreteRay` under `raySuccMap` ($x \mapsto x + 1$) with $a = 1/5$ and $b = 0$
  (`raySuccMap_counterexample_without_uniformDiscreteness`), even though `raySuccMap` is both
  $c_1$-continuous and metrically continuous. The repaired theorems
  `exists_fixedPt_of_kannanChatterjea` and `existsUnique_fixedPt_of_kannanChatterjea` make
  `(X : DigitalMetricSpace n)` and `(hd : IsUniformlyDiscrete X)` explicit.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2512_15975

/-! ### 1. Parametric Metrics and Metric Continuity vs. Digital Continuity (Subsection 3.1) -/

/-- A function $M : X \to X \to \mathbb{R} \to \mathbb{R}$ is a parametric metric on $X$ if for
every positive parameter $t > 0$, the slice $(x, y) \mapsto M(x, y, t)$ satisfies nonnegativity,
identity of indiscernibles, symmetry, and the triangle inequality. -/
def IsParametricMetric {X : Type*} (M : X → X → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    (∀ x y : X, 0 ≤ M x y t) ∧
    (∀ x y : X, M x y t = 0 ↔ x = y) ∧
    (∀ x y : X, M x y t = M y x t) ∧
    (∀ x y z : X, M x z t ≤ M x y t + M y z t)

/-- Definitional unfolding of `IsParametricMetric`. -/
lemma isParametricMetric_def {X : Type*} (M : X → X → ℝ → ℝ) :
    IsParametricMetric M =
      (∀ t : ℝ, 0 < t →
        (∀ x y : X, 0 ≤ M x y t) ∧
        (∀ x y : X, M x y t = 0 ↔ x = y) ∧
        (∀ x y : X, M x y t = M y x t) ∧
        (∀ x y z : X, M x z t ≤ M x y t + M y z t)) := rfl

/-- Characterization of `IsParametricMetric`. -/
@[simp, grind =] lemma isParametricMetric_iff {X : Type*} {M : X → X → ℝ → ℝ} :
    IsParametricMetric M ↔
      ∀ t : ℝ, 0 < t →
        (∀ x y : X, 0 ≤ M x y t) ∧
        (∀ x y : X, M x y t = 0 ↔ x = y) ∧
        (∀ x y : X, M x y t = M y x t) ∧
        (∀ x y z : X, M x z t ≤ M x y t + M y z t) := Iff.rfl

/-- Fixing any positive parameter $t > 0$ reduces a parametric metric $M$ to an ordinary
`MetricSpace` with distance $d(x, y) = M(x, y, t)$. -/
@[instance_reducible]
noncomputable def metricSpaceOfParametricMetric {X : Type*} {M : X → X → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t) : MetricSpace X :=
  let d : X → X → ℝ := fun x y ↦ M x y t
  have ⟨hnonneg, hzero, hcomm, htri⟩ := hM t ht
  have hd_self : ∀ x : X, d x x = 0 := fun x ↦ (hzero x x).mpr rfl
  { dist := d
    dist_self := hd_self
    dist_comm := hcomm
    dist_triangle := htri
    edist_dist := fun x y ↦ (ENNReal.ofReal_eq_coe_nnreal (hnonneg x y)).symm
    toUniformSpace := UniformSpace.ofDist d hd_self hcomm htri
    toBornology := Bornology.ofDist d hcomm htri
    eq_of_dist_eq_zero := fun {x y} h0 ↦ (hzero x y).mp h0 }

/-- Distance evaluation in `metricSpaceOfParametricMetric`. -/
@[simp] lemma metricSpaceOfParametricMetric_dist {X : Type*} {M : X → X → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t) (x y : X) :
    @dist X (metricSpaceOfParametricMetric hM ht).toDist x y = M x y t := rfl

/-- Equip a digital image $D$ and a parametric metric $M$ at fixed $t > 0$ as a
`DigitalMetricSpace`. -/
noncomputable def digitalMetricSpaceOfParametricMetric {n : ℕ}
    (D : SimpleGraph.DigitalImage n) {M : D.carrier → D.carrier → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t) : DigitalMetricSpace n :=
  DigitalMetricSpace.ofDigitalImage D (metricSpaceOfParametricMetric hM ht)

lemma digitalMetricSpaceOfParametricMetric_def {n : ℕ}
    (D : SimpleGraph.DigitalImage n) {M : D.carrier → D.carrier → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t) :
    digitalMetricSpaceOfParametricMetric D hM ht =
      DigitalMetricSpace.ofDigitalImage D (metricSpaceOfParametricMetric hM ht) := rfl

@[simp, grind =] lemma digitalMetricSpaceOfParametricMetric_carrier {n : ℕ}
    (D : SimpleGraph.DigitalImage n) {M : D.carrier → D.carrier → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t) :
    (digitalMetricSpaceOfParametricMetric D hM ht).carrier = D.carrier := rfl

@[simp, grind =] lemma digitalMetricSpaceOfParametricMetric_adj {n : ℕ}
    (D : SimpleGraph.DigitalImage n) {M : D.carrier → D.carrier → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t) :
    (digitalMetricSpaceOfParametricMetric D hM ht).adj = D.adj := rfl

@[simp] lemma digitalMetricSpaceOfParametricMetric_toDigitalImage {n : ℕ}
    (D : SimpleGraph.DigitalImage n) {M : D.carrier → D.carrier → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t) :
    (digitalMetricSpaceOfParametricMetric D hM ht).toDigitalImage = D := rfl

/-- Distance evaluation in `digitalMetricSpaceOfParametricMetric`. -/
@[simp] theorem digitalMetricSpaceOfParametricMetric_dist {n : ℕ}
    (D : SimpleGraph.DigitalImage n) {M : D.carrier → D.carrier → ℝ → ℝ}
    (hM : IsParametricMetric M) {t : ℝ} (ht : 0 < t)
    (x y : digitalMetricSpaceOfParametricMetric D hM ht) :
    dist x y = M x y t := rfl

/-- Any ordinary metric space $(X, d)$ induces a parameter-independent parametric metric
$(x, y, t) \mapsto d(x, y)$. -/
theorem isParametricMetric_const_dist (X : Type*) [MetricSpace X] :
    IsParametricMetric (fun (x y : X) (_ : ℝ) ↦ dist x y) :=
  fun _ _ ↦ ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero,
    fun x y ↦ dist_comm x y, fun x y z ↦ dist_triangle x y z⟩

/-- Scaling any metric $d$ linearly by $t > 0$ yields a parametric metric
$(x, y, t) \mapsto t \cdot d(x, y)$. -/
theorem isParametricMetric_mul_dist (X : Type*) [MetricSpace X] :
    IsParametricMetric (fun (x y : X) (t : ℝ) ↦ t * dist x y) := by
  intro t ht
  refine ⟨fun _ _ ↦ mul_nonneg ht.le dist_nonneg, fun x y ↦ ?_,
    fun x y ↦ by dsimp only; rw [dist_comm], fun x y z ↦ ?_⟩
  · dsimp only
    rw [mul_eq_zero, or_iff_right ht.ne', dist_eq_zero]
  · dsimp only
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle x y z) ht.le

/-- Pulling back a parametric metric along an injective map preserves `IsParametricMetric`. -/
theorem IsParametricMetric.comp_injective {X Y : Type*} {M : Y → Y → ℝ → ℝ}
    (hM : IsParametricMetric M) {g : X → Y} (hg : Function.Injective g) :
    IsParametricMetric (fun x y t ↦ M (g x) (g y) t) := by
  intro t ht
  obtain ⟨hnonneg, hzero, hcomm, htri⟩ := hM t ht
  exact ⟨fun x y ↦ hnonneg (g x) (g y),
    fun x y ↦ (hzero (g x) (g y)).trans hg.eq_iff,
    fun x y ↦ hcomm (g x) (g y),
    fun x y z ↦ htri (g x) (g y) (g z)⟩

/-- Positive witness on $\mathbb{Z}^2$: the constant-in-$t$ Euclidean lattice metric
$(x, y, t) \mapsto \mathrm{intLpDist}_2(x, y)$ is a parametric metric. -/
theorem isParametricMetric_const_intLpDist_two :
    IsParametricMetric (fun (x y : Fin 2 → ℤ) (_ : ℝ) ↦ intLpDist 2 x y) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hpull := (isParametricMetric_const_dist (PiLp 2 (fun _ : Fin 2 ↦ ℝ))).comp_injective
    (intToPiLp_injective 2 2)
  have hfun : (fun (x y : Fin 2 → ℤ) (_ : ℝ) ↦ intLpDist 2 x y) =
      fun x y _ ↦ dist (intToPiLp 2 x) (intToPiLp 2 y) := by
    ext x y _
    have hd := dist_intToPiLp_eq_intLpDist 2 ENNReal.ofNat_ne_top x y
    norm_num at hd
    exact hd.symm
  rw [hfun]
  exact hpull

/-- Positive witness on $\mathbb{Z}^2$: the $t$-scaled Euclidean lattice metric
$(x, y, t) \mapsto t \cdot \mathrm{intLpDist}_2(x, y)$ is a parametric metric. -/
theorem isParametricMetric_linear_intLpDist_two :
    IsParametricMetric (fun (x y : Fin 2 → ℤ) (t : ℝ) ↦ t * intLpDist 2 x y) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hpull := (isParametricMetric_mul_dist (PiLp 2 (fun _ : Fin 2 ↦ ℝ))).comp_injective
    (intToPiLp_injective 2 2)
  have hfun : (fun (x y : Fin 2 → ℤ) (t : ℝ) ↦ t * intLpDist 2 x y) =
      fun x y t ↦ t * dist (intToPiLp 2 x) (intToPiLp 2 y) := by
    ext x y t
    have hd := dist_intToPiLp_eq_intLpDist 2 ENNReal.ofNat_ne_top x y
    norm_num at hd
    rw [hd]
  rw [hfun]
  exact hpull

/-- The three-point subset $\{(0, 0, 0), (1, 1, 1), (2, 0, 0)\} \subseteq \mathbb{Z}^3$ separating
classical metric $\varepsilon$-$\delta$ continuity from digital continuity. -/
def boxerStaeckerSet : Set (Fin 3 → ℤ) := {![0, 0, 0], ![1, 1, 1], ![2, 0, 0]}

lemma boxerStaeckerSet_def :
    boxerStaeckerSet = ({![0, 0, 0], ![1, 1, 1], ![2, 0, 0]} : Set (Fin 3 → ℤ)) := rfl

@[simp, grind =] lemma mem_boxerStaeckerSet_iff {x : Fin 3 → ℤ} :
    x ∈ boxerStaeckerSet ↔ x = ![0, 0, 0] ∨ x = ![1, 1, 1] ∨ x = ![2, 0, 0] := Iff.rfl

theorem boxerStaeckerSet_nonempty : boxerStaeckerSet.Nonempty :=
  ⟨![0, 0, 0], mem_boxerStaeckerSet_iff.mpr (Or.inl rfl)⟩

/-- Digital image on `boxerStaeckerSet` equipped with $c_3$-adjacency in $\mathbb{Z}^3$. -/
def boxerStaeckerImage : SimpleGraph.DigitalImage 3 :=
  SimpleGraph.cuDigitalImage 3 3 (by decide) boxerStaeckerSet boxerStaeckerSet_nonempty

/-- Digital metric space on `boxerStaeckerSet` with $c_3$-adjacency and Manhattan metric. -/
noncomputable def boxerStaeckerSpace : DigitalMetricSpace 3 :=
  manhattanDigitalMetricSpace boxerStaeckerImage

private def bsPt0 : boxerStaeckerSpace :=
  ⟨![0, 0, 0], mem_boxerStaeckerSet_iff.mpr (Or.inl rfl)⟩

private def bsPt1 : boxerStaeckerSpace :=
  ⟨![1, 1, 1], mem_boxerStaeckerSet_iff.mpr (Or.inr (Or.inl rfl))⟩

private def bsPt2 : boxerStaeckerSpace :=
  ⟨![2, 0, 0], mem_boxerStaeckerSet_iff.mpr (Or.inr (Or.inr rfl))⟩

private lemma boxerStaeckerSpace_cases (x : boxerStaeckerSpace) :
    x = bsPt0 ∨ x = bsPt1 ∨ x = bsPt2 := by
  rcases mem_boxerStaeckerSet_iff.mp x.2 with h0 | h1 | h2
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Or.inl (Subtype.ext h1))
  · exact Or.inr (Or.inr (Subtype.ext h2))

private lemma bsAdj_pt0_pt1 : boxerStaeckerImage.adj.Adj bsPt0 bsPt1 := by
  change (Combinatorics.Grid.cuAdjGraph 3 3).Adj ![0, 0, 0] ![1, 1, 1]
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  refine ⟨by decide, (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩
  fin_cases j <;> simp at hj

private lemma bsAdj_pt1_pt2 : boxerStaeckerImage.adj.Adj bsPt1 bsPt2 := by
  change (Combinatorics.Grid.cuAdjGraph 3 3).Adj ![1, 1, 1] ![2, 0, 0]
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  refine ⟨by decide, (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩
  fin_cases j <;> simp at hj

private lemma not_bsAdj_pt0_pt2 : ¬ boxerStaeckerImage.adj.Adj bsPt0 bsPt2 := by
  change ¬ (Combinatorics.Grid.cuAdjGraph 3 3).Adj ![0, 0, 0] ![2, 0, 0]
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
  rintro ⟨_, _, hall⟩
  have h0 : (0 : ℤ) = 2 := hall 0 (by decide)
  omega

/-- The three-point digital image `boxerStaeckerImage` is $c_3$-connected. -/
theorem boxerStaeckerImage_connected : boxerStaeckerImage.adj.Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨bsPt1, fun y ↦ ?_⟩
  rcases boxerStaeckerSpace_cases y with rfl | rfl | rfl
  · exact bsAdj_pt0_pt1.symm.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact bsAdj_pt1_pt2.reachable

/-- Self-map on `boxerStaeckerSpace` sending $(0, 0, 0) \mapsto (0, 0, 0)$,
$(2, 0, 0) \mapsto (0, 0, 0)$, and $(1, 1, 1) \mapsto (2, 0, 0)$. -/
def boxerStaeckerMap (x : boxerStaeckerSpace) : boxerStaeckerSpace :=
  if x.1 = ![1, 1, 1] then
    ⟨![2, 0, 0], mem_boxerStaeckerSet_iff.mpr (Or.inr (Or.inr rfl))⟩
  else
    ⟨![0, 0, 0], mem_boxerStaeckerSet_iff.mpr (Or.inl rfl)⟩

lemma boxerStaeckerMap_def (x : boxerStaeckerSpace) :
    boxerStaeckerMap x =
      if x.1 = ![1, 1, 1] then
        ⟨![2, 0, 0], mem_boxerStaeckerSet_iff.mpr (Or.inr (Or.inr rfl))⟩
      else
        ⟨![0, 0, 0], mem_boxerStaeckerSet_iff.mpr (Or.inl rfl)⟩ := rfl

private lemma boxerStaeckerMap_pt0 : boxerStaeckerMap bsPt0 = bsPt0 := by
  apply Subtype.ext
  change (if (![0, 0, 0] : Fin 3 → ℤ) = ![1, 1, 1] then ![2, 0, 0] else ![0, 0, 0]) = ![0, 0, 0]
  decide

private lemma boxerStaeckerMap_pt1 : boxerStaeckerMap bsPt1 = bsPt2 := by
  apply Subtype.ext
  change (if (![1, 1, 1] : Fin 3 → ℤ) = ![1, 1, 1] then ![2, 0, 0] else ![0, 0, 0]) = ![2, 0, 0]
  decide

private lemma boxerStaeckerMap_pt2 : boxerStaeckerMap bsPt2 = bsPt0 := by
  apply Subtype.ext
  change (if (![2, 0, 0] : Fin 3 → ℤ) = ![1, 1, 1] then ![2, 0, 0] else ![0, 0, 0]) = ![0, 0, 0]
  decide

private lemma dist_bsPt0_pt1 : dist bsPt0 bsPt1 = 3 := by
  refine (manhattanDigitalMetricSpace_dist boxerStaeckerImage bsPt0 bsPt1).trans ?_
  rw [Fin.sum_univ_three]; simp [bsPt0, bsPt1]; norm_num

private lemma dist_bsPt1_pt0 : dist bsPt1 bsPt0 = 3 := by rw [dist_comm, dist_bsPt0_pt1]

private lemma dist_bsPt0_pt2 : dist bsPt0 bsPt2 = 2 := by
  refine (manhattanDigitalMetricSpace_dist boxerStaeckerImage bsPt0 bsPt2).trans ?_
  rw [Fin.sum_univ_three]; simp [bsPt0, bsPt2]

private lemma dist_bsPt2_pt0 : dist bsPt2 bsPt0 = 2 := by rw [dist_comm, dist_bsPt0_pt2]

private lemma dist_bsPt1_pt2 : dist bsPt1 bsPt2 = 3 := by
  refine (manhattanDigitalMetricSpace_dist boxerStaeckerImage bsPt1 bsPt2).trans ?_
  rw [Fin.sum_univ_three]; simp [bsPt1, bsPt2]; norm_num

private lemma dist_bsPt2_pt1 : dist bsPt2 bsPt1 = 3 := by rw [dist_comm, dist_bsPt1_pt2]

/-- `boxerStaeckerMap` is a metric $(2/3)$-contraction on `boxerStaeckerSpace`. -/
theorem boxerStaeckerMap_contraction (x y : boxerStaeckerSpace) :
    dist (boxerStaeckerMap x) (boxerStaeckerMap y) ≤ (2 / 3 : ℝ) * dist x y := by
  rcases boxerStaeckerSpace_cases x with rfl | rfl | rfl <;>
    rcases boxerStaeckerSpace_cases y with rfl | rfl | rfl <;>
    simp only [boxerStaeckerMap_pt0, boxerStaeckerMap_pt1, boxerStaeckerMap_pt2, dist_self,
      dist_bsPt0_pt1, dist_bsPt1_pt0, dist_bsPt0_pt2, dist_bsPt2_pt0, dist_bsPt1_pt2,
      dist_bsPt2_pt1] <;>
    norm_num

/-- `boxerStaeckerMap` is continuous in the classical metric $\varepsilon$-$\delta$ sense. -/
theorem continuous_boxerStaeckerMap : Continuous boxerStaeckerMap :=
  (isUniformlyDiscrete_lpDigitalMetricSpace 1 ENNReal.one_ne_top _).continuous_of_any
    boxerStaeckerMap

/-- `boxerStaeckerMap` is not digitally continuous on `boxerStaeckerImage`. -/
theorem not_isImageContinuous_boxerStaeckerMap :
    ¬ IsImageContinuous boxerStaeckerImage boxerStaeckerImage boxerStaeckerMap := by
  intro hcont
  have hp0 : (boxerStaeckerMap bsPt0).1 = ![0, 0, 0] := by decide
  have hp1 : (boxerStaeckerMap bsPt1).1 = ![2, 0, 0] := by decide
  rcases SimpleGraph.adjOrEq_iff.mp (IsKappaContinuous.adjOrEq hcont bsAdj_pt0_pt1) with hadj | heq
  · change (Combinatorics.Grid.cuAdjGraph 3 3).Adj (boxerStaeckerMap bsPt0).1
      (boxerStaeckerMap bsPt1).1 at hadj
    rw [hp0, hp1] at hadj
    exact not_bsAdj_pt0_pt2 hadj
  · have h0 : (0 : ℤ) = 2 := congrFun (hp0.symm.trans (congrArg Subtype.val heq |>.trans hp1)) 0
    omega

/-- `boxerStaeckerMap` is not $\kappa$-continuous on `boxerStaeckerSpace.adj`. -/
theorem not_isKappaContinuous_boxerStaeckerMap :
    ¬ IsKappaContinuous boxerStaeckerSpace.adj boxerStaeckerSpace.adj boxerStaeckerMap :=
  not_isImageContinuous_boxerStaeckerMap

/-- Classical metric $\varepsilon$-$\delta$ continuity (even for a $(2/3)$-contraction on a
$c_3$-connected digital metric space in $\mathbb{Z}^3$) does not imply digital continuity. -/
theorem boxerStaecker_continuous_not_digitalContinuous :
    Continuous boxerStaeckerMap ∧
      (∀ x y : boxerStaeckerSpace,
        dist (boxerStaeckerMap x) (boxerStaeckerMap y) ≤ (2 / 3 : ℝ) * dist x y) ∧
      ¬ IsImageContinuous boxerStaeckerImage boxerStaeckerImage boxerStaeckerMap ∧
      ¬ IsKappaContinuous boxerStaeckerSpace.adj boxerStaeckerSpace.adj boxerStaeckerMap :=
  ⟨continuous_boxerStaeckerMap, boxerStaeckerMap_contraction,
    not_isImageContinuous_boxerStaeckerMap, not_isKappaContinuous_boxerStaeckerMap⟩

/-- The 1D digital interval $[0, 2]_{\mathbb{Z}} \subseteq \mathbb{Z}^1$ with $c_1$-adjacency. -/
def intervalZeroTwoImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.intIntervalDigitalImage 0 2 (by decide)

/-- `intervalZeroTwoImage` is $c_1$-connected. -/
theorem intervalZeroTwoImage_connected : intervalZeroTwoImage.adj.Connected :=
  SimpleGraph.intIntervalDigitalImage_connected 0 2 (by decide)

/-- Manhattan digital metric space on $[0, 2]_{\mathbb{Z}} \subseteq \mathbb{Z}^1$. -/
noncomputable def intervalZeroTwoSpace : DigitalMetricSpace 1 :=
  manhattanDigitalMetricSpace intervalZeroTwoImage

/-- Self-map on $[0, 2]_{\mathbb{Z}}$ with $f(0) = 0$, $f(1) = 2$, and $f(2) = 2$. -/
def intervalJumpMap (x : intervalZeroTwoSpace) : intervalZeroTwoSpace :=
  if x.1 0 ≤ 0 then
    ⟨![0], Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩
  else
    ⟨![2], Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩

lemma intervalJumpMap_def (x : intervalZeroTwoSpace) :
    intervalJumpMap x =
      if x.1 0 ≤ 0 then
        ⟨![0], Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩
      else
        ⟨![2], Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩ := rfl

/-- `intervalJumpMap` is metrically continuous on $[0, 2]_{\mathbb{Z}}$. -/
theorem continuous_intervalJumpMap : Continuous intervalJumpMap :=
  (isUniformlyDiscrete_lpDigitalMetricSpace 1 ENNReal.one_ne_top _).continuous_of_any
    intervalJumpMap

/-- `intervalJumpMap` is not digitally continuous on $[0, 2]_{\mathbb{Z}}$ under $c_1$-adjacency. -/
theorem not_isKappaContinuous_intervalJumpMap :
    ¬ IsKappaContinuous intervalZeroTwoSpace.adj intervalZeroTwoSpace.adj intervalJumpMap := by
  intro hcont
  let p0 : intervalZeroTwoSpace :=
    ⟨![0], Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩
  let p1 : intervalZeroTwoSpace :=
    ⟨![1], Combinatorics.Grid.mem_intInterval.mpr ⟨by decide, by decide⟩⟩
  have hadj01 : intervalZeroTwoSpace.adj.Adj p0 p1 := by
    change (Combinatorics.Grid.cuAdjGraph 1 1).Adj ![0] ![1]
    rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
    refine ⟨by decide, (Finset.card_le_univ _).trans (by simp), fun j hj ↦ ?_⟩
    fin_cases j; simp at hj
  have hres := SimpleGraph.adjOrEq_iff.mp (hcont.adjOrEq hadj01)
  have hp0 : (intervalJumpMap p0).1 = ![0] := by decide
  have hp1 : (intervalJumpMap p1).1 = ![2] := by decide
  rcases hres with hadj | heq
  · change (Combinatorics.Grid.cuAdjGraph 1 1).Adj (intervalJumpMap p0).1
      (intervalJumpMap p1).1 at hadj
    rw [hp0, hp1, Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff] at hadj
    have h02 : (0 : ℤ) = 2 := hadj.2.2 0 (by decide)
    omega
  · have h02 : (0 : ℤ) = 2 := congrFun (hp0.symm.trans (congrArg Subtype.val heq |>.trans hp1)) 0
    omega

/-- `intervalJumpMap` is not image-continuous on `intervalZeroTwoImage`. -/
theorem not_isImageContinuous_intervalJumpMap :
    ¬ IsImageContinuous intervalZeroTwoImage intervalZeroTwoImage intervalJumpMap :=
  not_isKappaContinuous_intervalJumpMap

/-- 1D $c_1$-connected example on $[0, 2]_{\mathbb{Z}}$ that is metrically continuous yet not
digitally continuous. -/
theorem intervalJumpMap_continuous_not_digitalContinuous :
    intervalZeroTwoImage.adj.Connected ∧
      Continuous intervalJumpMap ∧
      ¬ IsKappaContinuous intervalZeroTwoSpace.adj intervalZeroTwoSpace.adj intervalJumpMap :=
  ⟨intervalZeroTwoImage_connected, continuous_intervalJumpMap,
    not_isKappaContinuous_intervalJumpMap⟩

/-! ### 2. Quasi-Contractions with $0 \le c < 1/2$ (Subsection 3.2) -/

/-- Shared helper: bounding one-step distances of Picard iterates geometrically yields convergence
in any complete metric space. -/
private lemma iterate_dist_le_geometric {X : Type*} [PseudoMetricSpace X] {f : X → X}
    (x₀ : X) {r : ℝ} (hr0 : 0 ≤ r)
    (hstep : ∀ n : ℕ, dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤ r * dist (f^[n] x₀) (f^[n + 1] x₀)) :
    ∀ n : ℕ, dist (f^[n] x₀) (f^[n + 1] x₀) ≤ dist x₀ (f x₀) * r ^ n
  | 0 => by simp
  | n + 1 => by
      calc dist (f^[n + 1] x₀) (f^[n + 2] x₀)
          ≤ r * dist (f^[n] x₀) (f^[n + 1] x₀) := hstep n
        _ ≤ r * (dist x₀ (f x₀) * r ^ n) :=
            mul_le_mul_of_nonneg_left (iterate_dist_le_geometric x₀ hr0 hstep n) hr0
        _ = dist x₀ (f x₀) * r ^ (n + 1) := by ring

private lemma exists_tendsto_iterate_of_step_le {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → X} (x₀ : X) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ n : ℕ, dist (f^[n + 1] x₀) (f^[n + 2] x₀) ≤ r * dist (f^[n] x₀) (f^[n + 1] x₀)) :
    ∃ z : X, Filter.Tendsto (fun n : ℕ ↦ f^[n] x₀) Filter.atTop (nhds z) :=
  cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric r (dist x₀ (f x₀)) hr1 (iterate_dist_le_geometric x₀ hr0 hstep)

/-- For $\delta < 1$, the derived ratio $\delta / (1 - \delta)$ is strictly less than $1$ if and
only if $\delta < 1 / 2$. -/
theorem div_one_sub_lt_one_iff {δ : ℝ} (h1 : δ < 1) :
    δ / (1 - δ) < 1 ↔ δ < 1 / 2 := by
  rw [div_lt_one (sub_pos.mpr h1)]
  constructor <;> intro h <;> linarith

/-- For $\delta \in [0, 1)$, the ratio $\delta / (1 - \delta)$ lies in $[0, 1)$ if and only if
$\delta < 1 / 2$. -/
theorem nonneg_and_div_one_sub_lt_one_iff {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) :
    0 ≤ δ / (1 - δ) ∧ δ / (1 - δ) < 1 ↔ δ < 1 / 2 := by
  rw [div_one_sub_lt_one_iff h1, and_iff_right (div_nonneg h0 (sub_pos.mpr h1).le)]

/-- Every $\delta \in [1 / 2, 1)$ satisfies $1 \le \delta / (1 - \delta)$, refuting the claim that
$\delta \in [0, 1)$ implies $\delta / (1 - \delta) < 1$. -/
theorem one_le_div_one_sub_of_half_le {δ : ℝ} (hhalf : 1 / 2 ≤ δ) (h1 : δ < 1) :
    1 ≤ δ / (1 - δ) := by
  rw [le_div_iff₀ (sub_pos.mpr h1)]
  linarith

/-- Concrete witness $\delta \in [0, 1)$ for which $\delta / (1 - \delta) < 1$ fails. -/
theorem exists_mem_Ico_zero_one_not_div_one_sub_lt_one :
    ∃ δ ∈ Set.Ico (0 : ℝ) 1, ¬ (δ / (1 - δ) < 1) :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Every quasi-contraction on a nonempty complete metric space with constant $0 \le c < 1/2$
admits a unique fixed point (with no continuity assumption on $f$). -/
theorem existsUnique_fixedPt_of_quasiContraction_lt_half_complete {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] (f : X → X) {c : ℝ}
    (hc0 : 0 ≤ c) (hcHalf : c < 1 / 2)
    (hf : ∀ x y : X, dist (f x) (f y) ≤
      c * max (dist x y)
        (max (dist x (f x)) (max (dist y (f y)) (max (dist x (f y)) (dist y (f x)))))) :
    ∃! x : X, Function.IsFixedPt f x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let u : ℕ → X := fun n ↦ f^[n] x₀
  have hu_succ : ∀ n : ℕ, u (n + 1) = f (u n) := fun n ↦ Function.iterate_succ_apply' f n x₀
  have h1c : 0 < 1 - c := by linarith
  have hstep : ∀ n : ℕ, dist (u (n + 1)) (u (n + 2)) ≤ (c / (1 - c)) * dist (u n) (u (n + 1)) := by
    intro n
    have hfn := hf (u n) (u (n + 1))
    rw [← hu_succ n, ← hu_succ (n + 1)] at hfn
    have hmax : max (dist (u n) (u (n + 1)))
        (max (dist (u n) (u (n + 1)))
          (max (dist (u (n + 1)) (u (n + 2)))
            (max (dist (u n) (u (n + 2))) (dist (u (n + 1)) (u (n + 1)))))) ≤
          dist (u n) (u (n + 1)) + dist (u (n + 1)) (u (n + 2)) := by
      have hd0 : 0 ≤ dist (u n) (u (n + 1)) := dist_nonneg
      have hd1 : 0 ≤ dist (u (n + 1)) (u (n + 2)) := dist_nonneg
      refine max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (max_le ?_ ?_)))
      · exact dist_triangle (u n) (u (n + 1)) (u (n + 2))
      · rw [dist_self]; linarith
    have hle : dist (u (n + 1)) (u (n + 2)) ≤
        c * (dist (u n) (u (n + 1)) + dist (u (n + 1)) (u (n + 2))) :=
      hfn.trans (mul_le_mul_of_nonneg_left hmax hc0)
    rw [div_mul_eq_mul_div, le_div_iff₀ h1c]
    linarith
  obtain ⟨z, hz⟩ := exists_tendsto_iterate_of_step_le x₀ (div_nonneg hc0 h1c.le)
    ((div_one_sub_lt_one_iff (by linarith)).mpr hcHalf) hstep
  have hz_fix : Function.IsFixedPt f z := by
    by_contra hne
    set d : ℝ := dist z (f z)
    have hd_pos : 0 < d := dist_pos.mpr (Ne.symm hne)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (d / 4) (by linarith)
    have hN0 : dist (u N) z < d / 4 := hN N le_rfl
    have hN1 : dist z (u (N + 1)) < d / 4 := by
      rw [dist_comm]; exact hN (N + 1) (by omega)
    have hmaxN : max (dist (u N) z)
        (max (dist (u N) (f (u N)))
          (max (dist z (f z)) (max (dist (u N) (f z)) (dist z (f (u N)))))) ≤
          dist (u N) z + dist z (u (N + 1)) + d := by
      rw [← hu_succ N]
      have ha0 : 0 ≤ dist (u N) z := dist_nonneg
      have ha1 : 0 ≤ dist z (u (N + 1)) := dist_nonneg
      refine max_le (by linarith) (max_le ?_ (max_le (by linarith) (max_le ?_ (by linarith))))
      · have htri := dist_triangle (u N) z (u (N + 1)); linarith
      · have htri := dist_triangle (u N) z (f z); linarith
    have htri : d ≤ dist z (u (N + 1)) + dist (f (u N)) (f z) := by
      simpa only [hu_succ N] using dist_triangle z (u (N + 1)) (f z)
    have hbound : dist (f (u N)) (f z) ≤ c * (dist (u N) z + dist z (u (N + 1)) + d) :=
      (hf (u N) z).trans (mul_le_mul_of_nonneg_left hmaxN hc0)
    have hstrict : c * (dist (u N) z + dist z (u (N + 1)) + d) <
        (1 / 2) * (dist (u N) z + dist z (u (N + 1)) + d) := by
      have hpos_sum : 0 < dist (u N) z + dist z (u (N + 1)) + d := by
        have := dist_nonneg (x := u N) (y := z)
        have := dist_nonneg (x := z) (y := u (N + 1))
        linarith
      exact mul_lt_mul_of_pos_right hcHalf hpos_sum
    linarith
  refine ⟨z, hz_fix, fun y hy ↦ ?_⟩
  have hfyz := hf y z
  rw [hy.eq, hz_fix.eq] at hfyz
  have hmax_yz : max (dist y z)
      (max (dist y y) (max (dist z z) (max (dist y z) (dist z y)))) ≤ dist y z := by
    rw [dist_self, dist_self, dist_comm z y]
    have hd_nn : 0 ≤ dist y z := dist_nonneg
    exact max_le le_rfl (max_le hd_nn (max_le hd_nn (max_le le_rfl le_rfl)))
  have hle_yz : dist y z ≤ c * dist y z :=
    hfyz.trans (mul_le_mul_of_nonneg_left hmax_yz hc0)
  have hd_nn : 0 ≤ dist y z := dist_nonneg
  exact eq_of_dist_eq_zero (by nlinarith)

/-- Every quasi-contraction on a uniformly discrete digital metric space $(X, d, \kappa)$ with
constant $0 \le c < 1/2$ admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_quasiContraction_lt_half {n : ℕ}
    (X : DigitalMetricSpace n) (hd : IsUniformlyDiscrete X) (f : X → X) {c : ℝ}
    (hc0 : 0 ≤ c) (hcHalf : c < 1 / 2)
    (hf : ∀ x y : X, dist (f x) (f y) ≤
      c * max (dist x y)
        (max (dist x (f x)) (max (dist y (f y)) (max (dist x (f y)) (dist y (f x)))))) :
    ∃! x : X, Function.IsFixedPt f x := by
  have _ : CompleteSpace X := hd.completeSpace
  exact existsUnique_fixedPt_of_quasiContraction_lt_half_complete f hc0 hcHalf hf

/-! ### 3. Kannan–Chatterjea Contractions and Uniform-Discreteness Sharpness (Subsection 3.3) -/

/-- Successor shift $x \mapsto x + 1$ on `nonUniformlyDiscreteRay`. -/
def raySuccMap (x : nonUniformlyDiscreteRay) : nonUniformlyDiscreteRay :=
  ⟨fun _ ↦ x.1 0 + 1,
    mem_nonnegIntRaySet_iff.mpr (by have := mem_nonnegIntRaySet_iff.mp x.2; omega)⟩

lemma raySuccMap_def (x : nonUniformlyDiscreteRay) :
    raySuccMap x = ⟨fun _ ↦ x.1 0 + 1,
      mem_nonnegIntRaySet_iff.mpr (by have := mem_nonnegIntRaySet_iff.mp x.2; omega)⟩ := rfl

@[simp, grind =] lemma raySuccMap_coe (x : nonUniformlyDiscreteRay) :
    (raySuccMap x).1 = fun _ ↦ x.1 0 + 1 := rfl

/-- `raySuccMap` scales distances by $1 / 10$ on `nonUniformlyDiscreteRay`. -/
theorem dist_raySuccMap (x y : nonUniformlyDiscreteRay) :
    dist (raySuccMap x) (raySuccMap y) = (1 / 10 : ℝ) * dist x y := by
  rw [nonUniformlyDiscreteRay_dist, nonUniformlyDiscreteRay_dist, raySuccMap_coe, raySuccMap_coe]
  have hx : (x.1 0 + 1).toNat = (x.1 0).toNat + 1 := by
    have := mem_nonnegIntRaySet_iff.mp x.2; omega
  have hy : (y.1 0 + 1).toNat = (y.1 0).toNat + 1 := by
    have := mem_nonnegIntRaySet_iff.mp y.2; omega
  rw [hx, hy, pow_succ', pow_succ', ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]

/-- `raySuccMap` is $c_1$-continuous on `nonUniformlyDiscreteRay`. -/
theorem isKappaContinuous_raySuccMap :
    IsKappaContinuous nonUniformlyDiscreteRay.adj nonUniformlyDiscreteRay.adj raySuccMap := by
  refine isKappaContinuous_iff_adjOrEq.mpr fun x y hxy ↦ SimpleGraph.adjOrEq_iff.mpr (Or.inl ?_)
  change (Combinatorics.Grid.cuAdjGraph 1 1).Adj x.1 y.1 at hxy
  change (Combinatorics.Grid.cuAdjGraph 1 1).Adj (fun _ ↦ x.1 0 + 1) (fun _ ↦ y.1 0 + 1)
  rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff] at hxy ⊢
  obtain ⟨hne, _, hall⟩ := hxy
  refine ⟨fun hEq ↦ hne (funext fun i ↦ ?_), (Finset.card_le_univ _).trans (by simp),
    fun j hj ↦ ?_⟩
  · rw [Fin.eq_zero i]
    have h0 : x.1 0 + 1 = y.1 0 + 1 := congrFun hEq 0
    omega
  · have hsub : (x.1 0 + 1) - (y.1 0 + 1) = x.1 0 - y.1 0 := by ring
    change |(x.1 0 + 1) - (y.1 0 + 1)| ≠ 1 at hj
    rw [hsub] at hj
    have h0 := hall 0 hj
    change x.1 0 + 1 = y.1 0 + 1
    omega

/-- `raySuccMap` is image-continuous on `nonUniformlyDiscreteRay.toDigitalImage`. -/
theorem isImageContinuous_raySuccMap :
    IsImageContinuous nonUniformlyDiscreteRay.toDigitalImage
      nonUniformlyDiscreteRay.toDigitalImage raySuccMap :=
  isKappaContinuous_raySuccMap

/-- `raySuccMap` is metrically continuous on `nonUniformlyDiscreteRay`. -/
theorem continuous_raySuccMap : Continuous raySuccMap := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_raySuccMap]
  have hd : 0 ≤ dist y x := dist_nonneg
  linarith

/-- On `nonUniformlyDiscreteRay`, `raySuccMap` satisfies the Kannan–Chatterjea inequality with
$a = 1/5$ and $b = 0$ ($0 \le a$, $0 \le b$, $a + b < 1/2$). -/
theorem raySuccMap_kannanChatterjea_ineq (x y : nonUniformlyDiscreteRay) :
    dist (raySuccMap x) (raySuccMap y) ≤
      (1 / 5 : ℝ) * (dist x (raySuccMap x) + dist y (raySuccMap y)) +
        (0 : ℝ) * (dist x (raySuccMap y) + dist y (raySuccMap x)) := by
  rw [dist_raySuccMap, nonUniformlyDiscreteRay_dist, nonUniformlyDiscreteRay_dist,
    nonUniformlyDiscreteRay_dist, raySuccMap_coe, raySuccMap_coe]
  have hx : (x.1 0 + 1).toNat = (x.1 0).toNat + 1 := by
    have := mem_nonnegIntRaySet_iff.mp x.2; omega
  have hy : (y.1 0 + 1).toNat = (y.1 0).toNat + 1 := by
    have := mem_nonnegIntRaySet_iff.mp y.2; omega
  rw [hx, hy, pow_succ, pow_succ]
  set ux : ℝ := (1 / 10 : ℝ) ^ (x.1 0).toNat
  set uy : ℝ := (1 / 10 : ℝ) ^ (y.1 0).toNat
  have hux : 0 ≤ ux := by positivity
  have huy : 0 ≤ uy := by positivity
  have habs_xy : |ux - uy| ≤ ux + uy := abs_le.mpr ⟨by linarith, by linarith⟩
  have habs_x : |ux - ux * (1 / 10)| = (9 / 10) * ux := by
    rw [abs_of_nonneg (by linarith)]; ring
  have habs_y : |uy - uy * (1 / 10)| = (9 / 10) * uy := by
    rw [abs_of_nonneg (by linarith)]; ring
  rw [habs_x, habs_y]
  linarith

/-- `raySuccMap` has no fixed point on `nonUniformlyDiscreteRay`. -/
theorem not_isFixedPt_raySuccMap (x : nonUniformlyDiscreteRay) :
    ¬ Function.IsFixedPt raySuccMap x := by
  intro hfix
  have h0 : x.1 0 + 1 = x.1 0 := congrFun (congrArg Subtype.val hfix) 0
  omega

/-- Counterexample showing that uniform discreteness (or completeness) cannot be omitted from the
Kannan–Chatterjea fixed point theorem on digital metric spaces: `nonUniformlyDiscreteRay` is a
$c_1$-connected digital metric space on which `raySuccMap` is both $c_1$-continuous and metrically
continuous and satisfies the inequality with $a = 1/5$, $b = 0$ ($a + b < 1/2$), yet has no fixed
point. -/
theorem raySuccMap_counterexample_without_uniformDiscreteness :
    nonUniformlyDiscreteRay.adj.Connected ∧
      ¬ IsUniformlyDiscrete nonUniformlyDiscreteRay ∧
      IsKappaContinuous nonUniformlyDiscreteRay.adj nonUniformlyDiscreteRay.adj raySuccMap ∧
      Continuous raySuccMap ∧
      (0 : ℝ) ≤ 1 / 5 ∧ (0 : ℝ) ≤ 0 ∧ (1 / 5 : ℝ) + 0 < 1 / 2 ∧
      (∀ x y : nonUniformlyDiscreteRay,
        dist (raySuccMap x) (raySuccMap y) ≤
          (1 / 5 : ℝ) * (dist x (raySuccMap x) + dist y (raySuccMap y)) +
            (0 : ℝ) * (dist x (raySuccMap y) + dist y (raySuccMap x))) ∧
      ∀ x : nonUniformlyDiscreteRay, ¬ Function.IsFixedPt raySuccMap x :=
  ⟨nonUniformlyDiscreteRay_connected, not_isUniformlyDiscrete_nonUniformlyDiscreteRay,
    isKappaContinuous_raySuccMap, continuous_raySuccMap, by norm_num, le_rfl, by norm_num,
    raySuccMap_kannanChatterjea_ineq, not_isFixedPt_raySuccMap⟩

/-- Every Kannan–Chatterjea contraction on a nonempty complete metric space with constants
$0 \le a$, $0 \le b$, and $a + b < 1/2$ admits a unique fixed point (with no continuity assumption
on $f$). -/
theorem existsUnique_fixedPt_of_kannanChatterjea_complete {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] (f : X → X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1 / 2)
    (hf : ∀ x y : X, dist (f x) (f y) ≤
      a * (dist x (f x) + dist y (f y)) + b * (dist x (f y) + dist y (f x))) :
    ∃! x : X, Function.IsFixedPt f x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let u : ℕ → X := fun n ↦ f^[n] x₀
  have hu_succ : ∀ n : ℕ, u (n + 1) = f (u n) := fun n ↦ Function.iterate_succ_apply' f n x₀
  have h1ab : 0 < 1 - (a + b) := by linarith
  have hstep : ∀ n : ℕ,
      dist (u (n + 1)) (u (n + 2)) ≤ ((a + b) / (1 - (a + b))) * dist (u n) (u (n + 1)) := by
    intro n
    have hfn := hf (u n) (u (n + 1))
    rw [← hu_succ n, ← hu_succ (n + 1), dist_self] at hfn
    have htri := dist_triangle (u n) (u (n + 1)) (u (n + 2))
    have hb_le : b * (dist (u n) (u (n + 2)) + 0) ≤
        b * (dist (u n) (u (n + 1)) + dist (u (n + 1)) (u (n + 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) hb
    rw [div_mul_eq_mul_div, le_div_iff₀ h1ab]
    linarith
  obtain ⟨z, hz⟩ := exists_tendsto_iterate_of_step_le x₀
    (div_nonneg (add_nonneg ha hb) h1ab.le)
    ((div_one_sub_lt_one_iff (by linarith)).mpr hab) hstep
  have hz_fix : Function.IsFixedPt f z := by
    by_contra hne
    set d : ℝ := dist z (f z)
    have hd_pos : 0 < d := dist_pos.mpr (Ne.symm hne)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz (d / 4) (by linarith)
    have hN0 : dist (u N) z < d / 4 := hN N le_rfl
    have hN1 : dist z (u (N + 1)) < d / 4 := by
      rw [dist_comm]; exact hN (N + 1) (by omega)
    have hfN := hf (u N) z
    rw [← hu_succ N] at hfN
    have htri_step : dist (u N) (u (N + 1)) ≤ dist (u N) z + dist z (u (N + 1)) :=
      dist_triangle (u N) z (u (N + 1))
    have htri_fz : dist (u N) (f z) ≤ dist (u N) z + d := dist_triangle (u N) z (f z)
    have ha_le : a * (dist (u N) (u (N + 1)) + d) ≤
        a * (dist (u N) z + dist z (u (N + 1)) + d) :=
      mul_le_mul_of_nonneg_left (by linarith) ha
    have hb_le : b * (dist (u N) (f z) + dist z (u (N + 1))) ≤
        b * (dist (u N) z + dist z (u (N + 1)) + d) :=
      mul_le_mul_of_nonneg_left (by linarith) hb
    have htri_d : d ≤ dist z (u (N + 1)) + dist (u (N + 1)) (f z) :=
      dist_triangle z (u (N + 1)) (f z)
    have hpos_sum : 0 < dist (u N) z + dist z (u (N + 1)) + d := by
      have := dist_nonneg (x := u N) (y := z)
      have := dist_nonneg (x := z) (y := u (N + 1))
      linarith
    have hab_strict : (a + b) * (dist (u N) z + dist z (u (N + 1)) + d) <
        (1 / 2) * (dist (u N) z + dist z (u (N + 1)) + d) :=
      mul_lt_mul_of_pos_right hab hpos_sum
    linarith
  refine ⟨z, hz_fix, fun y hy ↦ ?_⟩
  have hfyz := hf y z
  rw [hy.eq, hz_fix.eq, dist_self, dist_self, dist_comm z y] at hfyz
  have hd_nn : 0 ≤ dist y z := dist_nonneg
  exact eq_of_dist_eq_zero (by nlinarith)

/-- Repaired Kannan–Chatterjea unique-fixed-point theorem on a uniformly discrete digital metric
space $(X, d, \kappa)$ with $0 \le a$, $0 \le b$, and $a + b < 1/2$. -/
theorem existsUnique_fixedPt_of_kannanChatterjea {n : ℕ}
    (X : DigitalMetricSpace n) (hd : IsUniformlyDiscrete X) (f : X → X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1 / 2)
    (hf : ∀ x y : X, dist (f x) (f y) ≤
      a * (dist x (f x) + dist y (f y)) + b * (dist x (f y) + dist y (f x))) :
    ∃! x : X, Function.IsFixedPt f x := by
  have _ : CompleteSpace X := hd.completeSpace
  exact existsUnique_fixedPt_of_kannanChatterjea_complete f ha hb hab hf

/-- Existence of a fixed point for a Kannan–Chatterjea contraction on a uniformly discrete digital
metric space $(X, d, \kappa)$ with $0 \le a$, $0 \le b$, and $a + b < 1/2$. -/
theorem exists_fixedPt_of_kannanChatterjea {n : ℕ}
    (X : DigitalMetricSpace n) (hd : IsUniformlyDiscrete X) (f : X → X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < 1 / 2)
    (hf : ∀ x y : X, dist (f x) (f y) ≤
      a * (dist x (f x) + dist y (f y)) + b * (dist x (f y) + dist y (f x))) :
    ∃ x : X, Function.IsFixedPt f x :=
  (existsUnique_fixedPt_of_kannanChatterjea X hd f ha hb hab hf).exists

/-! ### 4. Power-of-Two Counterexample and Rational Contractions (Subsection 3.4) -/

/-- The subset $\{2^k \mid k \in \mathbb{N}\} \subseteq \mathbb{Z}^1$ (`Fin 1 → ℤ`). -/
def powTwoSet : Set (Fin 1 → ℤ) := {x | ∃ k : ℕ, x 0 = (2 : ℤ) ^ k}

lemma powTwoSet_def : powTwoSet = {x : Fin 1 → ℤ | ∃ k : ℕ, x 0 = (2 : ℤ) ^ k} := rfl

@[simp, grind =] lemma mem_powTwoSet_iff {x : Fin 1 → ℤ} :
    x ∈ powTwoSet ↔ ∃ k : ℕ, x 0 = (2 : ℤ) ^ k := Iff.rfl

/-- `powTwoSet` is nonempty (containing $2^0 = 1$). -/
theorem powTwoSet_nonempty : powTwoSet.Nonempty := ⟨fun _ ↦ 1, 0, rfl⟩

/-- Digital image on `powTwoSet` equipped with an arbitrary adjacency graph $\kappa$. -/
def powTwoDigitalImage (κ : SimpleGraph powTwoSet) : SimpleGraph.DigitalImage 1 :=
  ⟨Nat.one_pos, powTwoSet, powTwoSet_nonempty, κ⟩

lemma powTwoDigitalImage_def (κ : SimpleGraph powTwoSet) :
    powTwoDigitalImage κ = ⟨Nat.one_pos, powTwoSet, powTwoSet_nonempty, κ⟩ := rfl

@[simp, grind =] lemma powTwoDigitalImage_carrier (κ : SimpleGraph powTwoSet) :
    (powTwoDigitalImage κ).carrier = powTwoSet := rfl

@[simp, grind =] lemma powTwoDigitalImage_adj (κ : SimpleGraph powTwoSet) :
    (powTwoDigitalImage κ).adj = κ := rfl

/-- Digital metric space on `powTwoSet` with adjacency $\kappa$ and distance
$d(x, y) = |x_0 - y_0|$. -/
noncomputable def powTwoDigitalMetricSpace (κ : SimpleGraph powTwoSet) : DigitalMetricSpace 1 :=
  manhattanDigitalMetricSpace (powTwoDigitalImage κ)

lemma powTwoDigitalMetricSpace_def (κ : SimpleGraph powTwoSet) :
    powTwoDigitalMetricSpace κ = manhattanDigitalMetricSpace (powTwoDigitalImage κ) := rfl

@[simp, grind =] lemma powTwoDigitalMetricSpace_carrier (κ : SimpleGraph powTwoSet) :
    (powTwoDigitalMetricSpace κ).carrier = powTwoSet := rfl

@[simp, grind =] lemma powTwoDigitalMetricSpace_adj (κ : SimpleGraph powTwoSet) :
    (powTwoDigitalMetricSpace κ).adj = κ := rfl

@[simp] theorem powTwoDigitalMetricSpace_dist (κ : SimpleGraph powTwoSet)
    (x y : powTwoDigitalMetricSpace κ) : dist x y = |(x.1 0 - y.1 0 : ℝ)| :=
  (manhattanDigitalMetricSpace_dist (powTwoDigitalImage κ) x y).trans (Fin.sum_univ_one _)

/-- Doubling self-map $x \mapsto 2x$ on `powTwoDigitalMetricSpace κ`. -/
def powTwoDoubleMap (κ : SimpleGraph powTwoSet)
    (x : powTwoDigitalMetricSpace κ) : powTwoDigitalMetricSpace κ :=
  ⟨fun _ ↦ 2 * x.1 0, by
    obtain ⟨k, hk⟩ := mem_powTwoSet_iff.mp x.2
    exact mem_powTwoSet_iff.mpr ⟨k + 1, by rw [hk, pow_succ']⟩⟩

lemma powTwoDoubleMap_def (κ : SimpleGraph powTwoSet) (x : powTwoDigitalMetricSpace κ) :
    powTwoDoubleMap κ x = ⟨fun _ ↦ 2 * x.1 0, by
      obtain ⟨k, hk⟩ := mem_powTwoSet_iff.mp x.2
      exact mem_powTwoSet_iff.mpr ⟨k + 1, by rw [hk, pow_succ']⟩⟩ := rfl

@[simp, grind =] lemma powTwoDoubleMap_coe (κ : SimpleGraph powTwoSet)
    (x : powTwoDigitalMetricSpace κ) : (powTwoDoubleMap κ x).1 = fun _ ↦ 2 * x.1 0 := rfl

/-- For every adjacency $\kappa$, `powTwoDigitalMetricSpace κ` is uniformly discrete. -/
theorem isUniformlyDiscrete_powTwoDigitalMetricSpace (κ : SimpleGraph powTwoSet) :
    IsUniformlyDiscrete (powTwoDigitalMetricSpace κ) :=
  isUniformlyDiscrete_lpDigitalMetricSpace 1 ENNReal.one_ne_top (powTwoDigitalImage κ)

/-- For every adjacency $\kappa$, `powTwoDigitalMetricSpace κ` is a complete metric space. -/
theorem completeSpace_powTwoDigitalMetricSpace (κ : SimpleGraph powTwoSet) :
    CompleteSpace (powTwoDigitalMetricSpace κ) :=
  (isUniformlyDiscrete_powTwoDigitalMetricSpace κ).completeSpace

/-- For every adjacency $\kappa$, `powTwoDoubleMap κ` is metrically continuous. -/
theorem continuous_powTwoDoubleMap (κ : SimpleGraph powTwoSet) :
    Continuous (powTwoDoubleMap κ) :=
  (isUniformlyDiscrete_powTwoDigitalMetricSpace κ).continuous_of_any (powTwoDoubleMap κ)

/-- `powTwoDoubleMap κ` doubles distances: $d(2x, 2y) = 2 \cdot d(x, y)$. -/
theorem dist_powTwoDoubleMap (κ : SimpleGraph powTwoSet) (x y : powTwoDigitalMetricSpace κ) :
    dist (powTwoDoubleMap κ x) (powTwoDoubleMap κ y) = 2 * dist x y := by
  rw [powTwoDigitalMetricSpace_dist, powTwoDigitalMetricSpace_dist, powTwoDoubleMap_coe,
    powTwoDoubleMap_coe]
  push_cast
  have htwo : (2 : ℝ) * (x.1 0 : ℝ) - 2 * (y.1 0 : ℝ) = 2 * ((x.1 0 : ℝ) - (y.1 0 : ℝ)) := by
    ring
  rw [htwo, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Expansion bound $(3/2) \cdot d(x, y) \le d(2x, 2y)$ on `powTwoDigitalMetricSpace κ`. -/
theorem three_halves_mul_dist_le_powTwoDoubleMap (κ : SimpleGraph powTwoSet)
    (x y : powTwoDigitalMetricSpace κ) :
    (3 / 2 : ℝ) * dist x y ≤ dist (powTwoDoubleMap κ x) (powTwoDoubleMap κ y) := by
  rw [dist_powTwoDoubleMap]
  have hd : 0 ≤ dist x y := dist_nonneg
  linarith

/-- With $\delta_1 = 0$, $\delta_2 = 0$, $\delta_3 = 3/2$ ($\delta_2 + \delta_3 - 2 \delta_1 > 1$),
`powTwoDoubleMap κ` satisfies the reversed rational inequality for all $x \neq y$. -/
theorem powTwoDoubleMap_dinesh_reversed_rational_ineq (κ : SimpleGraph powTwoSet) :
    (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 3 / 2 ∧
      (0 : ℝ) + 3 / 2 - 2 * 0 > 1 ∧
      ∀ x y : powTwoDigitalMetricSpace κ, x ≠ y →
        (0 : ℝ) * (dist x (powTwoDoubleMap κ x) * dist x (powTwoDoubleMap κ x) / dist x y) +
          (3 / 2 : ℝ) * dist x y ≤
            dist (powTwoDoubleMap κ x) (powTwoDoubleMap κ y) +
              (0 : ℝ) * dist y (powTwoDoubleMap κ x) := by
  refine ⟨le_rfl, le_rfl, by norm_num, by norm_num, fun x y _ ↦ ?_⟩
  simpa using three_halves_mul_dist_le_powTwoDoubleMap κ x y

/-- `powTwoDoubleMap κ` admits no fixed point on `powTwoDigitalMetricSpace κ`. -/
theorem not_isFixedPt_powTwoDoubleMap (κ : SimpleGraph powTwoSet)
    (x : powTwoDigitalMetricSpace κ) : ¬ Function.IsFixedPt (powTwoDoubleMap κ) x := by
  intro hfix
  have h2 : 2 * x.1 0 = x.1 0 := congrFun (congrArg Subtype.val hfix) 0
  obtain ⟨k, hk⟩ := mem_powTwoSet_iff.mp x.2
  have hpos : 0 < (2 : ℤ) ^ k := by positivity
  omega

/-- Complete counterexample package on $\{2^k \mid k \in \mathbb{N}\}$: for every adjacency
$\kappa$, `powTwoDigitalMetricSpace κ` is uniformly discrete and complete, `powTwoDoubleMap κ` is
metrically continuous and satisfies the reversed rational inequality with $\delta_1 = \delta_2 = 0$
and $\delta_3 = 3/2$, yet `powTwoDoubleMap κ` has no fixed point. -/
theorem powTwoDoubleMap_counterexample (κ : SimpleGraph powTwoSet) :
    IsUniformlyDiscrete (powTwoDigitalMetricSpace κ) ∧
      CompleteSpace (powTwoDigitalMetricSpace κ) ∧
      Continuous (powTwoDoubleMap κ) ∧
      (∀ x y : powTwoDigitalMetricSpace κ, x ≠ y →
        (0 : ℝ) * (dist x (powTwoDoubleMap κ x) * dist x (powTwoDoubleMap κ x) / dist x y) +
          (3 / 2 : ℝ) * dist x y ≤
            dist (powTwoDoubleMap κ x) (powTwoDoubleMap κ y) +
              (0 : ℝ) * dist y (powTwoDoubleMap κ x)) ∧
      ∀ x : powTwoDigitalMetricSpace κ, ¬ Function.IsFixedPt (powTwoDoubleMap κ) x :=
  ⟨isUniformlyDiscrete_powTwoDigitalMetricSpace κ, completeSpace_powTwoDigitalMetricSpace κ,
    continuous_powTwoDoubleMap κ, (powTwoDoubleMap_dinesh_reversed_rational_ineq κ).2.2.2.2,
    not_isFixedPt_powTwoDoubleMap κ⟩

/-- Helper for rational contractions: uniqueness of fixed points under
$d(fx, fy) + a \cdot d(y, fx) \le b \cdot d(x, fx)^2 / d(x, y) + c \cdot d(x, y)$ when $0 \le a$,
$0 \le b$, and $b + c < 1$. -/
private lemma fixedPt_unique_of_rationalContraction {X : Type*} [MetricSpace X] {f : X → X}
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hbc : b + c < 1)
    (hf : ∀ x y : X, x ≠ y →
      dist (f x) (f y) + a * dist y (f x) ≤
        b * (dist x (f x) * dist x (f x) / dist x y) + c * dist x y)
    {y z : X} (hy : Function.IsFixedPt f y) (hz : Function.IsFixedPt f z) : y = z := by
  by_contra hyz
  have hineq := hf y z hyz
  rw [hy.eq, hz.eq, dist_self, zero_mul, zero_div, mul_zero, zero_add, dist_comm z y] at hineq
  have hd_pos : 0 < dist y z := dist_pos.mpr hyz
  nlinarith

/-- Every rational contraction on a nonempty complete metric space satisfying
$d(fx, fy) + a \cdot d(y, fx) \le b \cdot d(x, fx)^2 / d(x, y) + c \cdot d(x, y)$ for all
$x \neq y$ with $0 \le a$, $0 \le b$, $0 \le c$, and $b + c < 1$ admits a unique fixed point
(with no continuity assumption on $f$). -/
theorem existsUnique_fixedPt_of_rationalContraction_complete {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] (f : X → X)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c < 1)
    (hf : ∀ x y : X, x ≠ y →
      dist (f x) (f y) + a * dist y (f x) ≤
        b * (dist x (f x) * dist x (f x) / dist x y) + c * dist x y) :
    ∃! x : X, Function.IsFixedPt f x := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let u : ℕ → X := fun n ↦ f^[n] x₀
  have hu_succ : ∀ n : ℕ, u (n + 1) = f (u n) := fun n ↦ Function.iterate_succ_apply' f n x₀
  by_cases hex : ∃ n : ℕ, u (n + 1) = u n
  · obtain ⟨n, hn⟩ := hex
    have hfix : Function.IsFixedPt f (u n) := by rw [Function.IsFixedPt, ← hu_succ n, hn]
    exact ⟨u n, hfix, fun y hy ↦ fixedPt_unique_of_rationalContraction ha hb hbc hf hy hfix⟩
  · push Not at hex
    have hstep : ∀ n : ℕ, dist (u (n + 1)) (u (n + 2)) ≤ (b + c) * dist (u n) (u (n + 1)) := by
      intro n
      have hne : u n ≠ u (n + 1) := Ne.symm (hex n)
      have hfn := hf (u n) (u (n + 1)) hne
      rw [← hu_succ n, ← hu_succ (n + 1), dist_self, mul_zero, add_zero,
        mul_div_cancel_right₀ _ (dist_ne_zero.mpr hne)] at hfn
      linarith
    obtain ⟨z, hz⟩ := exists_tendsto_iterate_of_step_le x₀ (add_nonneg hb hc) hbc hstep
    have hz_fix : Function.IsFixedPt f z := by
      by_contra hnf
      set d : ℝ := dist z (f z)
      have hd_pos : 0 < d := dist_pos.mpr (Ne.symm hnf)
      set M : ℝ := 1 + 4 * b + c
      have hM_ge : 1 ≤ M := by linarith
      have hM_pos : 0 < M := by linarith
      set ε : ℝ := d / (2 * M)
      have hε_pos : 0 < ε := div_pos hd_pos (by linarith)
      have hε_lt_d : ε < d := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz ε hε_pos
      have hun_ne : ∀ n ≥ N, u n ≠ z := by
        intro n hn heq
        have h1 : dist (u (n + 1)) z = d := by
          rw [hu_succ n, heq, dist_comm]
        have h2 : dist (u (n + 1)) z < ε := hN (n + 1) (by omega)
        linarith
      have hex_dec : ∃ n ≥ N, dist (u (n + 1)) z ≤ dist (u n) z := by
        by_contra hall
        push Not at hall
        have hmono : ∀ k : ℕ, dist (u N) z ≤ dist (u (N + k)) z := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => exact ih.trans (hall (N + k) (by omega)).le
        have hrN_pos : 0 < dist (u N) z := dist_pos.mpr (hun_ne N le_rfl)
        obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp hz (dist (u N) z) hrN_pos
        let m : ℕ := max N N'
        have hm_lt : dist (u m) z < dist (u N) z := hN' m (le_max_right N N')
        have hm_ge : dist (u N) z ≤ dist (u m) z := by
          have hm_eq : N + (m - N) = m := Nat.add_sub_of_le (le_max_left N N')
          simpa only [hm_eq] using hmono (m - N)
        linarith
      obtain ⟨n, hnN, hdec⟩ := hex_dec
      set r : ℝ := dist (u n) z
      have hr_pos : 0 < r := dist_pos.mpr (hun_ne n hnN)
      have hr_lt : r < ε := hN n hnN
      have htri_step : dist (u n) (u (n + 1)) ≤ 2 * r := by
        have htri := dist_triangle (u n) z (u (n + 1))
        rw [dist_comm z (u (n + 1))] at htri
        linarith
      have hsq_div : dist (u n) (u (n + 1)) * dist (u n) (u (n + 1)) / r ≤ 4 * r := by
        rw [div_le_iff₀ hr_pos]
        have hd_nn : 0 ≤ dist (u n) (u (n + 1)) := dist_nonneg
        nlinarith
      have hfn := hf (u n) z (hun_ne n hnN)
      rw [← hu_succ n] at hfn
      have ha_nn : 0 ≤ a * dist z (u (n + 1)) := mul_nonneg ha dist_nonneg
      have hb_le : b * (dist (u n) (u (n + 1)) * dist (u n) (u (n + 1)) / r) ≤ b * (4 * r) :=
        mul_le_mul_of_nonneg_left hsq_div hb
      have htri_d : d ≤ dist (u (n + 1)) z + dist (u (n + 1)) (f z) := by
        rw [dist_comm (u (n + 1)) z]
        exact dist_triangle z (u (n + 1)) (f z)
      have hd_le_Mr : d ≤ M * r := by
        have : dist (u (n + 1)) (f z) ≤ (4 * b + c) * r := by linarith
        calc d ≤ dist (u (n + 1)) z + dist (u (n + 1)) (f z) := htri_d
          _ ≤ r + (4 * b + c) * r := add_le_add hdec this
          _ = M * r := by ring
      have hMr_lt : M * r < d / 2 := by
        calc M * r < M * ε := mul_lt_mul_of_pos_left hr_lt hM_pos
          _ = M * (d / (2 * M)) := rfl
          _ = d / 2 := by field_simp
      linarith
    exact ⟨z, hz_fix, fun y hy ↦ fixedPt_unique_of_rationalContraction ha hb hbc hf hy hz_fix⟩

/-- On a uniformly discrete digital metric space $(X, d, \kappa)$, every self-map $f : X \to X$
satisfying $d(fx, fy) + a \cdot d(y, fx) \le b \cdot d(x, fx)^2 / d(x, y) + c \cdot d(x, y)$ for
all $x \neq y$ with $0 \le a$, $0 \le b$, $0 \le c$, and $b + c < 1$ admits a unique fixed point. -/
theorem existsUnique_fixedPt_of_rationalContraction {n : ℕ}
    (X : DigitalMetricSpace n) (hd : IsUniformlyDiscrete X) (f : X → X)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hbc : b + c < 1)
    (hf : ∀ x y : X, x ≠ y →
      dist (f x) (f y) + a * dist y (f x) ≤
        b * (dist x (f x) * dist x (f x) / dist x y) + c * dist x y) :
    ∃! x : X, Function.IsFixedPt f x := by
  have _ : CompleteSpace X := hd.completeSpace
  exact existsUnique_fixedPt_of_rationalContraction_complete f ha hb hc hbc hf

/-! ### 5. Concrete 2D Example Satisfying All Three Contraction Conditions -/

/-- Three-point subset $\{(0, 0), (1, 0), (5, 0)\} \subseteq \mathbb{Z}^2$ carrying a non-constant
self-map that simultaneously satisfies the quasi-contraction, Kannan–Chatterjea, and rational
contraction conditions. -/
def jointWitnessSet : Set (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![5, 0]}

lemma jointWitnessSet_def :
    jointWitnessSet = ({![0, 0], ![1, 0], ![5, 0]} : Set (Fin 2 → ℤ)) := rfl

@[simp, grind =] lemma mem_jointWitnessSet_iff {x : Fin 2 → ℤ} :
    x ∈ jointWitnessSet ↔ x = ![0, 0] ∨ x = ![1, 0] ∨ x = ![5, 0] := Iff.rfl

theorem jointWitnessSet_nonempty : jointWitnessSet.Nonempty :=
  ⟨![0, 0], mem_jointWitnessSet_iff.mpr (Or.inl rfl)⟩

/-- Digital image on `jointWitnessSet` equipped with $c_1$-adjacency in $\mathbb{Z}^2$. -/
def jointWitnessImage : SimpleGraph.DigitalImage 2 :=
  SimpleGraph.cuDigitalImage 2 1 (by decide) jointWitnessSet jointWitnessSet_nonempty

/-- Uniformly discrete 2D Manhattan digital metric space on $\{(0, 0), (1, 0), (5, 0)\}$. -/
noncomputable def jointWitnessSpace : DigitalMetricSpace 2 :=
  manhattanDigitalMetricSpace jointWitnessImage

/-- `jointWitnessSpace` is uniformly discrete. -/
theorem isUniformlyDiscrete_jointWitnessSpace : IsUniformlyDiscrete jointWitnessSpace :=
  isUniformlyDiscrete_lpDigitalMetricSpace 1 ENNReal.one_ne_top jointWitnessImage

private def jwPt0 : jointWitnessSpace :=
  ⟨![0, 0], mem_jointWitnessSet_iff.mpr (Or.inl rfl)⟩

private def jwPt1 : jointWitnessSpace :=
  ⟨![1, 0], mem_jointWitnessSet_iff.mpr (Or.inr (Or.inl rfl))⟩

private def jwPt5 : jointWitnessSpace :=
  ⟨![5, 0], mem_jointWitnessSet_iff.mpr (Or.inr (Or.inr rfl))⟩

private lemma jointWitnessSpace_cases (x : jointWitnessSpace) :
    x = jwPt0 ∨ x = jwPt1 ∨ x = jwPt5 := by
  rcases mem_jointWitnessSet_iff.mp x.2 with h0 | h1 | h5
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Or.inl (Subtype.ext h1))
  · exact Or.inr (Or.inr (Subtype.ext h5))

/-- Non-constant self-map on `jointWitnessSpace` sending $(0, 0) \mapsto (0, 0)$,
$(1, 0) \mapsto (0, 0)$, and $(5, 0) \mapsto (1, 0)$. -/
def jointWitnessMap (x : jointWitnessSpace) : jointWitnessSpace :=
  if x.1 = ![5, 0] then
    ⟨![1, 0], mem_jointWitnessSet_iff.mpr (Or.inr (Or.inl rfl))⟩
  else
    ⟨![0, 0], mem_jointWitnessSet_iff.mpr (Or.inl rfl)⟩

lemma jointWitnessMap_def (x : jointWitnessSpace) :
    jointWitnessMap x =
      if x.1 = ![5, 0] then
        ⟨![1, 0], mem_jointWitnessSet_iff.mpr (Or.inr (Or.inl rfl))⟩
      else
        ⟨![0, 0], mem_jointWitnessSet_iff.mpr (Or.inl rfl)⟩ := rfl

private lemma jointWitnessMap_pt0 : jointWitnessMap jwPt0 = jwPt0 := by
  apply Subtype.ext
  change (if (![0, 0] : Fin 2 → ℤ) = ![5, 0] then ![1, 0] else ![0, 0]) = ![0, 0]
  decide

private lemma jointWitnessMap_pt1 : jointWitnessMap jwPt1 = jwPt0 := by
  apply Subtype.ext
  change (if (![1, 0] : Fin 2 → ℤ) = ![5, 0] then ![1, 0] else ![0, 0]) = ![0, 0]
  decide

private lemma jointWitnessMap_pt5 : jointWitnessMap jwPt5 = jwPt1 := by
  apply Subtype.ext
  change (if (![5, 0] : Fin 2 → ℤ) = ![5, 0] then ![1, 0] else ![0, 0]) = ![1, 0]
  decide

private lemma dist_jwPt0_pt1 : dist jwPt0 jwPt1 = 1 := by
  refine (manhattanDigitalMetricSpace_dist jointWitnessImage jwPt0 jwPt1).trans ?_
  rw [Fin.sum_univ_two]; simp [jwPt0, jwPt1]

private lemma dist_jwPt1_pt0 : dist jwPt1 jwPt0 = 1 := by rw [dist_comm, dist_jwPt0_pt1]

private lemma dist_jwPt0_pt5 : dist jwPt0 jwPt5 = 5 := by
  refine (manhattanDigitalMetricSpace_dist jointWitnessImage jwPt0 jwPt5).trans ?_
  rw [Fin.sum_univ_two]; simp [jwPt0, jwPt5]

private lemma dist_jwPt5_pt0 : dist jwPt5 jwPt0 = 5 := by rw [dist_comm, dist_jwPt0_pt5]

private lemma dist_jwPt1_pt5 : dist jwPt1 jwPt5 = 4 := by
  refine (manhattanDigitalMetricSpace_dist jointWitnessImage jwPt1 jwPt5).trans ?_
  rw [Fin.sum_univ_two]; simp [jwPt1, jwPt5]; norm_num

private lemma dist_jwPt5_pt1 : dist jwPt5 jwPt1 = 4 := by rw [dist_comm, dist_jwPt1_pt5]

/-- `jointWitnessMap` is genuinely non-constant on `jointWitnessSpace`. -/
theorem jointWitnessMap_nonconstant :
    ∃ x y : jointWitnessSpace, jointWitnessMap x ≠ jointWitnessMap y := by
  refine ⟨jwPt0, jwPt5, ?_⟩
  rw [jointWitnessMap_pt0, jointWitnessMap_pt5]
  intro heq
  have h01 : (0 : ℤ) = 1 := congrFun (congrArg Subtype.val heq) 0
  omega

/-- `jointWitnessMap` satisfies the quasi-contraction inequality with $c = 1/3 < 1/2$. -/
theorem jointWitnessMap_quasiContraction (x y : jointWitnessSpace) :
    dist (jointWitnessMap x) (jointWitnessMap y) ≤
      (1 / 3 : ℝ) * max (dist x y)
        (max (dist x (jointWitnessMap x))
          (max (dist y (jointWitnessMap y))
            (max (dist x (jointWitnessMap y)) (dist y (jointWitnessMap x))))) := by
  rcases jointWitnessSpace_cases x with rfl | rfl | rfl <;>
    rcases jointWitnessSpace_cases y with rfl | rfl | rfl <;>
    simp only [jointWitnessMap_pt0, jointWitnessMap_pt1, jointWitnessMap_pt5, dist_self,
      dist_jwPt0_pt1, dist_jwPt1_pt0, dist_jwPt0_pt5, dist_jwPt5_pt0, dist_jwPt1_pt5,
      dist_jwPt5_pt1] <;>
    norm_num

/-- `jointWitnessMap` satisfies the Kannan–Chatterjea inequality with $a = 1/4$ and $b = 1/6$
($a + b = 5/12 < 1/2$). -/
theorem jointWitnessMap_kannanChatterjea (x y : jointWitnessSpace) :
    dist (jointWitnessMap x) (jointWitnessMap y) ≤
      (1 / 4 : ℝ) * (dist x (jointWitnessMap x) + dist y (jointWitnessMap y)) +
        (1 / 6 : ℝ) * (dist x (jointWitnessMap y) + dist y (jointWitnessMap x)) := by
  rcases jointWitnessSpace_cases x with rfl | rfl | rfl <;>
    rcases jointWitnessSpace_cases y with rfl | rfl | rfl <;>
    simp only [jointWitnessMap_pt0, jointWitnessMap_pt1, jointWitnessMap_pt5, dist_self,
      dist_jwPt0_pt1, dist_jwPt1_pt0, dist_jwPt5_pt0, dist_jwPt5_pt1] <;>
    norm_num

/-- `jointWitnessMap` satisfies the rational contraction inequality with $a = 1/20$, $b = 1/10$,
and $c = 1/2$ ($b + c = 3/5 < 1$) for all $x \neq y$. -/
theorem jointWitnessMap_rationalContraction {x y : jointWitnessSpace} (hne : x ≠ y) :
    dist (jointWitnessMap x) (jointWitnessMap y) + (1 / 20 : ℝ) * dist y (jointWitnessMap x) ≤
      (1 / 10 : ℝ) * (dist x (jointWitnessMap x) * dist x (jointWitnessMap x) / dist x y) +
        (1 / 2 : ℝ) * dist x y := by
  rcases jointWitnessSpace_cases x with rfl | rfl | rfl <;>
    rcases jointWitnessSpace_cases y with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · simp only [jointWitnessMap_pt0, jointWitnessMap_pt1, dist_self, dist_jwPt0_pt1,
      dist_jwPt1_pt0]; norm_num
  · simp only [jointWitnessMap_pt0, jointWitnessMap_pt5, dist_self, dist_jwPt0_pt1,
      dist_jwPt0_pt5, dist_jwPt5_pt0]; norm_num
  · simp only [jointWitnessMap_pt1, jointWitnessMap_pt0, dist_self, dist_jwPt1_pt0]; norm_num
  · exact False.elim (hne rfl)
  · simp only [jointWitnessMap_pt1, jointWitnessMap_pt5, dist_jwPt0_pt1, dist_jwPt1_pt0,
      dist_jwPt5_pt0, dist_jwPt1_pt5]; norm_num
  · simp only [jointWitnessMap_pt5, jointWitnessMap_pt0, dist_jwPt1_pt0, dist_jwPt0_pt1,
      dist_jwPt5_pt1, dist_jwPt5_pt0]; norm_num
  · simp only [jointWitnessMap_pt5, jointWitnessMap_pt1, dist_self, dist_jwPt1_pt0,
      dist_jwPt5_pt1]; norm_num
  · exact False.elim (hne rfl)

/-- The non-constant self-map `jointWitnessMap` on the 2D uniformly discrete digital metric space
$\{(0, 0), (1, 0), (5, 0)\} \subseteq \mathbb{Z}^2$ simultaneously satisfies the quasi-contraction
condition ($c = 1/3$), the Kannan–Chatterjea condition ($a = 1/4$, $b = 1/6$), and the rational
contraction condition ($a = 1/20$, $b = 1/10$, $c = 1/2$), admitting a unique fixed point. -/
theorem jointWitness_satisfies_all_section3_theorems :
    IsUniformlyDiscrete jointWitnessSpace ∧
      (∃ x y : jointWitnessSpace, jointWitnessMap x ≠ jointWitnessMap y) ∧
      (∀ x y : jointWitnessSpace,
        dist (jointWitnessMap x) (jointWitnessMap y) ≤
          (1 / 3 : ℝ) * max (dist x y)
            (max (dist x (jointWitnessMap x))
              (max (dist y (jointWitnessMap y))
                (max (dist x (jointWitnessMap y)) (dist y (jointWitnessMap x)))))) ∧
      (∀ x y : jointWitnessSpace,
        dist (jointWitnessMap x) (jointWitnessMap y) ≤
          (1 / 4 : ℝ) * (dist x (jointWitnessMap x) + dist y (jointWitnessMap y)) +
            (1 / 6 : ℝ) * (dist x (jointWitnessMap y) + dist y (jointWitnessMap x))) ∧
      (∀ x y : jointWitnessSpace, x ≠ y →
        dist (jointWitnessMap x) (jointWitnessMap y) +
          (1 / 20 : ℝ) * dist y (jointWitnessMap x) ≤
            (1 / 10 : ℝ) * (dist x (jointWitnessMap x) * dist x (jointWitnessMap x) / dist x y) +
              (1 / 2 : ℝ) * dist x y) ∧
      ∃! x : jointWitnessSpace, Function.IsFixedPt jointWitnessMap x :=
  ⟨isUniformlyDiscrete_jointWitnessSpace,
    jointWitnessMap_nonconstant,
    jointWitnessMap_quasiContraction,
    jointWitnessMap_kannanChatterjea,
    fun _ _ hne ↦ jointWitnessMap_rationalContraction hne,
    existsUnique_fixedPt_of_quasiContraction_lt_half jointWitnessSpace
      isUniformlyDiscrete_jointWitnessSpace jointWitnessMap (by norm_num) (by norm_num)
      jointWitnessMap_quasiContraction⟩

end Papers.arxiv_2512_15975
