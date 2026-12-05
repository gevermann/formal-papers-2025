module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Remarks on Fixed Point
   Assertions in Digital Topology, 10", arXiv:2504.04593 (v1), https://arxiv.org/abs/2504.04593v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DigitalTopology.Basic
public import PaperLib.Topology.FixedPoint.AdmissibleContraction
public import PaperLib.Topology.FixedPoint.HardyRogers
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.FixedPoint.OrbitalCompleteness
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2504_04593.Preliminaries

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Digital Banach Contraction Principle and Analysis of Gopalakrishnan et al.'s Assertions

Formalizes Sections 3–4 and all seven figures (`GopalPrelimPrf4.eps.png`,
`GopolanEtAl-Results-Proof1*.eps.png`, `GopEtalRltsPrf2.eps.png`, `GopPrf2Err.eps.png`,
`GopPrf3-3.eps.png`, `Gop3.3Ineq.eps.png`) of Laurence Boxer, *Remarks on Fixed Point Assertions
in Digital Topology, 10* (`arXiv:2504.04593v1`, `main-4-6-25.tex`).

## Main declarations

- Section 3: `IsDigitalContraction`, `IsDigitalContraction.exists_contractingWith`,
  `existsUnique_isFixedPt_of_isDigitalContraction`,
  `existsUnique_isFixedPt_of_isDigitalContraction_digitalImage`,
  `ekBanach_proof_step_counterexample`, `ekBanach_geometric_tail_bound`.
- Subsection 4.2: `cm_adjacency_strict_extension_witness`.
- Subsection 4.3 & Fig. 1: `exists_isFixedPt_const`, `unitIntervalImage`, `unitIntervalFlip`,
  `unitIntervalFlip_digitalContinuous`, `not_exists_isFixedPt_unitIntervalFlip`,
  `HasFixedPointProperty`, `gopalPrelimPrf4_refutation`,
  `hasFixedPointProperty_iff_subsingleton`, `hasFixedPointProperty_iff_nonempty_subsingleton`.
- Subsection 4.4 & Figs. 2–3: `gopalPrf1_fig2_literal_refutation`,
  `gopalPrf1_fig3_literal_refutation`, `gopalPrf1_fig3_eq_of_eq`, `IsGopalContraction`,
  `IsGopalContraction.isHardyRogersContraction`,
  `existsUnique_isFixedPt_of_isGopalContraction_complete`,
  `existsUnique_isFixedPt_of_isGopalContraction`, `gopalPrf1_proof_step_counterexample`,
  `gopalPrf1_geometric_tail_bound`.
- Subsection 4.5 & Figs. 4–5: `IsGopalAssertion42Contraction`, `not_uncorrectedGopPrf2`,
  `existsUnique_isFixedPt_of_isGopalAssertion42_hausdorff_complete`,
  `existsUnique_isFixedPt_of_isGopalAssertion42_complete`,
  `existsUnique_isFixedPt_of_isGopalAssertion42`, `not_gopPrf2Err_for_arbitrary_seq`,
  `step_dist_le_of_isGopalAssertion42`, `gopPrf2Err_of_isGopalAssertion42`.
- Subsection 4.6 & Figs. 6–7: `IsGopalAssertion43Contraction`,
  `isGopalAssertion43Contraction_iff_ciric`, `not_uncorrectedGop3_3`,
  `existsUnique_isFixedPt_of_isGopalAssertion43_hausdorff_complete`,
  `existsUnique_isFixedPt_of_isGopalAssertion43_complete`,
  `existsUnique_isFixedPt_of_isGopalAssertion43`, `not_gop33Ineq_when_x_ne_xi`,
  `not_gop33Ineq_of_eq_arbitrary_seq`, `two_step_dist_le_of_isGopalAssertion43`,
  `gop33Ineq_of_isGopalAssertion43`, `not_gop33_global_case_dichotomy`.

## Source correspondence

- `\label{EKBanachThm}` (`main-4-6-25.tex:440-468`): `IsDigitalContraction`,
  `existsUnique_isFixedPt_of_isDigitalContraction`, `ekBanach_geometric_tail_bound`.
- Subsection 4.2 (`main-4-6-25.tex:494-498`): `cm_adjacency_strict_extension_witness`.
- Subsection 4.3 & Fig. 1: `gopalPrelimPrf4_refutation`,
  `hasFixedPointProperty_iff_nonempty_subsingleton`.
- Subsection 4.4 & Figs. 2–3: `gopalPrf1_fig2_literal_refutation`,
  `gopalPrf1_fig3_literal_refutation`, `existsUnique_isFixedPt_of_isGopalContraction`.
- Subsection 4.5 & Figs. 4–5: `not_uncorrectedGopPrf2`,
  `existsUnique_isFixedPt_of_isGopalAssertion42_hausdorff_complete`,
  `gopPrf2Err_of_isGopalAssertion42`.
- Subsection 4.6 & Figs. 6–7: `not_uncorrectedGop3_3`,
  `existsUnique_isFixedPt_of_isGopalAssertion43_hausdorff_complete`, `not_gop33Ineq_when_x_ne_xi`,
  `not_gop33Ineq_of_eq_arbitrary_seq`, `gop33Ineq_of_isGopalAssertion43`,
  `not_gop33_global_case_dichotomy`.

## Formalization Notes

- Proof of Theorem 3.1 (`main-4-6-25.tex:454`): the intermediate bound
  $d(x_{n+m}, x_n) \le k^{m-1} d(x_{n+1}, x_n) \le k^{m+n} d(x_1, x_0)$ is refuted by
  `ekBanach_proof_step_counterexample`; the sharp geometric tail bound is
  `ekBanach_geometric_tail_bound`.
- Proof of Theorem 4.1 (`main-4-6-25.tex:631-635`): the inequality
  $\sum_{i=0}^{m-1} A^{n+i} d(x_0, x_1) \le A^m d(x_0, x_1)$ is refuted by
  `gopalPrf1_proof_step_counterexample`; the sharp tail estimate is
  `gopalPrf1_geometric_tail_bound`.
-/

public section

namespace Papers.arxiv_2504_04593

open Filter Function
open scoped NNReal Topology

private lemma subsetLpMetricSpace_one_dist {X : Set (Fin 1 → ℤ)} (x y : X) :
    @dist X (subsetLpMetricSpace X le_rfl).toDist x y = |(x.1 0 : ℝ) - (y.1 0 : ℝ)| := by
  rw [subsetLpMetricSpace_dist, lpDist_def]; simp

private abbrev intGridImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos Set.univ ⟨0, Set.mem_univ _⟩

@[instance_reducible]
private noncomputable def intGridMetric : MetricSpace intGridImage.carrier :=
  subsetLpMetricSpace intGridImage.carrier le_rfl

private abbrev intGridPt (k : ℤ) : intGridImage.carrier := ⟨fun _ ↦ k, Set.mem_univ _⟩

private lemma intGridMetric_dist (x y : intGridImage.carrier) :
    @dist intGridImage.carrier intGridMetric.toDist x y = |(x.1 0 : ℝ) - (y.1 0 : ℝ)| :=
  subsetLpMetricSpace_one_dist x y

private abbrev threePtImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos
    {x : Fin 1 → ℤ | x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2} ⟨fun _ ↦ 0, Or.inl rfl⟩
private abbrev threePt0 : threePtImage.carrier := ⟨fun _ ↦ 0, Or.inl rfl⟩
private abbrev threePt1 : threePtImage.carrier := ⟨fun _ ↦ 1, Or.inr (Or.inl rfl)⟩
private abbrev threePt2 : threePtImage.carrier := ⟨fun _ ↦ 2, Or.inr (Or.inr rfl)⟩

private abbrev natGridImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos {x : Fin 1 → ℤ | 0 ≤ x 0} ⟨fun _ ↦ 0, by simp⟩

private noncomputable def natHalfDist (x y : natGridImage.carrier) : ℝ :=
  |(1 / 2 : ℝ) ^ (x.1 0).toNat - (1 / 2 : ℝ) ^ (y.1 0).toNat|

@[instance_reducible]
private noncomputable def natHalfMetric : MetricSpace natGridImage.carrier where
  dist := natHalfDist
  dist_self _ := by simp [natHalfDist]
  dist_comm _ _ := abs_sub_comm _ _
  dist_triangle _ _ _ := abs_sub_le _ _ _
  eq_of_dist_eq_zero {x y} h := by
    have hpow : StrictAnti (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      fun _ _ hab ↦ pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab
    have hnat := hpow.injective (sub_eq_zero.mp (abs_eq_zero.mp h))
    have hx : 0 ≤ x.1 0 := x.2; have hy : 0 ≤ y.1 0 := y.2
    exact Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; omega)
  edist_dist _ _ := rfl

private def natGridSucc (x : natGridImage.carrier) : natGridImage.carrier :=
  ⟨fun _ ↦ x.1 0 + 1, show (0 : ℤ) ≤ x.1 0 + 1 by have hx : 0 ≤ x.1 0 := x.2; omega⟩

private lemma natHalfMetric_dist_succ (x y : natGridImage.carrier) :
    @dist natGridImage.carrier natHalfMetric.toDist (natGridSucc x) (natGridSucc y) =
      (1 / 2 : ℝ) * @dist natGridImage.carrier natHalfMetric.toDist x y := by
  change natHalfDist (natGridSucc x) (natGridSucc y) = (1 / 2 : ℝ) * natHalfDist x y
  have hx : 0 ≤ x.1 0 := x.2; have hy : 0 ≤ y.1 0 := y.2
  simp only [natHalfDist, natGridSucc, show (x.1 0 + 1).toNat = (x.1 0).toNat + 1 by omega,
    show (y.1 0 + 1).toNat = (y.1 0).toNat + 1 by omega, pow_succ']
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-! ### 1. Section 3: Digital Banach Contraction Principle -/

/-- A self-map $f : X \to X$ is a **digital contraction map** if there exists $k \in [0, 1)$
with $d(f(x), f(y)) \le k \cdot d(x, y)$ for all $x, y \in X$. -/
def IsDigitalContraction {X : Type*} [PseudoMetricSpace X] (f : X → X) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ k * dist x y

/-- Definitional expansion of `IsDigitalContraction`. -/
lemma isDigitalContraction_def {X : Type*} [PseudoMetricSpace X] (f : X → X) :
    IsDigitalContraction f =
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ k * dist x y := by rfl

/-- Logical characterization of `IsDigitalContraction`. -/
@[simp, grind =]
lemma isDigitalContraction_iff {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    IsDigitalContraction f ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ k * dist x y := by
  rw [isDigitalContraction_def]

/-- Bridge from `IsDigitalContraction` to Mathlib's `ContractingWith`. -/
theorem IsDigitalContraction.exists_contractingWith {X : Type*} [MetricSpace X] {f : X → X}
    (hf : IsDigitalContraction f) : ∃ K : ℝ≥0, ContractingWith K f := by
  obtain ⟨k, hk0, hk1, hlip⟩ := hf
  exact ⟨⟨k, hk0⟩, NNReal.coe_lt_one.mp hk1, LipschitzWith.of_dist_le_mul hlip⟩

/-- Every digital contraction on a nonempty uniformly discrete metric space has a unique
fixed point. -/
theorem existsUnique_isFixedPt_of_isDigitalContraction {X : Type*} [MetricSpace X] [Nonempty X]
    (_G : SimpleGraph X) (hud : Metric.IsUniformlyDiscreteSpace X) {f : X → X}
    (hf : IsDigitalContraction f) : ∃! x : X, IsFixedPt f x := by
  obtain ⟨K, hK⟩ := hf.exists_contractingWith
  let _instComp : CompleteSpace X := hud.completeSpace
  exact hK.isHardyRogersContraction.existsUnique_fixedPt

/-- Every digital contraction on a digital image with a uniformly discrete metric has a unique
fixed point. -/
theorem existsUnique_isFixedPt_of_isDigitalContraction_digitalImage {n : ℕ}
    (I : SimpleGraph.DigitalImage n) (m : MetricSpace I.carrier)
    (hud : @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace)
    {f : I.carrier → I.carrier} (hf : @IsDigitalContraction I.carrier m.toPseudoMetricSpace f) :
    ∃! x : I.carrier, IsFixedPt f x :=
  @existsUnique_isFixedPt_of_isDigitalContraction I.carrier m
    (SimpleGraph.instNonemptyDigitalImageCarrier I) I.adj hud f hf

private noncomputable def ekDist (x y : threePtImage.carrier) : ℝ :=
  if x.1 0 = y.1 0 then 0 else if x.1 0 = 0 ∨ y.1 0 = 0 then 4 else 2

@[instance_reducible]
private noncomputable def ekMetric : MetricSpace threePtImage.carrier where
  dist := ekDist
  dist_self _ := by simp [ekDist]
  dist_comm _ _ := by dsimp only [ekDist]; simp only [eq_comm, or_comm]
  dist_triangle _ _ _ := by dsimp only [ekDist]; split_ifs <;> norm_num <;> omega
  eq_of_dist_eq_zero {x y} h := by
    refine Subtype.ext (funext fun i ↦ ?_); rw [Fin.eq_zero i]
    by_contra hne; dsimp only [ekDist] at h
    split_ifs at h <;> [exact absurd ‹_› hne; norm_num at h; norm_num at h]
  edist_dist _ _ := rfl

private def ekMap (x : threePtImage.carrier) : threePtImage.carrier :=
  if x.1 0 = 0 then threePt1 else threePt2

private lemma ekMap_dist_le (x y : threePtImage.carrier) :
    ekDist (ekMap x) (ekMap y) ≤ (1 / 2 : ℝ) * ekDist x y := by
  rcases x.2 with hx | hx | hx <;> rcases y.2 with hy | hy | hy <;>
    simp [ekDist, ekMap, hx, hy] <;> norm_num

/-- Counterexample showing that $d(f^{n+m}(x_0), f^n(x_0)) \le k^{m-1} d(f^{n+1}(x_0),
f^n(x_0)) \le k^{m+n} d(f(x_0), x_0)$ fails in general for digital contraction maps. -/
theorem ekBanach_proof_step_counterexample :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier)
      (f : I.carrier → I.carrier) (x₀ : I.carrier),
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      (∀ x y : I.carrier, @dist I.carrier m.toDist (f x) (f y) ≤
        (1 / 2 : ℝ) * @dist I.carrier m.toDist x y) ∧
      @IsDigitalContraction I.carrier m.toPseudoMetricSpace f ∧
      (1 / 2 : ℝ) ^ (2 - 1 : ℕ) * @dist I.carrier m.toDist (f^[0 + 1] x₀) (f^[0] x₀) <
        @dist I.carrier m.toDist (f^[0 + 2] x₀) (f^[0] x₀) ∧
      (1 / 2 : ℝ) ^ (2 + 0 : ℕ) * @dist I.carrier m.toDist (f x₀) x₀ <
        @dist I.carrier m.toDist (f^[0 + 2] x₀) (f^[0] x₀) := by
  have hud :
      @Metric.IsUniformlyDiscreteSpace threePtImage.carrier ekMetric.toPseudoMetricSpace := by
    rw [@Metric.isUniformlyDiscreteSpace_iff threePtImage.carrier ekMetric.toPseudoMetricSpace]
    refine ⟨1, zero_lt_one, fun x y hne ↦ ?_⟩
    change 1 ≤ ekDist x y; dsimp only [ekDist]
    split_ifs with h0 <;> [exact absurd (Subtype.ext (funext fun i ↦
      by rw [Fin.eq_zero i]; exact h0)) hne; norm_num; norm_num]
  refine ⟨threePtImage, ekMetric, ekMap, threePt0, hud, ekMap_dist_le,
    ⟨1 / 2, by norm_num, by norm_num, ekMap_dist_le⟩, ?_, ?_⟩ <;>
    · change _ * ekDist (ekMap threePt0) threePt0 < ekDist (ekMap (ekMap threePt0)) threePt0
      simp [ekDist, ekMap]; norm_num

/-- Sharp geometric tail estimate $d(f^{n+m}(x_0), f^n(x_0)) \le \frac{k^n}{1-k} d(f(x_0), x_0)$
for any $k$-contraction ($0 \le k < 1$) on a pseudometric space. -/
theorem ekBanach_geometric_tail_bound {X : Type*} [PseudoMetricSpace X] {f : X → X} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1) (hf : ∀ x y : X, dist (f x) (f y) ≤ k * dist x y)
    (x₀ : X) (n m : ℕ) :
    dist (f^[n + m] x₀) (f^[n] x₀) ≤ k ^ n / (1 - k) * dist (f x₀) x₀ := by
  have hq : Metric.IsCiricQuasiContractionWith k f :=
    Metric.isCiricQuasiContractionWith_iff.mpr ⟨hk0, hk1, fun x y ↦
      (hf x y).trans (mul_le_mul_of_nonneg_left (Metric.dist_le_ciricQuasiMax f x y) hk0)⟩
  have h := hq.dist_iterate_le x₀ (Nat.le_add_right n m)
  rwa [dist_comm, dist_comm x₀ (f x₀)] at h

/-! ### 2. Subsection 4.2: Strict Extension of $c_m$-Adjacency to $m = n$ -/

/-- In dimension $n = 2$, $(0, 0)$ and $(1, 1)$ are $c_2$-adjacent yet not $c_m$-adjacent for any
$m < 2$. -/
theorem cm_adjacency_strict_extension_witness :
    Combinatorics.Grid.cuAdj 2 2 (0 : Fin 2 → ℤ) (fun _ ↦ 1) ∧
      ∀ m : ℕ, m < 2 → ¬ Combinatorics.Grid.cuAdj 2 m (0 : Fin 2 → ℤ) (fun _ ↦ 1) :=
  ⟨SimpleGraph.cuAdjGraph_two_one_vs_two_witness.2.2.1, fun _ hm hadj ↦
    SimpleGraph.cuAdjGraph_two_one_vs_two_witness.2.1
      (Combinatorics.Grid.cuAdjGraph_mono (Nat.lt_succ_iff.mp hm) hadj)⟩

/-! ### 3. Subsection 4.3: Constant Maps, Unit Interval Flip, and Fixed Point Property -/

/-- Every constant self-map on a type $X$ has a fixed point (its constant value). -/
theorem exists_isFixedPt_const {X : Type*} (c : X) : ∃ x : X, IsFixedPt (fun _ : X ↦ c) x :=
  ⟨c, rfl⟩

/-- The two-point digital interval $[0, 1]_{\mathbb{Z}} \subset \mathbb{Z}^1$. -/
abbrev unitIntervalCarrier : Set (Fin 1 → ℤ) := Combinatorics.Grid.intInterval 0 1

/-- The canonical $c_1$-digital image on $[0, 1]_{\mathbb{Z}}$. -/
def unitIntervalImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one

/-- Definitional expansion of `unitIntervalImage`. -/
lemma unitIntervalImage_def :
    unitIntervalImage = SimpleGraph.intIntervalDigitalImage 0 1 zero_le_one := by rfl

/-- Carrier of `unitIntervalImage`. -/
@[simp]
lemma unitIntervalImage_carrier : unitIntervalImage.carrier = unitIntervalCarrier := by
  rw [unitIntervalImage_def]; rfl

/-- Adjacency characterization for `unitIntervalImage`. -/
@[simp]
lemma unitIntervalImage_adj_iff (x y : unitIntervalImage.carrier) :
    unitIntervalImage.adj.Adj x y ↔ (Combinatorics.Grid.cuAdjGraph 1 1).Adj x.1 y.1 := by rfl

/-- The involution $f(x) = 1 - x$ on $[0, 1]_{\mathbb{Z}}$. -/
def unitIntervalFlip (x : unitIntervalImage.carrier) : unitIntervalImage.carrier :=
  ⟨fun _ ↦ 1 - x.1 0, by
    have hx : 0 ≤ x.1 0 ∧ x.1 0 ≤ 1 := by simpa [Combinatorics.Grid.mem_intInterval] using x.2
    simp [Combinatorics.Grid.mem_intInterval]; omega⟩

/-- Definitional expansion of `unitIntervalFlip`. -/
lemma unitIntervalFlip_def :
    unitIntervalFlip = fun x : unitIntervalImage.carrier ↦
      (⟨fun _ ↦ 1 - x.1 0, by
        have hx : 0 ≤ x.1 0 ∧ x.1 0 ≤ 1 := by
          simpa [Combinatorics.Grid.mem_intInterval] using x.2
        simp [Combinatorics.Grid.mem_intInterval]; omega⟩ : unitIntervalImage.carrier) := by rfl

/-- Coordinate evaluation of `unitIntervalFlip`. -/
@[simp]
lemma unitIntervalFlip_apply (x : unitIntervalImage.carrier) :
    (unitIntervalFlip x).1 0 = 1 - x.1 0 := by rw [unitIntervalFlip_def]

/-- The map $f(x) = 1 - x$ on $[0, 1]_{\mathbb{Z}}$ is $c_1$-continuous. -/
theorem unitIntervalFlip_digitalContinuous :
    unitIntervalImage.adj.DigitalContinuous unitIntervalImage.adj unitIntervalFlip := by
  rw [SimpleGraph.digitalContinuous_iff]; intro x y hadj
  rw [unitIntervalImage_adj_iff, Combinatorics.Grid.cuAdjGraph_adj,
    Combinatorics.Grid.cuAdj_iff] at hadj
  right; rw [unitIntervalImage_adj_iff, Combinatorics.Grid.cuAdjGraph_adj,
    Combinatorics.Grid.cuAdj_iff]
  refine ⟨fun h ↦ hadj.1 (funext fun i ↦ ?_), (Finset.card_le_univ _).trans (by simp), ?_⟩
  · have h0 := congrFun h 0; simp only [unitIntervalFlip_apply] at h0; rw [Fin.eq_zero i]; omega
  · intro j hj; rcases Fin.eq_zero j with rfl; simp only [unitIntervalFlip_apply] at hj ⊢
    rw [show (1 - x.1 0) - (1 - y.1 0) = -(x.1 0 - y.1 0) by ring, abs_neg] at hj
    have h0 := hadj.2.2 0 hj; omega

/-- The map $f(x) = 1 - x$ on $[0, 1]_{\mathbb{Z}}$ has no fixed point. -/
theorem not_exists_isFixedPt_unitIntervalFlip :
    ¬ ∃ x : unitIntervalImage.carrier, IsFixedPt unitIntervalFlip x := by
  rintro ⟨x, hx⟩; have h0 := congrArg (fun z : unitIntervalImage.carrier ↦ z.1 0) hx
  simp only [unitIntervalFlip_apply] at h0; omega

/-- A digital image `(V, G)` has the **Fixed Point Property (FPP)** if every digitally
continuous self-map $f : V \to V$ has a fixed point. -/
def HasFixedPointProperty {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ f : V → V, G.DigitalContinuous G f → ∃ x : V, IsFixedPt f x

/-- Definitional expansion of `HasFixedPointProperty`. -/
lemma hasFixedPointProperty_def {V : Type*} (G : SimpleGraph V) :
    HasFixedPointProperty G =
      ∀ f : V → V, G.DigitalContinuous G f → ∃ x : V, IsFixedPt f x := by rfl

/-- Logical characterization of `HasFixedPointProperty`. -/
@[simp, grind =]
lemma hasFixedPointProperty_iff {V : Type*} {G : SimpleGraph V} :
    HasFixedPointProperty G ↔
      ∀ f : V → V, G.DigitalContinuous G f → ∃ x : V, IsFixedPt f x := by
  rw [hasFixedPointProperty_def]

/-- Refutes the literal claim that if every constant self-map on a digital image has a fixed
point, then the digital image has the Fixed Point Property. -/
theorem gopalPrelimPrf4_refutation :
    ∃ (n : ℕ) (I : SimpleGraph.DigitalImage n),
      (∀ c : I.carrier, ∃ x : I.carrier, IsFixedPt (fun _ ↦ c) x) ∧
        ¬ HasFixedPointProperty I.adj :=
  ⟨1, unitIntervalImage, fun c ↦ exists_isFixedPt_const c, fun hfpp ↦
    not_exists_isFixedPt_unitIntervalFlip
      (hfpp unitIntervalFlip unitIntervalFlip_digitalContinuous)⟩

/-- A nonempty digital image `(V, G)` has the FPP iff `#V = 1` (`Subsingleton V`). -/
theorem hasFixedPointProperty_iff_subsingleton {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    HasFixedPointProperty G ↔ Subsingleton V := by
  classical
  constructor
  · intro hfpp; refine ⟨fun x y ↦ ?_⟩; by_contra hxy
    have hno : ∀ a b : V, a ≠ b →
        G.DigitalContinuous G (fun z ↦ if z = a then b else a) → False := by
      intro a b hab hc; obtain ⟨z, hz⟩ := hfpp _ hc
      by_cases hza : z = a <;> simp only [IsFixedPt, hza, ↓reduceIte] at hz <;>
        [exact hab hz.symm; exact hza hz.symm]
    by_cases hedge : ∃ u v : V, G.Adj u v
    · obtain ⟨u, v, huv⟩ := hedge
      refine hno u v huv.ne (SimpleGraph.digitalContinuous_iff.mpr fun a b _ ↦ ?_)
      by_cases ha : a = u <;> by_cases hb : b = u <;> simp [ha, hb, huv, huv.symm]
    · push Not at hedge
      exact hno x y hxy (SimpleGraph.digitalContinuous_iff.mpr fun a b hab ↦ (hedge a b hab).elim)
  · intro _ f _; obtain ⟨x₀⟩ := ‹Nonempty V›; exact ⟨x₀, Subsingleton.elim (f x₀) x₀⟩

/-- A digital image `(V, G)` has the FPP iff `V` is nonempty and a subsingleton. -/
theorem hasFixedPointProperty_iff_nonempty_subsingleton {V : Type*} (G : SimpleGraph V) :
    HasFixedPointProperty G ↔ Nonempty V ∧ Subsingleton V := by
  constructor
  · intro hfpp; obtain ⟨x, _⟩ := hfpp id (SimpleGraph.digitalContinuous_id G)
    have _instNe : Nonempty V := ⟨x⟩
    exact ⟨_instNe, (hasFixedPointProperty_iff_subsingleton G).mp hfpp⟩
  · rintro ⟨_instNe, hsub⟩; exact (hasFixedPointProperty_iff_subsingleton G).mpr hsub

/-! ### 4. Subsection 4.4: Gopalakrishnan et al.'s First Compression Assertion -/

/-- Refutes the literal statement with Hausdorff left-hand side $H(\{T\xi\}, \{T\zeta\})$ and
unconstrained $b$ alongside $\theta_1 + \theta_2 < 1/2$, $\theta_1, \theta_2 \in [0, 1/2)$. -/
theorem gopalPrf1_fig2_literal_refutation :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier) (T : I.carrier → I.carrier)
      (θ₁ θ₂ b : ℝ), @CompleteSpace I.carrier m.toUniformSpace ∧
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      0 ≤ θ₁ ∧ θ₁ < 1 / 2 ∧ 0 ≤ θ₂ ∧ θ₂ < 1 / 2 ∧ θ₁ + θ₂ < 1 / 2 ∧ 0 ≤ b ∧
      (∀ ξ ζ : I.carrier,
        @Metric.hausdorffDist I.carrier m.toPseudoMetricSpace ({T ξ} : Set I.carrier) {T ζ} ≤
          θ₁ * (@dist I.carrier m.toDist ξ (T ξ) + @dist I.carrier m.toDist ζ (T ζ)) +
            b * (@dist I.carrier m.toDist ξ (T ζ) + @dist I.carrier m.toDist (T ξ) ζ)) ∧
      ¬ ∃ x : I.carrier, IsFixedPt T x := by
  let T : intGridImage.carrier → intGridImage.carrier := fun x ↦ intGridPt (x.1 0 + 1)
  have hud := isUniformlyDiscreteSpace_subsetLpMetricSpace intGridImage.carrier le_rfl
  refine ⟨intGridImage, intGridMetric, T, 0, 0, 1 / 2,
    @Metric.IsUniformlyDiscreteSpace.completeSpace _ intGridMetric hud, hud,
    le_rfl, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, fun ξ ζ ↦ ?_, ?_⟩
  · rw [@Metric.hausdorffDist_singleton intGridImage.carrier intGridMetric.toPseudoMetricSpace]
    simp only [intGridMetric_dist, zero_mul, zero_add, T, Int.cast_add, Int.cast_one]
    have htri : 2 * |(ξ.1 0 : ℝ) - (ζ.1 0 : ℝ)| ≤
        |(ξ.1 0 : ℝ) - ((ζ.1 0 : ℝ) + 1)| + |(ξ.1 0 : ℝ) + 1 - (ζ.1 0 : ℝ)| := by
      rw [← abs_two, ← abs_mul, show (2 : ℝ) * ((ξ.1 0 : ℝ) - (ζ.1 0 : ℝ)) =
        ((ξ.1 0 : ℝ) - ((ζ.1 0 : ℝ) + 1)) + ((ξ.1 0 : ℝ) + 1 - (ζ.1 0 : ℝ)) by ring]
      exact abs_add_le _ _
    rw [show (ξ.1 0 : ℝ) + 1 - ((ζ.1 0 : ℝ) + 1) = (ξ.1 0 : ℝ) - (ζ.1 0 : ℝ) by ring]; linarith
  · rintro ⟨x, hx⟩; have h0 := congrArg (fun z : intGridImage.carrier ↦ z.1 0) hx
    simp only [T] at h0; omega

/-- Refutes the unidentified-sequence inequality involving both $(\xi_k)$ and $(x_k)$ when
$\xi \ne x$. -/
theorem gopalPrf1_fig3_literal_refutation :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier) (θ₁ θ₂ : ℝ)
      (x ξ : ℕ → I.carrier) (n : ℕ),
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      0 ≤ θ₁ ∧ θ₁ < 1 / 2 ∧ 0 ≤ θ₂ ∧ θ₂ < 1 / 2 ∧ θ₁ + θ₂ < 1 / 2 ∧ 1 ≤ n ∧ ξ 0 = x 0 ∧
      θ₁ * (@dist I.carrier m.toDist (x n) (x (n + 1)) +
          @dist I.carrier m.toDist (x (n - 1)) (x n)) +
        θ₂ * @dist I.carrier m.toDist (x (n + 1)) (x (n - 1)) <
      θ₁ * (@dist I.carrier m.toDist (ξ n) (ξ (n + 1)) +
          @dist I.carrier m.toDist (ξ (n - 1)) (ξ n)) +
        θ₂ * (@dist I.carrier m.toDist (ξ n) (x n) +
          @dist I.carrier m.toDist (ξ (n + 1)) (ξ (n - 1))) := by
  refine ⟨intGridImage, intGridMetric, 1 / 4, 0, fun _ ↦ intGridPt 0,
    fun k ↦ intGridPt (k : ℤ), 1,
    isUniformlyDiscreteSpace_subsetLpMetricSpace intGridImage.carrier le_rfl,
    by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, le_rfl, rfl, ?_⟩
  simp only [intGridMetric_dist]; norm_num

/-- When $\xi = x$, the two-sequence comparison inequality holds with exact equality. -/
theorem gopalPrf1_fig3_eq_of_eq {X : Type*} [PseudoMetricSpace X] (θ₁ θ₂ : ℝ)
    (x ξ : ℕ → X) (hxeq : ξ = x) (n : ℕ) :
    θ₁ * (dist (ξ n) (ξ (n + 1)) + dist (ξ (n - 1)) (ξ n)) +
        θ₂ * (dist (ξ n) (x n) + dist (ξ (n + 1)) (ξ (n - 1))) =
      θ₁ * (dist (x n) (x (n + 1)) + dist (x (n - 1)) (x n)) +
        θ₂ * dist (x (n + 1)) (x (n - 1)) := by subst hxeq; simp [dist_self]

/-- Two-parameter contractive condition $a, b \ge 0$, $a + b < 1/2$, and
$d(Tx, Ty) \le a [d(x, Tx) + d(y, Ty)] + b [d(x, Ty) + d(Tx, y)]$. -/
def IsGopalContraction {X : Type*} [PseudoMetricSpace X] (a b : ℝ) (T : X → X) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a + b < 1 / 2 ∧
    ∀ x y : X, dist (T x) (T y) ≤
      a * (dist x (T x) + dist y (T y)) + b * (dist x (T y) + dist (T x) y)

/-- Definitional expansion of `IsGopalContraction`. -/
lemma isGopalContraction_def {X : Type*} [PseudoMetricSpace X] (a b : ℝ) (T : X → X) :
    IsGopalContraction a b T = (0 ≤ a ∧ 0 ≤ b ∧ a + b < 1 / 2 ∧ ∀ x y : X, dist (T x) (T y) ≤
      a * (dist x (T x) + dist y (T y)) + b * (dist x (T y) + dist (T x) y)) := by rfl

/-- Logical characterization of `IsGopalContraction`. -/
@[simp, grind =]
lemma isGopalContraction_iff {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X} :
    IsGopalContraction a b T ↔ 0 ≤ a ∧ 0 ≤ b ∧ a + b < 1 / 2 ∧ ∀ x y : X, dist (T x) (T y) ≤
      a * (dist x (T x) + dist y (T y)) + b * (dist x (T y) + dist (T x) y) := by
  rw [isGopalContraction_def]

/-- Every `IsGopalContraction a b T` is an `IsHardyRogersContraction 0 a b T`. -/
theorem IsGopalContraction.isHardyRogersContraction {X : Type*} [PseudoMetricSpace X]
    {a b : ℝ} {T : X → X} (hT : IsGopalContraction a b T) :
    IsHardyRogersContraction 0 a b T := by
  obtain ⟨ha, hb, _, hlip⟩ := hT
  refine ⟨le_rfl, ha, hb, by linarith, fun x y ↦ ?_⟩
  simpa only [zero_mul, zero_add, dist_comm y (T x)] using hlip x y

/-- On a nonempty complete metric space, every `IsGopalContraction a b T` has a unique fixed
point. -/
theorem existsUnique_isFixedPt_of_isGopalContraction_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {a b : ℝ} {T : X → X} (hT : IsGopalContraction a b T) :
    ∃! x : X, IsFixedPt T x := hT.isHardyRogersContraction.existsUnique_fixedPt

/-- On a nonempty uniformly discrete digital metric space, every `IsGopalContraction a b T` has a
unique fixed point. -/
theorem existsUnique_isFixedPt_of_isGopalContraction {X : Type*} [MetricSpace X] [Nonempty X]
    (_G : SimpleGraph X) (hud : Metric.IsUniformlyDiscreteSpace X) {a b : ℝ} {T : X → X}
    (hT : IsGopalContraction a b T) : ∃! x : X, IsFixedPt T x :=
  let _instComp : CompleteSpace X := hud.completeSpace
  existsUnique_isFixedPt_of_isGopalContraction_complete hT

/-- Counterexample on $[0, 1]_{\mathbb{Z}}$ showing that $\sum_{i=0}^{m-1} A^{n+i} d(x_0, T x_0)$
need not be bounded above by $A^m d(x_0, T x_0)$. -/
theorem gopalPrf1_proof_step_counterexample :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier) (T : I.carrier → I.carrier)
      (a b : ℝ) (x₀ : I.carrier), @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      @IsGopalContraction I.carrier m.toPseudoMetricSpace a b T ∧
      let A : ℝ := (a + b) / (1 - (a + b))
      A ^ (2 : ℕ) * @dist I.carrier m.toDist x₀ (T x₀) <
        ∑ i ∈ Finset.range 2, A ^ (0 + i) * @dist I.carrier m.toDist x₀ (T x₀) := by
  let m := subsetLpMetricSpace unitIntervalImage.carrier le_rfl
  let p0 : unitIntervalImage.carrier := ⟨fun _ ↦ 0, by simp [Combinatorics.Grid.mem_intInterval]⟩
  let p1 : unitIntervalImage.carrier := ⟨fun _ ↦ 1, by simp [Combinatorics.Grid.mem_intInterval]⟩
  refine ⟨unitIntervalImage, m, fun _ ↦ p1, 1 / 3, 0, p0,
    isUniformlyDiscreteSpace_subsetLpMetricSpace unitIntervalImage.carrier le_rfl, ?_, ?_⟩
  · refine ⟨by norm_num, le_rfl, by norm_num, fun x y ↦ ?_⟩
    change @dist unitIntervalImage.carrier m.toDist p1 p1 ≤ _
    rw [@dist_self _ m.toPseudoMetricSpace p1, zero_mul, add_zero]
    exact mul_nonneg (by norm_num) (add_nonneg
      (@dist_nonneg _ m.toPseudoMetricSpace x p1) (@dist_nonneg _ m.toPseudoMetricSpace y p1))
  · have h01 : @dist unitIntervalImage.carrier m.toDist p0 p1 = 1 := by
      rw [subsetLpMetricSpace_one_dist]; simp [p0, p1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h01]; norm_num

/-- Sharp geometric tail estimate $d(T^n x_0, T^m x_0) \le \frac{A^n}{1-A} d(x_0, T x_0)$
($n \le m$) for `IsGopalContraction a b T` with $A = \frac{a + b}{1 - (a + b)}$. -/
theorem gopalPrf1_geometric_tail_bound {X : Type*} [PseudoMetricSpace X] {a b : ℝ} {T : X → X}
    (hT : IsGopalContraction a b T) (x₀ : X) {n m : ℕ} (hnm : n ≤ m) :
    let A : ℝ := (a + b) / (1 - (a + b))
    dist (T^[n] x₀) (T^[m] x₀) ≤ A ^ n / (1 - A) * dist x₀ (T x₀) := by
  intro A; have hHR := hT.isHardyRogersContraction
  have hAf : hardyRogersFactor 0 a b = A := by rw [hardyRogersFactor_def]; simp only [A]; ring
  have hA0 : 0 ≤ A := hAf ▸ hardyRogersFactor_nonneg le_rfl hT.1 hT.2.1 (by linarith [hT.2.2.1])
  have h1A : 0 < 1 - A :=
    sub_pos.mpr (hAf ▸ hardyRogersFactor_lt_one le_rfl (by linarith [hT.2.2.1]))
  have hstep : ∀ k : ℕ, dist (T^[k] x₀) (T^[k + 1] x₀) ≤ A ^ k * dist x₀ (T x₀) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hHR.step_dist_le (T^[k] x₀)
      rw [hAf, ← iterate_succ_apply' T k x₀, ← iterate_succ_apply' T (k + 1) x₀] at hs
      exact hs.trans (by simpa [pow_succ', mul_assoc] using mul_le_mul_of_nonneg_left ih hA0)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
  have htri : dist (T^[n] x₀) (T^[n + d] x₀) ≤
      (A ^ n - A ^ (n + d)) / (1 - A) * dist x₀ (T x₀) := by
    induction d with
    | zero => simp
    | succ d ih =>
      refine (dist_triangle _ (T^[n + d] x₀) _).trans ((add_le_add ih (hstep (n + d))).trans_eq ?_)
      rw [← add_mul, show n + (d + 1) = n + d + 1 by omega, pow_succ]
      field_simp [h1A.ne']; ring
  exact htri.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hA0 _)) h1A.le) dist_nonneg)

/-! ### 5. Subsection 4.5: Gopalakrishnan et al.'s Max-Contraction Assertion -/

/-- Max-type contractive condition
$d(T\xi, T\zeta) \le r \max\{d(\xi, \zeta), d(\xi, T\xi), d(\zeta, T\zeta)\}$ with $0 \le r < 1$. -/
def IsGopalAssertion42Contraction {X : Type*} [PseudoMetricSpace X] (r : ℝ) (T : X → X) : Prop :=
  0 ≤ r ∧ r < 1 ∧
    ∀ x y : X, dist (T x) (T y) ≤ r * max (dist x y) (max (dist x (T x)) (dist y (T y)))

/-- Definitional expansion of `IsGopalAssertion42Contraction`. -/
lemma isGopalAssertion42Contraction_def {X : Type*} [PseudoMetricSpace X] (r : ℝ) (T : X → X) :
    IsGopalAssertion42Contraction r T = (0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤
      r * max (dist x y) (max (dist x (T x)) (dist y (T y)))) := by rfl

/-- Logical characterization of `IsGopalAssertion42Contraction`. -/
@[simp, grind =]
lemma isGopalAssertion42Contraction_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ} {T : X → X} :
    IsGopalAssertion42Contraction r T ↔ 0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤
      r * max (dist x y) (max (dist x (T x)) (dist y (T y))) := by
  rw [isGopalAssertion42Contraction_def]

/-- Every `IsGopalAssertion42Contraction` is a Ćirić quasi-contraction. -/
theorem IsGopalAssertion42Contraction.isCiricQuasiContractionWith {X : Type*}
    [PseudoMetricSpace X] {r : ℝ} {T : X → X} (hT : IsGopalAssertion42Contraction r T) :
    Metric.IsCiricQuasiContractionWith r T :=
  Metric.isCiricQuasiContractionWith_iff.mpr ⟨hT.1, hT.2.1, fun x y ↦
    (hT.2.2 x y).trans (mul_le_mul_of_nonneg_left (max_le (Metric.dist_le_ciricQuasiMax T x y)
      (max_le (Metric.dist_self_left_le_ciricQuasiMax T x y)
        (Metric.dist_self_right_le_ciricQuasiMax T x y))) hT.1)⟩

private lemma natGridSucc_isGopal42 :
    @IsGopalAssertion42Contraction natGridImage.carrier natHalfMetric.toPseudoMetricSpace
      (1 / 2) natGridSucc :=
  ⟨by norm_num, by norm_num, fun x y ↦ by
    rw [natHalfMetric_dist_succ]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)⟩

/-- Refutes the literal max-contraction assertion without completeness on
$(\mathbb{N} \subset \mathbb{Z}^1, d(m, n) = |2^{-m} - 2^{-n}|, c_1)$. -/
theorem not_uncorrectedGopPrf2 :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier)
      (T : I.carrier → I.carrier) (r : ℝ),
      @IsGopalAssertion42Contraction I.carrier m.toPseudoMetricSpace r T ∧
      ¬ ∃ x : I.carrier, IsFixedPt T x := by
  refine ⟨natGridImage, natHalfMetric, natGridSucc, 1 / 2, natGridSucc_isGopal42, ?_⟩
  rintro ⟨x, hx⟩; have h0 := congrArg (fun z : natGridImage.carrier ↦ z.1 0) hx
  simp only [natGridSucc] at h0; omega

/-- Complete Hausdorff DCMS version of the max-contraction fixed-point theorem. -/
theorem existsUnique_isFixedPt_of_isGopalAssertion42_hausdorff_complete {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {r : ℝ} {T : X → X}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hH : ∀ ξ ζ : X, Metric.hausdorffDist ({T ξ} : Set X) {T ζ} ≤
      r * max (dist ξ ζ) (max (dist ξ (T ξ)) (dist ζ (T ζ)))) :
    ∃! x : X, IsFixedPt T x := by
  have hT : IsGopalAssertion42Contraction r T :=
    ⟨hr0, hr1, fun ξ ζ ↦ by simpa only [Metric.hausdorffDist_singleton] using hH ξ ζ⟩
  exact hT.isCiricQuasiContractionWith.existsUnique_fixedPt
    (Metric.isOrbitallyComplete_of_completeSpace T)

/-- On a nonempty complete metric space, every `IsGopalAssertion42Contraction` has a unique
fixed point. -/
theorem existsUnique_isFixedPt_of_isGopalAssertion42_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {r : ℝ} {T : X → X}
    (hT : IsGopalAssertion42Contraction r T) : ∃! x : X, IsFixedPt T x :=
  hT.isCiricQuasiContractionWith.existsUnique_fixedPt
    (Metric.isOrbitallyComplete_of_completeSpace T)

/-- On a nonempty uniformly discrete digital metric space, every `IsGopalAssertion42Contraction`
has a unique fixed point. -/
theorem existsUnique_isFixedPt_of_isGopalAssertion42 {X : Type*} [MetricSpace X] [Nonempty X]
    (_G : SimpleGraph X) (hud : Metric.IsUniformlyDiscreteSpace X) {r : ℝ} {T : X → X}
    (hT : IsGopalAssertion42Contraction r T) : ∃! x : X, IsFixedPt T x :=
  let _instComp : CompleteSpace X := hud.completeSpace
  existsUnique_isFixedPt_of_isGopalAssertion42_complete hT

/-- Counterexample on $\{0, 1, 3\} \subset \mathbb{Z}$ showing that $r \max\{d(\xi_n, \xi_{n-1}),
d(\xi_n, \xi_{n+1}), d(\xi_{n-1}, \xi_n)\} \le r d(\xi_n, \xi_{n-1})$ fails for arbitrary
sequences. -/
theorem not_gopPrf2Err_for_arbitrary_seq :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier) (r : ℝ)
      (ξ : ℕ → I.carrier) (n : ℕ),
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      0 < r ∧ r < 1 ∧ 1 ≤ n ∧
      r * @dist I.carrier m.toDist (ξ n) (ξ (n - 1)) <
        r * max (@dist I.carrier m.toDist (ξ n) (ξ (n - 1)))
          (max (@dist I.carrier m.toDist (ξ n) (ξ (n + 1)))
            (@dist I.carrier m.toDist (ξ (n - 1)) (ξ n))) := by
  let ξ : ℕ → contractionNotDigitalContinuousImage.carrier := fun k ↦
    if k = 0 then ⟨fun _ ↦ 0, by simp⟩ else if k = 1 then ⟨fun _ ↦ 1, by simp⟩
    else ⟨fun _ ↦ 3, by simp⟩
  refine ⟨contractionNotDigitalContinuousImage,
    subsetLpMetricSpace contractionNotDigitalContinuousImage.carrier le_rfl, 1 / 2, ξ, 1,
    isUniformlyDiscreteSpace_subsetLpMetricSpace _ le_rfl, by norm_num, by norm_num, le_rfl, ?_⟩
  simp only [subsetLpMetricSpace_one_dist, ξ]; norm_num

/-- Under `IsGopalAssertion42Contraction r T`, the Picard iterates $\xi_n = T^n x_0$ satisfy
$d(\xi_{n+2}, \xi_{n+1}) \le r \, d(\xi_{n+1}, \xi_n) \le d(\xi_{n+1}, \xi_n)$. -/
theorem step_dist_le_of_isGopalAssertion42 {X : Type*} [PseudoMetricSpace X] {r : ℝ} {T : X → X}
    (hT : IsGopalAssertion42Contraction r T) (x₀ : X) (n : ℕ) :
    dist (T^[n + 2] x₀) (T^[n + 1] x₀) ≤ r * dist (T^[n + 1] x₀) (T^[n] x₀) ∧
      dist (T^[n + 2] x₀) (T^[n + 1] x₀) ≤ dist (T^[n + 1] x₀) (T^[n] x₀) := by
  obtain ⟨hr0, hr1, hlip⟩ := hT
  have hraw := hlip (T^[n + 1] x₀) (T^[n] x₀)
  rw [← iterate_succ_apply' T (n + 1) x₀, ← iterate_succ_apply' T n x₀,
    dist_comm (T^[n] x₀) (T^[n + 1] x₀), dist_comm (T^[n + 1] x₀) (T^[n + 2] x₀),
    max_comm (dist (T^[n + 2] x₀) (T^[n + 1] x₀)), ← max_assoc, max_self] at hraw
  set d1 := dist (T^[n + 1] x₀) (T^[n] x₀); set d2 := dist (T^[n + 2] x₀) (T^[n + 1] x₀)
  have hd1 : 0 ≤ d1 := dist_nonneg; have hd2 : 0 ≤ d2 := dist_nonneg
  have hstep : d2 ≤ r * d1 := by
    rcases le_total d1 d2 with hle | hge
    · rw [max_eq_right hle] at hraw; nlinarith [mul_nonneg hr0 hd1]
    · rwa [max_eq_left hge] at hraw
  exact ⟨hstep, by nlinarith⟩

/-- Verifies the step-reduction inequality along Picard orbits of an
`IsGopalAssertion42Contraction`. -/
theorem gopPrf2Err_of_isGopalAssertion42 {X : Type*} [PseudoMetricSpace X] {r : ℝ} {T : X → X}
    (hT : IsGopalAssertion42Contraction r T) (ξ₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    let ξ : ℕ → X := fun k ↦ T^[k] ξ₀
    r * max (dist (ξ n) (ξ (n - 1)))
        (max (dist (ξ n) (ξ (n + 1))) (dist (ξ (n - 1)) (ξ n))) ≤
      r * dist (ξ n) (ξ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel]
  have hle := (step_dist_le_of_isGopalAssertion42 hT ξ₀ k).2
  rw [dist_comm (T^[k + 2] ξ₀) (T^[k + 1] ξ₀)] at hle
  exact mul_le_mul_of_nonneg_left (max_le le_rfl (max_le hle (by rw [dist_comm]))) hT.1

/-! ### 6. Subsection 4.6: Gopalakrishnan et al.'s Quasi-Contraction Assertion -/

/-- Ćirić quasi-contraction condition
$d(T\xi, T\zeta) \le r \max\{d(\xi, \zeta), d(\xi, T\xi), d(\zeta, T\zeta),
d(\xi, T\zeta), d(T\xi, \zeta)\}$ with $0 \le r < 1$. -/
def IsGopalAssertion43Contraction {X : Type*} [PseudoMetricSpace X] (r : ℝ) (T : X → X) : Prop :=
  0 ≤ r ∧ r < 1 ∧
    ∀ x y : X, dist (T x) (T y) ≤
      r * max (dist x y)
        (max (max (dist x (T x)) (dist y (T y))) (max (dist x (T y)) (dist (T x) y)))

/-- Definitional expansion of `IsGopalAssertion43Contraction`. -/
lemma isGopalAssertion43Contraction_def {X : Type*} [PseudoMetricSpace X] (r : ℝ) (T : X → X) :
    IsGopalAssertion43Contraction r T = (0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤
      r * max (dist x y) (max (max (dist x (T x)) (dist y (T y)))
        (max (dist x (T y)) (dist (T x) y)))) := by rfl

/-- Logical characterization of `IsGopalAssertion43Contraction`. -/
@[simp, grind =]
lemma isGopalAssertion43Contraction_iff {X : Type*} [PseudoMetricSpace X] {r : ℝ} {T : X → X} :
    IsGopalAssertion43Contraction r T ↔ 0 ≤ r ∧ r < 1 ∧ ∀ x y : X, dist (T x) (T y) ≤
      r * max (dist x y) (max (max (dist x (T x)) (dist y (T y)))
        (max (dist x (T y)) (dist (T x) y))) := by
  rw [isGopalAssertion43Contraction_def]

private lemma gopal43Max_eq_ciricQuasiMax {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (x y : X) :
    max (dist x y) (max (max (dist x (T x)) (dist y (T y))) (max (dist x (T y)) (dist (T x) y))) =
      Metric.ciricQuasiMax T x y := by
  refine le_antisymm (max_le (Metric.dist_le_ciricQuasiMax T x y)
    (max_le (max_le (Metric.dist_self_left_le_ciricQuasiMax T x y)
      (Metric.dist_self_right_le_ciricQuasiMax T x y))
      (max_le (Metric.dist_cross_left_le_ciricQuasiMax T x y)
        (by rw [dist_comm]; exact Metric.dist_cross_right_le_ciricQuasiMax T x y)))) ?_
  rw [Metric.ciricQuasiMax_le_iff]
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_⟩ <;> [skip; skip; skip; rw [dist_comm]] <;>
    simp only [le_max_iff, le_rfl, true_or, or_true]

/-- Equivalence between `IsGopalAssertion43Contraction` and `Metric.IsCiricQuasiContractionWith`.
-/
theorem isGopalAssertion43Contraction_iff_ciric {X : Type*} [PseudoMetricSpace X]
    {r : ℝ} {T : X → X} :
    IsGopalAssertion43Contraction r T ↔ Metric.IsCiricQuasiContractionWith r T := by
  rw [isGopalAssertion43Contraction_iff, Metric.isCiricQuasiContractionWith_iff]
  simp only [gopal43Max_eq_ciricQuasiMax]

/-- Refutes the literal quasi-contraction assertion without completeness via the incomplete
reciprocal-dyadic space on $\mathbb{N} \subset \mathbb{Z}^1$. -/
theorem not_uncorrectedGop3_3 :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier)
      (T : I.carrier → I.carrier) (r : ℝ),
      @IsGopalAssertion43Contraction I.carrier m.toPseudoMetricSpace r T ∧
      ¬ ∃ x : I.carrier, IsFixedPt T x := by
  refine ⟨natGridImage, natHalfMetric, natGridSucc, 1 / 2,
    (@isGopalAssertion43Contraction_iff_ciric _ natHalfMetric.toPseudoMetricSpace _ _).mpr
      (@IsGopalAssertion42Contraction.isCiricQuasiContractionWith _
        natHalfMetric.toPseudoMetricSpace _ _ natGridSucc_isGopal42), ?_⟩
  rintro ⟨x, hx⟩; have h0 := congrArg (fun z : natGridImage.carrier ↦ z.1 0) hx
  simp only [natGridSucc] at h0; omega

/-- Complete Hausdorff DCMS version of the Ćirić quasi-contraction fixed-point theorem. -/
theorem existsUnique_isFixedPt_of_isGopalAssertion43_hausdorff_complete {X : Type*}
    [MetricSpace X] [CompleteSpace X] [Nonempty X] {r : ℝ} {T : X → X}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hH : ∀ ξ ζ : X, Metric.hausdorffDist ({T ξ} : Set X) {T ζ} ≤
      r * max (dist ξ ζ)
        (max (max (dist ξ (T ξ)) (dist ζ (T ζ))) (max (dist ξ (T ζ)) (dist (T ξ) ζ)))) :
    ∃! x : X, IsFixedPt T x := by
  have hT : IsGopalAssertion43Contraction r T :=
    ⟨hr0, hr1, fun ξ ζ ↦ by simpa only [Metric.hausdorffDist_singleton] using hH ξ ζ⟩
  exact (isGopalAssertion43Contraction_iff_ciric.mp hT).existsUnique_fixedPt
    (Metric.isOrbitallyComplete_of_completeSpace T)

/-- On a nonempty complete metric space, every `IsGopalAssertion43Contraction` has a unique
fixed point. -/
theorem existsUnique_isFixedPt_of_isGopalAssertion43_complete {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {r : ℝ} {T : X → X}
    (hT : IsGopalAssertion43Contraction r T) : ∃! x : X, IsFixedPt T x :=
  (isGopalAssertion43Contraction_iff_ciric.mp hT).existsUnique_fixedPt
    (Metric.isOrbitallyComplete_of_completeSpace T)

/-- On a nonempty uniformly discrete digital metric space, every `IsGopalAssertion43Contraction`
has a unique fixed point. -/
theorem existsUnique_isFixedPt_of_isGopalAssertion43 {X : Type*} [MetricSpace X] [Nonempty X]
    (_G : SimpleGraph X) (hud : Metric.IsUniformlyDiscreteSpace X) {r : ℝ} {T : X → X}
    (hT : IsGopalAssertion43Contraction r T) : ∃! x : X, IsFixedPt T x :=
  let _instComp : CompleteSpace X := hud.completeSpace
  existsUnique_isFixedPt_of_isGopalAssertion43_complete hT

/-- Counterexample showing that $r \max\{d(\xi_n, \xi_{n-1}), d(\xi_n, \xi_{n+1}),
d(\xi_{n+1}, \xi_{n-1})\} \le r \max\{d(\xi_n, x_{n-1}), d(\xi_{n+1}, \xi_{n-1})\}$ fails even
along a Picard orbit of a quasi-contraction when $x_{n-1} \ne \xi_{n-1}$. -/
theorem not_gop33Ineq_when_x_ne_xi :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier) (T : I.carrier → I.carrier)
      (r : ℝ) (x : ℕ → I.carrier) (ξ₀ : I.carrier) (n : ℕ),
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      @IsGopalAssertion43Contraction I.carrier m.toPseudoMetricSpace r T ∧
      1 ≤ n ∧ x (n - 1) ≠ T^[n - 1] ξ₀ ∧
      let ξ : ℕ → I.carrier := fun k ↦ T^[k] ξ₀
      r * max (@dist I.carrier m.toDist (ξ n) (x (n - 1)))
          (@dist I.carrier m.toDist (ξ (n + 1)) (ξ (n - 1))) <
        r * max (@dist I.carrier m.toDist (ξ n) (ξ (n - 1)))
          (max (@dist I.carrier m.toDist (ξ n) (ξ (n + 1)))
            (@dist I.carrier m.toDist (ξ (n + 1)) (ξ (n - 1)))) := by
  let T : threePtImage.carrier → threePtImage.carrier :=
    fun z ↦ if z.1 0 = 0 then threePt2 else threePt1
  refine ⟨threePtImage, subsetLpMetricSpace threePtImage.carrier le_rfl, T, 1 / 2,
    fun _ ↦ threePt2, threePt0, 1,
    isUniformlyDiscreteSpace_subsetLpMetricSpace threePtImage.carrier le_rfl, ?_, le_rfl, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun a b ↦ ?_⟩
    simp only [subsetLpMetricSpace_one_dist, T]
    rcases a.2 with ha | ha | ha <;> rcases b.2 with hb | hb | hb <;> simp [ha, hb] <;> norm_num
  · intro h; exact absurd (congrArg (fun z : threePtImage.carrier ↦ z.1 0) h) (by norm_num)
  · simp only [subsetLpMetricSpace_one_dist, iterate_succ_apply', iterate_zero, id_eq, T]; norm_num

/-- Counterexample on $\mathbb{Z}$ showing that $r \max\{d(\xi_n, \xi_{n-1}), d(\xi_n, \xi_{n+1}),
d(\xi_{n+1}, \xi_{n-1})\} \le r \max\{d(\xi_n, \xi_{n-1}), d(\xi_{n+1}, \xi_{n-1})\}$ fails for
arbitrary sequences even when $x = \xi$. -/
theorem not_gop33Ineq_of_eq_arbitrary_seq :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier) (r : ℝ)
      (ξ : ℕ → I.carrier) (n : ℕ),
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      0 < r ∧ r < 1 ∧ 1 ≤ n ∧
      r * max (@dist I.carrier m.toDist (ξ n) (ξ (n - 1)))
          (@dist I.carrier m.toDist (ξ (n + 1)) (ξ (n - 1))) <
        r * max (@dist I.carrier m.toDist (ξ n) (ξ (n - 1)))
          (max (@dist I.carrier m.toDist (ξ n) (ξ (n + 1)))
            (@dist I.carrier m.toDist (ξ (n + 1)) (ξ (n - 1)))) := by
  let ξ : ℕ → intGridImage.carrier :=
    fun k ↦ intGridPt (if k = 0 then 0 else if k = 1 then -1 else 1)
  refine ⟨intGridImage, intGridMetric, 1 / 2, ξ, 1,
    isUniformlyDiscreteSpace_subsetLpMetricSpace intGridImage.carrier le_rfl,
    by norm_num, by norm_num, le_rfl, ?_⟩
  simp only [intGridMetric_dist, ξ]; norm_num

/-- Under `IsGopalAssertion43Contraction r T`, the Picard iterates $\xi_n = T^n x_0$ satisfy
$d(\xi_{n+2}, \xi_{n+1}) \le r \max\{d(\xi_{n+1}, \xi_n), d(\xi_{n+2}, \xi_n)\}$. -/
theorem two_step_dist_le_of_isGopalAssertion43 {X : Type*} [PseudoMetricSpace X] {r : ℝ}
    {T : X → X} (hT : IsGopalAssertion43Contraction r T) (x₀ : X) (n : ℕ) :
    dist (T^[n + 2] x₀) (T^[n + 1] x₀) ≤
      r * max (dist (T^[n + 1] x₀) (T^[n] x₀)) (dist (T^[n + 2] x₀) (T^[n] x₀)) := by
  obtain ⟨hr0, hr1, hlip⟩ := hT
  have hraw := hlip (T^[n + 1] x₀) (T^[n] x₀)
  rw [← iterate_succ_apply' T (n + 1) x₀, ← iterate_succ_apply' T n x₀, dist_self,
    dist_comm (T^[n] x₀) (T^[n + 1] x₀), dist_comm (T^[n + 1] x₀) (T^[n + 2] x₀)] at hraw
  set d1 := dist (T^[n + 1] x₀) (T^[n] x₀); set d2 := dist (T^[n + 2] x₀) (T^[n + 1] x₀)
  set d3 := dist (T^[n + 2] x₀) (T^[n] x₀)
  have hd1 : 0 ≤ d1 := dist_nonneg; have hd2 : 0 ≤ d2 := dist_nonneg
  have hle_max : max d1 (max (max d2 d1) (max 0 d3)) ≤ max d2 (max d1 d3) :=
    max_le (le_max_of_le_right (le_max_left _ _))
      (max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
        (max_le (hd1.trans (le_max_of_le_right (le_max_left d1 d3)))
          (le_max_of_le_right (le_max_right _ _))))
  have hbound : d2 ≤ r * max d2 (max d1 d3) := hraw.trans (mul_le_mul_of_nonneg_left hle_max hr0)
  rcases le_total d2 (max d1 d3) with hle | hge
  · rwa [max_eq_right hle] at hbound
  · rw [max_eq_left hge] at hbound; nlinarith [mul_nonneg hr0 (hd1.trans (le_max_left d1 d3))]

/-- Verifies the two-step max-reduction inequality along Picard orbits of an
`IsGopalAssertion43Contraction` when $x = \xi$. -/
theorem gop33Ineq_of_isGopalAssertion43 {X : Type*} [PseudoMetricSpace X] {r : ℝ} {T : X → X}
    (hT : IsGopalAssertion43Contraction r T) (ξ₀ : X) {n : ℕ} (hn : 1 ≤ n) :
    let ξ : ℕ → X := fun k ↦ T^[k] ξ₀
    r * max (dist (ξ n) (ξ (n - 1)))
        (max (dist (ξ n) (ξ (n + 1))) (dist (ξ (n + 1)) (ξ (n - 1)))) ≤
      r * max (dist (ξ n) (ξ (n - 1))) (dist (ξ (n + 1)) (ξ (n - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp only [Nat.add_sub_cancel]
  have hle : dist (T^[k + 1] ξ₀) (T^[k + 2] ξ₀) ≤
      max (dist (T^[k + 1] ξ₀) (T^[k] ξ₀)) (dist (T^[k + 2] ξ₀) (T^[k] ξ₀)) := by
    rw [dist_comm]; exact (two_step_dist_le_of_isGopalAssertion43 hT ξ₀ k).trans
      (mul_le_of_le_one_left (le_max_of_le_left dist_nonneg) hT.2.1.le)
  exact mul_le_mul_of_nonneg_left (max_le (le_max_left _ _) (max_le hle (le_max_right _ _))) hT.1

private abbrev fourPtImage : SimpleGraph.DigitalImage 1 :=
  SimpleGraph.cuDigitalImage 1 1 Nat.one_pos
    {x : Fin 1 → ℤ | x 0 = 0 ∨ x 0 = 20 ∨ x 0 = 30 ∨ x 0 = 27} ⟨fun _ ↦ 0, Or.inl rfl⟩
private abbrev fourPt0 : fourPtImage.carrier := ⟨fun _ ↦ 0, Or.inl rfl⟩
private abbrev fourPt20 : fourPtImage.carrier := ⟨fun _ ↦ 20, Or.inr (Or.inl rfl)⟩
private abbrev fourPt30 : fourPtImage.carrier := ⟨fun _ ↦ 30, Or.inr (Or.inr (Or.inl rfl))⟩
private abbrev fourPt27 : fourPtImage.carrier := ⟨fun _ ↦ 27, Or.inr (Or.inr (Or.inr rfl))⟩

private def fourPtMap (x : fourPtImage.carrier) : fourPtImage.carrier :=
  if x.1 0 = 0 then fourPt20 else if x.1 0 = 20 then fourPt30 else fourPt27

/-- Counterexample on $\{0, 20, 30, 27\} \subset \mathbb{Z}^1$ showing that neither branch of
$d(\xi_{n+1}, \xi_n) \le r \max\{d(\xi_n, \xi_{n-1}), d(\xi_{n+1}, \xi_{n-1})\}$ holds globally
for all $n \ge 1$. -/
theorem not_gop33_global_case_dichotomy :
    ∃ (I : SimpleGraph.DigitalImage 1) (m : MetricSpace I.carrier)
      (T : I.carrier → I.carrier) (ξ₀ : I.carrier),
      @Metric.IsUniformlyDiscreteSpace I.carrier m.toPseudoMetricSpace ∧
      @IsGopalAssertion43Contraction I.carrier m.toPseudoMetricSpace (2 / 5) T ∧
      ¬ (∀ n : ℕ, 1 ≤ n →
        @dist I.carrier m.toDist (T^[n + 1] ξ₀) (T^[n] ξ₀) ≤
          (2 / 5 : ℝ) * @dist I.carrier m.toDist (T^[n] ξ₀) (T^[n - 1] ξ₀)) ∧
      ¬ (∀ n : ℕ, 1 ≤ n →
        @dist I.carrier m.toDist (T^[n + 1] ξ₀) (T^[n] ξ₀) ≤
          (2 / 5 : ℝ) * @dist I.carrier m.toDist (T^[n + 1] ξ₀) (T^[n - 1] ξ₀)) := by
  refine ⟨fourPtImage, subsetLpMetricSpace fourPtImage.carrier le_rfl, fourPtMap, fourPt0,
    isUniformlyDiscreteSpace_subsetLpMetricSpace fourPtImage.carrier le_rfl, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [subsetLpMetricSpace_one_dist, fourPtMap]
    rcases x.2 with hx | hx | hx | hx <;> rcases y.2 with hy | hy | hy | hy <;>
      simp [hx, hy] <;> norm_num
  · intro h; have h1 := h 1 le_rfl
    simp only [subsetLpMetricSpace_one_dist, Nat.sub_self, iterate_succ_apply',
      iterate_zero, id_eq, fourPtMap] at h1; norm_num at h1
  · intro h; have h2 := h 2 (by omega)
    simp only [subsetLpMetricSpace_one_dist, show (2 : ℕ) - 1 = 1 from rfl,
      iterate_succ_apply', iterate_zero, id_eq, fourPtMap] at h2; norm_num at h2

end Papers.arxiv_2504_04593
