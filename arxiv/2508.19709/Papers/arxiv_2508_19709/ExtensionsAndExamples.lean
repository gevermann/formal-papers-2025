module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, A. González Cortés, E. A. Sánchez
   Pérez, S. Sanjuan, "Metric spaces of walks and Lipschitz duality on graphs", arXiv:2508.19709
   (v1), https://arxiv.org/abs/2508.19709v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.McShaneWhitney
public import Papers.arxiv_2508_19709.Proximities

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# McShane–Whitney Extensions, Average Proximities, and Walk Clustering

This module formalizes the general McShane–Whitney Lipschitz extension sandwich theorems of
Section 1 (lines 228–231, via `PaperLib.Topology.MetricSpace.McShaneWhitney`) and the
exploratory-walk extension and clustering theory of Section 5 (`\label{s5}`, lines 812–948) of
R. Arnau, A. González Cortés, E. A. Sánchez Pérez, and S. Sanjuan,
*Metric spaces of walks and Lipschitz duality on graphs* (`arXiv:2508.19709v1`). The concrete
10-vertex worked example is formalized separately in `TenVertexExample.lean`.

## Main declarations

- **Remark 5.1 (`\label{remal}`, lines 812–841)**: `remark5_1_coeff_formula`,
  `remark5_1_coeff_lower_bound`, `remark5_1_singleton_eq_zero`, `remark5_1_domination`.
- **General McShane–Whitney Extensions & Section 1 Sandwich (lines 228–231)**: `mcShaneExt`,
  `whitneyExt`, `mcShaneWhitneyExt`, `bddAbove_mcShaneExt_range`, `bddBelow_whitneyExt_range`,
  `mcShaneExt_le_whitneyExt`, `mcShaneExt_eq_on`, `whitneyExt_eq_on`, `mcShaneWhitneyExt_eq_on`,
  `mcShaneExt_abs_sub_le`, `whitneyExt_abs_sub_le`, `mcShaneWhitneyExt_abs_sub_le`,
  `mcShaneExt_le_of_lipschitz_of_eqOn`, `le_whitneyExt_of_lipschitz_of_eqOn`,
  `mcShaneWhitneyExt_sandwich`.
- **Graph Specialization (`\label{formula_ext}`, lines 858–866)**: `exploredVertices`,
  `graphMcShaneExt`, `graphWhitneyExt`, `graphMcShaneWhitneyExt`,
  `graphMcShaneWhitneyExt_eq_on`, `graphMcShaneWhitneyExt_abs_sub_le`, `mcShaneWhitneyEval`,
  `norm_mcShaneWhitneyEval_le_one`, `norm_mcShaneWhitneyEval_eq_one`.
- **Step 2 Average Weights, Step 3 Average Proximity $\widehat{P}$ & Lemma 5.2 (lines 868–926)**:
  `avgWeights`, `avgWeights_nonneg`, `avgWeights_le`, `avgProximity`, `avgProximity_nonneg`,
  `avgProximity_self`, `avgProximity_symm`, `summable_avgProximity_term`, `avgProximity_triangle`,
  `avgProximityPseudoMetricSpace`, `avgProximity_lemma5_2`,
  `avgProximity_of_exploredWalks_lemma5_2`.
- **Walk Classification Rule $C_{w_k}$ & Witness (line 946)**: `walkCluster`,
  `self_mem_walkCluster`, `extensionsSection_nonvacuous`.
-/

public section

namespace Papers.arxiv_2508_19709

open Filter Function Metric Set Topology
open scoped NNReal BigOperators MeasureTheory

private theorem summable_ite_tau_mul {τ : WeightSeq} {f : ℕ → ℝ} {C : ℝ}
    (hf0 : ∀ i : ℕ, 0 ≤ f i) (hfC : ∀ i : ℕ, f i ≤ C) (A : Set ℕ) :
    Summable (fun i : ℕ ↦ by classical exact if i ∈ A then τ i * f i else 0) := by
  classical
  have hC : 0 ≤ C := (hf0 0).trans (hfC 0)
  refine Summable.of_nonneg_of_le
    (fun i ↦ by by_cases hi : i ∈ A <;> simp [hi, mul_nonneg, τ.nonneg i, hf0 i])
    (fun i ↦ ?_) (τ.summable.mul_left C)
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (hfC i) (τ.nonneg i)).trans_eq (mul_comm _ _)
  · simp only [hi, ↓reduceIte]; exact mul_nonneg hC (τ.nonneg i)

/-! ### Remark 5.1: Weight Identification and Domination -/

section Remark51

variable {V : Type*} {G : SimpleGraph V} [Fact G.Connected]

/-- **Remark 5.1 (first equation, lines 813–817)**: if $P$ admits the
representation $P(w_1, w_2, A) = \sum_{i \in A} \tau_i s_i |\varphi_0(w_1(i)) - \varphi_0(w_2(i))|$,
then whenever $\varphi_0(w_1(i)) \ne \varphi_0(w_2(i))$,
$s_i = P(w_1, w_2, \{i\}) / (\tau_i |\varphi_0(w_1(i)) - \varphi_0(w_2(i))|)$. -/
theorem remark5_1_coeff_formula {v₀ : V} (τ : WeightSeq) (φ₀ : GraphEval G v₀)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) (w₁ w₂ : GraphWalk G) (s : ℕ → ℝ)
    (hrep : ∀ A : Set ℕ, P w₁ w₂ A = ∑' i : ℕ, by
      classical
      exact if i ∈ A then τ i * s i * |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))| else 0)
    (i : ℕ) (hne : φ₀ (.ofVert (w₁ i)) ≠ φ₀ (.ofVert (w₂ i))) :
    s i = P w₁ w₂ {i} / (τ i * |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))|) := by
  have hsing := hrep {i}
  simp only [Set.mem_singleton_iff, tsum_ite_eq] at hsing
  have hden_ne : τ i * |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))| ≠ 0 :=
    ne_of_gt (mul_pos (τ.pos i) (abs_pos.mpr (sub_ne_zero.mpr hne)))
  rw [hsing, mul_comm (τ i) (s i), mul_assoc, mul_div_cancel_right₀ _ hden_ne]

/-- **Remark 5.1 (lower bound on $s_i$, lines 822–825)**: when $s_i \ge 0$ and
$\varphi_0(w_1(i)) \ne \varphi_0(w_2(i))$,
$s_i \ge P(w_1, w_2, \{i\}) / (\|\varphi_0\| \, \tau_i \, d(w_1(i), w_2(i)))$. -/
theorem remark5_1_coeff_lower_bound {v₀ : V} (τ : WeightSeq) (φ₀ : GraphEval G v₀)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) (w₁ w₂ : GraphWalk G) (s : ℕ → ℝ)
    (hs_nonneg : ∀ j : ℕ, 0 ≤ s j)
    (hrep : ∀ A : Set ℕ, P w₁ w₂ A = ∑' j : ℕ, by
      classical
      exact if j ∈ A then τ j * s j * |φ₀ (.ofVert (w₁ j)) - φ₀ (.ofVert (w₂ j))| else 0)
    (i : ℕ) (hne : φ₀ (.ofVert (w₁ i)) ≠ φ₀ (.ofVert (w₂ i))) :
    P w₁ w₂ {i} / (‖φ₀‖ * τ i * (G.dist (w₁ i) (w₂ i) : ℝ)) ≤ s i := by
  have hsing := hrep {i}; simp only [Set.mem_singleton_iff, tsum_ite_eq] at hsing
  have hlip := eval_apply_abs_sub_le φ₀ (w₁ i) (w₂ i)
  have hmul_pos : 0 < ‖φ₀‖ * (G.dist (w₁ i) (w₂ i) : ℝ) :=
    (abs_pos.mpr (sub_ne_zero.mpr hne)).trans_le hlip
  have hden_pos : 0 < ‖φ₀‖ * τ i * (G.dist (w₁ i) (w₂ i) : ℝ) :=
    mul_pos (mul_pos (pos_of_mul_pos_left hmul_pos (Nat.cast_nonneg _)) (τ.pos i))
      (pos_of_mul_pos_right hmul_pos (norm_nonneg φ₀))
  rw [div_le_iff₀ hden_pos, hsing]
  exact (mul_le_mul_of_nonneg_left hlip
    (mul_nonneg (τ.nonneg i) (hs_nonneg i))).trans_eq (by ring)

/-- **Remark 5.1 (vanishing on equal coordinates, line 830)**:
if $\varphi_0(w_1(i)) = \varphi_0(w_2(i))$, then $P(w_1, w_2, \{i\}) = 0$. -/
theorem remark5_1_singleton_eq_zero {v₀ : V} (τ : WeightSeq) (φ₀ : GraphEval G v₀)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) (w₁ w₂ : GraphWalk G) (s : ℕ → ℝ)
    (hrep : ∀ A : Set ℕ, P w₁ w₂ A = ∑' j : ℕ, by
      classical
      exact if j ∈ A then τ j * s j * |φ₀ (.ofVert (w₁ j)) - φ₀ (.ofVert (w₂ j))| else 0)
    (i : ℕ) (heq : φ₀ (.ofVert (w₁ i)) = φ₀ (.ofVert (w₂ i))) :
    P w₁ w₂ {i} = 0 := by
  classical
  rw [hrep {i}]
  simp [Set.mem_singleton_iff, heq]

/-- **Remark 5.1 (domination by weighted distance, lines 828–838)**: if
$0 \le s_i \le K$ for all $i \in \mathbb{N}$, then:
- $P(w_1, w_2, \{i\}) \le \|\varphi_0\| \cdot s_i \cdot \tau_i \, d(w_1(i), w_2(i))$;
- $P(w_1, w_2, A) \le \|\varphi_0\| \sum_{j \in A} s_j \, \tau_j \, d(w_1(j), w_2(j))$;
- $P(w_1, w_2, A) \le \|\varphi_0\| \cdot K \cdot d_\tau(w_1(A), w_2(A))
  \le \|\varphi_0\| \cdot K \cdot d_\tau(w_1, w_2)$. -/
theorem remark5_1_domination {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (φ₀ : GraphEval G v₀)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) (w₁ w₂ : GraphWalk G)
    (s : ℕ → ℝ) {K : ℝ} (hs_nonneg : ∀ j : ℕ, 0 ≤ s j) (hs_le : ∀ j : ℕ, s j ≤ K)
    (hrep : ∀ A : Set ℕ, P w₁ w₂ A = ∑' j : ℕ, by
      classical
      exact if j ∈ A then τ j * s j * |φ₀ (.ofVert (w₁ j)) - φ₀ (.ofVert (w₂ j))| else 0) :
    (∀ i : ℕ, P w₁ w₂ {i} ≤ ‖φ₀‖ * s i * (τ i * (G.dist (w₁ i) (w₂ i) : ℝ))) ∧
    (∀ A : Set ℕ,
      P w₁ w₂ A ≤ ‖φ₀‖ * ∑' j : ℕ, by
        classical
        exact if j ∈ A then s j * τ j * (G.dist (w₁ j) (w₂ j) : ℝ) else 0) ∧
    (∀ A : Set ℕ,
      P w₁ w₂ A ≤ ‖φ₀‖ * K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) ∧
      P w₁ w₂ A ≤ ‖φ₀‖ * K * walkDist τ w₁ w₂) := by
  classical
  have hK_nonneg : 0 ≤ K := (hs_nonneg 0).trans (hs_le 0)
  have hdist_le : ∀ j : ℕ, (G.dist (w₁ j) (w₂ j) : ℝ) ≤ D := fun j ↦ by
    exact_mod_cast hD (w₁ j) (w₂ j)
  have hsing_bound :
      ∀ i : ℕ, P w₁ w₂ {i} ≤ ‖φ₀‖ * s i * (τ i * (G.dist (w₁ i) (w₂ i) : ℝ)) := fun i ↦ by
    have hsing := hrep {i}; simp only [Set.mem_singleton_iff, tsum_ite_eq] at hsing; rw [hsing]
    exact (mul_le_mul_of_nonneg_left (eval_apply_abs_sub_le φ₀ (w₁ i) (w₂ i))
      (mul_nonneg (τ.nonneg i) (hs_nonneg i))).trans_eq (by ring)
  have hs_inner : ∀ A : Set ℕ, Summable (fun j : ℕ ↦
      if j ∈ A then s j * τ j * (G.dist (w₁ j) (w₂ j) : ℝ) else 0) := fun A ↦ by
    have h := summable_ite_tau_mul (τ := τ)
      (f := fun j ↦ s j * (G.dist (w₁ j) (w₂ j) : ℝ)) (C := K * (D : ℝ))
      (fun j ↦ mul_nonneg (hs_nonneg j) (Nat.cast_nonneg _))
      (fun j ↦ mul_le_mul (hs_le j) (hdist_le j) (Nat.cast_nonneg _) hK_nonneg) A
    convert h using 2 with j; split_ifs <;> ring
  have hmid_bound : ∀ A : Set ℕ, P w₁ w₂ A ≤ ‖φ₀‖ * ∑' j : ℕ,
      if j ∈ A then s j * τ j * (G.dist (w₁ j) (w₂ j) : ℝ) else 0 := fun A ↦ by
    have hs1 : Summable (fun j : ℕ ↦
        if j ∈ A then τ j * s j * |φ₀ (.ofVert (w₁ j)) - φ₀ (.ofVert (w₂ j))| else 0) := by
      have h := summable_ite_tau_mul (τ := τ)
        (f := fun j ↦ s j * |φ₀ (.ofVert (w₁ j)) - φ₀ (.ofVert (w₂ j))|)
        (C := K * (‖φ₀‖ * (D : ℝ))) (fun j ↦ mul_nonneg (hs_nonneg j) (abs_nonneg _))
        (fun j ↦ mul_le_mul (hs_le j) ((eval_apply_abs_sub_le φ₀ (w₁ j) (w₂ j)).trans
          (mul_le_mul_of_nonneg_left (hdist_le j) (norm_nonneg φ₀)))
          (abs_nonneg _) hK_nonneg) A
      convert h using 2 with j; split_ifs <;> ring
    rw [hrep A, ← tsum_mul_left]
    refine hs1.tsum_le_tsum (fun j ↦ ?_) ((hs_inner A).mul_left ‖φ₀‖)
    by_cases hj : j ∈ A
    · simp only [hj, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left (eval_apply_abs_sub_le φ₀ (w₁ j) (w₂ j))
        (mul_nonneg (τ.nonneg j) (hs_nonneg j))).trans_eq (by ring)
    · simp [hj]
  refine ⟨hsing_bound, hmid_bound, fun A ↦ ?_⟩
  have h1 : P w₁ w₂ A ≤
      ‖φ₀‖ * K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
    have hs_dom : Summable (fun j : ℕ ↦
        K * (if j ∈ A then τ j * (G.dist (w₁ j) (w₂ j) : ℝ) else 0)) :=
      (summable_ite_tau_mul (τ := τ) (f := fun j ↦ (G.dist (w₁ j) (w₂ j) : ℝ)) (C := D)
        (fun _ ↦ Nat.cast_nonneg _) hdist_le A).mul_left K
    have htsum_le :
        (∑' j : ℕ, if j ∈ A then s j * τ j * (G.dist (w₁ j) (w₂ j) : ℝ) else 0) ≤
          K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
      rw [seqGraphDist_walkRestrict_eq, ← tsum_mul_left]
      refine (hs_inner A).tsum_le_tsum (fun j ↦ ?_) hs_dom
      by_cases hj : j ∈ A
      · simp only [hj, ↓reduceIte]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hs_le j) (τ.nonneg j))
          (Nat.cast_nonneg _)).trans_eq (by ring)
      · simp [hj]
    exact (hmid_bound A).trans ((mul_le_mul_of_nonneg_left htsum_le
      (norm_nonneg φ₀)).trans_eq (by ring))
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left
    (seqGraphDist_walkRestrict_le_walkDist τ hD v₀ w₁ w₂ A)
    (mul_nonneg (norm_nonneg φ₀) hK_nonneg))⟩

end Remark51

/-! ### McShane–Whitney Extensions on `PseudoMetricSpace M` (Section 1) -/

section PseudoMetricMcShaneWhitney

/-- McShane lower $K$-Lipschitz extension
$F^M(x) = \sup_{u \in S} (\varphi_0(u) - K \, d(x, u))$ (Section 1, line 229). -/
noncomputable abbrev mcShaneExt {M : Type*} [PseudoMetricSpace M]
    (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) : ℝ :=
  Metric.mcShaneExt S φ₀ K x

theorem mcShaneExt_def {M : Type*} [PseudoMetricSpace M]
    (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) :
    mcShaneExt S φ₀ K x = ⨆ u : S, (φ₀ u - K * dist x u.1) :=
  Metric.mcShaneExt_def S φ₀ K x

/-- Whitney upper $K$-Lipschitz extension
$F^W(x) = \inf_{u \in S} (\varphi_0(u) + K \, d(x, u))$ (Section 1, line 229). -/
noncomputable abbrev whitneyExt {M : Type*} [PseudoMetricSpace M]
    (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) : ℝ :=
  Metric.whitneyExt S φ₀ K x

theorem whitneyExt_def {M : Type*} [PseudoMetricSpace M]
    (S : Set M) (φ₀ : S → ℝ) (K : ℝ) (x : M) :
    whitneyExt S φ₀ K x = ⨅ u : S, (φ₀ u + K * dist x u.1) :=
  Metric.whitneyExt_def S φ₀ K x

/-- Convex combination $F_\alpha(x) = (1 - \alpha) F^M(x) + \alpha F^W(x)$ of the McShane and
Whitney extensions (Section 1, line 230). -/
noncomputable abbrev mcShaneWhitneyExt {M : Type*} [PseudoMetricSpace M]
    (S : Set M) (φ₀ : S → ℝ) (K α : ℝ) (x : M) : ℝ :=
  Metric.mcShaneWhitneyExt S φ₀ K α x

variable {M : Type*} [PseudoMetricSpace M]

theorem mcShaneWhitneyExt_def (S : Set M) (φ₀ : S → ℝ) (K α : ℝ) (x : M) :
    mcShaneWhitneyExt S φ₀ K α x =
      (1 - α) * mcShaneExt S φ₀ K x + α * whitneyExt S φ₀ K x :=
  Metric.mcShaneWhitneyExt_def S φ₀ K α x

theorem bddAbove_mcShaneExt_range {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x : M) :
    BddAbove (Set.range fun u : S ↦ φ₀ u - K * dist x u.1) :=
  Metric.bddAbove_mcShaneExt_range hK hlip hS x

theorem bddBelow_whitneyExt_range {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x : M) :
    BddBelow (Set.range fun u : S ↦ φ₀ u + K * dist x u.1) :=
  Metric.bddBelow_whitneyExt_range hK hlip hS x

theorem mcShaneExt_le_whitneyExt {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x : M) :
    mcShaneExt S φ₀ K x ≤ whitneyExt S φ₀ K x :=
  Metric.mcShaneExt_le_whitneyExt hK hlip hS x

theorem mcShaneExt_eq_on {S : Set M} {φ₀ : S → ℝ} {K : ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (u : S) :
    mcShaneExt S φ₀ K u.1 = φ₀ u :=
  Metric.mcShaneExt_eq_on hlip u

theorem whitneyExt_eq_on {S : Set M} {φ₀ : S → ℝ} {K : ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (u : S) :
    whitneyExt S φ₀ K u.1 = φ₀ u :=
  Metric.whitneyExt_eq_on hlip u

theorem mcShaneWhitneyExt_eq_on {S : Set M} {φ₀ : S → ℝ} {K : ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (α : ℝ) (u : S) :
    mcShaneWhitneyExt S φ₀ K α u.1 = φ₀ u :=
  Metric.mcShaneWhitneyExt_eq_on hlip α u

theorem mcShaneExt_abs_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x y : M) :
    |mcShaneExt S φ₀ K x - mcShaneExt S φ₀ K y| ≤ K * dist x y :=
  Metric.mcShaneExt_abs_sub_le hK hlip hS x y

theorem whitneyExt_abs_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty) (x y : M) :
    |whitneyExt S φ₀ K x - whitneyExt S φ₀ K y| ≤ K * dist x y :=
  Metric.whitneyExt_abs_sub_le hK hlip hS x y

theorem mcShaneWhitneyExt_abs_sub_le {S : Set M} {φ₀ : S → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ K * dist u.1 w.1) (hS : S.Nonempty)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : M) :
    |mcShaneWhitneyExt S φ₀ K α x - mcShaneWhitneyExt S φ₀ K α y| ≤ K * dist x y :=
  Metric.mcShaneWhitneyExt_abs_sub_le hK hlip hS hα0 hα1 x y

/-- **Section 1 Sandwich Theorem (lower bound, line 230)**: any $K$-Lipschitz extension $F$ of
$\varphi_0$ satisfies $F^M(x) \le F(x)$ for all $x \in M$. -/
theorem mcShaneExt_le_of_lipschitz_of_eqOn {S : Set M} {φ₀ : S → ℝ} {K : ℝ} {F : M → ℝ}
    (hF_eq : ∀ u : S, F u.1 = φ₀ u) (hF_lip : ∀ x y : M, |F x - F y| ≤ K * dist x y)
    (hS : S.Nonempty) (x : M) : mcShaneExt S φ₀ K x ≤ F x :=
  Metric.mcShaneExt_le_of_lipschitz_of_eqOn hF_eq hF_lip hS x

/-- **Section 1 Sandwich Theorem (upper bound, line 230)**: any $K$-Lipschitz extension $F$ of
$\varphi_0$ satisfies $F(x) \le F^W(x)$ for all $x \in M$. -/
theorem le_whitneyExt_of_lipschitz_of_eqOn {S : Set M} {φ₀ : S → ℝ} {K : ℝ} {F : M → ℝ}
    (hF_eq : ∀ u : S, F u.1 = φ₀ u) (hF_lip : ∀ x y : M, |F x - F y| ≤ K * dist x y)
    (hS : S.Nonempty) (x : M) : F x ≤ whitneyExt S φ₀ K x :=
  Metric.le_whitneyExt_of_lipschitz_of_eqOn hF_eq hF_lip hS x

/-- **Section 1 Sandwich Theorem (line 230)**: every $K$-Lipschitz extension $F$ of $\varphi_0$
is sandwiched between the McShane and Whitney extensions: $F^M(x) \le F(x) \le F^W(x)$. -/
theorem mcShaneWhitneyExt_sandwich {S : Set M} {φ₀ : S → ℝ} {K : ℝ} {F : M → ℝ}
    (hF_eq : ∀ u : S, F u.1 = φ₀ u) (hF_lip : ∀ x y : M, |F x - F y| ≤ K * dist x y)
    (hS : S.Nonempty) (x : M) :
    mcShaneExt S φ₀ K x ≤ F x ∧ F x ≤ whitneyExt S φ₀ K x :=
  Metric.mcShaneWhitneyExt_sandwich hF_eq hF_lip hS x

end PseudoMetricMcShaneWhitney

/-! ### Graph McShane–Whitney Extensions -/

section GraphMcShaneWhitney

variable {V : Type*}

/-- The set of vertices visited by a collection `W₀ : Set (GraphWalk G)` of exploratory walks
(Section 5, lines 863–864). -/
@[expose]
def exploredVertices {G : SimpleGraph V} (W₀ : Set (GraphWalk G)) : Set V :=
  { v : V | ∃ (w₀ : GraphWalk G) (i : ℕ), w₀ ∈ W₀ ∧ w₀ i = v }

theorem exploredVertices_def {G : SimpleGraph V} (W₀ : Set (GraphWalk G)) :
    exploredVertices W₀ = { v : V | ∃ (w₀ : GraphWalk G) (i : ℕ), w₀ ∈ W₀ ∧ w₀ i = v } := rfl

@[simp]
theorem mem_exploredVertices_iff {G : SimpleGraph V} (W₀ : Set (GraphWalk G)) (v : V) :
    v ∈ exploredVertices W₀ ↔ ∃ (w₀ : GraphWalk G) (i : ℕ), w₀ ∈ W₀ ∧ w₀ i = v := Iff.rfl

/-- Graph McShane lower $1$-Lipschitz extension
$f^M(v) = \sup_{u \in S} (\varphi_0(u) - d(v, u))$ (Equation `\label{formula_ext}`, line 863). -/
noncomputable def graphMcShaneExt (G : SimpleGraph V) (S : Set V) (φ₀ : S → ℝ) (v : V) : ℝ :=
  ⨆ u : S, (φ₀ u - (G.dist v u.1 : ℝ))

@[simp]
theorem graphMcShaneExt_eq_iSup (G : SimpleGraph V) (S : Set V) (φ₀ : S → ℝ) (v : V) :
    graphMcShaneExt G S φ₀ v = ⨆ u : S, (φ₀ u - (G.dist v u.1 : ℝ)) := by
  unfold graphMcShaneExt; rfl

/-- Graph Whitney upper $1$-Lipschitz extension
$f^W(v) = \inf_{u \in S} (\varphi_0(u) + d(v, u))$ (Equation `\label{formula_ext}`, line 864). -/
noncomputable def graphWhitneyExt (G : SimpleGraph V) (S : Set V) (φ₀ : S → ℝ) (v : V) : ℝ :=
  ⨅ u : S, (φ₀ u + (G.dist v u.1 : ℝ))

@[simp]
theorem graphWhitneyExt_eq_iInf (G : SimpleGraph V) (S : Set V) (φ₀ : S → ℝ) (v : V) :
    graphWhitneyExt G S φ₀ v = ⨅ u : S, (φ₀ u + (G.dist v u.1 : ℝ)) := by
  unfold graphWhitneyExt; rfl

/-- Convex combination of the graph McShane and Whitney extensions
$\widehat{\varphi}(v) = \alpha f^M(v) + (1 - \alpha) f^W(v)$
(Equation `\label{formula_ext}`, line 859). -/
noncomputable def graphMcShaneWhitneyExt (G : SimpleGraph V) (S : Set V) (φ₀ : S → ℝ)
    (α : ℝ) (v : V) : ℝ :=
  α * graphMcShaneExt G S φ₀ v + (1 - α) * graphWhitneyExt G S φ₀ v

theorem graphMcShaneWhitneyExt_def (G : SimpleGraph V) (S : Set V) (φ₀ : S → ℝ)
    (α : ℝ) (v : V) :
    graphMcShaneWhitneyExt G S φ₀ α v =
      α * graphMcShaneExt G S φ₀ v + (1 - α) * graphWhitneyExt G S φ₀ v := by
  unfold graphMcShaneWhitneyExt; rfl

variable {G : SimpleGraph V} [Fact G.Connected]

private def subtypeWithGraphDistEquiv (S : Set V) :
    S ≃ (SimpleGraph.WithGraphDist.toVert ⁻¹' S : Set G.WithGraphDist) where
  toFun u := ⟨.ofVert u.1, u.2⟩
  invFun x := ⟨x.1.toVert, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem graphMcShaneExt_eq_mcShaneExt (S : Set V) (φ₀ : S → ℝ) (v : V) :
    graphMcShaneExt G S φ₀ v =
      mcShaneExt (M := G.WithGraphDist) (SimpleGraph.WithGraphDist.toVert ⁻¹' S)
        (fun x ↦ φ₀ ⟨x.1.toVert, x.2⟩) 1 (.ofVert v) := by
  rw [graphMcShaneExt_eq_iSup, mcShaneExt_def]
  refine (subtypeWithGraphDistEquiv (G := G) S).iSup_congr fun u ↦ ?_
  simp [subtypeWithGraphDistEquiv, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]

theorem graphWhitneyExt_eq_whitneyExt (S : Set V) (φ₀ : S → ℝ) (v : V) :
    graphWhitneyExt G S φ₀ v =
      whitneyExt (M := G.WithGraphDist) (SimpleGraph.WithGraphDist.toVert ⁻¹' S)
        (fun x ↦ φ₀ ⟨x.1.toVert, x.2⟩) 1 (.ofVert v) := by
  rw [graphWhitneyExt_eq_iInf, whitneyExt_def]
  refine (subtypeWithGraphDistEquiv (G := G) S).iInf_congr fun u ↦ ?_
  simp [subtypeWithGraphDistEquiv, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]

theorem graphMcShaneWhitneyExt_eq_mcShaneWhitneyExt (S : Set V) (φ₀ : S → ℝ) (α : ℝ) (v : V) :
    graphMcShaneWhitneyExt G S φ₀ α v =
      mcShaneWhitneyExt (M := G.WithGraphDist) (SimpleGraph.WithGraphDist.toVert ⁻¹' S)
        (fun x ↦ φ₀ ⟨x.1.toVert, x.2⟩) 1 (1 - α) (.ofVert v) := by
  rw [graphMcShaneWhitneyExt_def, mcShaneWhitneyExt_def, graphMcShaneExt_eq_mcShaneExt,
    graphWhitneyExt_eq_whitneyExt]; ring

private theorem lift_lipschitz_to_withGraphDist {S : Set V} {φ₀ : S → ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ)) :
    ∀ x y : (SimpleGraph.WithGraphDist.toVert ⁻¹' S : Set G.WithGraphDist),
      |φ₀ ⟨x.1.toVert, x.2⟩ - φ₀ ⟨y.1.toVert, y.2⟩| ≤ 1 * dist x.1 y.1 := fun x y ↦ by
  rw [one_mul, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
  exact hlip ⟨x.1.toVert, x.2⟩ ⟨y.1.toVert, y.2⟩

theorem graphMcShaneWhitneyExt_eq_on {S : Set V} {φ₀ : S → ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ)) (α : ℝ) (u : S) :
    graphMcShaneWhitneyExt G S φ₀ α u.1 = φ₀ u := by
  rw [graphMcShaneWhitneyExt_eq_mcShaneWhitneyExt]
  exact mcShaneWhitneyExt_eq_on (M := G.WithGraphDist)
    (lift_lipschitz_to_withGraphDist hlip) (1 - α) ⟨.ofVert u.1, u.2⟩

/-- **Equation (`\label{formula_ext}`, lines 858–866)**: for every $\alpha \in [0, 1]$, the
convex combination $\widehat{\varphi} = \alpha f^M + (1 - \alpha) f^W$ is $1$-Lipschitz on $V$. -/
theorem graphMcShaneWhitneyExt_abs_sub_le {S : Set V} {φ₀ : S → ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ)) (hS : S.Nonempty)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x y : V) :
    |graphMcShaneWhitneyExt G S φ₀ α x - graphMcShaneWhitneyExt G S φ₀ α y| ≤
      (G.dist x y : ℝ) := by
  rw [graphMcShaneWhitneyExt_eq_mcShaneWhitneyExt, graphMcShaneWhitneyExt_eq_mcShaneWhitneyExt]
  obtain ⟨u₀, hu₀⟩ := hS
  have h := mcShaneWhitneyExt_abs_sub_le (M := G.WithGraphDist) zero_le_one
    (lift_lipschitz_to_withGraphDist hlip) ⟨.ofVert u₀, hu₀⟩
    (sub_nonneg.mpr hα1) (sub_le_self 1 hα0) (.ofVert x) (.ofVert y)
  simpa [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] using h

/-- Package the McShane–Whitney convex combination $\widehat{\varphi}$ as an element of $E(G)$
with $\|\widehat{\varphi}\| \le 1$, extending $\varphi_0$ whenever $v_0 \in S$ and
$\varphi_0(v_0) = 0$. -/
@[expose]
noncomputable def mcShaneWhitneyEval {v₀ : V} {S : Set V}
    (hv₀ : v₀ ∈ S) {φ₀ : S → ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ))
    (hbase : φ₀ ⟨v₀, hv₀⟩ = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    GraphEval G v₀ :=
  LipZeroMap.mkOfIsLipschitz
    (fun x : G.WithGraphDist ↦ graphMcShaneWhitneyExt G S φ₀ α x.toVert)
    (Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by
      rw [Real.dist_eq, one_mul, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
      exact graphMcShaneWhitneyExt_abs_sub_le hlip ⟨v₀, hv₀⟩ hα0 hα1 x.toVert y.toVert⟩)
    (by simp [graphMcShaneWhitneyExt_eq_on hlip α ⟨v₀, hv₀⟩, hbase])

@[simp]
theorem mcShaneWhitneyEval_apply {v₀ : V} {S : Set V}
    (hv₀ : v₀ ∈ S) {φ₀ : S → ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ))
    (hbase : φ₀ ⟨v₀, hv₀⟩ = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x : G.WithGraphDist) :
    mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1 x =
      graphMcShaneWhitneyExt G S φ₀ α x.toVert := rfl

theorem norm_mcShaneWhitneyEval_le_one {v₀ : V} {S : Set V}
    (hv₀ : v₀ ∈ S) {φ₀ : S → ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ))
    (hbase : φ₀ ⟨v₀, hv₀⟩ = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ‖mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1‖ ≤ 1 := by
  refine (LipZeroMap.norm_le_iff zero_le_one).mpr fun x y ↦ ?_
  rw [Real.norm_eq_abs, one_mul, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
    mcShaneWhitneyEval_apply, mcShaneWhitneyEval_apply]
  exact graphMcShaneWhitneyExt_abs_sub_le hlip ⟨v₀, hv₀⟩ hα0 hα1 x.toVert y.toVert

theorem norm_mcShaneWhitneyEval_eq_one {v₀ : V} {S : Set V}
    (hv₀ : v₀ ∈ S) {φ₀ : S → ℝ}
    (hlip : ∀ u w : S, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ))
    (hbase : φ₀ ⟨v₀, hv₀⟩ = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (u w : S) (hne : u.1 ≠ w.1) (hattain : |φ₀ u - φ₀ w| = (G.dist u.1 w.1 : ℝ)) :
    ‖mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1‖ = 1 := by
  refine le_antisymm (norm_mcShaneWhitneyEval_le_one hv₀ hlip hbase hα0 hα1) ?_
  have hd_pos : (0 : ℝ) < (G.dist u.1 w.1 : ℝ) := by
    exact_mod_cast Fact.out (p := G.Connected).pos_dist_of_ne hne
  have h1 := eval_apply_abs_sub_le (mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1) u.1 w.1
  simp only [mcShaneWhitneyEval_apply, graphMcShaneWhitneyExt_eq_on hlip α u,
    graphMcShaneWhitneyExt_eq_on hlip α w, hattain] at h1
  nlinarith

end GraphMcShaneWhitney

/-! ### Step 2 Average Weights and Step 3 Average Proximity $\widehat{P}$ (Lemma 5.2) -/

section AverageProximity

variable {V : Type*} {G : SimpleGraph V}

/-- **Step 2 Average Weights (Section 5, line 868)**: arithmetic mean
$s_i = \mathrm{Avg}\bigl((s_i^{w_1, w_2})_i : w_1, w_2 \in W_0,\, w_1 \ne w_2\bigr)$
over all ordered pairs of distinct walks in a finite exploratory set `W₀`. -/
noncomputable def avgWeights (W₀ : Finset (GraphWalk G))
    (s : GraphWalk G → GraphWalk G → ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ p ∈ W₀.offDiag, s p.1 p.2 i) / (W₀.offDiag.card : ℝ)

theorem avgWeights_def (W₀ : Finset (GraphWalk G))
    (s : GraphWalk G → GraphWalk G → ℕ → ℝ) (i : ℕ) :
    avgWeights W₀ s i = (∑ p ∈ W₀.offDiag, s p.1 p.2 i) / (W₀.offDiag.card : ℝ) := by
  unfold avgWeights; rfl

theorem avgWeights_nonneg (W₀ : Finset (GraphWalk G))
    {s : GraphWalk G → GraphWalk G → ℕ → ℝ}
    (hs : ∀ w₁ ∈ W₀, ∀ w₂ ∈ W₀, w₁ ≠ w₂ → ∀ i : ℕ, 0 ≤ s w₁ w₂ i) (i : ℕ) :
    0 ≤ avgWeights W₀ s i := by
  rw [avgWeights_def]
  refine div_nonneg (Finset.sum_nonneg fun p hp ↦ ?_) (Nat.cast_nonneg _)
  rw [Finset.mem_offDiag] at hp; exact hs p.1 hp.1 p.2 hp.2.1 hp.2.2 i

theorem avgWeights_le (W₀ : Finset (GraphWalk G))
    {s : GraphWalk G → GraphWalk G → ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ w₁ ∈ W₀, ∀ w₂ ∈ W₀, w₁ ≠ w₂ → ∀ i : ℕ, s w₁ w₂ i ≤ K) (i : ℕ) :
    avgWeights W₀ s i ≤ K := by
  rw [avgWeights_def]
  rcases Nat.eq_zero_or_pos W₀.offDiag.card with h0 | hpos
  · simp [h0, hK]
  · have hcard : (0 : ℝ) < (W₀.offDiag.card : ℝ) := Nat.cast_pos.mpr hpos
    rw [div_le_iff₀ hcard]
    calc (∑ p ∈ W₀.offDiag, s p.1 p.2 i)
      _ ≤ ∑ _ ∈ W₀.offDiag, K := Finset.sum_le_sum fun p hp ↦ by
        rw [Finset.mem_offDiag] at hp; exact hs p.1 hp.1 p.2 hp.2.1 hp.2.2 i
      _ = K * (W₀.offDiag.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

variable [Fact G.Connected]

/-- **Average proximity $\widehat{P}$ (Section 5, Step 3, line 873)**:
$\widehat{P}(w_1, w_2, A) =
  \sum_{i \in A} \tau_i s_i |\widehat{\varphi}(w_1(i)) - \widehat{\varphi}(w_2(i))|$. -/
noncomputable def avgProximity {v₀ : V} (τ : WeightSeq) (s : ℕ → ℝ)
    (φhat : GraphEval G v₀) (w₁ w₂ : GraphWalk G) (A : Set ℕ) : ℝ :=
  ∑' i : ℕ, by
    classical
    exact if i ∈ A then τ i * s i * |φhat (.ofVert (w₁ i)) - φhat (.ofVert (w₂ i))| else 0

theorem avgProximity_def {v₀ : V} (τ : WeightSeq) (s : ℕ → ℝ)
    (φhat : GraphEval G v₀) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    avgProximity τ s φhat w₁ w₂ A = ∑' i : ℕ, by
      classical
      exact if i ∈ A then τ i * s i * |φhat (.ofVert (w₁ i)) - φhat (.ofVert (w₂ i))| else 0 := by
  unfold avgProximity; rfl

theorem avgProximity_nonneg {v₀ : V} (τ : WeightSeq) {s : ℕ → ℝ} (hs : ∀ i : ℕ, 0 ≤ s i)
    (φhat : GraphEval G v₀) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    0 ≤ avgProximity τ s φhat w₁ w₂ A := by
  classical
  rw [avgProximity_def]
  exact tsum_nonneg fun i ↦ by
    by_cases hi : i ∈ A <;> simp [hi, mul_nonneg, τ.nonneg i, hs i, abs_nonneg]

@[simp]
theorem avgProximity_self {v₀ : V} (τ : WeightSeq) (s : ℕ → ℝ)
    (φhat : GraphEval G v₀) (w : GraphWalk G) (A : Set ℕ) :
    avgProximity τ s φhat w w A = 0 := by
  classical
  simp [avgProximity_def]

theorem avgProximity_symm {v₀ : V} (τ : WeightSeq) (s : ℕ → ℝ)
    (φhat : GraphEval G v₀) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    avgProximity τ s φhat w₁ w₂ A = avgProximity τ s φhat w₂ w₁ A := by
  classical
  rw [avgProximity_def, avgProximity_def]
  congr 1 with i
  by_cases hi : i ∈ A <;> simp [hi, abs_sub_comm]

theorem summable_avgProximity_term {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {s : ℕ → ℝ} {K : ℝ}
    (hs_nonneg : ∀ i : ℕ, 0 ≤ s i) (hs_le : ∀ i : ℕ, s i ≤ K)
    (φhat : GraphEval G v₀) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    Summable ((fun i : ℕ ↦ by
      classical
      exact if i ∈ A then τ i * s i * |φhat (.ofVert (w₁ i)) - φhat (.ofVert (w₂ i))| else 0) :
        ℕ → ℝ) := by
  classical
  have hK_nonneg : 0 ≤ K := (hs_nonneg 0).trans (hs_le 0)
  have hdist_le : ∀ i : ℕ, (G.dist (w₁ i) (w₂ i) : ℝ) ≤ D := fun i ↦ by
    exact_mod_cast hD (w₁ i) (w₂ i)
  have h := summable_ite_tau_mul (τ := τ)
    (f := fun i ↦ s i * |φhat (.ofVert (w₁ i)) - φhat (.ofVert (w₂ i))|)
    (C := K * (‖φhat‖ * (D : ℝ))) (fun i ↦ mul_nonneg (hs_nonneg i) (abs_nonneg _))
    (fun i ↦ mul_le_mul (hs_le i) ((eval_apply_abs_sub_le φhat (w₁ i) (w₂ i)).trans
      (mul_le_mul_of_nonneg_left (hdist_le i) (norm_nonneg φhat)))
      (abs_nonneg _) hK_nonneg) A
  convert h using 2 with i; split_ifs <;> ring

theorem avgProximity_triangle {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {s : ℕ → ℝ} {K : ℝ}
    (hs_nonneg : ∀ i : ℕ, 0 ≤ s i) (hs_le : ∀ i : ℕ, s i ≤ K)
    (φhat : GraphEval G v₀) (A : Set ℕ) (w₁ w₂ w₃ : GraphWalk G) :
    avgProximity τ s φhat w₁ w₃ A ≤
      avgProximity τ s φhat w₁ w₂ A + avgProximity τ s φhat w₂ w₃ A := by
  classical
  rw [avgProximity_def, avgProximity_def, avgProximity_def,
    ← (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₁ w₂ A).tsum_add
      (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₂ w₃ A)]
  refine (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₁ w₃ A).tsum_le_tsum
    (fun i ↦ ?_) ((summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₁ w₂ A).add
      (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₂ w₃ A))
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _)
      (mul_nonneg (τ.nonneg i) (hs_nonneg i))).trans_eq (by ring)
  · simp [hi]

/-- Pseudometric space structure on `GraphWalk G` induced by `avgProximity τ s φhat · · A`
for every index subset `A : Set ℕ` when `0 ≤ s i ≤ K` (Lemma 5.2, part (iii)). -/
@[instance_reducible]
noncomputable def avgProximityPseudoMetricSpace {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {s : ℕ → ℝ} {K : ℝ}
    (hs_nonneg : ∀ i : ℕ, 0 ≤ s i) (hs_le : ∀ i : ℕ, s i ≤ K)
    (φhat : GraphEval G v₀) (A : Set ℕ) : PseudoMetricSpace (GraphWalk G) where
  dist w₁ w₂ := avgProximity τ s φhat w₁ w₂ A
  dist_self w := avgProximity_self τ s φhat w A
  dist_comm w₁ w₂ := avgProximity_symm τ s φhat w₁ w₂ A
  dist_triangle w₁ w₂ w₃ := avgProximity_triangle τ hD hs_nonneg hs_le φhat A w₁ w₂ w₃
  edist_dist w₁ w₂ := by
    rw [ENNReal.ofReal_eq_coe_nnreal (avgProximity_nonneg τ hs_nonneg φhat w₁ w₂ A)]

@[simp]
theorem avgProximityPseudoMetricSpace_dist {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {s : ℕ → ℝ} {K : ℝ}
    (hs_nonneg : ∀ i : ℕ, 0 ≤ s i) (hs_le : ∀ i : ℕ, s i ≤ K)
    (φhat : GraphEval G v₀) (A : Set ℕ) (w₁ w₂ : GraphWalk G) :
    @Dist.dist (GraphWalk G)
      (avgProximityPseudoMetricSpace τ hD hs_nonneg hs_le φhat A).toDist w₁ w₂ =
      avgProximity τ s φhat w₁ w₂ A := by unfold avgProximityPseudoMetricSpace; rfl

/-- **Lemma 5.2 (lines 881–926)**: when $0 \le s_i \le K$ ($K > 0$) and
$\|\widehat{\varphi}\| \le 1$, the average proximity $\widehat{P}$ satisfies:
- (i) $\widehat{P}$ is a proximity on $\Sigma = \mathcal{P}(\mathbb{N})$ that is finitely and
  countably additive and $1$-concave with constant $K$;
- (ii) $\widehat{P}(w_1, w_2, A) \le K \, d_\tau(w_1(A), w_2(A)) \le K \, d_\tau(w_1, w_2)$;
- (iii) for every $A \subseteq \mathbb{N}$, $\widehat{P}(\cdot, \cdot, A)$ coincides with the
  distance of `avgProximityPseudoMetricSpace` and is a pseudometric on $W(G)$. -/
theorem avgProximity_lemma5_2 {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {s : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hs_nonneg : ∀ i : ℕ, 0 ≤ s i) (hs_le : ∀ i : ℕ, s i ≤ K)
    (φhat : GraphEval G v₀) (hφ_norm : ‖φhat‖ ≤ 1) :
    (IsProximity τ hD v₀ ⊤ (avgProximity τ s φhat) ∧
     IsAdditiveProximity ⊤ (avgProximity τ s φhat) ∧
     (∀ (w₁ w₂ : GraphWalk G) (A : ℕ → Set ℕ), Pairwise (Disjoint on A) →
       avgProximity τ s φhat w₁ w₂ (⋃ n : ℕ, A n) =
         ∑' n : ℕ, avgProximity τ s φhat w₁ w₂ (A n)) ∧
     IsOneConcaveProximity τ v₀ ⊤ (avgProximity τ s φhat) K) ∧
    (∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ),
      avgProximity τ s φhat w₁ w₂ A ≤
        K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) ∧
      avgProximity τ s φhat w₁ w₂ A ≤ K * walkDist τ w₁ w₂) ∧
    (∀ (A : Set ℕ) (w₁ w₂ w₃ : GraphWalk G),
      @Dist.dist (GraphWalk G)
        (avgProximityPseudoMetricSpace τ hD hs_nonneg hs_le φhat A).toDist w₁ w₂ =
        avgProximity τ s φhat w₁ w₂ A ∧
      0 ≤ avgProximity τ s φhat w₁ w₂ A ∧
      avgProximity τ s φhat w₁ w₁ A = 0 ∧
      avgProximity τ s φhat w₁ w₂ A = avgProximity τ s φhat w₂ w₁ A ∧
      avgProximity τ s φhat w₁ w₃ A ≤
        avgProximity τ s φhat w₁ w₂ A + avgProximity τ s φhat w₂ w₃ A) := by
  classical
  have hadd : IsAdditiveProximity ⊤ (avgProximity τ s φhat) := by
    intro w₁ w₂ A B _ _ hdisj
    rw [avgProximity_def, avgProximity_def, avgProximity_def,
      ← (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₁ w₂ A).tsum_add
        (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₁ w₂ B)]
    congr 1 with i
    by_cases hiA : i ∈ A
    · simp [hiA, Set.disjoint_left.mp hdisj hiA]
    · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
  have hdom_K : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ),
      avgProximity τ s φhat w₁ w₂ A ≤ K * totalVarEvalProximity τ φhat w₁ w₂ A := fun w₁ w₂ A ↦ by
    rw [avgProximity_def, totalVarEvalProximity_def, ← tsum_mul_left]
    refine (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₁ w₂ A).tsum_le_tsum
      (fun i ↦ ?_) ((summable_totalVarEvalProximity_term τ hD φhat w₁ w₂ A).mul_left K)
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs_le i) (τ.nonneg i)) (abs_nonneg _)).trans_eq (by ring)
    · simp [hi]
  have hpart_ii : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ),
      avgProximity τ s φhat w₁ w₂ A ≤
        K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) ∧
      avgProximity τ s φhat w₁ w₂ A ≤ K * walkDist τ w₁ w₂ := fun w₁ w₂ A ↦ by
    have h1 : avgProximity τ s φhat w₁ w₂ A ≤
        K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
      calc avgProximity τ s φhat w₁ w₂ A
        _ ≤ K * totalVarEvalProximity τ φhat w₁ w₂ A := hdom_K w₁ w₂ A
        _ ≤ K * (‖φhat‖ * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)) :=
          mul_le_mul_of_nonneg_left
            (totalVarEvalProximity_le_norm_mul_seqGraphDist τ hD φhat w₁ w₂ A) hK.le
        _ ≤ K * (1 * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hφ_norm (seqGraphDist_nonneg τ _ _)) hK.le
        _ = K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by ring
    exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left
      (seqGraphDist_walkRestrict_le_walkDist τ hD v₀ w₁ w₂ A) hK.le)⟩
  have hpart_iii : ∀ (A : Set ℕ) (w₁ w₂ w₃ : GraphWalk G),
      @Dist.dist (GraphWalk G)
        (avgProximityPseudoMetricSpace τ hD hs_nonneg hs_le φhat A).toDist w₁ w₂ =
        avgProximity τ s φhat w₁ w₂ A ∧
      0 ≤ avgProximity τ s φhat w₁ w₂ A ∧ avgProximity τ s φhat w₁ w₁ A = 0 ∧
      avgProximity τ s φhat w₁ w₂ A = avgProximity τ s φhat w₂ w₁ A ∧
      avgProximity τ s φhat w₁ w₃ A ≤
        avgProximity τ s φhat w₁ w₂ A + avgProximity τ s φhat w₂ w₃ A :=
    fun A w₁ w₂ w₃ ↦ ⟨avgProximityPseudoMetricSpace_dist τ hD hs_nonneg hs_le φhat A w₁ w₂,
      avgProximity_nonneg τ hs_nonneg φhat w₁ w₂ A, avgProximity_self τ s φhat w₁ A,
      avgProximity_symm τ s φhat w₁ w₂ A,
        avgProximity_triangle τ hD hs_nonneg hs_le φhat A w₁ w₂ w₃⟩
  have hprox : IsProximity τ hD v₀ ⊤ (avgProximity τ s φhat) := by
    refine fun A _ ↦ ⟨fun w₁ w₂ u₁ u₂ hw₁ hw₂ ↦ ?_, ?_, fun w ↦ avgProximity_self τ s φhat w A⟩
    · rw [avgProximity_def, avgProximity_def]; congr 1 with i
      by_cases hi : i ∈ A
      · have h1 : w₁ i = u₁ i := by simpa [walkRestrict_of_mem _ hi] using congrFun hw₁ i
        have h2 : w₂ i = u₂ i := by simpa [walkRestrict_of_mem _ hi] using congrFun hw₂ i
        simp [hi, h1, h2]
      · simp [hi]
    · let _ : MetricSpace (GraphWalk G) := walkMetricSpace τ hD
      refine Metric.continuous_iff.mpr fun ⟨w₁, w₂⟩ ε hε ↦
        ⟨ε / (2 * K), div_pos hε (by positivity), fun ⟨u₁, u₂⟩ hdist ↦ ?_⟩
      have hd1 : walkDist τ u₁ w₁ < ε / (2 * K) := by
        simpa only [walkMetricSpace_dist] using (le_max_left _ _).trans_lt hdist
      have hd2 : walkDist τ u₂ w₂ < ε / (2 * K) := by
        simpa only [walkMetricSpace_dist] using (le_max_right _ _).trans_lt hdist
      have htri1 := avgProximity_triangle τ hD hs_nonneg hs_le φhat A u₁ w₁ u₂
      have htri2 := avgProximity_triangle τ hD hs_nonneg hs_le φhat A w₁ w₂ u₂
      have htri3 := avgProximity_triangle τ hD hs_nonneg hs_le φhat A w₁ u₁ w₂
      have htri4 := avgProximity_triangle τ hD hs_nonneg hs_le φhat A u₁ u₂ w₂
      rw [avgProximity_symm τ s φhat w₂ u₂ A] at htri2
      rw [avgProximity_symm τ s φhat w₁ u₁ A] at htri3
      have h1_le := (hpart_ii u₁ w₁ A).2; have h2_le := (hpart_ii u₂ w₂ A).2
      change |avgProximity τ s φhat u₁ u₂ A - avgProximity τ s φhat w₁ w₂ A| < ε
      have habs_le : |avgProximity τ s φhat u₁ u₂ A - avgProximity τ s φhat w₁ w₂ A| ≤
          K * (walkDist τ u₁ w₁ + walkDist τ u₂ w₂) := by rw [abs_le]; constructor <;> linarith
      calc |avgProximity τ s φhat u₁ u₂ A - avgProximity τ s φhat w₁ w₂ A|
        _ ≤ K * (walkDist τ u₁ w₁ + walkDist τ u₂ w₂) := habs_le
        _ < K * (ε / (2 * K) + ε / (2 * K)) := mul_lt_mul_of_pos_left (add_lt_add hd1 hd2) hK
        _ = ε := by field_simp [ne_of_gt hK]; ring
  have hcount : ∀ (w₁ w₂ : GraphWalk G) (A : ℕ → Set ℕ), Pairwise (Disjoint on A) →
      avgProximity τ s φhat w₁ w₂ (⋃ n : ℕ, A n) =
        ∑' n : ℕ, avgProximity τ s φhat w₁ w₂ (A n) := fun w₁ w₂ A hdisj ↦ by
    have hM_sum : Summable (fun i : ℕ ↦ K * (2 * (D : ℝ)) * τ i) :=
      τ.summable.mul_left (K * (2 * (D : ℝ)))
    have hdom_M : ∀ B : Set ℕ, |avgProximity τ s φhat w₁ w₂ B| ≤
        ∑' i : ℕ, if i ∈ B then K * (2 * (D : ℝ)) * τ i else 0 := fun B ↦ by
      rw [abs_of_nonneg (avgProximity_nonneg τ hs_nonneg φhat w₁ w₂ B), avgProximity_def]
      have hB_sum : Summable (fun i : ℕ ↦ if i ∈ B then K * (2 * (D : ℝ)) * τ i else 0) := by
        have h := (summable_ite_tau_mul (τ := τ) (f := fun _ ↦ (1 : ℝ)) (C := 1)
          (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) B).mul_left (K * (2 * (D : ℝ)))
        convert h using 2 with i; split_ifs <;> ring
      refine (summable_avgProximity_term τ hD hs_nonneg hs_le φhat w₁ w₂ B).tsum_le_tsum
        (fun i ↦ ?_) hB_sum
      by_cases hi : i ∈ B
      · simp only [hi, ↓reduceIte]
        have h1 : |φhat (.ofVert (w₁ i))| ≤ (D : ℝ) := (eval_apply_abs_le_diam φhat hD (w₁ i)).trans
          (by simpa using mul_le_mul_of_nonneg_right hφ_norm (Nat.cast_nonneg D))
        have h2 : |φhat (.ofVert (w₂ i))| ≤ (D : ℝ) := (eval_apply_abs_le_diam φhat hD (w₂ i)).trans
          (by simpa using mul_le_mul_of_nonneg_right hφ_norm (Nat.cast_nonneg D))
        have hsub : |φhat (.ofVert (w₁ i)) - φhat (.ofVert (w₂ i))| ≤ 2 * (D : ℝ) :=
          (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hs_le i) (τ.nonneg i)) hsub
          (abs_nonneg _) (mul_nonneg (τ.nonneg i) hK.le)).trans_eq (by ring)
      · simp [hi]
    exact tsum_iUnion_of_additive_dominated hadd
      (fun i ↦ mul_nonneg (mul_nonneg hK.le (mul_nonneg zero_le_two (Nat.cast_nonneg D)))
        (τ.nonneg i)) hM_sum w₁ w₂ hdom_M A hdisj
  have h1c : IsOneConcaveProximity τ v₀ ⊤ (avgProximity τ s φhat) K := by
    refine ⟨hK, fun n w₁ w₂ A _ ↦ ?_⟩
    let S := { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
      r = ∑ k : Fin n, totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) }
    calc (∑ k : Fin n, avgProximity τ s φhat (w₁ k) (w₂ k) (A k))
      _ ≤ ∑ k : Fin n, K * totalVarEvalProximity τ φhat (w₁ k) (w₂ k) (A k) :=
        Finset.sum_le_sum fun k _ ↦ hdom_K (w₁ k) (w₂ k) (A k)
      _ = K * ∑ k : Fin n, totalVarEvalProximity τ φhat (w₁ k) (w₂ k) (A k) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ K * sSup S := mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_fin_totalVar_sum τ hD n w₁ w₂ A) ⟨φhat, hφ_norm, rfl⟩) hK.le
  exact ⟨⟨hprox, hadd, hcount, h1c⟩, hpart_ii, hpart_iii⟩

/-- **Lemma 5.2 (for McShane–Whitney extension and averaged walk weights, lines 858–893)**:
instantiation of `avgProximity_lemma5_2` to $\widehat{\varphi} = F_\alpha$ and
$s_i = \mathrm{avgWeights}(W_0, s)_i$. -/
theorem avgProximity_of_exploredWalks_lemma5_2 {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {W₀ : Finset (GraphWalk G)}
    (hv₀ : v₀ ∈ exploredVertices (W₀ : Set (GraphWalk G)))
    {φ₀ : exploredVertices (W₀ : Set (GraphWalk G)) → ℝ}
    (hlip : ∀ u w, |φ₀ u - φ₀ w| ≤ (G.dist u.1 w.1 : ℝ))
    (hbase : φ₀ ⟨v₀, hv₀⟩ = 0) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {K : ℝ} (hK : 0 < K)
    (s : GraphWalk G → GraphWalk G → ℕ → ℝ)
    (hs_nonneg : ∀ w₁ ∈ W₀, ∀ w₂ ∈ W₀, w₁ ≠ w₂ → ∀ i : ℕ, 0 ≤ s w₁ w₂ i)
    (hs_le : ∀ w₁ ∈ W₀, ∀ w₂ ∈ W₀, w₁ ≠ w₂ → ∀ i : ℕ, s w₁ w₂ i ≤ K) :
    let φhat := mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1
    let Phat := avgProximity τ (avgWeights W₀ s) φhat
    (IsProximity τ hD v₀ ⊤ Phat ∧
     IsAdditiveProximity ⊤ Phat ∧
     (∀ (w₁ w₂ : GraphWalk G) (A : ℕ → Set ℕ),
       Pairwise (Disjoint on A) → Phat w₁ w₂ (⋃ n : ℕ, A n) = ∑' n : ℕ, Phat w₁ w₂ (A n)) ∧
     IsOneConcaveProximity τ v₀ ⊤ Phat K) ∧
    (∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ),
      Phat w₁ w₂ A ≤ K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) ∧
      Phat w₁ w₂ A ≤ K * walkDist τ w₁ w₂) ∧
    (∀ (A : Set ℕ) (w₁ w₂ w₃ : GraphWalk G),
      @Dist.dist (GraphWalk G)
        (avgProximityPseudoMetricSpace τ hD
          (avgWeights_nonneg W₀ (s := s) hs_nonneg)
          (avgWeights_le W₀ (s := s) hK.le hs_le) φhat A).toDist
        w₁ w₂ = Phat w₁ w₂ A ∧
      0 ≤ Phat w₁ w₂ A ∧ Phat w₁ w₁ A = 0 ∧ Phat w₁ w₂ A = Phat w₂ w₁ A ∧
      Phat w₁ w₃ A ≤ Phat w₁ w₂ A + Phat w₂ w₃ A) :=
  avgProximity_lemma5_2 τ hD hK (avgWeights_nonneg W₀ (s := s) hs_nonneg)
    (avgWeights_le W₀ (s := s) hK.le hs_le) (mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1)
    (norm_mcShaneWhitneyEval_le_one hv₀ hlip hbase hα0 hα1)

end AverageProximity

/-! ### Walk Classification Rule $C_{w_k}$ and Non-Vacuity Witness -/

section WalkClustering

variable {V : Type*} {G : SimpleGraph V}

/-- **Walk classification rule (Section 5, line 946)**: for a family of reference walks
`w : ι → GraphWalk G` and index `k : ι`, the cluster $C_{w_k}$ consists of all walks whose
proximity to $w_k$ is minimal among $\{w_j : j \in \iota\}$. -/
@[expose]
def walkCluster (Phat : GraphWalk G → GraphWalk G → Set ℕ → ℝ) {ι : Type*}
    (w : ι → GraphWalk G) (k : ι) : Set (GraphWalk G) :=
  { u : GraphWalk G | ∀ j : ι, Phat u (w k) Set.univ ≤ Phat u (w j) Set.univ }

theorem walkCluster_def (Phat : GraphWalk G → GraphWalk G → Set ℕ → ℝ) {ι : Type*}
    (w : ι → GraphWalk G) (k : ι) :
    walkCluster Phat w k =
      { u : GraphWalk G | ∀ j : ι, Phat u (w k) Set.univ ≤ Phat u (w j) Set.univ } := rfl

@[simp]
theorem mem_walkCluster_iff (Phat : GraphWalk G → GraphWalk G → Set ℕ → ℝ) {ι : Type*}
    (w : ι → GraphWalk G) (k : ι) (u : GraphWalk G) :
    u ∈ walkCluster Phat w k ↔ ∀ j : ι, Phat u (w k) Set.univ ≤ Phat u (w j) Set.univ := Iff.rfl

theorem mem_walkCluster_iff_ne (Phat : GraphWalk G → GraphWalk G → Set ℕ → ℝ) {ι : Type*}
    (w : ι → GraphWalk G) (k : ι) (u : GraphWalk G) :
    u ∈ walkCluster Phat w k ↔
      ∀ j : ι, j ≠ k → Phat u (w k) Set.univ ≤ Phat u (w j) Set.univ := by
  refine ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  rcases eq_or_ne j k with rfl | hne
  · exact le_rfl
  · exact h j hne

theorem self_mem_walkCluster {Phat : GraphWalk G → GraphWalk G → Set ℕ → ℝ}
    (hnonneg : ∀ u₁ u₂ : GraphWalk G, 0 ≤ Phat u₁ u₂ Set.univ)
    (hself : ∀ u : GraphWalk G, Phat u u Set.univ = 0)
    {ι : Type*} (w : ι → GraphWalk G) (k : ι) :
    w k ∈ walkCluster Phat w k := fun j ↦ by rw [hself (w k)]; exact hnonneg (w k) (w j)

/-- Non-vacuity witness for Section 5: on $K_3$ (`⊤ : SimpleGraph (Fin 3)`), there exist an
exploratory walk pair $W_0 = \{w_0, w_1\}$ with proper explored vertex set
$S = \mathrm{exploredVertices}(W_0) \subsetneq V$, a $1$-Lipschitz basepoint-vanishing function
$\varphi_0 : S \to \mathbb{R}$, a McShane–Whitney extension $\widehat{\varphi} \in E(G)$ with
$\|\widehat{\varphi}\| = 1$, positive averaged weights $s_i \in (0, 1]$, and an average proximity
$\widehat{P}$ satisfying Lemma 5.2 with distinct walk clusters
$w_0 \in C_{w_0} \setminus C_{w_1}$ and $w_1 \in C_{w_1} \setminus C_{w_0}$. -/
theorem extensionsSection_nonvacuous :
    ∃ (_hconn : Fact (⊤ : SimpleGraph (Fin 3)).Connected)
      (W₀ : Finset (GraphWalk (⊤ : SimpleGraph (Fin 3))))
      (hv₀ : (0 : Fin 3) ∈ exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))))
      (φ₀ : exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))) → ℝ)
      (hlip : ∀ u w, |φ₀ u - φ₀ w| ≤ ((⊤ : SimpleGraph (Fin 3)).dist u.1 w.1 : ℝ))
      (hbase : φ₀ ⟨0, hv₀⟩ = 0) (hα0 : (0 : ℝ) ≤ 1 / 2) (hα1 : (1 / 2 : ℝ) ≤ 1)
      (s : ℕ → ℝ),
      let φhat := mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1
      let Phat := avgProximity WeightSeq.geometricTwo s φhat
      (2 : Fin 3) ∉ exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))) ∧
      ‖φhat‖ = 1 ∧ (∀ i : ℕ, 0 < s i ∧ s i ≤ 1) ∧
      (∀ w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Fin 3)),
        Phat w₁ w₂ Set.univ ≤ walkDist WeightSeq.geometricTwo w₁ w₂) ∧
      (let ref : Fin 2 → GraphWalk (⊤ : SimpleGraph (Fin 3)) :=
        ![GraphWalk.const 0, GraphWalk.const 1]
       ref 0 ∈ walkCluster Phat ref 0 ∧ ref 0 ∉ walkCluster Phat ref 1 ∧
       ref 1 ∈ walkCluster Phat ref 1 ∧ ref 1 ∉ walkCluster Phat ref 0) := by
  classical
  have hconn : Fact (⊤ : SimpleGraph (Fin 3)).Connected := ⟨SimpleGraph.connected_top⟩
  have hD : IsGraphBounded (⊤ : SimpleGraph (Fin 3)) 1 := fun u v ↦ by
    by_cases huv : u = v <;> simp [huv, SimpleGraph.dist_top_of_ne]
  let w₀ : GraphWalk (⊤ : SimpleGraph (Fin 3)) := GraphWalk.const 0
  let w₁ : GraphWalk (⊤ : SimpleGraph (Fin 3)) := GraphWalk.const 1
  let W₀ : Finset (GraphWalk (⊤ : SimpleGraph (Fin 3))) := {w₀, w₁}
  have hv₀ : (0 : Fin 3) ∈ exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))) :=
    ⟨w₀, 0, Finset.mem_insert_self _ _, GraphWalk.const_apply 0 0⟩
  have hv₁ : (1 : Fin 3) ∈ exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))) :=
    ⟨w₁, 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), GraphWalk.const_apply 1 0⟩
  have hv₂ : (2 : Fin 3) ∉ exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))) := by
    rintro ⟨w, i, hw, hwi⟩
    simp only [W₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> simp [w₀, w₁] at hwi
  let φ₀ : exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))) → ℝ :=
    fun u ↦ if u.1 = 0 then 0 else 1
  have hlip : ∀ u w : exploredVertices (W₀ : Set (GraphWalk (⊤ : SimpleGraph (Fin 3)))),
      |φ₀ u - φ₀ w| ≤ ((⊤ : SimpleGraph (Fin 3)).dist u.1 w.1 : ℝ) := fun ⟨u, _⟩ ⟨w, _⟩ ↦ by
    fin_cases u <;> fin_cases w <;> simp [φ₀, SimpleGraph.dist_top_of_ne]
  have hbase : φ₀ ⟨0, hv₀⟩ = 0 := by simp [φ₀]
  have hα0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  let s : ℕ → ℝ := avgWeights W₀ (fun _ _ _ ↦ (1 / 2 : ℝ))
  have hw01 : w₀ ≠ w₁ := fun h ↦ by
    simpa [w₀, w₁] using congrArg (fun w : GraphWalk (⊤ : SimpleGraph (Fin 3)) ↦ w 0) h
  have hoff_ne : W₀.offDiag.Nonempty := ⟨(w₀, w₁), Finset.mem_offDiag.mpr
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hw01⟩⟩
  have hs_eq : ∀ i : ℕ, s i = 1 / 2 := fun i ↦ by
    dsimp only [s]; rw [avgWeights_def]
    have hsum : (∑ _ ∈ W₀.offDiag, (1 / 2 : ℝ)) = (W₀.offDiag.card : ℝ) * (1 / 2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hoff_ne).ne')]
  have hs_nonneg : ∀ i : ℕ, 0 ≤ s i := fun i ↦ by rw [hs_eq]; norm_num
  have hs_le : ∀ i : ℕ, s i ≤ 1 := fun i ↦ by rw [hs_eq]; norm_num
  refine ⟨hconn, W₀, hv₀, φ₀, hlip, hbase, hα0, hα1, s, ?_⟩
  dsimp only
  set φhat := mcShaneWhitneyEval hv₀ hlip hbase hα0 hα1
  set Phat := avgProximity WeightSeq.geometricTwo s φhat
  have hnorm_eq : ‖φhat‖ = 1 := norm_mcShaneWhitneyEval_eq_one hv₀ hlip hbase hα0 hα1
    ⟨0, hv₀⟩ ⟨1, hv₁⟩ (by decide : (0 : Fin 3) ≠ 1)
    (by simp [φ₀, SimpleGraph.dist_top_of_ne])
  have hlemma := avgProximity_lemma5_2 WeightSeq.geometricTwo hD (K := 1) zero_lt_one
    hs_nonneg hs_le φhat hnorm_eq.le
  have hp01 : Phat w₀ w₁ Set.univ = 1 / 2 := by
    dsimp only [Phat]; rw [avgProximity_def]
    trans (∑' i : ℕ, WeightSeq.geometricTwo i * (1 / 2 : ℝ))
    · congr 1 with i
      simp only [Set.mem_univ, ↓reduceIte, hs_eq i, w₀, w₁, GraphWalk.const_apply,
        φhat, mcShaneWhitneyEval_apply]
      rw [graphMcShaneWhitneyExt_eq_on hlip (1 / 2) ⟨0, hv₀⟩,
        graphMcShaneWhitneyExt_eq_on hlip (1 / 2) ⟨1, hv₁⟩]
      norm_num [φ₀]
    · rw [tsum_mul_right, WeightSeq.geometricTwo.tsum_eq_one, one_mul]
  have hp10 : Phat w₁ w₀ Set.univ = 1 / 2 := by
    dsimp only [Phat]; rw [avgProximity_symm]; exact hp01
  refine ⟨hv₂, hnorm_eq, fun i ↦ ⟨by rw [hs_eq]; norm_num, hs_le i⟩, fun u₁ u₂ ↦ ?_, ?_⟩
  · simpa using (hlemma.2.1 u₁ u₂ Set.univ).2
  · let ref : Fin 2 → GraphWalk (⊤ : SimpleGraph (Fin 3)) := ![w₀, w₁]
    refine ⟨self_mem_walkCluster (fun u₁ u₂ ↦ avgProximity_nonneg _ hs_nonneg _ u₁ u₂ _)
      (fun u ↦ avgProximity_self _ _ _ u _) ref 0, fun hmem ↦ ?_,
      self_mem_walkCluster (fun u₁ u₂ ↦ avgProximity_nonneg _ hs_nonneg _ u₁ u₂ _)
        (fun u ↦ avgProximity_self _ _ _ u _) ref 1, fun hmem ↦ ?_⟩
    · have hle : Phat w₀ w₁ Set.univ ≤ Phat w₀ w₀ Set.univ := hmem 0
      rw [hp01] at hle; dsimp only [Phat] at hle; rw [avgProximity_self] at hle; norm_num at hle
    · have hle : Phat w₁ w₀ Set.univ ≤ Phat w₁ w₁ Set.univ := hmem 1
      rw [hp10] at hle; dsimp only [Phat] at hle; rw [avgProximity_self] at hle; norm_num at hle

end WalkClustering

end Papers.arxiv_2508_19709
