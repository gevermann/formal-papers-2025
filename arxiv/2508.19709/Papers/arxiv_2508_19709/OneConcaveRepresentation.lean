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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2508_19709.Proximities

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.CompactlySupported
import TauCeti.Analysis.Convex.Caratheodory

/-!
# 1-Concave Proximities, Pietsch Domination, and Canonical Representation

This module formalizes Section 4.2 (Lemma 4.3, Theorem 4.5, and Remark 4.6) of R. Arnau,
A. González Cortés, E. A. Sánchez Pérez, and S. Sanjuan, *Metric spaces of walks and Lipschitz
duality on graphs* (`arXiv:2508.19709v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_19709.evalClosedBallTopology` and
  `Papers.arxiv_2508_19709.evalClosedBallMeasurableSpace`: the pointwise walk-evaluation
  topology $T_p$ and its Borel $\sigma$-algebra on the closed unit ball $B_{E(G)}$.
- `Papers.arxiv_2508_19709.oneConcave_rat_convex_comb` and
  `Papers.arxiv_2508_19709.oneConcave_real_convex_comb`: rational and real convex combination
  extensions of the $1$-concavity inequality on arbitrary sub-$\sigma$-algebras `m₀`.
- `Papers.arxiv_2508_19709.exists_probMeasure_eval_le_of_oneConcave`
  (Global Pietsch Domination, Lemma 4.3): existence of a regular Borel
  probability measure $\mu$ on $B_{E(G)}$ dominating every $1$-concave proximity $P$ via
  $P(w_1, w_2, A) \le K \int_{B_{E(G)}} \nu_\varphi(w_1, w_2, A) \, d\mu(\varphi)$.
- `Papers.arxiv_2508_19709.exists_convex_eval_le_of_oneConcave`: finite convex-combination
  Pietsch domination on $B_{E(G)}$ for finite families of walk pairs and measurable sets.
- `Papers.arxiv_2508_19709.exists_pietsch_seq_rep_of_oneConcave`
  (Global Pietsch Representation, Theorem 4.5): canonical sequential
  representation of non-negative additive $1$-concave proximities on arbitrary `m₀` against
  the Pietsch probability measure $\mu$ on $B_{E(G)}$.
- `Papers.arxiv_2508_19709.exists_seq_rep_of_eval_dom_additive`: single-evaluation specialization
  of Theorem 4.5 on arbitrary `m₀`.
- `Papers.arxiv_2508_19709.le_walkDist_of_oneConcave` (Remark 4.6): unconditional domination
  $P(w_1, w_2, A) \le K \, d_\tau(w_1(A), w_2(A)) \le K \, d_\tau(w_1, w_2)$ on arbitrary `m₀`.
- `Papers.arxiv_2508_19709.oneConcaveRepresentation_nonvacuous`: non-vacuity witness for the
  joint hypotheses on a non-degenerate connected bounded graph.
-/

public section

namespace Papers.arxiv_2508_19709

open Filter Function Metric Set Topology
open scoped BigOperators MeasureTheory NNReal Pointwise

/-! ### Pointwise Topology and Borel Structure on $B_{E(G)}$ -/

section UnitBallSpace

/-- The pointwise walk-evaluation topology $T_p$ restricted to the closed unit ball
$B_{E(G)} = \{\varphi \in E(G) \mid \|\varphi\| \le 1\}$. -/
@[expose, instance_reducible]
noncomputable def evalClosedBallTopology {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    (τ : WeightSeq) (v₀ : V) :
    TopologicalSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
  @TopologicalSpace.induced (Metric.closedBall (0 : GraphEval G v₀) 1)
    (GraphEval G v₀) Subtype.val (walkPointwiseTopology τ v₀)

/-- Definitional unfolding of `evalClosedBallTopology`. -/
theorem evalClosedBallTopology_def {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    (τ : WeightSeq) (v₀ : V) :
    evalClosedBallTopology G τ v₀ =
      @TopologicalSpace.induced (Metric.closedBall (0 : GraphEval G v₀) 1)
        (GraphEval G v₀) Subtype.val (walkPointwiseTopology τ v₀) :=
  rfl

/-- The Borel $\sigma$-algebra on the closed unit ball $B_{E(G)}$ induced by
`evalClosedBallTopology G τ v₀`. -/
@[expose, instance_reducible]
noncomputable def evalClosedBallMeasurableSpace {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    (τ : WeightSeq) (v₀ : V) :
    MeasurableSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
  @borel _ (evalClosedBallTopology G τ v₀)

/-- Definitional unfolding of `evalClosedBallMeasurableSpace`. -/
theorem evalClosedBallMeasurableSpace_def {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    (τ : WeightSeq) (v₀ : V) :
    evalClosedBallMeasurableSpace G τ v₀ = @borel _ (evalClosedBallTopology G τ v₀) :=
  rfl

private theorem compactSpace_evalClosedBall {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D) (v₀ : V) :
    @CompactSpace (Metric.closedBall (0 : GraphEval G v₀) 1)
      (evalClosedBallTopology G τ v₀) :=
  (@isCompact_iff_compactSpace (GraphEval G v₀) (walkPointwiseTopology τ v₀)
    (Metric.closedBall (0 : GraphEval G v₀) 1)).mp
    (isCompact_closedBall_walkPointwiseTopology τ hD v₀)

private theorem t2Space_evalClosedBall {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    (τ : WeightSeq) (v₀ : V) :
    @T2Space (Metric.closedBall (0 : GraphEval G v₀) 1)
      (evalClosedBallTopology G τ v₀) :=
  @Topology.IsEmbedding.t2Space (Metric.closedBall (0 : GraphEval G v₀) 1)
    (GraphEval G v₀) (evalClosedBallTopology G τ v₀) (walkPointwiseTopology τ v₀)
    (t2Space_walkPointwiseTopology τ v₀) Subtype.val
    (@Topology.IsEmbedding.mk _ _ (evalClosedBallTopology G τ v₀) (walkPointwiseTopology τ v₀)
      Subtype.val
      (@Topology.IsInducing.mk _ _ (evalClosedBallTopology G τ v₀) (walkPointwiseTopology τ v₀)
        Subtype.val rfl)
      Subtype.val_injective)

private theorem continuous_evalClosedBall_totalVar {V : Type*} (G : SimpleGraph V)
    [Fact G.Connected] (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D) (v₀ : V)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    @Continuous (Metric.closedBall (0 : GraphEval G v₀) 1) ℝ
      (evalClosedBallTopology G τ v₀) _
      (fun φ ↦ totalVarEvalProximity τ φ.1 w₁ w₂ A) :=
  (@continuousOn_iff_continuous_domRestrict (GraphEval G v₀) ℝ
    (walkPointwiseTopology τ v₀) _ (fun φ ↦ totalVarEvalProximity τ φ w₁ w₂ A)
    (Metric.closedBall (0 : GraphEval G v₀) 1)).mp
    (continuousOn_closedBall_totalVarEvalProximity τ hD w₁ w₂ A)

private theorem continuous_evalClosedBall_vertex {V : Type*} (G : SimpleGraph V)
    [Fact G.Connected] (τ : WeightSeq) (v₀ : V) (v : V) :
    @Continuous (Metric.closedBall (0 : GraphEval G v₀) 1) ℝ
      (evalClosedBallTopology G τ v₀) _
      (fun φ ↦ φ.1 (.ofVert v)) := by
  let tP := walkPointwiseTopology (G := G) τ v₀
  let g : GraphEval G v₀ → (GraphWalk G × GraphWalk G × Set ℕ → ℝ) :=
    fun φ p ↦ walkDiffPairingSet τ v₀ p.1 p.2.1 p.2.2 φ
  have hg_cont : @Continuous (GraphEval G v₀) (GraphWalk G × GraphWalk G × Set ℕ → ℝ)
      tP Pi.topologicalSpace g :=
    (show tP = TopologicalSpace.induced g Pi.topologicalSpace from walkPointwiseTopology_def τ v₀) ▸
      @continuous_induced_dom _ _ g Pi.topologicalSpace
  have hcoord : @Continuous (GraphEval G v₀) ℝ tP _
      (fun φ : GraphEval G v₀ ↦ φ (.ofVert v)) := by
    have heq : (fun φ : GraphEval G v₀ ↦ φ (.ofVert v)) =
        fun φ ↦ g φ (GraphWalk.const v, GraphWalk.const v₀, Set.univ) := by
      ext φ
      simp [g, walkDiffPairingSet_def, GraphWalk.const_apply,
        LipZeroMap.map_basepoint, sub_zero, tsum_mul_right, τ.tsum_eq_one, one_mul]
    rw [heq]
    exact (@continuous_apply (GraphWalk G × GraphWalk G × Set ℕ) (fun _ ↦ ℝ) _
      (GraphWalk.const v, GraphWalk.const v₀, Set.univ)).comp hg_cont
  exact hcoord.comp (@continuous_induced_dom _ _ Subtype.val tP)

end UnitBallSpace

/-! ### Lemma 4.3: Convex Combinations and Pietsch Domination -/

section OneConcaveRepresentation

variable {V : Type*} {G : SimpleGraph V} [Fact G.Connected]

omit [Fact G.Connected] in
private theorem walkDist_nonneg (τ : WeightSeq) (w₁ w₂ : GraphWalk G) :
    0 ≤ walkDist τ w₁ w₂ := by
  rw [walkDist_def, ← seqGraphDist_def]
  exact seqGraphDist_nonneg τ w₁ w₂

private theorem bddAbove_weighted_totalVar_sum (v₀ : V) (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (n : ℕ) (w₁ w₂ : Fin n → GraphWalk G) (A : Fin n → Set ℕ)
    (α : Fin n → ℝ) (hα : ∀ k : Fin n, 0 ≤ α k) :
    BddAbove { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
      r = ∑ k : Fin n, α k * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) } := by
  refine ⟨∑ k : Fin n, α k * walkDist τ (w₁ k) (w₂ k), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hα k)
  exact (totalVarEvalProximity_le_norm_mul_walkDist τ hD φ _ _ _).trans
    ((mul_le_mul_of_nonneg_right hφ (walkDist_nonneg τ _ _)).trans_eq (one_mul _))

private theorem sum_repeat_rat {n M : ℕ} (a : Fin n → ℕ) (q : Fin n → ℚ)
    (ha_real : ∀ k : Fin n, (a k : ℝ) = (q k : ℝ) * (M : ℝ))
    (e : (Σ k : Fin n, Fin (a k)) ≃ Fin M) (f : Fin n → ℝ) :
    (∑ j : Fin M, f (e.symm j).1) = (M : ℝ) * ∑ k : Fin n, (q k : ℝ) * f k := by
  rw [← Equiv.sum_comp e (fun j : Fin M ↦ f (e.symm j).1), Fintype.sum_sigma]
  simp only [Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ha_real, Finset.mul_sum]
  congr 1 with k; ring

/-- **Lemma 4.3 (rational convex combination step, lines 652–658)**: extending the integer-sum
1-concavity inequality to rational convex combinations by repeating terms. -/
theorem oneConcave_rat_convex_comb {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {m₀ : MeasurableSpace ℕ}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} {K : ℝ}
    (h1c : IsOneConcaveProximity τ v₀ m₀ P K)
    (n : ℕ) (w₁ w₂ : Fin n → GraphWalk G) (A : Fin n → Set ℕ)
    (hA : ∀ k : Fin n, MeasurableSet[m₀] (A k))
    (q : Fin n → ℚ) (hq_nonneg : ∀ k : Fin n, 0 ≤ q k) (hq_sum : ∑ k : Fin n, q k = 1) :
    (∑ k : Fin n, (q k : ℝ) * P (w₁ k) (w₂ k) (A k)) ≤
      K * sSup { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ k : Fin n, (q k : ℝ) * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) } := by
  let M : ℕ := ∏ k : Fin n, (q k).den
  have hM_pos : 0 < M := Finset.prod_pos fun k _ ↦ (q k).pos
  let a : Fin n → ℕ := fun k ↦ (q k).num.toNat * (M / (q k).den)
  have ha_real : ∀ k : Fin n, (a k : ℝ) = (q k : ℝ) * (M : ℝ) := fun k ↦ by
    have hnum : ((q k).num.toNat : ℝ) = ((q k).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq_nonneg k))
    have hdvd : (q k).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have hden_ne : ((q k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q k).den_nz
    dsimp only [a]; rw [Nat.cast_mul, hnum, Nat.cast_div hdvd hden_ne, Rat.cast_def]
    field_simp [hden_ne]
  have ha_sum : ∑ k : Fin n, a k = M := by
    refine Nat.cast_injective (R := ℝ) ?_
    rw [Nat.cast_sum]; simp_rw [ha_real]
    rw [← Finset.sum_mul, ← Rat.cast_sum, hq_sum, Rat.cast_one, one_mul]
  let e : (Σ k : Fin n, Fin (a k)) ≃ Fin M :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, ha_sum])
  let w₁' : Fin M → GraphWalk G := fun j ↦ w₁ (e.symm j).1
  let w₂' : Fin M → GraphWalk G := fun j ↦ w₂ (e.symm j).1
  let A' : Fin M → Set ℕ := fun j ↦ A (e.symm j).1
  have hsum_P := sum_repeat_rat a q ha_real e fun k ↦ P (w₁ k) (w₂ k) (A k)
  have hsum_T : ∀ φ : GraphEval G v₀,
      (∑ j : Fin M, totalVarEvalProximity τ φ (w₁' j) (w₂' j) (A' j)) =
        (M : ℝ) * ∑ k : Fin n, (q k : ℝ) * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) := fun φ ↦
    sum_repeat_rat a q ha_real e fun k ↦ totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k)
  have hint := h1c.2 M w₁' w₂' A' (fun j ↦ hA (e.symm j).1)
  change (∑ j : Fin M, P (w₁' j) (w₂' j) (A' j)) ≤ _ at hint
  rw [hsum_P] at hint
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsSup_eq :
      sSup { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ j : Fin M, totalVarEvalProximity τ φ (w₁' j) (w₂' j) (A' j) } =
      (M : ℝ) * sSup { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ k : Fin n, (q k : ℝ) * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) } := by
    have hS₁_ne : { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ j : Fin M, totalVarEvalProximity τ φ (w₁' j) (w₂' j) (A' j) }.Nonempty :=
      ⟨0, 0, by simp, by simp [totalVarEvalProximity_def, LipZeroMap.zero_apply]⟩
    have hS₂_ne : { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ k : Fin n, (q k : ℝ) * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) }.Nonempty :=
      ⟨0, 0, by simp, by simp [totalVarEvalProximity_def, LipZeroMap.zero_apply]⟩
    have hS₂_bdd := bddAbove_weighted_totalVar_sum v₀ τ hD n w₁ w₂ A (fun k ↦ (q k : ℝ))
      (fun k ↦ Rat.cast_nonneg.mpr (hq_nonneg k))
    refine le_antisymm ?_ ?_
    · refine csSup_le hS₁_ne ?_; rintro _ ⟨φ, hφ, rfl⟩; rw [hsum_T]
      exact mul_le_mul_of_nonneg_left (le_csSup hS₂_bdd ⟨φ, hφ, rfl⟩) (Nat.cast_nonneg M)
    · rw [← le_div_iff₀' hM_real_pos]
      refine csSup_le hS₂_ne ?_; rintro _ ⟨φ, hφ, rfl⟩
      rw [le_div_iff₀ hM_real_pos, mul_comm _ (M : ℝ), ← hsum_T]
      exact le_csSup (bddAbove_fin_totalVar_sum τ hD M w₁' w₂' A') ⟨φ, hφ, rfl⟩
  rw [hsSup_eq] at hint
  nlinarith

private theorem sum_sub_mul_abs_le {n : ℕ} (u v g : Fin n → ℝ) {M : ℝ}
    (huv : ∀ k : Fin n, |u k - v k| ≤ M) :
    (∑ k : Fin n, u k * g k) - (∑ k : Fin n, v k * g k) ≤ M * ∑ k : Fin n, |g k| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← sub_mul]
  calc (u k - v k) * g k ≤ |(u k - v k) * g k| := le_abs_self _
    _ = |u k - v k| * |g k| := abs_mul _ _
    _ ≤ M * |g k| := mul_le_mul_of_nonneg_right (huv k) (abs_nonneg (g k))

/-- **Lemma 4.3 (real convex combination step, lines 653–658)**: extending the 1-concavity
inequality to arbitrary real convex combinations $\alpha_k \ge 0, \sum_k \alpha_k = 1$. -/
theorem oneConcave_real_convex_comb {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {m₀ : MeasurableSpace ℕ}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} {K : ℝ}
    (h1c : IsOneConcaveProximity τ v₀ m₀ P K)
    (n : ℕ) (w₁ w₂ : Fin n → GraphWalk G) (A : Fin n → Set ℕ)
    (hA : ∀ k : Fin n, MeasurableSet[m₀] (A k))
    (α : Fin n → ℝ) (hα_nonneg : ∀ k : Fin n, 0 ≤ α k) (hα_sum : ∑ k : Fin n, α k = 1) :
    (∑ k : Fin n, α k * P (w₁ k) (w₂ k) (A k)) ≤
      K * sSup { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ k : Fin n, α k * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) } := by
  have hn_pos : 0 < n := by
    by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0; simp at hα_sum
  let C : ℝ := (∑ k : Fin n, |P (w₁ k) (w₂ k) (A k)|) +
    K * (∑ k : Fin n, walkDist τ (w₁ k) (w₂ k)) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ ∑ k : Fin n, |P (w₁ k) (w₂ k) (A k)| := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    have h2 : 0 ≤ K * (∑ k : Fin n, walkDist τ (w₁ k) (w₂ k)) :=
      mul_nonneg h1c.1.le (Finset.sum_nonneg fun k _ ↦ walkDist_nonneg τ _ _)
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 2) (ε / (4 * (n : ℝ) * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hrat_approx : ∀ k : Fin n, ∃ q₀ : ℚ, α k ≤ (q₀ : ℝ) ∧ (q₀ : ℝ) ≤ α k + δ := fun k ↦ by
    obtain ⟨q₀, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right (α k) hδ_pos)
    exact ⟨q₀, h1.le, h2.le⟩
  choose q₀ hq₀_ge hq₀_le using hrat_approx
  let Qsum : ℚ := ∑ k : Fin n, q₀ k
  have hQsum_ge : 1 ≤ (Qsum : ℝ) := by
    rw [Rat.cast_sum]; exact hα_sum.symm.trans_le (Finset.sum_le_sum fun k _ ↦ hq₀_ge k)
  have hQsum_le : (Qsum : ℝ) ≤ 1 + (n : ℝ) * δ := by
    rw [Rat.cast_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hq₀_le k).trans_eq (by simp [Finset.sum_add_distrib, hα_sum])
  have hQsum_pos : (0 : ℚ) < Qsum := Rat.cast_pos.mp (lt_of_lt_of_le zero_lt_one hQsum_ge)
  let q : Fin n → ℚ := fun k ↦ q₀ k / Qsum
  have hq_nonneg : ∀ k : Fin n, 0 ≤ q k := fun k ↦
    div_nonneg (Rat.cast_nonneg.mp ((hα_nonneg k).trans (hq₀_ge k))) hQsum_pos.le
  have hq_sum : ∑ k : Fin n, q k = 1 := by
    rw [← Finset.sum_div]; exact div_self (ne_of_gt hQsum_pos)
  have hdiff_bound : ∀ k : Fin n, |(q k : ℝ) - α k| ≤ 2 * (n : ℝ) * δ := fun k ↦ by
    have hq_cast : (q k : ℝ) = (q₀ k : ℝ) / (Qsum : ℝ) := Rat.cast_div _ _
    have hQpos : (0 : ℝ) < (Qsum : ℝ) := Rat.cast_pos.mpr hQsum_pos
    have hα1 : α k ≤ 1 := hα_sum ▸
      Finset.single_le_sum (fun j _ ↦ hα_nonneg j) (Finset.mem_univ k)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hn_pos
    rw [hq_cast, abs_le]
    refine ⟨le_sub_iff_add_le.mpr ((le_div_iff₀ hQpos).mpr (by nlinarith [hq₀_ge k, hα_nonneg k,
      hn1])),
      sub_le_iff_le_add.mpr ((div_le_iff₀ hQpos).mpr ?_)⟩
    have h1 : 2 * (n : ℝ) * δ ≤ (2 * (n : ℝ) * δ) * (Qsum : ℝ) :=
      le_mul_of_one_le_right (by positivity) hQsum_ge
    have h2 : α k ≤ α k * (Qsum : ℝ) := le_mul_of_one_le_right (hα_nonneg k) hQsum_ge
    nlinarith [hq₀_le k, hα_nonneg k, hn1]
  have hrat_ineq := oneConcave_rat_convex_comb τ hD h1c n w₁ w₂ A hA q hq_nonneg hq_sum
  let Sα := { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
    r = ∑ k : Fin n, α k * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) }
  let Sq := { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
    r = ∑ k : Fin n, (q k : ℝ) * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) }
  have hSq_ne : Sq.Nonempty :=
    ⟨0, 0, by simp, by simp [totalVarEvalProximity_def, LipZeroMap.zero_apply]⟩
  have hSα_bdd := bddAbove_weighted_totalVar_sum v₀ τ hD n w₁ w₂ A α hα_nonneg
  have hP_err := sum_sub_mul_abs_le α (fun k ↦ (q k : ℝ)) (fun k ↦ P (w₁ k) (w₂ k) (A k))
    (fun k ↦ by rw [abs_sub_comm]; exact hdiff_bound k)
  have hsSup_err :
      sSup Sq ≤ sSup Sα + 2 * (n : ℝ) * δ * (∑ k : Fin n, walkDist τ (w₁ k) (w₂ k)) := by
    refine csSup_le hSq_ne ?_
    rintro _ ⟨φ, hφ, rfl⟩
    have hdiff := sum_sub_mul_abs_le (fun k ↦ (q k : ℝ)) α
      (fun k ↦ totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k)) hdiff_bound
    have hsum_abs : (∑ k : Fin n, |totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k)|) ≤
        ∑ k : Fin n, walkDist τ (w₁ k) (w₂ k) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_of_nonneg (totalVarEvalProximity_nonneg _ _ _ _ _)]
      exact (totalVarEvalProximity_le_norm_mul_walkDist τ hD φ _ _ _).trans
        ((mul_le_mul_of_nonneg_right hφ (walkDist_nonneg τ _ _)).trans_eq (one_mul _))
    have hmul_abs := mul_le_mul_of_nonneg_left hsum_abs (by positivity : 0 ≤ 2 * (n : ℝ) * δ)
    linarith [le_csSup hSα_bdd ⟨φ, hφ, rfl⟩]
  have hδ_le : δ ≤ ε / (4 * (n : ℝ) * C) := min_le_right _ _
  have h4nC_pos : 0 < 4 * (n : ℝ) * C := by positivity
  have herr_small : 2 * (n : ℝ) * δ * C ≤ ε / 2 := by
    have hmul : 2 * (n : ℝ) * δ * C ≤ 2 * (n : ℝ) * (ε / (4 * (n : ℝ) * C)) * C := by gcongr
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn_pos)
    have hC_ne : C ≠ 0 := ne_of_gt hC_pos
    have hsimp : 2 * (n : ℝ) * (ε / (4 * (n : ℝ) * C)) * C = ε / 2 := by
      field_simp [hn_ne, hC_ne]; ring
    linarith
  have hmul_C : 2 * (n : ℝ) * δ * ((∑ k : Fin n, |P (w₁ k) (w₂ k) (A k)|) +
      K * (∑ k : Fin n, walkDist τ (w₁ k) (w₂ k))) ≤ 2 * (n : ℝ) * δ * C := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    dsimp only [C]; linarith
  have hK_sSup : K * sSup Sq ≤
      K * (sSup Sα + 2 * (n : ℝ) * δ * (∑ k : Fin n, walkDist τ (w₁ k) (w₂ k))) :=
    mul_le_mul_of_nonneg_left hsSup_err h1c.1.le
  linarith

/-- **Lemma 4.3 (Global Pietsch Domination, lines 638–685)**: if $P$ is a
$1$-concave proximity with constant $K > 0$ on an arbitrary sub-$\sigma$-algebra
`m₀ : MeasurableSpace ℕ`, then there exists a regular Borel probability measure $\mu$ on
$B_{E(G)}$ (endowed with the pointwise walk-evaluation topology $T_p$) such that
$P(w_1, w_2, A) \le K \int_{B_{E(G)}} \nu_\varphi(w_1, w_2, A) \, d\mu(\varphi)$
for all walks $w_1, w_2 \in W(G)$ and all $A \in \Sigma_0$. -/
theorem exists_probMeasure_eval_le_of_oneConcave (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (m₀ : MeasurableSpace ℕ)
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} {K : ℝ}
    (hprox : IsProximity τ hD v₀ m₀ P)
    (h1c : IsOneConcaveProximity τ v₀ m₀ P K) :
    let _ : TopologicalSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
      evalClosedBallTopology G τ v₀
    let _ : MeasurableSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
      evalClosedBallMeasurableSpace G τ v₀
    ∃ μ : MeasureTheory.Measure (Metric.closedBall (0 : GraphEval G v₀) 1),
      MeasureTheory.IsProbabilityMeasure μ ∧
      μ.Regular ∧
      ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A →
        P w₁ w₂ A ≤ K * ∫ φ : Metric.closedBall (0 : GraphEval G v₀) 1,
          totalVarEvalProximity τ φ.1 w₁ w₂ A ∂μ := by
  let X := Metric.closedBall (0 : GraphEval G v₀) 1
  let _ : TopologicalSpace X := evalClosedBallTopology G τ v₀
  let _ : MeasurableSpace X := @borel X (evalClosedBallTopology G τ v₀)
  have _ : CompactSpace X := compactSpace_evalClosedBall G τ hD v₀
  have _ : T2Space X := t2Space_evalClosedBall G τ v₀
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : Nonempty X := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let U : Set C(X, ℝ) := { f : C(X, ℝ) | ∀ x : X, 0 < f x }
  have hU_conv : Convex ℝ U := fun f hf g hg a b ha hb hab x ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hg x
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hf x)) (mul_nonneg hb (hg x).le)
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]; intro f hf
    obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
    refine ⟨f x₀, hf x₀, fun g hg x ↦ ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hg
    have hnorm : |g x - f x| < f x₀ :=
      (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (g - f) x).trans_lt hg
    have h1 : f x - f x₀ < g x := by
      have hneg := (abs_lt.mp hnorm).1
      have hadd := add_lt_add_left hneg (f x)
      rw [neg_add_eq_sub, sub_add_cancel] at hadd
      exact hadd
    have h2 : (0 : ℝ) ≤ f x - f x₀ := sub_nonneg.mpr (hx₀ (Set.mem_univ x))
    exact lt_of_le_of_lt h2 h1
  let S₀ : Set C(X, ℝ) := { g : C(X, ℝ) | ∃ (w₁ w₂ : GraphWalk G) (A : Set ℕ),
    MeasurableSet[m₀] A ∧ ∀ φ : X, g φ = P w₁ w₂ A - K * totalVarEvalProximity τ φ.1 w₁ w₂ A }
  have h0_mem : (0 : C(X, ℝ)) ∈ convexHull ℝ S₀ := by
    refine subset_convexHull ℝ S₀
      ⟨GraphWalk.const v₀, GraphWalk.const v₀, ∅, MeasurableSet.empty, fun φ ↦ ?_⟩
    rw [(hprox ∅ MeasurableSet.empty).2.2 (GraphWalk.const v₀),
      totalVarEvalProximity_self, mul_zero, sub_zero, ContinuousMap.zero_apply]
  have hdisj : Disjoint U (convexHull ℝ S₀) := by
    rw [Set.disjoint_left]; intro f hfU hfHull
    obtain ⟨ι, _instF, w, z, hw_nonneg, hw_sum, hz_mem, hfz⟩ :=
      mem_convexHull_iff_exists_fintype.mp hfHull
    let n : ℕ := Fintype.card ι
    let e : Fin n ≃ ι := (Fintype.equivFin ι).symm
    let α : Fin n → ℝ := fun k ↦ w (e k)
    have hα_nonneg : ∀ k : Fin n, 0 ≤ α k := fun k ↦ hw_nonneg (e k)
    have hα_sum : ∑ k : Fin n, α k = 1 := (Equiv.sum_comp e w).trans hw_sum
    choose w₁ w₂ A hA hz_eq using fun k : Fin n ↦ hz_mem (e k)
    let h : X → ℝ := fun φ ↦ ∑ k : Fin n, α k * totalVarEvalProximity τ φ.1 (w₁ k) (w₂ k) (A k)
    have hk_cont : ∀ k : Fin n, Continuous
        (fun φ : X ↦ α k * totalVarEvalProximity τ φ.1 (w₁ k) (w₂ k) (A k)) := fun k ↦
      continuous_const.mul (continuous_evalClosedBall_totalVar G τ hD v₀ (w₁ k) (w₂ k) (A k))
    have hh_cont : Continuous h := by fun_prop
    obtain ⟨φm, _, hφm⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hh_cont.continuousOn
    have hsSup_le : sSup { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ k : Fin n, α k * totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) } ≤ h φm := by
      refine csSup_le ⟨0, 0, by simp, by simp [totalVarEvalProximity_def, LipZeroMap.zero_apply]⟩ ?_
      rintro _ ⟨φ, hφ, rfl⟩; exact hφm (Set.mem_univ ⟨φ, mem_closedBall_zero_iff.mpr hφ⟩)
    have hconv := oneConcave_real_convex_comb τ hD h1c n w₁ w₂ A hA α hα_nonneg hα_sum
    have hle0 : f φm ≤ 0 := by
      have hfx : f φm = ∑ k : Fin n, α k *
          (P (w₁ k) (w₂ k) (A k) - K * totalVarEvalProximity τ φm.1 (w₁ k) (w₂ k) (A k)) := by
        rw [← hfz, ContinuousMap.coe_sum, Finset.sum_apply, ← Equiv.sum_comp e]
        congr 1 with k; simp [α, hz_eq k]
      simp only [mul_sub, Finset.sum_sub_distrib] at hfx
      have hmul : (∑ k : Fin n, α k *
          (K * totalVarEvalProximity τ φm.1 (w₁ k) (w₂ k) (A k))) = K * h φm := by
        rw [Finset.mul_sum]; congr 1 with k; ring
      have hK_le := mul_le_mul_of_nonneg_left hsSup_le h1c.1.le
      linarith
    exact absurd (hfU φm) (not_lt.mpr hle0)
  obtain ⟨f, u, hfu_lt, hu_le⟩ :=
    geometric_hahn_banach_open hU_conv hU_open (convex_convexHull ℝ S₀) hdisj
  have hu_eq0 : u = 0 := by
    have hu_le0 : u ≤ 0 := by have h := hu_le 0 h0_mem; rwa [map_zero] at h
    have h0_leu : 0 ≤ u := by
      by_contra! hu_neg
      rcases le_or_gt 0 (f 1) with hf1 | hf1
      · have h := hfu_lt (1 : C(X, ℝ)) (fun _ ↦ zero_lt_one)
        linarith
      · have hε : 0 < u / (2 * f 1) := div_pos_of_neg_of_neg hu_neg (by linarith)
        have h := hfu_lt ((u / (2 * f 1)) • (1 : C(X, ℝ))) (fun _ ↦ by simp [hε])
        rw [map_smul, smul_eq_mul] at h
        have hf1_ne : f 1 ≠ 0 := ne_of_lt hf1
        have heq : u / (2 * f 1) * f 1 = u / 2 := by field_simp
        linarith
    exact le_antisymm hu_le0 h0_leu
  have hneg_f1_pos : 0 < -f 1 := by
    have h1U : (1 : C(X, ℝ)) ∈ U := fun _ ↦ zero_lt_one
    linarith [hfu_lt 1 h1U, hu_eq0]
  let Λ₀ : C(X, ℝ) → ℝ := fun g ↦ (-f g) / (-f 1)
  have hΛ₀_add : ∀ g₁ g₂ : C(X, ℝ), Λ₀ (g₁ + g₂) = Λ₀ g₁ + Λ₀ g₂ := fun g₁ g₂ ↦ by
    simp [Λ₀, map_add, add_div]
  have hΛ₀_smul : ∀ (c : ℝ) (g : C(X, ℝ)), Λ₀ (c • g) = c * Λ₀ g := fun c g ↦ by
    simp [Λ₀, map_smul, smul_eq_mul]; ring
  have hΛ₀_nonneg : ∀ g : C(X, ℝ), (∀ x : X, 0 ≤ g x) → 0 ≤ Λ₀ g := by
    intro g hg
    refine div_nonneg (neg_nonneg.mpr ?_) hneg_f1_pos.le
    by_contra! hfg
    have hε : 0 < f g / (-f 1) := div_pos hfg hneg_f1_pos
    have h := hu_eq0 ▸ hfu_lt (g + (f g / (-f 1)) • (1 : C(X, ℝ)))
      (fun x ↦ by simp; linarith [hg x])
    rw [map_add, map_smul, smul_eq_mul] at h
    have hf1_ne : f 1 ≠ 0 := fun h0 ↦ by
      rw [h0, neg_zero] at hneg_f1_pos
      exact lt_irrefl 0 hneg_f1_pos
    have heq : f g / (-f 1) * f 1 = -f g := by field_simp
    linarith
  let Λ : CompactlySupportedContinuousMap X ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun g ↦ Λ₀ g.toContinuousMap
      map_add' := fun g₁ g₂ ↦ hΛ₀_add g₁.toContinuousMap g₂.toContinuousMap
      map_smul' := fun c g ↦ hΛ₀_smul c g.toContinuousMap
      monotone' := fun g₁ g₂ hg ↦ by
        have hpos := hΛ₀_nonneg (g₂.toContinuousMap - g₁.toContinuousMap)
          fun x ↦ sub_nonneg.mpr (hg x)
        have hlin : Λ₀ (g₂.toContinuousMap - g₁.toContinuousMap) =
            Λ₀ g₂.toContinuousMap - Λ₀ g₁.toContinuousMap := by
          rw [sub_eq_add_neg, ← neg_one_smul ℝ g₁.toContinuousMap, hΛ₀_add, hΛ₀_smul]; ring
        linarith }
  let μ : MeasureTheory.Measure X := RealRMK.rieszMeasure Λ
  have hreg : μ.Regular := RealRMK.regular_rieszMeasure Λ
  have hfin : μ Set.univ < ⊤ := isCompact_univ.measure_lt_top
  have hint_eq : ∀ g : C(X, ℝ), ∫ φ : X, g φ ∂μ = Λ₀ g := fun g ↦
    RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv g)
  have huniv_real : (μ Set.univ).toReal = 1 := by
    have hint1 : ∫ φ : X, ((1 : C(X, ℝ)) φ) ∂μ = 1 := by
      rw [hint_eq 1]; dsimp only [Λ₀]; exact div_self (ne_of_gt hneg_f1_pos)
    simpa [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real_def] using hint1
  have hprob : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨by rw [← ENNReal.ofReal_toReal (ne_of_lt hfin), huniv_real, ENNReal.ofReal_one]⟩
  refine ⟨μ, hprob, hreg, fun w₁ w₂ A hA ↦ ?_⟩
  let g : C(X, ℝ) :=
    ⟨fun φ ↦ P w₁ w₂ A - K * totalVarEvalProximity τ φ.1 w₁ w₂ A,
      continuous_const.sub (continuous_const.mul
        (continuous_evalClosedBall_totalVar G τ hD v₀ w₁ w₂ A))⟩
  have hfg : 0 ≤ f g := hu_eq0 ▸ hu_le g (subset_convexHull ℝ S₀ ⟨w₁, w₂, A, hA, fun _ ↦ rfl⟩)
  have hΛg : ∫ φ : X, g φ ∂μ ≤ 0 := by
    rw [hint_eq g]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hfg) hneg_f1_pos.le
  have hint_tv : MeasureTheory.Integrable (fun φ : X ↦ totalVarEvalProximity τ φ.1 w₁ w₂ A) μ := by
    refine (MeasureTheory.integrable_const (walkDist τ w₁ w₂)).mono'
      (continuous_evalClosedBall_totalVar G τ hD v₀ w₁ w₂ A).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (totalVarEvalProximity_nonneg τ φ.1 w₁ w₂ A)]
    exact (totalVarEvalProximity_le_norm_mul_walkDist τ hD φ.1 w₁ w₂ A).trans
      ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp φ.2)
        (walkDist_nonneg τ _ _)).trans_eq (one_mul _))
  have hint_expand : ∫ φ : X, g φ ∂μ =
      P w₁ w₂ A - K * ∫ φ : X, totalVarEvalProximity τ φ.1 w₁ w₂ A ∂μ := by
    change ∫ φ : X, (P w₁ w₂ A - K * totalVarEvalProximity τ φ.1 w₁ w₂ A) ∂μ = _
    rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const _) (hint_tv.const_mul K),
      MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.real_def, huniv_real, one_smul]
  linarith

/-- **Lemma 4.3 (finite convex-combination form, lines 638–685)**: if $P$ is a
$1$-concave proximity with constant $K > 0$, then for every finite collection
$(w^1_1, w^2_1, A_1), \dots, (w^1_n, w^2_n, A_n)$ with $A_k \in \Sigma_0$, there exist $m \ge 1$,
convex weights $\lambda_1, \dots, \lambda_m \ge 0$ ($\sum_j \lambda_j = 1$), and evaluations
$\varphi_1, \dots, \varphi_m \in B_{E(G)}$ ($\|\varphi_j\|_{\mathrm{Lip}} \le 1$) dominating
$P(w^1_k, w^2_k, A_k)$ simultaneously for all $k \in \{1, \dots, n\}$. -/
theorem exists_convex_eval_le_of_oneConcave (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (m₀ : MeasurableSpace ℕ)
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} {K : ℝ}
    (h1c : IsOneConcaveProximity τ v₀ m₀ P K)
    (n : ℕ) (w₁ w₂ : Fin n → GraphWalk G) (A : Fin n → Set ℕ)
    (hA : ∀ k : Fin n, MeasurableSet[m₀] (A k)) :
    ∃ (m : ℕ) (lam : Fin m → ℝ) (φ : Fin m → GraphEval G v₀),
      (∀ j : Fin m, 0 ≤ lam j) ∧ (∑ j : Fin m, lam j = 1) ∧
      (∀ j : Fin m, ‖φ j‖ ≤ 1) ∧
      ∀ k : Fin n, P (w₁ k) (w₂ k) (A k) ≤
        K * ∑ j : Fin m, lam j * totalVarEvalProximity τ (φ j) (w₁ k) (w₂ k) (A k) := by
  let X := Metric.closedBall (0 : GraphEval G v₀) 1
  let _ : TopologicalSpace X := evalClosedBallTopology G τ v₀
  have _ : CompactSpace X := compactSpace_evalClosedBall G τ hD v₀
  let v : X → (Fin n → ℝ) := fun ψ k ↦
    P (w₁ k) (w₂ k) (A k) - K * totalVarEvalProximity τ ψ.1 (w₁ k) (w₂ k) (A k)
  let Cone : Set (Fin n → ℝ) := { y : Fin n → ℝ | ∀ k : Fin n, 0 ≤ y k }
  have hS_conv : Convex ℝ (convexHull ℝ (Set.range v) + Cone) :=
    (convex_convexHull ℝ (Set.range v)).add fun y hy z hz a b ha hb _ k ↦
      add_nonneg (mul_nonneg ha (hy k)) (mul_nonneg hb (hz k))
  have hv_comp : IsCompact (Set.range v) :=
    isCompact_range (continuous_pi fun k ↦ continuous_const.sub
      (continuous_const.mul (continuous_evalClosedBall_totalVar G τ hD v₀ (w₁ k) (w₂ k) (A k))))
  have hCone_closed : IsClosed Cone := by
    have heq : Cone = ⋂ k : Fin n, { y : Fin n → ℝ | 0 ≤ y k } := by ext y; simp [Cone]
    rw [heq]; exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
  have hHull_comp : IsCompact (convexHull ℝ (Set.range v)) :=
    hv_comp.convexHull
  have hHullCone_closed : IsClosed (convexHull ℝ (Set.range v) + Cone) := by
    refine isSeqClosed_iff_isClosed.mp fun u y hu hy ↦ ?_
    choose k hk c hc huc using hu
    obtain ⟨k₀, hk₀, φ, hφ_mono, hk_tendsto⟩ := hHull_comp.isSeqCompact hk
    have hc_tendsto : Filter.Tendsto (fun m ↦ c (φ m)) Filter.atTop (nhds (y - k₀)) := by
      have heq : (fun m ↦ c (φ m)) = fun m ↦ u (φ m) - k (φ m) := by
        ext m j; simp [← huc (φ m)]
      rw [heq]; exact (hy.comp hφ_mono.tendsto_atTop).sub hk_tendsto
    exact ⟨k₀, hk₀, y - k₀, hCone_closed.mem_of_tendsto hc_tendsto
      (Filter.Eventually.of_forall fun m ↦ hc (φ m)), by ext j; simp⟩
  have hzero_mem : (0 : Fin n → ℝ) ∈ convexHull ℝ (Set.range v) + Cone := by
    by_contra hzero
    obtain ⟨f, u, hfu0, hfuS⟩ :=
      geometric_hahn_banach_point_closed hS_conv hHullCone_closed hzero
    rw [map_zero] at hfu0
    let x0 : X := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    have hfv0 : u < f (v x0) := hfuS (v x0)
      ⟨v x0, subset_convexHull ℝ (Set.range v) ⟨x0, rfl⟩, 0, fun _ ↦ le_rfl, by simp⟩
    have hf_single_nonneg : ∀ k : Fin n, 0 ≤ f (Pi.single k 1) := fun k ↦ by
      by_contra hneg; push Not at hneg
      let c : ℝ := (f (v x0) - u) / (-f (Pi.single k 1)) + 1
      have hc_pos : 0 < c := div_pos (by linarith) (by linarith) |>.trans (lt_add_one _)
      have hvc_mem : v x0 + c • Pi.single k 1 ∈ convexHull ℝ (Set.range v) + Cone := by
        refine ⟨v x0, subset_convexHull ℝ (Set.range v) ⟨x0, rfl⟩,
          c • Pi.single k 1, fun j ↦ ?_, rfl⟩
        by_cases hjk : j = k <;> simp [hjk, hc_pos.le]
      have hlt := hfuS (v x0 + c • Pi.single k 1) hvc_mem
      rw [map_add, map_smul, smul_eq_mul] at hlt
      have hcalc : c * f (Pi.single k 1) = -(f (v x0) - u) + f (Pi.single k 1) := by
        dsimp only [c]
        calc ((f (v x0) - u) / (-f (Pi.single k 1)) + 1) * f (Pi.single k 1)
          _ = -((f (v x0) - u) / (-f (Pi.single k 1)) * (-f (Pi.single k 1))) +
                f (Pi.single k 1) := by ring
          _ = -(f (v x0) - u) + f (Pi.single k 1) := by rw [div_mul_cancel₀ _ (by linarith)]
      linarith
    have hf_expand : ∀ y : Fin n → ℝ, f y = ∑ k : Fin n, y k * f (Pi.single k 1) := fun y ↦ by
      have hy_sum : y = ∑ k : Fin n, y k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hy_sum, map_sum]
      congr 1 with k; rw [map_smul, smul_eq_mul]
    let σ : ℝ := ∑ k : Fin n, f (Pi.single k 1)
    have hσ_nonneg : 0 ≤ σ := Finset.sum_nonneg fun k _ ↦ hf_single_nonneg k
    have hσ_pos : 0 < σ := by
      by_contra hσ0
      have hall0 : ∀ k ∈ (Finset.univ : Finset (Fin n)), f (Pi.single k 1) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hf_single_nonneg k).mp
          (le_antisymm (not_lt.mp hσ0) hσ_nonneg)
      have hfv00 : f (v x0) = 0 := by
        rw [hf_expand]; exact Finset.sum_eq_zero fun k hk ↦ by simp [hall0 k hk]
      linarith
    let α : Fin n → ℝ := fun k ↦ f (Pi.single k 1) / σ
    have hα_nonneg : ∀ k : Fin n, 0 ≤ α k := fun k ↦ div_nonneg (hf_single_nonneg k) hσ_pos.le
    have hα_sum : ∑ k : Fin n, α k = 1 := by
      rw [← Finset.sum_div]; exact div_self (ne_of_gt hσ_pos)
    let Sα := { r : ℝ | ∃ ψ : GraphEval G v₀, ‖ψ‖ ≤ 1 ∧
      r = ∑ k : Fin n, α k * totalVarEvalProximity τ ψ (w₁ k) (w₂ k) (A k) }
    have hSα_ne : Sα.Nonempty :=
      ⟨0, 0, by simp, by simp [totalVarEvalProximity_def, LipZeroMap.zero_apply]⟩
    have hSα_bound : sSup Sα ≤
        ((∑ k : Fin n, α k * P (w₁ k) (w₂ k) (A k)) - u / σ) / K := by
      refine csSup_le hSα_ne ?_
      rintro _ ⟨ψ, hψ, rfl⟩
      let ψ' : X := ⟨ψ, mem_closedBall_zero_iff.mpr hψ⟩
      have hlt := hfuS (v ψ') ⟨v ψ', subset_convexHull ℝ (Set.range v) ⟨ψ', rfl⟩,
        0, fun _ ↦ le_rfl, by simp⟩
      rw [hf_expand] at hlt
      have hsum_eq : (∑ k : Fin n, α k * v ψ' k) * σ =
          ∑ k : Fin n, v ψ' k * f (Pi.single k 1) := by
        simp only [α, Finset.sum_mul]; congr 1 with k
        calc f (Pi.single k 1) / σ * v ψ' k * σ
          _ = f (Pi.single k 1) / σ * σ * v ψ' k := by ring
          _ = v ψ' k * f (Pi.single k 1) := by rw [div_mul_cancel₀ _ (ne_of_gt hσ_pos), mul_comm]
      have hsep : u / σ ≤ ∑ k : Fin n, α k * v ψ' k := (div_le_iff₀ hσ_pos).mpr (by linarith)
      simp only [v, mul_sub, Finset.sum_sub_distrib] at hsep
      have hmul_sum :
          (∑ k : Fin n, α k * (K * totalVarEvalProximity τ ψ (w₁ k) (w₂ k) (A k))) =
          K * ∑ k : Fin n, α k * totalVarEvalProximity τ ψ (w₁ k) (w₂ k) (A k) := by
        rw [Finset.mul_sum]; congr 1 with k; ring
      rw [le_div_iff₀ h1c.1]
      linarith [mul_comm K (∑ k : Fin n, α k * totalVarEvalProximity τ ψ (w₁ k) (w₂ k) (A k))]
    have hconv_ineq := oneConcave_real_convex_comb τ hD h1c n w₁ w₂ A hA α hα_nonneg hα_sum
    have huσ_pos : 0 < u / σ := div_pos hfu0 hσ_pos
    have hcontra : (∑ k : Fin n, α k * P (w₁ k) (w₂ k) (A k)) ≤
        (∑ k : Fin n, α k * P (w₁ k) (w₂ k) (A k)) - u / σ := by
      calc (∑ k : Fin n, α k * P (w₁ k) (w₂ k) (A k))
        _ ≤ K * sSup Sα := hconv_ineq
        _ ≤ K * (((∑ k : Fin n, α k * P (w₁ k) (w₂ k) (A k)) - u / σ) / K) :=
          mul_le_mul_of_nonneg_left hSα_bound h1c.1.le
        _ = (∑ k : Fin n, α k * P (w₁ k) (w₂ k) (A k)) - u / σ :=
          mul_div_cancel₀ _ (ne_of_gt h1c.1)
    linarith
  rcases hzero_mem with ⟨y, hy_hull, c, hc_cone, hyc_eq⟩
  obtain ⟨ι, _instFin, w, z, hw_nonneg, hw_sum, hz_mem, hy_eq⟩ :=
    mem_convexHull_iff_exists_fintype.mp hy_hull
  let m : ℕ := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let lam : Fin m → ℝ := fun j ↦ w (e j)
  choose φ_raw hφ_raw_eq using fun i : ι ↦ hz_mem i
  let φ : Fin m → GraphEval G v₀ := fun j ↦ (φ_raw (e j)).1
  refine ⟨m, lam, φ, fun j ↦ hw_nonneg (e j), (Equiv.sum_comp e w).trans hw_sum,
    fun j ↦ mem_closedBall_zero_iff.mp (φ_raw (e j)).2, fun k ↦ ?_⟩
  have hyk : y k + c k = 0 := congrFun hyc_eq k
  have hyk_le : y k ≤ 0 := by linarith [hc_cone k]
  have hyk_expand : y k = ∑ j : Fin m, lam j *
      (P (w₁ k) (w₂ k) (A k) - K * totalVarEvalProximity τ (φ j) (w₁ k) (w₂ k) (A k)) := by
    rw [← hy_eq, Finset.sum_apply, ← Equiv.sum_comp e]
    congr 1 with j; simp only [lam, φ, Pi.smul_apply, smul_eq_mul, ← hφ_raw_eq (e j), v]
  simp only [hyk_expand, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hyk_le
  rw [(Equiv.sum_comp e w).trans hw_sum, one_mul] at hyk_le
  have hmul_sum : (∑ j : Fin m, lam j * (K * totalVarEvalProximity τ (φ j) (w₁ k) (w₂ k) (A k))) =
      K * ∑ j : Fin m, lam j * totalVarEvalProximity τ (φ j) (w₁ k) (w₂ k) (A k) := by
    rw [Finset.mul_sum]; congr 1 with j; ring
  linarith

/-! #### Theorem 4.5 and Remark 4.6 -/

private theorem evalClosedBall_abs_sub_le {v₀ : V} {D : ℕ} (hD : IsGraphBounded G D)
    (u v : V) (φ : Metric.closedBall (0 : GraphEval G v₀) 1) :
    |φ.1 (.ofVert u) - φ.1 (.ofVert v)| ≤ 2 * (D : ℝ) := by
  have hφ1 : ‖φ.1‖ ≤ 1 := mem_closedBall_zero_iff.mp φ.2
  have h1 : |φ.1 (.ofVert u)| ≤ (D : ℝ) :=
    (eval_apply_abs_le_diam φ.1 hD u).trans
      ((mul_le_mul_of_nonneg_right hφ1 (Nat.cast_nonneg D)).trans_eq (one_mul _))
  have h2 : |φ.1 (.ofVert v)| ≤ (D : ℝ) :=
    (eval_apply_abs_le_diam φ.1 hD v).trans
      ((mul_le_mul_of_nonneg_right hφ1 (Nat.cast_nonneg D)).trans_eq (one_mul _))
  exact (abs_sub _ _).trans (by linarith)

private theorem integrable_evalClosedBall_abs_sub (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V)
    (μ : @MeasureTheory.Measure (Metric.closedBall (0 : GraphEval G v₀) 1)
      (@borel _ (evalClosedBallTopology G τ v₀)))
    [MeasureTheory.IsFiniteMeasure μ] (u v : V) :
    let _ : TopologicalSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
      evalClosedBallTopology G τ v₀
    let _ : MeasurableSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
      @borel _ (evalClosedBallTopology G τ v₀)
    MeasureTheory.Integrable (fun φ : Metric.closedBall (0 : GraphEval G v₀) 1 ↦
      |φ.1 (.ofVert u) - φ.1 (.ofVert v)|) μ := by
  let _ : TopologicalSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
    evalClosedBallTopology G τ v₀
  let _ : MeasurableSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
    @borel _ (evalClosedBallTopology G τ v₀)
  have _ : BorelSpace (Metric.closedBall (0 : GraphEval G v₀) 1) := ⟨rfl⟩
  have hcont : Continuous (fun φ : Metric.closedBall (0 : GraphEval G v₀) 1 ↦
      |φ.1 (.ofVert u) - φ.1 (.ofVert v)|) :=
    ((continuous_evalClosedBall_vertex G τ v₀ u).sub
      (continuous_evalClosedBall_vertex G τ v₀ v)).abs
  exact (MeasureTheory.integrable_const (2 * (D : ℝ))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun φ ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact evalClosedBall_abs_sub_le hD u v φ)

/-- **Theorem 4.5 (Global Pietsch Representation, lines 736–773)**:
for every non-negative additive $1$-concave proximity $P$ with constant $K > 0$ on an arbitrary
sub-$\sigma$-algebra `m₀ : MeasurableSpace ℕ`, there exists a regular Borel probability measure
$\mu$ on $B_{E(G)}$ such that for every pair of walks $w_1, w_2 \in W(G)$, there exists a
sequence $(s_i^{w_1, w_2})_i$ with $0 \le s_i^{w_1, w_2} \le K$ satisfying
$P(w_1, w_2, A) = \sum_{i \in A} \tau_i s_i^{w_1, w_2}
  \int_{B_{E(G)}} |\varphi(w_1(i)) - \varphi(w_2(i))| \, d\mu(\varphi)$
for all $A \in \Sigma_0$. -/
theorem exists_pietsch_seq_rep_of_oneConcave (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (m₀ : MeasurableSpace ℕ)
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} {K : ℝ}
    (hprox : IsProximity τ hD v₀ m₀ P)
    (hnonneg : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A → 0 ≤ P w₁ w₂ A)
    (hadd : IsAdditiveProximity m₀ P)
    (h1c : IsOneConcaveProximity τ v₀ m₀ P K) :
    let _ : TopologicalSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
      evalClosedBallTopology G τ v₀
    let _ : MeasurableSpace (Metric.closedBall (0 : GraphEval G v₀) 1) :=
      evalClosedBallMeasurableSpace G τ v₀
    ∃ μ : MeasureTheory.Measure (Metric.closedBall (0 : GraphEval G v₀) 1),
      MeasureTheory.IsProbabilityMeasure μ ∧
      μ.Regular ∧
      ∀ w₁ w₂ : GraphWalk G, ∃ s : ℕ → ℝ,
        (∀ i : ℕ, 0 ≤ s i ∧ s i ≤ K) ∧
        ∀ A : Set ℕ, MeasurableSet[m₀] A →
          P w₁ w₂ A = ∑' i : ℕ, @ite ℝ (i ∈ A) (Classical.propDecidable _)
            (τ i * s i * ∫ φ : Metric.closedBall (0 : GraphEval G v₀) 1,
              |φ.1 (.ofVert (w₁ i)) - φ.1 (.ofVert (w₂ i))| ∂μ) 0 := by
  classical
  let X := Metric.closedBall (0 : GraphEval G v₀) 1
  let _ : TopologicalSpace X := evalClosedBallTopology G τ v₀
  let _ : MeasurableSpace X := @borel X (evalClosedBallTopology G τ v₀)
  have _ : CompactSpace X := compactSpace_evalClosedBall G τ hD v₀
  have _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ, hprob, hreg, hdom_int⟩ :=
    exists_probMeasure_eval_le_of_oneConcave τ hD v₀ m₀ hprox h1c
  have _ : MeasureTheory.IsProbabilityMeasure μ := hprob
  refine ⟨μ, hprob, hreg, fun w₁ w₂ ↦ ?_⟩
  let w : ℕ → ℝ := fun i ↦ τ i * ∫ φ : X, |φ.1 (.ofVert (w₁ i)) - φ.1 (.ofVert (w₂ i))| ∂μ
  have hw_nonneg : ∀ i : ℕ, 0 ≤ w i := fun i ↦
    mul_nonneg (τ.nonneg i) (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)
  have hint_le : ∀ i : ℕ, ∫ φ : X, |φ.1 (.ofVert (w₁ i)) - φ.1 (.ofVert (w₂ i))| ∂μ ≤
      2 * (D : ℝ) := fun i ↦ by
    calc ∫ φ : X, |φ.1 (.ofVert (w₁ i)) - φ.1 (.ofVert (w₂ i))| ∂μ
      _ ≤ ∫ _ : X, (2 * (D : ℝ)) ∂μ := MeasureTheory.integral_mono
          (integrable_evalClosedBall_abs_sub τ hD v₀ μ (w₁ i) (w₂ i))
          (MeasureTheory.integrable_const _) (evalClosedBall_abs_sub_le hD (w₁ i) (w₂ i))
      _ = 2 * (D : ℝ) := by
        rw [MeasureTheory.integral_const, MeasureTheory.Measure.real_def,
          MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul]
  have hw_sum : Summable w := Summable.of_nonneg_of_le hw_nonneg
    (fun i ↦ (mul_le_mul_of_nonneg_left (hint_le i) (τ.nonneg i)).trans_eq (by ring))
    (τ.summable.mul_left (2 * (D : ℝ)))
  have hdom_w : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      P w₁ w₂ A ≤ K * ∑' i : ℕ, if i ∈ A then w i else 0 := fun A hA ↦ by
    let F : ℕ → X → ℝ := fun i φ ↦
      if i ∈ A then τ i * |φ.1 (.ofVert (w₁ i)) - φ.1 (.ofVert (w₂ i))| else 0
    have hF_int : ∀ i : ℕ, MeasureTheory.Integrable (F i) μ := fun i ↦ by
      by_cases hi : i ∈ A
      · simp only [F, hi, ↓reduceIte]
        exact (integrable_evalClosedBall_abs_sub τ hD v₀ μ (w₁ i) (w₂ i)).const_mul (τ i)
      · simp only [F, hi, ↓reduceIte]; exact MeasureTheory.integrable_zero X ℝ μ
    have hF_sum : Summable fun i : ℕ ↦ ∫ φ : X, ‖F i φ‖ ∂μ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun i ↦ ?_) (τ.summable.mul_left (2 * (D : ℝ)))
      by_cases hi : i ∈ A
      · have hnorm_eq : (fun φ : X ↦ ‖F i φ‖) =
            fun φ : X ↦ τ i * |φ.1 (.ofVert (w₁ i)) - φ.1 (.ofVert (w₂ i))| := funext fun φ ↦ by
          simp only [F, hi, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ.nonneg i),
            abs_abs]
        rw [hnorm_eq, MeasureTheory.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hint_le i) (τ.nonneg i)).trans_eq (by ring)
      · simp only [F, hi, ↓reduceIte, norm_zero]
        rw [MeasureTheory.integral_zero]
        exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg D)) (τ.nonneg i)
    have hint_eq_tsum :
        (∫ φ : X, totalVarEvalProximity τ φ.1 w₁ w₂ A ∂μ) =
          ∑' i : ℕ, if i ∈ A then w i else 0 := by
      have h1 : (fun φ : X ↦ totalVarEvalProximity τ φ.1 w₁ w₂ A) = fun φ : X ↦ ∑' i : ℕ, F i φ :=
        funext fun φ ↦ totalVarEvalProximity_def τ φ.1 w₁ w₂ A
      rw [h1, (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum).symm]
      congr 1 with i
      by_cases hi : i ∈ A
      · simp only [F, hi, ↓reduceIte, w, MeasureTheory.integral_const_mul]
      · simp [F, hi]
    rw [← hint_eq_tsum]
    exact hdom_int w₁ w₂ A hA
  obtain ⟨s, hs_bound, hrep⟩ := exists_nonneg_density_of_dominated_additive
    (fun A B hA hB hd ↦ hadd w₁ w₂ A B hA hB hd) (fun A hA ↦ hnonneg w₁ w₂ A hA)
    hw_nonneg hw_sum h1c.1.le hdom_w
  refine ⟨s, hs_bound, fun A hA ↦ ?_⟩
  rw [hrep A hA]
  congr 1 with i
  split_ifs
  · dsimp only [w]; ring
  · rfl

/-- **Theorem 4.5 (single-evaluation specialization, lines 736–773)**:
whenever a non-negative additive proximity $P$ on an arbitrary sub-$\sigma$-algebra
`m₀ : MeasurableSpace ℕ` is dominated by $K \, \nu_{\varphi_0}$ for a unit-norm evaluation
$\varphi_0 \in B_{E(G)}$, for every $w_1, w_2 \in W(G)$ there exists a sequence $(s_i^{w_1, w_2})_i$
with $0 \le s_i^{w_1, w_2} \le K$ such that
$P(w_1, w_2, A) = \sum_{i \in A} \tau_i s_i^{w_1, w_2} |\varphi_0(w_1(i)) - \varphi_0(w_2(i))|$
for all $A \in \Sigma_0$. -/
theorem exists_seq_rep_of_eval_dom_additive (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (m₀ : MeasurableSpace ℕ)
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hnonneg : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A → 0 ≤ P w₁ w₂ A)
    (hadd : IsAdditiveProximity m₀ P)
    (φ₀ : GraphEval G v₀) (hφ₀_norm : ‖φ₀‖ ≤ 1)
    (hφ₀_dom : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A →
      P w₁ w₂ A ≤ K * totalVarEvalProximity τ φ₀ w₁ w₂ A) :
    ∀ w₁ w₂ : GraphWalk G, ∃ s : ℕ → ℝ,
      (∀ i : ℕ, 0 ≤ s i ∧ s i ≤ K) ∧
      ∀ A : Set ℕ, MeasurableSet[m₀] A →
        P w₁ w₂ A = ∑' i : ℕ, @ite ℝ (i ∈ A) (Classical.propDecidable _)
          (τ i * s i * |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))|) 0 := by
  classical
  intro w₁ w₂
  let w : ℕ → ℝ := fun i ↦ τ i * |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))|
  have hw_nonneg : ∀ i : ℕ, 0 ≤ w i := fun i ↦ mul_nonneg (τ.nonneg i) (abs_nonneg _)
  have hw_sum : Summable w := by
    refine Summable.of_nonneg_of_le hw_nonneg (fun i ↦ ?_) (τ.summable.mul_left (2 * (D : ℝ)))
    have h1 : |φ₀ (.ofVert (w₁ i))| ≤ (D : ℝ) :=
      (eval_apply_abs_le_diam φ₀ hD (w₁ i)).trans
        ((mul_le_mul_of_nonneg_right hφ₀_norm (Nat.cast_nonneg D)).trans_eq (one_mul _))
    have h2 : |φ₀ (.ofVert (w₂ i))| ≤ (D : ℝ) :=
      (eval_apply_abs_le_diam φ₀ hD (w₂ i)).trans
        ((mul_le_mul_of_nonneg_right hφ₀_norm (Nat.cast_nonneg D)).trans_eq (one_mul _))
    have hsub : |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))| ≤ 2 * (D : ℝ) :=
      (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hsub (τ.nonneg i)).trans_eq (by ring)
  have hdom : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      P w₁ w₂ A ≤ K * ∑' i : ℕ, if i ∈ A then w i else 0 := fun A hA ↦ by
    simpa only [totalVarEvalProximity_def, w] using hφ₀_dom w₁ w₂ A hA
  obtain ⟨s, hs_bound, hrep⟩ := exists_nonneg_density_of_dominated_additive
    (fun A B hA hB hd ↦ hadd w₁ w₂ A B hA hB hd) (fun A hA ↦ hnonneg w₁ w₂ A hA)
    hw_nonneg hw_sum hK hdom
  refine ⟨s, hs_bound, fun A hA ↦ ?_⟩
  rw [hrep A hA]
  congr 1 with i
  split_ifs
  · dsimp only [w]; ring
  · rfl

/-- **Remark 4.6 (lines 776–784)**: every $1$-concave proximity with constant $K > 0$ on an
arbitrary sub-$\sigma$-algebra `m₀ : MeasurableSpace ℕ` is unconditionally dominated by
$K \, d_\tau(w_1(A), w_2(A)) \le K \, d_\tau(w_1, w_2)$ for all $A \in \Sigma_0$. -/
theorem le_walkDist_of_oneConcave (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) {m₀ : MeasurableSpace ℕ}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} {K : ℝ}
    (h1c : IsOneConcaveProximity τ v₀ m₀ P K)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) (hA : MeasurableSet[m₀] A) :
    P w₁ w₂ A ≤ K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) ∧
    P w₁ w₂ A ≤ K * walkDist τ w₁ w₂ := by
  obtain ⟨m, lam, φ, hlam_nonneg, hlam_sum, hφ_norm, hdom⟩ :=
    exists_convex_eval_le_of_oneConcave τ hD v₀ m₀ h1c 1 (fun _ ↦ w₁) (fun _ ↦ w₂) (fun _ ↦ A)
      (fun _ ↦ hA)
  have h1 : P w₁ w₂ A ≤ K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
    calc P w₁ w₂ A
      _ ≤ K * ∑ j : Fin m, lam j * totalVarEvalProximity τ (φ j) w₁ w₂ A := hdom 0
      _ ≤ K * ∑ j : Fin m, lam j *
            seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) h1c.1.le
        refine mul_le_mul_of_nonneg_left ?_ (hlam_nonneg j)
        exact (totalVarEvalProximity_le_norm_mul_seqGraphDist τ hD (φ j) w₁ w₂ A).trans
          ((mul_le_mul_of_nonneg_right (hφ_norm j)
            (seqGraphDist_nonneg τ _ _)).trans_eq (one_mul _))
      _ = K * ((∑ j : Fin m, lam j) *
            seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)) := by
        rw [← Finset.sum_mul]
      _ = K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
        rw [hlam_sum, one_mul]
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left
    (seqGraphDist_walkRestrict_le_walkDist τ hD v₀ w₁ w₂ A) h1c.1.le)⟩

/-- Non-vacuity witness for the joint hypotheses of `exists_probMeasure_eval_le_of_oneConcave`
and `exists_pietsch_seq_rep_of_oneConcave` on the complete graph $K_2$ (`SimpleGraph (Fin 2)`). -/
theorem oneConcaveRepresentation_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (hconn : Fact G.Connected) (D : ℕ)
      (hD : IsGraphBounded G D) (τ : WeightSeq) (v₀ : V) (m₀ : MeasurableSpace ℕ)
      (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) (K : ℝ),
      Nontrivial V ∧
      @IsProximity V G hconn τ D hD v₀ m₀ P ∧
      (∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A → 0 ≤ P w₁ w₂ A) ∧
      IsAdditiveProximity m₀ P ∧
      @IsOneConcaveProximity V G hconn τ v₀ m₀ P K ∧
      ∃ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A ∧ 0 < P w₁ w₂ A := by
  have hconn : Fact (⊤ : SimpleGraph (Fin 2)).Connected := ⟨SimpleGraph.connected_top⟩
  have hd01 : (⊤ : SimpleGraph (Fin 2)).dist 0 1 = 1 :=
    (⊤ : SimpleGraph (Fin 2)).dist_eq_one_iff_adj.mpr (by decide)
  have hd10 : (⊤ : SimpleGraph (Fin 2)).dist 1 0 = 1 :=
    (⊤ : SimpleGraph (Fin 2)).dist_eq_one_iff_adj.mpr (by decide)
  have hD : IsGraphBounded (⊤ : SimpleGraph (Fin 2)) 1 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp [hd01, hd10]
  have hstep : ∀ x y : (⊤ : SimpleGraph (Fin 2)).WithGraphDist,
      |(if x.toVert = 0 then (0 : ℝ) else 1) - (if y.toVert = 0 then 0 else 1)| ≤
        1 * dist x y := fun ⟨x⟩ ⟨y⟩ ↦ by
    fin_cases x <;> fin_cases y <;>
      (rw [@SimpleGraph.dist_withGraphDist (Fin 2) ⊤ hconn, SimpleGraph.realDist_def]
       norm_num [hd01, hd10])
  let φ₀ : GraphEval (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2) :=
    LipZeroMap.mkOfIsLipschitz
      (fun x : (⊤ : SimpleGraph (Fin 2)).WithGraphDist ↦ if x.toVert = 0 then (0 : ℝ) else 1)
      (Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦
        (Real.dist_eq _ _).trans_le (hstep x y)⟩)
      rfl
  have hφ₀_norm : ‖φ₀‖ ≤ 1 := by
    rw [LipZeroMap.norm_def]
    exact Metric.lipschitzSeminorm_le_of_forall zero_le_one hstep
  let P := totalVarEvalProximity WeightSeq.geometricTwo φ₀
  have hpack :=
    totalVarEvalProximity_isProximity_and_countablyAdditive WeightSeq.geometricTwo hD ⊤ φ₀
  have h1c : IsOneConcaveProximity WeightSeq.geometricTwo (0 : Fin 2) ⊤ P 1 := by
    refine ⟨zero_lt_one, fun n w₁ w₂ A _ ↦ ?_⟩
    rw [one_mul]
    exact le_csSup (bddAbove_fin_totalVar_sum WeightSeq.geometricTwo hD n w₁ w₂ A)
      ⟨φ₀, hφ₀_norm, rfl⟩
  have hpos : 0 < P (GraphWalk.const 0) (GraphWalk.const 1) Set.univ := by
    have hts := WeightSeq.geometricTwo.tsum_eq_one
    simp only [WeightSeq.geometricTwo_apply] at hts
    have heq : P (GraphWalk.const 0) (GraphWalk.const 1) Set.univ = 1 := by
      simpa [P, totalVarEvalProximity_def, φ₀] using hts
    linarith
  exact ⟨Fin 2, ⊤, hconn, 1, hD, WeightSeq.geometricTwo, 0, ⊤, P, 1, inferInstance,
    hpack.1, fun w₁ w₂ A _ ↦ totalVarEvalProximity_nonneg _ _ _ _ _, hpack.2.1, h1c,
    GraphWalk.const 0, GraphWalk.const 1, Set.univ, trivial, hpos⟩

end OneConcaveRepresentation

end Papers.arxiv_2508_19709
