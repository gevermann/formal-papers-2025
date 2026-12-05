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

public import Papers.arxiv_2508_19709.Proximities

import Mathlib.SetTheory.Cardinal.Basic

/-!
# Counterexamples to Single-Evaluation Domination and Representation

This module formalizes Case-2 refutations of the literal single-evaluation forms of Lemma 4.3
(`\label{1conca}`, `arXivMetWalks.tex` lines 638–685) and Theorem 4.5 (`\label{main1con}`,
lines 736–773) in R. Arnau, A. González Cortés, E. A. Sánchez Pérez, and S. Sanjuan,
*Metric spaces of walks and Lipschitz duality on graphs* (`arXiv:2508.19709v1`), under all
standing and local hypotheses and under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_19709.refute_lemma4_3_and_theorem4_5_finite_K4`: for every weight sequence
  `τ : WeightSeq`, on $K_4$ (`⊤ : SimpleGraph (Fin 4)`), $P(w_1, w_2, A) =
  \frac{2}{3} d_\tau(w_1(A), w_2(A))$ is a non-negative, countably additive, $1$-concave proximity
  with constant $K = 1$, yet fails literal Lemma 4.3 and literal Theorem 4.5 with $K = 1$.
- `Papers.arxiv_2508_19709.refute_lemma4_3_and_theorem4_5_powerset_real`: for every weight
  sequence `τ : WeightSeq`, on $K_{\mathcal{P}(\mathbb{R})}$ (`⊤ : SimpleGraph (Set ℝ)`),
  $P(w_1, w_2, A) = \frac{1}{3} d_\tau(w_1(A), w_2(A))$ is a non-negative, countably additive,
  $1$-concave proximity with constant $K = 1$, yet fails single-evaluation domination and
  sequential representation for all $K' \in \mathbb{R}$ and $\varphi_0 \in B_{E(G)}$ by
  `Cardinal.cantor`.
- `Papers.arxiv_2508_19709.oneConcaveErrata_nonvacuous`: unconditional standing-hypothesis
  non-vacuity witness on $K_4$ with `WeightSeq.geometricTwo`.
-/

public section

namespace Papers.arxiv_2508_19709

open Filter Function Metric Set Topology
open scoped BigOperators MeasureTheory NNReal

/-! ### Complete Graphs and Scaled Restricted Walk Proximities -/

section ScaledWalkProximity

private theorem isGraphBounded_top_one (V : Type*) :
    IsGraphBounded (⊤ : SimpleGraph V) 1 := fun u v ↦ by
  by_cases huv : u = v
  · subst huv; simp
  · exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr huv :
      (⊤ : SimpleGraph V).dist u v = 1).le

private noncomputable def scaledWalkDist {V : Type*} (G : SimpleGraph V) (τ : WeightSeq)
    (v₀ : V) (c : ℝ) (w₁ w₂ : GraphWalk G) (A : Set ℕ) : ℝ :=
  c * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)

private theorem scaledWalkDist_nonneg {V : Type*} (G : SimpleGraph V) (τ : WeightSeq)
    (v₀ : V) {c : ℝ} (hc : 0 ≤ c) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    0 ≤ scaledWalkDist G τ v₀ c w₁ w₂ A :=
  mul_nonneg hc (seqGraphDist_nonneg τ _ _)

private theorem seqGraphDist_sub_le {V : Type*} {G : SimpleGraph V} [Fact G.Connected]
    (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D) (a b c d : ℕ → V) :
    seqGraphDist G τ a b - seqGraphDist G τ c d ≤
      seqGraphDist G τ a c + seqGraphDist G τ b d := by
  have h1 : seqGraphDist G τ a b ≤ seqGraphDist G τ a c + seqGraphDist G τ c b :=
    seqGraphDist_triangle τ hD a c b
  have h2 : seqGraphDist G τ c b ≤ seqGraphDist G τ c d + seqGraphDist G τ d b :=
    seqGraphDist_triangle τ hD c d b
  refine sub_le_iff_le_add.mpr ?_
  calc seqGraphDist G τ a b
    _ ≤ seqGraphDist G τ a c + seqGraphDist G τ c b := h1
    _ ≤ seqGraphDist G τ a c + (seqGraphDist G τ c d + seqGraphDist G τ d b) :=
      add_le_add_right h2 _
    _ = seqGraphDist G τ a c + seqGraphDist G τ b d + seqGraphDist G τ c d := by
      rw [seqGraphDist_comm τ d b]; ring

private theorem scaledWalkDist_isProximity {V : Type*} (G : SimpleGraph V) [Fact G.Connected]
    (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D) (v₀ : V) {c : ℝ} (hc : 0 ≤ c) :
    IsProximity τ hD v₀ ⊤ (scaledWalkDist G τ v₀ c) := by
  refine fun A _ ↦ ⟨fun w₁ w₂ u₁ u₂ hw₁ hw₂ ↦ ?_, ?_, fun w ↦ by
    simp [scaledWalkDist, seqGraphDist_self]⟩
  · simp only [scaledWalkDist, hw₁, hw₂]
  · let _ : MetricSpace (GraphWalk G) := walkMetricSpace τ hD
    refine Metric.continuous_iff.mpr fun ⟨w₁, w₂⟩ ε hε ↦
      ⟨ε / (2 * (c + 1)), div_pos hε (by positivity), fun ⟨u₁, u₂⟩ hdist ↦ ?_⟩
    have hd1 : walkDist τ u₁ w₁ < ε / (2 * (c + 1)) := by
      simpa only [walkMetricSpace_dist] using (le_max_left _ _).trans_lt hdist
    have hd2 : walkDist τ u₂ w₂ < ε / (2 * (c + 1)) := by
      simpa only [walkMetricSpace_dist] using (le_max_right _ _).trans_lt hdist
    have htri : |seqGraphDist G τ (walkRestrict v₀ u₁ A) (walkRestrict v₀ u₂ A) -
          seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)| ≤
        walkDist τ u₁ w₁ + walkDist τ u₂ w₂ := by
      have hle1 := seqGraphDist_walkRestrict_le_walkDist τ hD v₀ u₁ w₁ A
      have hle2 := seqGraphDist_walkRestrict_le_walkDist τ hD v₀ u₂ w₂ A
      have hle1' : seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ u₁ A) ≤
          walkDist τ u₁ w₁ := by
        rw [seqGraphDist_comm]; exact hle1
      have hle2' : seqGraphDist G τ (walkRestrict v₀ w₂ A) (walkRestrict v₀ u₂ A) ≤
          walkDist τ u₂ w₂ := by
        rw [seqGraphDist_comm]; exact hle2
      have hs1 : seqGraphDist G τ (walkRestrict v₀ u₁ A) (walkRestrict v₀ u₂ A) -
          seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) ≤
          walkDist τ u₁ w₁ + walkDist τ u₂ w₂ :=
        (seqGraphDist_sub_le τ hD (walkRestrict v₀ u₁ A) (walkRestrict v₀ u₂ A)
          (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)).trans (add_le_add hle1 hle2)
      have hs2 : seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) -
          seqGraphDist G τ (walkRestrict v₀ u₁ A) (walkRestrict v₀ u₂ A) ≤
          walkDist τ u₁ w₁ + walkDist τ u₂ w₂ :=
        (seqGraphDist_sub_le τ hD (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)
          (walkRestrict v₀ u₁ A) (walkRestrict v₀ u₂ A)).trans (add_le_add hle1' hle2')
      exact abs_sub_le_iff.mpr ⟨hs1, hs2⟩
    change |c * seqGraphDist G τ (walkRestrict v₀ u₁ A) (walkRestrict v₀ u₂ A) -
      c * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)| < ε
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    have hwd_nonneg : 0 ≤ walkDist τ u₁ w₁ + walkDist τ u₂ w₂ := by
      rw [walkDist_def, walkDist_def]
      exact add_nonneg (tsum_nonneg fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _))
        (tsum_nonneg fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _))
    calc c * |seqGraphDist G τ (walkRestrict v₀ u₁ A) (walkRestrict v₀ u₂ A) -
          seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A)|
      _ ≤ (c + 1) * (walkDist τ u₁ w₁ + walkDist τ u₂ w₂) :=
        (mul_le_mul_of_nonneg_left htri hc).trans
          (mul_le_mul_of_nonneg_right (by linarith) hwd_nonneg)
      _ < (c + 1) * (ε / (2 * (c + 1)) + ε / (2 * (c + 1))) :=
        mul_lt_mul_of_pos_left (add_lt_add hd1 hd2) (by positivity)
      _ = ε := by field_simp; ring

private theorem summable_ite_seqGraphDist {V : Type*} (G : SimpleGraph V) (τ : WeightSeq)
    {D : ℕ} (hD : IsGraphBounded G D) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    Summable (fun i : ℕ ↦
      @ite ℝ (i ∈ A) (Classical.propDecidable _) (τ i * (G.dist (w₁ i) (w₂ i) : ℝ)) 0) := by
  classical
  refine Summable.of_nonneg_of_le
    (fun i ↦ by by_cases hi : i ∈ A <;> simp [hi, mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)])
    (fun i ↦ by
      split_ifs
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD (w₁ i) (w₂ i)) (τ.nonneg i)
      · exact mul_nonneg (τ.nonneg i) (Nat.cast_nonneg D))
    (τ.summable.mul_right (D : ℝ))

private theorem scaledWalkDist_isAdditive {V : Type*} (G : SimpleGraph V) (τ : WeightSeq)
    {D : ℕ} (hD : IsGraphBounded G D) (v₀ : V) (c : ℝ) :
    IsAdditiveProximity ⊤ (scaledWalkDist G τ v₀ c) := by
  classical
  intro w₁ w₂ A B _ _ hdisj
  simp only [scaledWalkDist, seqGraphDist_walkRestrict_eq, ← mul_add]
  congr 1
  rw [← (summable_ite_seqGraphDist G τ hD w₁ w₂ A).tsum_add
    (summable_ite_seqGraphDist G τ hD w₁ w₂ B)]
  congr 1 with i
  by_cases hiA : i ∈ A
  · simp [hiA, Set.disjoint_left.mp hdisj hiA]
  · by_cases hiB : i ∈ B <;> simp [hiA, hiB]

private theorem scaledWalkDist_countablyAdditive {V : Type*} (G : SimpleGraph V) (τ : WeightSeq)
    {D : ℕ} (hD : IsGraphBounded G D) (v₀ : V) {c : ℝ} (hc : 0 ≤ c)
    (w₁ w₂ : GraphWalk G) (A : ℕ → Set ℕ) (hdisj : Pairwise (Disjoint on A)) :
    scaledWalkDist G τ v₀ c w₁ w₂ (⋃ n : ℕ, A n) =
      ∑' n : ℕ, scaledWalkDist G τ v₀ c w₁ w₂ (A n) := by
  classical
  let M : ℕ → ℝ := fun i ↦ c * (D : ℝ) * τ i
  have hM_nonneg : ∀ i : ℕ, 0 ≤ M i := fun i ↦
    mul_nonneg (mul_nonneg hc (Nat.cast_nonneg D)) (τ.nonneg i)
  have hM_sum : Summable M := τ.summable.mul_left (c * (D : ℝ))
  have hdom : ∀ B : Set ℕ, |scaledWalkDist G τ v₀ c w₁ w₂ B| ≤
      ∑' i : ℕ, @ite ℝ (i ∈ B) (Classical.propDecidable _) (M i) 0 := fun B ↦ by
    rw [abs_of_nonneg (scaledWalkDist_nonneg G τ v₀ hc w₁ w₂ B),
      scaledWalkDist, seqGraphDist_walkRestrict_eq, ← tsum_mul_left]
    have hs2 : Summable (fun i : ℕ ↦ @ite ℝ (i ∈ B) (Classical.propDecidable _) (M i) 0) :=
      Summable.of_nonneg_of_le (fun i ↦ by by_cases hi : i ∈ B <;> simp [hi, hM_nonneg i])
        (fun i ↦ by by_cases hi : i ∈ B <;> simp [hi, hM_nonneg i]) hM_sum
    refine ((summable_ite_seqGraphDist G τ hD w₁ w₂ B).mul_left c).tsum_le_tsum (fun i ↦ ?_) hs2
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte, M]
      have hd_le : (G.dist (w₁ i) (w₂ i) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (hD (w₁ i) (w₂ i))
      calc c * (τ i * (G.dist (w₁ i) (w₂ i) : ℝ))
        _ ≤ c * (τ i * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_le (τ.nonneg i)) hc
        _ = c * (D : ℝ) * τ i := by ring
    · simp [hi]
  exact tsum_iUnion_of_additive_dominated (scaledWalkDist_isAdditive G τ hD v₀ c)
    hM_nonneg hM_sum w₁ w₂ hdom A hdisj

private theorem scaledWalkDist_const_univ_top {V : Type*} (τ : WeightSeq) (v₀ : V) (c : ℝ)
    {u v : V} (huv : u ≠ v) :
    scaledWalkDist (⊤ : SimpleGraph V) τ v₀ c
      (GraphWalk.const u) (GraphWalk.const v) Set.univ = c := by
  simp only [scaledWalkDist, seqGraphDist_walkRestrict_eq, Set.mem_univ, ↓reduceIte,
    GraphWalk.const_apply]
  have hd1 : ((⊤ : SimpleGraph V).dist u v : ℝ) = 1 := by
    exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr huv : (⊤ : SimpleGraph V).dist u v = 1)
  simp [hd1, τ.tsum_eq_one]

end ScaledWalkProximity

/-! ### Constant-Walk Lower Bounds, Indicators, and Averaging 1-Concavity -/

section ConstantWalkAndIndicators

private theorem totalVarEvalProximity_const_univ {V : Type*} {G : SimpleGraph V}
    [Fact G.Connected] (τ : WeightSeq) {v₀ : V} (φ : GraphEval G v₀) (u v : V) :
    totalVarEvalProximity τ φ (GraphWalk.const u) (GraphWalk.const v) Set.univ =
      |φ (.ofVert u) - φ (.ofVert v)| := by
  rw [totalVarEvalProximity_def]; simp [tsum_mul_right, τ.tsum_eq_one]

private theorem outerEvalProximity_const_univ {V : Type*} {G : SimpleGraph V}
    [Fact G.Connected] (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (v₀ : V) (φ : GraphEval G v₀) (u v : V) :
    outerEvalProximity τ v₀ φ (GraphWalk.const u) (GraphWalk.const v) Set.univ =
      |φ (.ofVert u) - φ (.ofVert v)| := by
  rw [outerEvalProximity_def, walkDiffPairingSet_univ τ hD, walkDiffPairing_eq_tsum τ hD]
  simp [tsum_mul_right, τ.tsum_eq_one]

private theorem lower_bound_of_seq_rep_const_univ {V : Type*} {G : SimpleGraph V}
    [Fact G.Connected] (τ : WeightSeq) (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ)
    (K' : ℝ) {v₀ : V} (φ₀ : GraphEval G v₀) (u v : V) (s : ℕ → ℝ)
    (hs : ∀ i : ℕ, 0 ≤ s i ∧ s i ≤ K')
    (hrep : P (GraphWalk.const u) (GraphWalk.const v) Set.univ =
      ∑' i : ℕ, @ite ℝ (i ∈ Set.univ) (Classical.propDecidable _)
        (τ i * s i * |φ₀ (.ofVert (GraphWalk.const (G := G) u i)) -
          φ₀ (.ofVert (GraphWalk.const (G := G) v i))|) 0) :
    P (GraphWalk.const u) (GraphWalk.const v) Set.univ ≤
      K' * |φ₀ (.ofVert u) - φ₀ (.ofVert v)| := by
  have hsimp : ∀ i : ℕ,
      (@ite ℝ (i ∈ Set.univ) (Classical.propDecidable _)
        (τ i * s i * |φ₀ (.ofVert (GraphWalk.const (G := G) u i)) -
          φ₀ (.ofVert (GraphWalk.const (G := G) v i))|) 0) =
        τ i * s i * |φ₀ (.ofVert u) - φ₀ (.ofVert v)| := fun i ↦ by classical simp
  have hterm_le : ∀ i : ℕ, τ i * s i * |φ₀ (.ofVert u) - φ₀ (.ofVert v)| ≤
      (K' * |φ₀ (.ofVert u) - φ₀ (.ofVert v)|) * τ i := fun i ↦
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs i).2 (τ.nonneg i))
      (abs_nonneg _)).trans_eq (by ring)
  have hsum_maj := τ.summable.mul_left (K' * |φ₀ (.ofVert u) - φ₀ (.ofVert v)|)
  have hsum_lhs : Summable (fun i : ℕ ↦ τ i * s i * |φ₀ (.ofVert u) - φ₀ (.ofVert v)|) :=
    Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (mul_nonneg (τ.nonneg i) (hs i).1) (abs_nonneg _)) hterm_le hsum_maj
  rw [hrep]; simp_rw [hsimp]
  exact (hsum_lhs.tsum_le_tsum hterm_le hsum_maj).trans_eq
    (by rw [tsum_mul_left, τ.tsum_eq_one, mul_one])

private noncomputable def indicatorEval {V : Type*} (G : SimpleGraph V) [hconn : Fact G.Connected]
    (hD : IsGraphBounded G 1) (v₀ : V) (p : V → Prop) [DecidablePred p] (hp0 : ¬ p v₀) :
    GraphEval G v₀ :=
  LipZeroMap.mkOfIsLipschitz
    (fun x : G.WithGraphDist ↦ if p x.toVert then (1 : ℝ) else 0)
    (Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by
      rcases x with ⟨x⟩; rcases y with ⟨y⟩
      rw [Real.dist_eq, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hd : G.dist x y = 1 := Nat.le_antisymm (hD x y) (hconn.out.pos_dist_of_ne hxy)
        rw [hd, Nat.cast_one, one_mul]; dsimp only; split_ifs <;> norm_num⟩)
    (by simp [hp0])

private theorem norm_indicatorEval_le_one {V : Type*} (G : SimpleGraph V) [hconn : Fact G.Connected]
    (hD : IsGraphBounded G 1) (v₀ : V) (p : V → Prop) [DecidablePred p] (hp0 : ¬ p v₀) :
    ‖indicatorEval G hD v₀ p hp0‖ ≤ 1 := by
  rw [LipZeroMap.norm_le_iff zero_le_one]
  intro x y; rcases x with ⟨x⟩; rcases y with ⟨y⟩
  rw [Real.norm_eq_abs, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hd : G.dist x y = 1 := Nat.le_antisymm (hD x y) (hconn.out.pos_dist_of_ne hxy)
    rw [hd, Nat.cast_one, one_mul]
    simp only [indicatorEval, LipZeroMap.mkOfIsLipschitz_apply]; split_ifs <;> norm_num

private theorem topGraph_scaledWalkDist_oneConcave {V : Type}
    [Fact (⊤ : SimpleGraph V).Connected] (hD : IsGraphBounded (⊤ : SimpleGraph V) 1)
    (v₀ : V) (τ : WeightSeq) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (havg : ∀ F : Finset V, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
      (φ : ι → GraphEval (⊤ : SimpleGraph V) v₀),
      (∀ j : ι, ‖φ j‖ ≤ 1) ∧
      ∀ u ∈ F, ∀ v ∈ F, u ≠ v →
        (Fintype.card ι : ℝ) * c ≤ ∑ j : ι, |φ j (.ofVert u) - φ j (.ofVert v)|) :
    IsOneConcaveProximity τ v₀ ⊤ (scaledWalkDist (⊤ : SimpleGraph V) τ v₀ c) 1 := by
  classical
  let G : SimpleGraph V := ⊤
  let P := scaledWalkDist G τ v₀ c
  refine ⟨zero_lt_one, fun n w₁ w₂ A _ ↦ ?_⟩
  rw [one_mul]
  let S := { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
    r = ∑ k : Fin n, totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) }
  have hS_bdd : BddAbove S := bddAbove_fin_totalVar_sum τ hD n w₁ w₂ A
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp τ.summable.hasSum.tendsto_sum_nat)
    (ε / ((n : ℝ) + 1)) (by positivity)
  have htail_small : ∑' i : ℕ, τ (i + N) ≤ ε / ((n : ℝ) + 1) := by
    have hsplit := τ.summable.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact (show (∑' i : ℕ, τ (i + N)) = (∑' i : ℕ, τ i) - ∑ i ∈ Finset.range N, τ i by
      linarith) ▸ (le_abs_self _).trans hdist.le
  let F : Finset V := Finset.univ.biUnion fun k : Fin n ↦
    (Finset.range N).image (fun i ↦ w₁ k i) ∪ (Finset.range N).image (fun i ↦ w₂ k i)
  obtain ⟨ι, _, _, φ, hφ_norm, hpair_avg⟩ := havg F
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htrunc_bound :
      (∑ k : Fin n, c * ∑ i ∈ Finset.range N,
        if i ∈ A k then τ i * (G.dist (w₁ k i) (w₂ k i) : ℝ) else 0) ≤ sSup S := by
    have havg_ineq :
        (Fintype.card ι : ℝ) * (∑ k : Fin n, c * ∑ i ∈ Finset.range N,
          if i ∈ A k then τ i * (G.dist (w₁ k i) (w₂ k i) : ℝ) else 0) ≤
        ∑ j : ι, ∑ k : Fin n, ∑ i ∈ Finset.range N,
          if i ∈ A k then τ i * |φ j (.ofVert (w₁ k i)) - φ j (.ofVert (w₂ k i))| else 0 := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      by_cases hiA : i ∈ A k
      · simp only [hiA, ↓reduceIte]
        by_cases hw_eq : w₁ k i = w₂ k i
        · simp [hw_eq]
        · have hd1 : (G.dist (w₁ k i) (w₂ k i) : ℝ) = 1 := by
            exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr hw_eq :
              G.dist (w₁ k i) (w₂ k i) = 1)
          have hw1F : w₁ k i ∈ F := Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
          have hw2F : w₂ k i ∈ F := Finset.mem_biUnion.mpr
            ⟨k, Finset.mem_univ k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
          have hp := hpair_avg (w₁ k i) hw1F (w₂ k i) hw2F hw_eq
          rw [hd1, mul_one, ← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left hp (τ.nonneg i)).trans_eq' (by ring)
      · simp [hiA]
    have hj_le_sSup : ∀ j : ι,
        (∑ k : Fin n, ∑ i ∈ Finset.range N,
          if i ∈ A k then τ i * |φ j (.ofVert (w₁ k i)) - φ j (.ofVert (w₂ k i))| else 0) ≤
        sSup S := fun j ↦ by
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (le_csSup hS_bdd ⟨φ j, hφ_norm j, rfl⟩)
      rw [totalVarEvalProximity_def]
      exact (summable_totalVarEvalProximity_term τ hD (φ j) (w₁ k) (w₂ k) (A k)).sum_le_tsum
        (Finset.range N) (fun i _ ↦ by
          by_cases hi : i ∈ A k <;> simp [hi, mul_nonneg (τ.nonneg i) (abs_nonneg _)])
    exact le_of_mul_le_mul_left
      (havg_ineq.trans ((Finset.sum_le_sum fun j _ ↦ hj_le_sSup j).trans_eq (by simp))) hcard_pos
  have hP_split : ∀ k : Fin n,
      P (w₁ k) (w₂ k) (A k) ≤
        c * (∑ i ∈ Finset.range N,
          if i ∈ A k then τ i * (G.dist (w₁ k i) (w₂ k i) : ℝ) else 0) +
        c * (∑' i : ℕ, τ (i + N)) := fun k ↦ by
    simp only [P, scaledWalkDist, seqGraphDist_walkRestrict_eq]
    have hs_ind := summable_ite_seqGraphDist G τ hD (w₁ k) (w₂ k) (A k)
    rw [← hs_ind.sum_add_tsum_nat_add N, mul_add]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hc0) _
    refine ((summable_nat_add_iff N).mpr hs_ind).tsum_le_tsum (fun i ↦ ?_)
      ((summable_nat_add_iff N).mpr τ.summable)
    by_cases hiA : i + N ∈ A k
    · simp only [hiA, ↓reduceIte]
      exact mul_le_of_le_one_right (τ.nonneg (i + N))
        (by exact_mod_cast hD (w₁ k (i + N)) (w₂ k (i + N)))
    · simp [hiA, τ.nonneg (i + N)]
  calc (∑ k : Fin n, P (w₁ k) (w₂ k) (A k))
    _ ≤ (∑ k : Fin n, c * ∑ i ∈ Finset.range N,
          if i ∈ A k then τ i * (G.dist (w₁ k i) (w₂ k i) : ℝ) else 0) +
        (n : ℝ) * (c * (∑' i : ℕ, τ (i + N))) := by
      have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        fun k _ ↦ hP_split k
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] using hsum
    _ ≤ sSup S + (n : ℝ) * (c * (ε / ((n : ℝ) + 1))) := by gcongr
    _ ≤ sSup S + ε := by
      have hn_lt : (n : ℝ) * (c * (ε / ((n : ℝ) + 1))) ≤ ε :=
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc1 (by positivity))
          (Nat.cast_nonneg n)).trans
          (by rw [one_mul, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
      linarith

end ConstantWalkAndIndicators

/-! ### Finite Counterexample on $K_4$ with $K = 1$ -/

section FiniteK4Counterexample

private theorem finite_four_points_close (f : Fin 4 → ℝ)
    (hbound : ∀ i j : Fin 4, |f i - f j| ≤ 1) :
    ∃ i j : Fin 4, i ≠ j ∧ |f i - f j| ≤ 1 / 3 := by
  by_contra hfar
  push Not at hfar
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ f ⟨0, Finset.mem_univ 0⟩
  have h01_ne : i₀ ≠ i₁ := by
    rintro rfl
    have h := hfar 0 1 (by decide)
    have h0a := hi₀_min 0 (Finset.mem_univ 0); have h0b := hi₁_max 0 (Finset.mem_univ 0)
    have h1a := hi₀_min 1 (Finset.mem_univ 1); have h1b := hi₁_max 1 (Finset.mem_univ 1)
    rw [show f 0 - f 1 = 0 by linarith, abs_zero] at h; linarith
  have hcard : 1 < ((Finset.univ.erase i₀).erase i₁).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h01_ne.symm, Finset.mem_univ i₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]
    norm_num
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp hcard
  have hmin : ∀ j ∈ (Finset.univ.erase i₀).erase i₁, 1 / 3 < f j - f i₀ := fun j hj ↦ by
    have hlt := hfar j i₀ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))
    rwa [abs_of_nonneg (sub_nonneg.mpr (hi₀_min j (Finset.mem_univ j)))] at hlt
  have hmax : ∀ j ∈ (Finset.univ.erase i₀).erase i₁, 1 / 3 < f i₁ - f j := fun j hj ↦ by
    have hlt := hfar i₁ j (Finset.ne_of_mem_erase hj).symm
    rwa [abs_of_nonneg (sub_nonneg.mpr (hi₁_max j (Finset.mem_univ j)))] at hlt
  have hmin1 := hmin j₁ hj₁; have hmax1 := hmax j₁ hj₁
  have hmin2 := hmin j₂ hj₂; have hmax2 := hmax j₂ hj₂
  have hdiam : f i₁ - f i₀ ≤ 1 := (abs_le.mp (hbound i₁ i₀)).2
  have hclose : |f j₁ - f j₂| ≤ 1 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith [hfar j₁ j₂ hjne]

private theorem scaledWalkDist_fin4_oneConcave (τ : WeightSeq)
    (_hconn : Fact (⊤ : SimpleGraph (Fin 4)).Connected)
    (hD : IsGraphBounded (⊤ : SimpleGraph (Fin 4)) 1) :
    IsOneConcaveProximity τ (0 : Fin 4) ⊤
      (scaledWalkDist (⊤ : SimpleGraph (Fin 4)) τ 0 (2 / 3)) 1 := by
  refine topGraph_scaledWalkDist_oneConcave hD 0 τ (by norm_num) (by norm_num) fun _ ↦ ?_
  let p : Fin 3 → Fin 4 → Prop := fun j x ↦ x ≠ 0 ∧ x.val ≠ j.val + 1
  have hp0 : ∀ j : Fin 3, ¬ p j 0 := fun j h ↦ h.1 rfl
  let φ : Fin 3 → GraphEval (⊤ : SimpleGraph (Fin 4)) 0 :=
    fun j ↦ indicatorEval ⊤ hD 0 (p j) (hp0 j)
  refine ⟨Fin 3, inferInstance, ⟨0⟩, φ,
    fun j ↦ norm_indicatorEval_le_one ⊤ hD 0 (p j) (hp0 j), fun u _ v _ huv ↦ ?_⟩
  rw [Fintype.card_fin, Fin.sum_univ_three]; norm_num
  dsimp only [φ, indicatorEval, LipZeroMap.mkOfIsLipschitz_apply,
    SimpleGraph.WithGraphDist.toVert_ofVert, p]
  fin_cases u <;> fin_cases v <;> simp_all <;> norm_num

/-- **Case-2 Refutation of Literal Lemma 4.3 and Literal Theorem 4.5 on $K_4$ (`Fin 4`) with
Constant $K = 1$**:
for every normalized positive weight sequence `τ : WeightSeq`, on the finite complete graph
$K_4 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 4))$ with basepoint $v_0 = 0$ and $\Sigma_0 =
\mathcal{P}(\mathbb{N})$, the scaled restricted walk metric
$P(w_1, w_2, A) = \frac{2}{3} d_\tau(w_1(A), w_2(A))$ is a non-negative, countably additive,
$1$-concave proximity with constant $K = 1$, yet no unit-norm Lipschitz evaluation
$\varphi_0 \in B_{E(K_4)}$ satisfies single-evaluation domination (for either
`totalVarEvalProximity` or `outerEvalProximity`) or single-evaluation sequential representation with
constant $K = 1$. -/
theorem refute_lemma4_3_and_theorem4_5_finite_K4 (τ : WeightSeq) :
    ∃ (_hconn : Fact (⊤ : SimpleGraph (Fin 4)).Connected)
      (hD : IsGraphBounded (⊤ : SimpleGraph (Fin 4)) 1)
      (v₀ : Fin 4)
      (P : GraphWalk (⊤ : SimpleGraph (Fin 4)) →
        GraphWalk (⊤ : SimpleGraph (Fin 4)) → Set ℕ → ℝ),
      IsProximity τ hD v₀ ⊤ P ∧
      IsAdditiveProximity ⊤ P ∧
      (∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Fin 4))) (A : Set ℕ), 0 ≤ P w₁ w₂ A) ∧
      (∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Fin 4))) (A : ℕ → Set ℕ),
        Pairwise (Disjoint on A) → P w₁ w₂ (⋃ n, A n) = ∑' n, P w₁ w₂ (A n)) ∧
      IsOneConcaveProximity τ v₀ ⊤ P 1 ∧
      (¬ ∃ φ₀ : GraphEval (⊤ : SimpleGraph (Fin 4)) v₀, ‖φ₀‖ ≤ 1 ∧
        ∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Fin 4))) (A : Set ℕ),
          P w₁ w₂ A ≤ 1 * totalVarEvalProximity τ φ₀ w₁ w₂ A) ∧
      (¬ ∃ φ₀ : GraphEval (⊤ : SimpleGraph (Fin 4)) v₀, ‖φ₀‖ ≤ 1 ∧
        ∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Fin 4))) (A : Set ℕ),
          P w₁ w₂ A ≤ 1 * outerEvalProximity τ v₀ φ₀ w₁ w₂ A) ∧
      (¬ ∃ φ₀ : GraphEval (⊤ : SimpleGraph (Fin 4)) v₀, ‖φ₀‖ ≤ 1 ∧
        ∀ w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Fin 4)), ∃ s : ℕ → ℝ,
          (∀ i : ℕ, 0 ≤ s i ∧ s i ≤ 1) ∧
          ∀ A : Set ℕ, P w₁ w₂ A =
            ∑' i : ℕ, @ite ℝ (i ∈ A) (Classical.propDecidable _)
              (τ i * s i * |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))|) 0) := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hconn : Fact G.Connected := ⟨SimpleGraph.connected_top⟩
  have hD : IsGraphBounded G 1 := isGraphBounded_top_one (Fin 4)
  let v₀ : Fin 4 := 0
  let P : GraphWalk G → GraphWalk G → Set ℕ → ℝ := scaledWalkDist G τ v₀ (2 / 3)
  have hc : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hno_pair : ∀ φ₀ : GraphEval G v₀, ‖φ₀‖ ≤ 1 →
      ∃ u v : Fin 4, u ≠ v ∧ |φ₀ (.ofVert u) - φ₀ (.ofVert v)| < 2 / 3 := by
    intro φ₀ hφ₀
    have hbound : ∀ u v : Fin 4, |φ₀ (.ofVert u) - φ₀ (.ofVert v)| ≤ 1 := fun u v ↦
      (eval_apply_abs_sub_le φ₀ u v).trans
        ((mul_le_mul hφ₀ (by exact_mod_cast hD u v : (G.dist u v : ℝ) ≤ 1)
          (Nat.cast_nonneg _) zero_le_one).trans_eq (one_mul 1))
    obtain ⟨u, v, huv, hclose⟩ := finite_four_points_close (fun x ↦ φ₀ (.ofVert x)) hbound
    exact ⟨u, v, huv, by linarith⟩
  refine ⟨hconn, hD, v₀, P,
    scaledWalkDist_isProximity G τ hD v₀ hc,
    scaledWalkDist_isAdditive G τ hD v₀ (2 / 3),
    scaledWalkDist_nonneg G τ v₀ hc,
    scaledWalkDist_countablyAdditive G τ hD v₀ hc,
    scaledWalkDist_fin4_oneConcave τ hconn hD, ?_, ?_, ?_⟩
  · rintro ⟨φ₀, hφ₀, hdom⟩
    obtain ⟨u, v, huv, hlt⟩ := hno_pair φ₀ hφ₀
    have hP : P (GraphWalk.const u) (GraphWalk.const v) Set.univ = 2 / 3 :=
      scaledWalkDist_const_univ_top τ v₀ (2 / 3) huv
    have hb := hdom (GraphWalk.const u) (GraphWalk.const v) Set.univ
    rw [hP, totalVarEvalProximity_const_univ, one_mul] at hb; linarith
  · rintro ⟨φ₀, hφ₀, hdom⟩
    obtain ⟨u, v, huv, hlt⟩ := hno_pair φ₀ hφ₀
    have hP : P (GraphWalk.const u) (GraphWalk.const v) Set.univ = 2 / 3 :=
      scaledWalkDist_const_univ_top τ v₀ (2 / 3) huv
    have hb := hdom (GraphWalk.const u) (GraphWalk.const v) Set.univ
    rw [hP, outerEvalProximity_const_univ τ hD v₀, one_mul] at hb; linarith
  · rintro ⟨φ₀, hφ₀, hrep⟩
    obtain ⟨u, v, huv, hlt⟩ := hno_pair φ₀ hφ₀
    obtain ⟨s, hs, hs_rep⟩ := hrep (GraphWalk.const u) (GraphWalk.const v)
    have hle := lower_bound_of_seq_rep_const_univ τ P 1 φ₀ u v s hs (hs_rep Set.univ)
    have hP : P (GraphWalk.const u) (GraphWalk.const v) Set.univ = 2 / 3 :=
      scaledWalkDist_const_univ_top τ v₀ (2 / 3) huv
    rw [hP, one_mul] at hle; linarith

end FiniteK4Counterexample

/-! ### Infinite Counterexample on $K_{\mathcal{P}(\mathbb{R})}$ for All $K' \in \mathbb{R}$ -/

section PowersetRealCounterexample

private theorem scaledWalkDist_powersetReal_oneConcave (τ : WeightSeq)
    (_hconn : Fact (⊤ : SimpleGraph (Set ℝ)).Connected)
    (hD : IsGraphBounded (⊤ : SimpleGraph (Set ℝ)) 1) :
    IsOneConcaveProximity τ (∅ : Set ℝ) ⊤
      (scaledWalkDist (⊤ : SimpleGraph (Set ℝ)) τ ∅ (1 / 3)) 1 := by
  classical
  refine topGraph_scaledWalkDist_oneConcave hD ∅ τ (by norm_num) (by norm_num) fun F ↦ ?_
  let v₀ : Set ℝ := ∅
  let F' : Finset (Set ℝ) := F.erase v₀
  have hv0_notMem : v₀ ∉ F' := Finset.notMem_erase v₀ F
  let p : (↥F' → Bool) → Set ℝ → Prop := fun b x ↦
    (if hx : x ∈ F' then b ⟨x, hx⟩ else false) = true
  have hp0 : ∀ b : ↥F' → Bool, ¬ p b v₀ := fun b ↦ by simp [p, hv0_notMem]
  let φb : (↥F' → Bool) → GraphEval (⊤ : SimpleGraph (Set ℝ)) v₀ :=
    fun b ↦ indicatorEval ⊤ hD v₀ (p b) (hp0 b)
  have hφb_mem : ∀ (b : ↥F' → Bool) {x : Set ℝ} (hx : x ∈ F'),
      φb b (.ofVert x) = if b ⟨x, hx⟩ then 1 else 0 := fun b x hx ↦ by
    simp [φb, indicatorEval, p, hx]
  have hφb_notMem : ∀ (b : ↥F' → Bool) {x : Set ℝ}, x ∉ F' → φb b (.ofVert x) = 0 :=
    fun b x hx ↦ by simp [φb, indicatorEval, p, hx]
  refine ⟨↥F' → Bool, inferInstance, ⟨fun _ ↦ false⟩, φb,
    fun b ↦ norm_indicatorEval_le_one ⊤ hD v₀ (p b) (hp0 b), fun u hu v hv huv ↦ ?_⟩
  have havg_toggle : ∀ z : ↥F',
      (∀ b : ↥F' → Bool, |φb b (.ofVert u) - φb b (.ofVert v)| +
        |φb (Function.update b z (!b z)) (.ofVert u) -
          φb (Function.update b z (!b z)) (.ofVert v)| = 1) →
      (Fintype.card (↥F' → Bool) : ℝ) * (1 / 2 : ℝ) ≤
        ∑ b : ↥F' → Bool, |φb b (.ofVert u) - φb b (.ofVert v)| := fun z hstep ↦ by
    have htoggle :
        (∑ b : ↥F' → Bool, |φb (Function.update b z (!b z)) (.ofVert u) -
          φb (Function.update b z (!b z)) (.ofVert v)|) =
        ∑ b : ↥F' → Bool, |φb b (.ofVert u) - φb b (.ofVert v)| :=
      Equiv.sum_comp
        { toFun := fun b ↦ Function.update b z (!b z)
          invFun := fun b ↦ Function.update b z (!b z)
          left_inv := fun b ↦ by ext w; by_cases hw : w = z <;> simp [hw]
          right_inv := fun b ↦ by ext w; by_cases hw : w = z <;> simp [hw] }
        (fun b ↦ |φb b (.ofVert u) - φb b (.ofVert v)|)
    have hsum2 : (∑ b : ↥F' → Bool, |φb b (.ofVert u) - φb b (.ofVert v)|) +
        (∑ b : ↥F' → Bool, |φb (Function.update b z (!b z)) (.ofVert u) -
          φb (Function.update b z (!b z)) (.ofVert v)|) =
        (Fintype.card (↥F' → Bool) : ℝ) := by rw [← Finset.sum_add_distrib]; simp [hstep]
    rw [htoggle] at hsum2; linarith
  have hhalf : (Fintype.card (↥F' → Bool) : ℝ) * (1 / 2 : ℝ) ≤
      ∑ b : ↥F' → Bool, |φb b (.ofVert u) - φb b (.ofVert v)| := by
    by_cases hu0 : u = v₀
    · have hv_mem : v ∈ F' := Finset.mem_erase.mpr ⟨hu0 ▸ Ne.symm huv, hv⟩
      refine havg_toggle ⟨v, hv_mem⟩ fun b ↦ ?_
      have hbu : φb b (.ofVert u) = 0 := by subst hu0; exact LipZeroMap.map_basepoint _
      have hbu' : φb (Function.update b ⟨v, hv_mem⟩ (!b ⟨v, hv_mem⟩)) (.ofVert u) = 0 := by
        subst hu0; exact LipZeroMap.map_basepoint _
      rw [hbu, hbu', hφb_mem b hv_mem,
        hφb_mem (Function.update b ⟨v, hv_mem⟩ (!b ⟨v, hv_mem⟩)) hv_mem, Function.update_self]
      cases b ⟨v, hv_mem⟩ <;> norm_num
    · have hu_mem : u ∈ F' := Finset.mem_erase.mpr ⟨hu0, hu⟩
      let zu : ↥F' := ⟨u, hu_mem⟩
      refine havg_toggle zu fun b ↦ ?_
      rw [hφb_mem b hu_mem, hφb_mem (Function.update b zu (!b zu)) hu_mem,
        show (⟨u, hu_mem⟩ : ↥F') = zu from rfl, Function.update_self]
      by_cases hv' : v ∈ F'
      · have hne_zu : (⟨v, hv'⟩ : ↥F') ≠ zu := fun h ↦ huv (congrArg Subtype.val h).symm
        rw [hφb_mem b hv', hφb_mem (Function.update b zu (!b zu)) hv',
          Function.update_of_ne hne_zu]
        cases b zu <;> cases b ⟨v, hv'⟩ <;> norm_num
      · rw [hφb_notMem b hv', hφb_notMem (Function.update b zu (!b zu)) hv']
        cases b zu <;> norm_num
  exact (show (Fintype.card (↥F' → Bool) : ℝ) * (1 / 3 : ℝ) ≤
    (Fintype.card (↥F' → Bool) : ℝ) * (1 / 2 : ℝ) by gcongr; norm_num).trans hhalf

/-- **Case-2 Refutation of Lemma 4.3 and Theorem 4.5
on $K_{\mathcal{P}(\mathbb{R})}$ (`Set ℝ`) for ALL Constants $K' \in \mathbb{R}$**:
for every normalized positive weight sequence `τ : WeightSeq`, on the complete graph
$K_{\mathcal{P}(\mathbb{R})} = (\top : \mathrm{SimpleGraph}\ (\mathrm{Set}\ \mathbb{R}))$ with
basepoint $v_0 = \emptyset$ and $\Sigma_0 = \mathcal{P}(\mathbb{N})$, the scaled restricted walk
metric $P(w_1, w_2, A) = \frac{1}{3} d_\tau(w_1(A), w_2(A))$ is a non-negative, countably
additive, $1$-concave proximity with constant $K = 1$, yet **no** $K' \in \mathbb{R}$ and **no**
unit-norm evaluation $\varphi_0 \in B_{E(G)}$ can satisfy single-evaluation domination (for either
`totalVarEvalProximity` or `outerEvalProximity`) or single-evaluation sequential representation,
because every $\varphi_0 : \mathcal{P}(\mathbb{R}) \to \mathbb{R}$ identifies two distinct
subsets by Cantor's theorem (`Cardinal.cantor`). -/
theorem refute_lemma4_3_and_theorem4_5_powerset_real (τ : WeightSeq) :
    ∃ (_hconn : Fact (⊤ : SimpleGraph (Set ℝ)).Connected)
      (hD : IsGraphBounded (⊤ : SimpleGraph (Set ℝ)) 1)
      (v₀ : Set ℝ)
      (P : GraphWalk (⊤ : SimpleGraph (Set ℝ)) →
        GraphWalk (⊤ : SimpleGraph (Set ℝ)) → Set ℕ → ℝ),
      IsProximity τ hD v₀ ⊤ P ∧
      IsAdditiveProximity ⊤ P ∧
      (∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Set ℝ))) (A : Set ℕ), 0 ≤ P w₁ w₂ A) ∧
      (∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Set ℝ))) (A : ℕ → Set ℕ),
        Pairwise (Disjoint on A) → P w₁ w₂ (⋃ n, A n) = ∑' n, P w₁ w₂ (A n)) ∧
      IsOneConcaveProximity τ v₀ ⊤ P 1 ∧
      (¬ ∃ (K' : ℝ) (φ₀ : GraphEval (⊤ : SimpleGraph (Set ℝ)) v₀), ‖φ₀‖ ≤ 1 ∧
        ∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Set ℝ))) (A : Set ℕ),
          P w₁ w₂ A ≤ K' * totalVarEvalProximity τ φ₀ w₁ w₂ A) ∧
      (¬ ∃ (K' : ℝ) (φ₀ : GraphEval (⊤ : SimpleGraph (Set ℝ)) v₀), ‖φ₀‖ ≤ 1 ∧
        ∀ (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Set ℝ))) (A : Set ℕ),
          P w₁ w₂ A ≤ K' * outerEvalProximity τ v₀ φ₀ w₁ w₂ A) ∧
      (¬ ∃ (K' : ℝ) (φ₀ : GraphEval (⊤ : SimpleGraph (Set ℝ)) v₀), ‖φ₀‖ ≤ 1 ∧
        ∀ w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Set ℝ)), ∃ s : ℕ → ℝ,
          (∀ i : ℕ, 0 ≤ s i ∧ s i ≤ K') ∧
          ∀ A : Set ℕ, P w₁ w₂ A =
            ∑' i : ℕ, @ite ℝ (i ∈ A) (Classical.propDecidable _)
              (τ i * s i * |φ₀ (.ofVert (w₁ i)) - φ₀ (.ofVert (w₂ i))|) 0) := by
  let G : SimpleGraph (Set ℝ) := ⊤
  have hconn : Fact G.Connected := ⟨SimpleGraph.connected_top⟩
  have hD : IsGraphBounded G 1 := isGraphBounded_top_one (Set ℝ)
  let v₀ : Set ℝ := ∅
  let P : GraphWalk G → GraphWalk G → Set ℕ → ℝ := scaledWalkDist G τ v₀ (1 / 3)
  have hc : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hcantor_pair : ∀ φ₀ : GraphEval G v₀,
      ∃ u v : Set ℝ, u ≠ v ∧ φ₀ (.ofVert u) = φ₀ (.ofVert v) := by
    intro φ₀
    have hnot_inj : ¬ Function.Injective (fun x : Set ℝ ↦ φ₀ (.ofVert x)) := fun hinj ↦
      not_le_of_gt (Cardinal.cantor (Cardinal.mk ℝ))
        (by simpa [Cardinal.mk_set] using Cardinal.mk_le_of_injective hinj)
    rw [Function.Injective] at hnot_inj; push Not at hnot_inj
    obtain ⟨u, v, hφ_eq, huv⟩ := hnot_inj; exact ⟨u, v, huv, hφ_eq⟩
  refine ⟨hconn, hD, v₀, P,
    scaledWalkDist_isProximity G τ hD v₀ hc,
    scaledWalkDist_isAdditive G τ hD v₀ (1 / 3),
    scaledWalkDist_nonneg G τ v₀ hc,
    scaledWalkDist_countablyAdditive G τ hD v₀ hc,
    scaledWalkDist_powersetReal_oneConcave τ hconn hD, ?_, ?_, ?_⟩
  · rintro ⟨K', φ₀, _, hdom⟩
    obtain ⟨u, v, huv, hφ_eq⟩ := hcantor_pair φ₀
    have hP : P (GraphWalk.const u) (GraphWalk.const v) Set.univ = 1 / 3 :=
      scaledWalkDist_const_univ_top τ v₀ (1 / 3) huv
    have hb := hdom (GraphWalk.const u) (GraphWalk.const v) Set.univ
    rw [hP, totalVarEvalProximity_const_univ, hφ_eq, sub_self, abs_zero, mul_zero] at hb
    norm_num at hb
  · rintro ⟨K', φ₀, _, hdom⟩
    obtain ⟨u, v, huv, hφ_eq⟩ := hcantor_pair φ₀
    have hP : P (GraphWalk.const u) (GraphWalk.const v) Set.univ = 1 / 3 :=
      scaledWalkDist_const_univ_top τ v₀ (1 / 3) huv
    have hb := hdom (GraphWalk.const u) (GraphWalk.const v) Set.univ
    rw [hP, outerEvalProximity_const_univ τ hD v₀, hφ_eq, sub_self, abs_zero, mul_zero] at hb
    norm_num at hb
  · rintro ⟨K', φ₀, _, hrep⟩
    obtain ⟨u, v, huv, hφ_eq⟩ := hcantor_pair φ₀
    obtain ⟨s, hs, hs_rep⟩ := hrep (GraphWalk.const u) (GraphWalk.const v)
    have hle := lower_bound_of_seq_rep_const_univ τ P K' φ₀ u v s hs (hs_rep Set.univ)
    have hP : P (GraphWalk.const u) (GraphWalk.const v) Set.univ = 1 / 3 :=
      scaledWalkDist_const_univ_top τ v₀ (1 / 3) huv
    rw [hP, hφ_eq, sub_self, abs_zero, mul_zero] at hle; norm_num at hle

end PowersetRealCounterexample

/-! ### Unconditional Standing-Hypothesis Non-Vacuity Witness -/

section NonVacuity

/-- Unconditional standing-hypothesis non-vacuity witness on $K_4$ (`⊤ : SimpleGraph (Fin 4)`)
with basepoint `0`, geometric weight sequence `WeightSeq.geometricTwo`, non-zero unit-ball
evaluation `φ : GraphEval G 0`, and non-zero $1$-concave additive proximity $P$. -/
theorem oneConcaveErrata_nonvacuous :
    ∃ (_hconn : Fact (⊤ : SimpleGraph (Fin 4)).Connected)
      (hD : IsGraphBounded (⊤ : SimpleGraph (Fin 4)) 1)
      (P : GraphWalk (⊤ : SimpleGraph (Fin 4)) →
        GraphWalk (⊤ : SimpleGraph (Fin 4)) → Set ℕ → ℝ)
      (φ : GraphEval (⊤ : SimpleGraph (Fin 4)) (0 : Fin 4)),
      IsProximity WeightSeq.geometricTwo hD (0 : Fin 4) ⊤ P ∧
      IsAdditiveProximity ⊤ P ∧
      IsOneConcaveProximity WeightSeq.geometricTwo (0 : Fin 4) ⊤ P 1 ∧
      0 < ‖φ‖ ∧ ‖φ‖ ≤ 1 ∧
      P (GraphWalk.const (0 : Fin 4)) (GraphWalk.const (1 : Fin 4)) Set.univ = 2 / 3 := by
  let G : SimpleGraph (Fin 4) := ⊤
  have hconn : Fact G.Connected := ⟨SimpleGraph.connected_top⟩
  have hD : IsGraphBounded G 1 := isGraphBounded_top_one (Fin 4)
  let P : GraphWalk G → GraphWalk G → Set ℕ → ℝ :=
    scaledWalkDist G WeightSeq.geometricTwo 0 (2 / 3)
  have hc : (0 : ℝ) ≤ 2 / 3 := by norm_num
  let p : Fin 4 → Prop := fun x ↦ x ≠ 0 ∧ x.val ≠ 1
  have hp0 : ¬ p 0 := fun h ↦ h.1 rfl
  let φ : GraphEval G 0 := indicatorEval G hD 0 p hp0
  have hφ_norm : ‖φ‖ ≤ 1 := norm_indicatorEval_le_one G hD 0 p hp0
  have hφ_pos : 0 < ‖φ‖ := by
    have hval : φ (.ofVert (2 : Fin 4)) = 1 := by simp [φ, indicatorEval, p]
    have hd : dist (SimpleGraph.WithGraphDist.ofVert (Γ := G) (2 : Fin 4))
        (.ofVert (0 : Fin 4)) = 1 := by
      rw [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
      exact_mod_cast (SimpleGraph.dist_eq_one_iff_adj.mpr (by decide) : G.dist (2 : Fin 4) 0 = 1)
    have hle := φ.norm_apply_le (.ofVert (2 : Fin 4))
    rw [hval, norm_one, hd, mul_one] at hle; linarith
  exact ⟨hconn, hD, P, φ,
    scaledWalkDist_isProximity G WeightSeq.geometricTwo hD 0 hc,
    scaledWalkDist_isAdditive G WeightSeq.geometricTwo hD 0 (2 / 3),
    scaledWalkDist_fin4_oneConcave WeightSeq.geometricTwo hconn hD,
    hφ_pos, hφ_norm,
    scaledWalkDist_const_univ_top WeightSeq.geometricTwo 0 (2 / 3) (by decide)⟩

end NonVacuity

end Papers.arxiv_2508_19709
