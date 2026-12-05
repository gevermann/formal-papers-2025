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

public import PaperLib.Analysis.LipschitzFree.Basic
public import PaperLib.Analysis.LipschitzFree.LipZero
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2508_19709.WalkMetric

import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Compactness.Compact

/-!
# Lipschitz Duality, Arens–Eells Free Spaces, and Compactness on Walk Spaces

Formalization of Section 3 of R. Arnau, A. González Cortés, E. A. Sánchez Pérez, and S. Sanjuan,
*Metric spaces of walks and Lipschitz duality on graphs* (`arXiv:2508.19709v1`): canonical
carriers `GraphEval` and `GraphFreeSpace`, weighted sequence metric `seqWeightedMetricSpace` on
`ℕ →ᵇ ℝ`, Lemma 3.1, walk restrictions and duality brackets, Lemma 3.3 and Remark 3.4, and
Theorem 3.5 via Banach–Alaoglu.
-/

public section

namespace Papers.arxiv_2508_19709

open Filter Function Metric Set Topology
open scoped BoundedContinuousFunction NNReal

/-! ### Canonical Carriers $E(G) = \mathrm{Lip}_0(V, \mathbb{R})$ and $\mathcal{F}(G)$ -/

section CanonicalCarriers

/-- The Banach space $E(G) = \mathrm{Lip}_0(V, \mathbb{R})$ of basepoint-vanishing real-valued
Lipschitz functions on a connected graph `G` with chosen base vertex `v₀`. -/
abbrev GraphEval {V : Type*} (G : SimpleGraph V) [Fact G.Connected] (v₀ : V) : Type _ :=
  LipZeroMap G.WithGraphDist (.ofVert v₀) ℝ

/-- The Arens–Eells / Lipschitz-free Banach space $\mathcal{F}(G)$ on a connected graph `G` with
chosen base vertex `v₀`. -/
abbrev GraphFreeSpace {V : Type*} (G : SimpleGraph V) [Fact G.Connected] (v₀ : V) : Type _ :=
  LipschitzFree G.WithGraphDist (.ofVert v₀)

variable {V : Type*} {G : SimpleGraph V} [Fact G.Connected] {v₀ : V}

/-- Optimal Lipschitz difference bound for `φ : GraphEval G v₀` evaluated at graph vertices. -/
theorem eval_apply_abs_sub_le (φ : GraphEval G v₀) (u v : V) :
    |φ (.ofVert u) - φ (.ofVert v)| ≤ ‖φ‖ * (G.dist u v : ℝ) := by
  simpa only [Real.norm_eq_abs, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def,
    SimpleGraph.WithGraphDist.toVert_ofVert] using φ.norm_sub_apply_le (.ofVert u) (.ofVert v)

/-- Pointwise growth bound `|φ (.ofVert v)| ≤ ‖φ‖ * G.dist v v₀` for `φ : GraphEval G v₀`. -/
theorem eval_apply_abs_le (φ : GraphEval G v₀) (v : V) :
    |φ (.ofVert v)| ≤ ‖φ‖ * (G.dist v v₀ : ℝ) := by
  simpa only [LipZeroMap.map_basepoint, sub_zero] using eval_apply_abs_sub_le φ v v₀

/-- Uniform diameter bound `|φ (.ofVert v)| ≤ ‖φ‖ * D` on a `D`-bounded connected graph `G`. -/
theorem eval_apply_abs_le_diam (φ : GraphEval G v₀) {D : ℕ}
    (hD : IsGraphBounded G D) (v : V) : |φ (.ofVert v)| ≤ ‖φ‖ * (D : ℝ) :=
  (eval_apply_abs_le φ v).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hD v v₀) (norm_nonneg φ))

end CanonicalCarriers

/-! ### Bounded Real Sequences $\mathcal{B}(\mathbb{R})$ and Walk Compositions -/

section BoundedSequencesAndComposition

/-- Weighted metric $d_{\mathbb{R},\tau}(a, b) = \sum_{i=0}^\infty \tau_i |a_i - b_i|$ on
$\mathcal{B}(\mathbb{R}) = (\mathbb{N} \to^b \mathbb{R})$. -/
noncomputable def seqWeightedDist (τ : WeightSeq) (a b : ℕ →ᵇ ℝ) : ℝ := ∑' i : ℕ, τ i * |a i - b i|

/-- Definitional unfolding of `seqWeightedDist`. -/
theorem seqWeightedDist_def (τ : WeightSeq) (a b : ℕ →ᵇ ℝ) :
    seqWeightedDist τ a b = ∑' i : ℕ, τ i * |a i - b i| := by unfold seqWeightedDist; rfl

theorem summable_seqWeightedDist (τ : WeightSeq) (a b : ℕ →ᵇ ℝ) :
    Summable (fun i : ℕ ↦ τ i * |a i - b i|) := by
  refine Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (τ.nonneg i) (abs_nonneg _))
    (fun i ↦ mul_le_mul_of_nonneg_left ?_ (τ.nonneg i)) (τ.summable.mul_right (dist a b))
  simpa only [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist (f := a) (g := b) i

theorem seqWeightedDist_nonneg (τ : WeightSeq) (a b : ℕ →ᵇ ℝ) : 0 ≤ seqWeightedDist τ a b :=
  seqWeightedDist_def τ a b ▸ tsum_nonneg fun i ↦ mul_nonneg (τ.nonneg i) (abs_nonneg _)

@[simp] theorem seqWeightedDist_self (τ : WeightSeq) (a : ℕ →ᵇ ℝ) :
    seqWeightedDist τ a a = 0 := by simp [seqWeightedDist_def]

theorem seqWeightedDist_comm (τ : WeightSeq) (a b : ℕ →ᵇ ℝ) :
    seqWeightedDist τ a b = seqWeightedDist τ b a := by simp [seqWeightedDist_def, abs_sub_comm]

theorem seqWeightedDist_triangle (τ : WeightSeq) (a b c : ℕ →ᵇ ℝ) :
    seqWeightedDist τ a c ≤ seqWeightedDist τ a b + seqWeightedDist τ b c := by
  rw [seqWeightedDist_def, seqWeightedDist_def, seqWeightedDist_def,
    ← (summable_seqWeightedDist τ a b).tsum_add (summable_seqWeightedDist τ b c)]
  refine (summable_seqWeightedDist τ a c).tsum_le_tsum (fun i ↦ ?_)
    ((summable_seqWeightedDist τ a b).add (summable_seqWeightedDist τ b c))
  exact (mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (τ.nonneg i)).trans_eq (mul_add _ _ _)

theorem eq_of_seqWeightedDist_eq_zero (τ : WeightSeq) {a b : ℕ →ᵇ ℝ}
    (h : seqWeightedDist τ a b = 0) : a = b := by
  ext i
  have hle : τ i * |a i - b i| ≤ 0 := h ▸ seqWeightedDist_def τ a b ▸
    (summable_seqWeightedDist τ a b).le_tsum i (fun j _ ↦ mul_nonneg (τ.nonneg j) (abs_nonneg _))
  rcases mul_eq_zero.mp (le_antisymm hle (mul_nonneg (τ.nonneg i) (abs_nonneg _))) with hτ | hab
  · exact absurd hτ (ne_of_gt (τ.pos i))
  · exact sub_eq_zero.mp (abs_eq_zero.mp hab)

/-- Weighted `MetricSpace` on `ℕ →ᵇ ℝ` induced by `τ : WeightSeq`. -/
@[instance_reducible] noncomputable def seqWeightedMetricSpace (τ : WeightSeq) :
    MetricSpace (ℕ →ᵇ ℝ) where
  dist := seqWeightedDist τ; dist_self := seqWeightedDist_self τ
  dist_comm := seqWeightedDist_comm τ; dist_triangle := seqWeightedDist_triangle τ
  eq_of_dist_eq_zero := eq_of_seqWeightedDist_eq_zero τ
  edist_dist a b := by rw [ENNReal.ofReal_eq_coe_nnreal (seqWeightedDist_nonneg τ a b)]

@[simp] theorem seqWeightedMetricSpace_dist (τ : WeightSeq) (a b : ℕ →ᵇ ℝ) :
    @Dist.dist (ℕ →ᵇ ℝ) (seqWeightedMetricSpace τ).toDist a b = seqWeightedDist τ a b := by
  unfold seqWeightedMetricSpace; rfl

variable {V : Type*} {G : SimpleGraph V} [Fact G.Connected] {v₀ : V}

/-- **Lemma 3.1 (part (i))**: composing an evaluation `φ : GraphEval G v₀`
with any walk `w : GraphWalk G` produces a bounded sequence `compWalkBounded φ hD w : ℕ →ᵇ ℝ`. -/
noncomputable def compWalkBounded (φ : GraphEval G v₀) {D : ℕ} (hD : IsGraphBounded G D)
    (w : GraphWalk G) : ℕ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
  ⟨fun i : ℕ ↦ φ (.ofVert (w i)), continuous_of_discreteTopology⟩ (‖φ‖ * (D : ℝ)) fun i j ↦
    (Real.dist_eq _ _).trans_le ((eval_apply_abs_sub_le φ (w i) (w j)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hD (w i) (w j)) (norm_nonneg φ)))

/-- Definitional unfolding of `compWalkBounded`. -/
theorem compWalkBounded_def (φ : GraphEval G v₀) {D : ℕ} (hD : IsGraphBounded G D)
    (w : GraphWalk G) : compWalkBounded φ hD w = BoundedContinuousFunction.mkOfBound
      ⟨fun i : ℕ ↦ φ (.ofVert (w i)), continuous_of_discreteTopology⟩ (‖φ‖ * (D : ℝ)) fun i j ↦
        (Real.dist_eq _ _).trans_le ((eval_apply_abs_sub_le φ (w i) (w j)).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hD (w i) (w j)) (norm_nonneg φ))) := by
  unfold compWalkBounded; rfl

@[simp] theorem compWalkBounded_apply (φ : GraphEval G v₀) {D : ℕ}
    (hD : IsGraphBounded G D) (w : GraphWalk G) (i : ℕ) :
    compWalkBounded φ hD w i = φ (.ofVert (w i)) := by unfold compWalkBounded; rfl

private theorem comp_walk_eq (φ : GraphEval G v₀) (w : GraphWalk G) :
    (fun i : ℕ ↦ φ (.ofVert (w i))) = (φ : G.WithGraphDist → ℝ) ∘ w.toWithGraphDistSeq := by
  ext i; simp

theorem isLipschitz_comp_walk (φ : GraphEval G v₀) (w : GraphWalk G) :
    Metric.IsLipschitz (fun i : ℕ ↦ φ (.ofVert (w i))) :=
  comp_walk_eq φ w ▸ φ.isLipschitz.comp w.lipschitzWith_toWithGraphDistSeq.isLipschitz

/-- **Lemma 3.1 (part (i) seminorm bound)**: for every `φ : GraphEval G v₀`
and `w : GraphWalk G`, `‖φ ∘ w‖_Lip ≤ ‖φ‖`. -/
theorem lipschitzSeminorm_comp_walk_le (φ : GraphEval G v₀) (w : GraphWalk G) :
    Metric.lipschitzSeminorm (fun i : ℕ ↦ φ (.ofVert (w i))) ≤ ‖φ‖ :=
  comp_walk_eq φ w ▸ (Metric.lipschitzSeminorm_comp_le φ.isLipschitz
    w.lipschitzWith_toWithGraphDistSeq.isLipschitz).trans
    ((mul_le_mul_of_nonneg_left w.lipschitzSeminorm_toWithGraphDistSeq_le_one
      (norm_nonneg φ)).trans_eq (mul_one _))

/-- **Lemma 3.1 (part (ii))**: the Lipschitz norm of `φ : GraphEval G v₀`
equals the supremum of `‖φ ∘ w‖_Lip` over all walks `w : GraphWalk G`. -/
theorem norm_eq_iSup_walk (φ : GraphEval G v₀) :
    ‖φ‖ = ⨆ w : GraphWalk G, Metric.lipschitzSeminorm (fun i : ℕ ↦ φ (.ofVert (w i))) := by
  have hnonempty : Nonempty (GraphWalk G) := ⟨GraphWalk.const v₀⟩
  have hbdd : BddAbove (Set.range fun w : GraphWalk G ↦
      Metric.lipschitzSeminorm (fun i : ℕ ↦ φ (.ofVert (w i)))) :=
    ⟨‖φ‖, by rintro _ ⟨w, rfl⟩; exact lipschitzSeminorm_comp_walk_le φ w⟩
  refine le_antisymm ?_ (ciSup_le (lipschitzSeminorm_comp_walk_le φ))
  have hM : 0 ≤ ⨆ w : GraphWalk G, Metric.lipschitzSeminorm (fun i : ℕ ↦ φ (.ofVert (w i))) :=
    (Metric.lipschitzSeminorm_nonneg _).trans (le_ciSup hbdd (GraphWalk.const v₀))
  rw [LipZeroMap.norm_def]
  refine Metric.lipschitzSeminorm_le_of_forall hM fun x y ↦ ?_
  rw [Real.dist_eq]
  rcases eq_or_ne x y with rfl | _
  · simp
  · obtain ⟨p, hp⟩ := Fact.out (p := G.Connected).exists_walk_length_eq_dist x.toVert y.toVert
    let w : GraphWalk G := GraphWalk.ofWalk p
    have hw0 : (SimpleGraph.WithGraphDist.ofVert (w 0) : G.WithGraphDist) = x := by simp [w]
    have hwl : (SimpleGraph.WithGraphDist.ofVert (w p.length) : G.WithGraphDist) = y := by
      simp [w]
    have hd : dist (0 : ℕ) p.length = dist x y := by
      rw [Nat.dist_eq, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast, hp,
        SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    have hstep : |φ x - φ y| ≤
        Metric.lipschitzSeminorm (fun i : ℕ ↦ φ (.ofVert (w i))) * dist x y := by
      simpa only [Real.dist_eq, hw0, hwl, hd] using
        Metric.dist_le_lipschitzSeminorm_mul_dist (isLipschitz_comp_walk φ w) 0 p.length
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_ciSup hbdd w) dist_nonneg)

/-- **Lemma 3.1 (part (iii))**: `w ↦ compWalkBounded φ hD w` is
`‖φ‖₊`-Lipschitz from `(GraphWalk G, walkMetricSpace τ hD)` to
`(ℕ →ᵇ ℝ, seqWeightedMetricSpace τ)`. -/
theorem lipschitzWith_compWalkBounded (φ : GraphEval G v₀) {D : ℕ} (hD : IsGraphBounded G D)
    (τ : WeightSeq) : @LipschitzWith (GraphWalk G) (ℕ →ᵇ ℝ)
      (walkMetricSpace τ hD).toPseudoEMetricSpace (seqWeightedMetricSpace τ).toPseudoEMetricSpace
      ‖φ‖₊ (compWalkBounded φ hD) := by
  refine @LipschitzWith.of_dist_le_mul (GraphWalk G) (ℕ →ᵇ ℝ)
    (walkMetricSpace τ hD).toPseudoMetricSpace (seqWeightedMetricSpace τ).toPseudoMetricSpace
    ‖φ‖₊ (compWalkBounded φ hD) fun w u ↦ ?_
  change @Dist.dist (ℕ →ᵇ ℝ) (seqWeightedMetricSpace τ).toDist (compWalkBounded φ hD w)
    (compWalkBounded φ hD u) ≤ ‖φ‖ * @Dist.dist (GraphWalk G) (walkMetricSpace τ hD).toDist w u
  rw [seqWeightedMetricSpace_dist, walkMetricSpace_dist, seqWeightedDist_def, walkDist_def,
    ← tsum_mul_left]
  refine (summable_seqWeightedDist τ _ _).tsum_le_tsum (fun i ↦ ?_)
    ((summable_seqGraphDist τ hD w u).mul_left ‖φ‖)
  simp only [compWalkBounded_apply]
  exact (mul_le_mul_of_nonneg_left (eval_apply_abs_sub_le φ (w i) (u i))
    (τ.nonneg i)).trans_eq (by ring)

/-- **Lemma 3.1 (part (iii) seminorm bound)**: the Lipschitz seminorm of
`compWalkBounded φ hD` into `(ℕ →ᵇ ℝ, seqWeightedMetricSpace τ)` is at most `‖φ‖`. -/
theorem lipschitzSeminorm_compWalkBounded_le (φ : GraphEval G v₀) {D : ℕ}
    (hD : IsGraphBounded G D) (τ : WeightSeq) :
    @Metric.lipschitzSeminorm (GraphWalk G) (ℕ →ᵇ ℝ) (walkMetricSpace τ hD).toPseudoMetricSpace
      (seqWeightedMetricSpace τ).toPseudoMetricSpace (compWalkBounded φ hD) ≤ ‖φ‖ :=
  @Metric.lipschitzSeminorm_le_coe (GraphWalk G) (ℕ →ᵇ ℝ) (walkMetricSpace τ hD).toPseudoMetricSpace
    (seqWeightedMetricSpace τ).toPseudoMetricSpace (compWalkBounded φ hD) ‖φ‖₊
    (lipschitzWith_compWalkBounded φ hD τ)

end BoundedSequencesAndComposition

/-! ### Walk Restrictions, Duality Brackets, and Dual Norm Characterization -/

section DualityBrackets

variable {V : Type*} {G : SimpleGraph V}

/-- Restriction $w(A) : \mathbb{N} \to V$ of a walk $w \in W(G)$ to an index set
$A \subseteq \mathbb{N}$, equal to $w(i)$ for $i \in A$ and $v_0$ for $i \notin A$. -/
noncomputable def walkRestrict (v₀ : V) (w : GraphWalk G) (A : Set ℕ) : ℕ → V := by
  classical exact fun i ↦ if i ∈ A then w i else v₀

/-- Definitional unfolding of `walkRestrict`. -/
theorem walkRestrict_def (v₀ : V) (w : GraphWalk G) (A : Set ℕ) :
    walkRestrict v₀ w A = fun i ↦ by classical exact if i ∈ A then w i else v₀ := by
  unfold walkRestrict; rfl

@[simp] theorem walkRestrict_of_mem {v₀ : V} (w : GraphWalk G) {A : Set ℕ} {i : ℕ} (hi : i ∈ A) :
    walkRestrict v₀ w A i = w i := by
  classical rw [walkRestrict_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp] theorem walkRestrict_of_notMem {v₀ : V} (w : GraphWalk G) {A : Set ℕ} {i : ℕ}
    (hi : i ∉ A) : walkRestrict v₀ w A i = v₀ := by
  classical rw [walkRestrict_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hi

@[simp] theorem walkRestrict_univ (v₀ : V) (w : GraphWalk G) :
    walkRestrict v₀ w Set.univ = w := by ext i; simp [walkRestrict_of_mem]

@[simp] theorem walkRestrict_empty (v₀ : V) (w : GraphWalk G) :
    walkRestrict v₀ w ∅ = fun _ ↦ v₀ := by ext i; simp [walkRestrict_of_notMem]

theorem seqGraphDist_walkRestrict_eq (τ : WeightSeq) (v₀ : V) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) =
      ∑' i : ℕ, by classical exact if i ∈ A then τ i * (G.dist (w₁ i) (w₂ i) : ℝ) else 0 := by
  classical rw [seqGraphDist_def]; congr 1 with i; by_cases hi : i ∈ A <;> simp [hi]

theorem seqGraphDist_walkRestrict_le_walkDist (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) ≤ walkDist τ w₁ w₂ := by
  classical rw [seqGraphDist_def, walkDist_def]
  refine (summable_seqGraphDist τ hD _ _).tsum_le_tsum (fun i ↦ ?_)
    (summable_seqGraphDist τ hD w₁ w₂)
  by_cases hi : i ∈ A <;> simp [hi, mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)]

private theorem walkDist_nonneg (τ : WeightSeq) (w₁ w₂ : GraphWalk G) : 0 ≤ walkDist τ w₁ w₂ :=
  walkDist_def τ w₁ w₂ ▸ tsum_nonneg fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)

variable [Fact G.Connected] {v₀ : V}

/-- Duality pairing $\langle w, \varphi \rangle = \sum_{i=0}^\infty \tau_i \, \varphi(w(i))$
between a walk $w \in W(G)$ and an evaluation $\varphi \in E(G)$. -/
noncomputable def walkPairing (τ : WeightSeq) (w : GraphWalk G) (φ : GraphEval G v₀) : ℝ :=
  ∑' i : ℕ, τ i * φ (.ofVert (w i))

/-- Definitional unfolding of `walkPairing`. -/
theorem walkPairing_def (τ : WeightSeq) (w : GraphWalk G) (φ : GraphEval G v₀) :
    walkPairing τ w φ = ∑' i : ℕ, τ i * φ (.ofVert (w i)) := by unfold walkPairing; rfl

theorem summable_walkPairing (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (w : GraphWalk G) (φ : GraphEval G v₀) : Summable (fun i : ℕ ↦ τ i * φ (.ofVert (w i))) := by
  refine Summable.of_norm_bounded (τ.summable.mul_right (‖φ‖ * (D : ℝ))) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ.nonneg i)]
  exact mul_le_mul_of_nonneg_left (eval_apply_abs_le_diam φ hD (w i)) (τ.nonneg i)

/-- Difference duality pairing $\langle w_1 \circleddash w_2, \varphi \rangle =
\langle w_1, \varphi \rangle - \langle w_2, \varphi \rangle$. -/
noncomputable def walkDiffPairing (τ : WeightSeq) (w₁ w₂ : GraphWalk G)
    (φ : GraphEval G v₀) : ℝ := walkPairing τ w₁ φ - walkPairing τ w₂ φ

/-- Definitional unfolding of `walkDiffPairing`. -/
theorem walkDiffPairing_def (τ : WeightSeq) (w₁ w₂ : GraphWalk G) (φ : GraphEval G v₀) :
    walkDiffPairing τ w₁ w₂ φ = walkPairing τ w₁ φ - walkPairing τ w₂ φ := by
  unfold walkDiffPairing; rfl

theorem walkDiffPairing_eq_tsum (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (w₁ w₂ : GraphWalk G) (φ : GraphEval G v₀) :
    walkDiffPairing τ w₁ w₂ φ = ∑' i : ℕ, τ i * (φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))) := by
  rw [walkDiffPairing_def, walkPairing_def, walkPairing_def,
    ← (summable_walkPairing τ hD w₁ φ).tsum_sub (summable_walkPairing τ hD w₂ φ)]
  congr 1 with i; ring

/-- Restricted difference pairing $\langle w_1 \circleddash w_2, \varphi \rangle (A) =
\langle w_1(A) \circleddash w_2(A), \varphi \rangle =
\sum_{i \in A} \tau_i \, (\varphi(w_1(i)) - \varphi(w_2(i)))$. -/
noncomputable def walkDiffPairingSet (τ : WeightSeq) (v₀ : V) (w₁ w₂ : GraphWalk G) (A : Set ℕ)
    (φ : GraphEval G v₀) : ℝ :=
  ∑' i : ℕ, τ i * (φ (.ofVert (walkRestrict v₀ w₁ A i)) - φ (.ofVert (walkRestrict v₀ w₂ A i)))

/-- Definitional unfolding of `walkDiffPairingSet`. -/
theorem walkDiffPairingSet_def (τ : WeightSeq) (v₀ : V) (w₁ w₂ : GraphWalk G) (A : Set ℕ)
    (φ : GraphEval G v₀) : walkDiffPairingSet τ v₀ w₁ w₂ A φ = ∑' i : ℕ,
      τ i * (φ (.ofVert (walkRestrict v₀ w₁ A i)) - φ (.ofVert (walkRestrict v₀ w₂ A i))) := by
  unfold walkDiffPairingSet; rfl

theorem walkDiffPairingSet_eq_indicator_tsum (τ : WeightSeq) (v₀ : V) (w₁ w₂ : GraphWalk G)
    (A : Set ℕ) (φ : GraphEval G v₀) :
    walkDiffPairingSet τ v₀ w₁ w₂ A φ = ∑' i : ℕ, by
      classical exact if i ∈ A then τ i * (φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))) else 0 := by
  classical rw [walkDiffPairingSet_def]; congr 1 with i; by_cases hi : i ∈ A <;> simp [hi]

theorem walkDiffPairingSet_univ (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (w₁ w₂ : GraphWalk G) (φ : GraphEval G v₀) :
    walkDiffPairingSet τ v₀ w₁ w₂ Set.univ φ = walkDiffPairing τ w₁ w₂ φ := by
  rw [walkDiffPairing_eq_tsum τ hD, walkDiffPairingSet_def]; simp

theorem summable_walkDiffPairingSet (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (v₀ : V) (w₁ w₂ : GraphWalk G) (A : Set ℕ) (φ : GraphEval G v₀) :
    Summable (fun i : ℕ ↦
      τ i * (φ (.ofVert (walkRestrict v₀ w₁ A i)) - φ (.ofVert (walkRestrict v₀ w₂ A i)))) := by
  refine Summable.of_norm_bounded (τ.summable.mul_right (2 * (‖φ‖ * (D : ℝ)))) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ.nonneg i)]
  have h1 := eval_apply_abs_le_diam φ hD (walkRestrict v₀ w₁ A i)
  have h2 := eval_apply_abs_le_diam φ hD (walkRestrict v₀ w₂ A i)
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (τ.nonneg i)

theorem abs_walkDiffPairingSet_le_norm_mul_seqGraphDist (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (w₁ w₂ : GraphWalk G) (A : Set ℕ)
    (φ : GraphEval G v₀) : |walkDiffPairingSet τ v₀ w₁ w₂ A φ| ≤
      ‖φ‖ * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
  rw [walkDiffPairingSet_def, seqGraphDist_def, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (summable_walkDiffPairingSet τ hD v₀ w₁ w₂ A φ).norm).trans ?_
  refine (summable_walkDiffPairingSet τ hD v₀ w₁ w₂ A φ).norm.tsum_le_tsum (fun i ↦ ?_)
    ((summable_seqGraphDist τ hD _ _).mul_left ‖φ‖)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ.nonneg i)]
  exact (mul_le_mul_of_nonneg_left (eval_apply_abs_sub_le φ _ _) (τ.nonneg i)).trans_eq (by ring)

theorem abs_walkDiffPairingSet_le_norm_mul_walkDist (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (w₁ w₂ : GraphWalk G) (A : Set ℕ)
    (φ : GraphEval G v₀) : |walkDiffPairingSet τ v₀ w₁ w₂ A φ| ≤ ‖φ‖ * walkDist τ w₁ w₂ :=
  (abs_walkDiffPairingSet_le_norm_mul_seqGraphDist τ hD v₀ w₁ w₂ A φ).trans
    (mul_le_mul_of_nonneg_left
      (seqGraphDist_walkRestrict_le_walkDist τ hD v₀ w₁ w₂ A) (norm_nonneg φ))

/-- **Section 3 Lemma (part (i), unlabelled, line 430)**: the Lipschitz norm of
`φ : GraphEval G v₀` equals the supremum of
`|⟨w₁ ⊖ w₂ (A), φ⟩| / d_τ(w₁, w₂)` over distinct walks `w₁ ≠ w₂` and subsets `A : Set ℕ`. -/
theorem norm_eq_sSup_walkDiffPairingSet (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (φ : GraphEval G v₀) :
    ‖φ‖ = sSup { r : ℝ | ∃ (w₁ w₂ : GraphWalk G) (A : Set ℕ),
      w₁ ≠ w₂ ∧ r = |walkDiffPairingSet τ v₀ w₁ w₂ A φ| / walkDist τ w₁ w₂ } := by
  let S : Set ℝ := { r : ℝ | ∃ (w₁ w₂ : GraphWalk G) (A : Set ℕ),
    w₁ ≠ w₂ ∧ r = |walkDiffPairingSet τ v₀ w₁ w₂ A φ| / walkDist τ w₁ w₂ }
  have hdist_pos : ∀ {w₁ w₂ : GraphWalk G}, w₁ ≠ w₂ → 0 < walkDist τ w₁ w₂ := fun hne ↦ by
    simpa only [walkMetricSpace_dist] using
      (@dist_pos (GraphWalk G) (walkMetricSpace τ hD) _ _).mpr hne
  have hmem_le : ∀ r ∈ S, r ≤ ‖φ‖ := fun _ ⟨w₁, w₂, A, hne, hr⟩ ↦ hr ▸
    (div_le_iff₀ (hdist_pos hne)).mpr
      (abs_walkDiffPairingSet_le_norm_mul_walkDist τ hD v₀ w₁ w₂ A φ)
  have hS_bdd : BddAbove S := ⟨‖φ‖, hmem_le⟩
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hφ0 : φ = 0 := by
      ext x; rw [SimpleGraph.WithGraphDist.ext (hsub.elim x.toVert v₀), LipZeroMap.map_basepoint,
        LipZeroMap.zero_apply]
    have hS0 : S = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨w₁, w₂, _, h, _⟩ ↦
      h (GraphWalk.ext fun _ ↦ hsub.elim _ _)
    change ‖φ‖ = sSup S; rw [hφ0, norm_zero, hS0, Real.sSup_empty]
  · obtain ⟨u, v, huv⟩ := hnontriv.exists_pair_ne
    have hwne0 : GraphWalk.const (G := G) u ≠ GraphWalk.const (G := G) v :=
      fun h ↦ huv (by simpa using congrArg (fun w : GraphWalk G ↦ w 0) h)
    have hS_ne : S.Nonempty := ⟨_, GraphWalk.const u, GraphWalk.const v, Set.univ, hwne0, rfl⟩
    refine le_antisymm ?_ (csSup_le hS_ne hmem_le)
    have hsSup_nonneg : 0 ≤ sSup S := by
      rcases hS_ne with ⟨_, w₁, w₂, A, _, rfl⟩
      exact (div_nonneg (abs_nonneg _) (walkDist_nonneg τ _ _)).trans
        (le_csSup hS_bdd ⟨w₁, w₂, A, ‹_›, rfl⟩)
    rw [LipZeroMap.norm_def]
    refine Metric.lipschitzSeminorm_le_of_forall hsSup_nonneg fun x y ↦ ?_
    rw [Real.dist_eq]
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · have hwne : GraphWalk.const (G := G) x.toVert ≠ GraphWalk.const y.toVert := fun h ↦ hxy
        (SimpleGraph.WithGraphDist.ext (by simpa using congrArg (fun w : GraphWalk G ↦ w 0) h))
      have hpair : walkDiffPairingSet τ v₀ (.const x.toVert) (.const y.toVert) Set.univ φ =
          φ x - φ y := by
        rw [walkDiffPairingSet_univ τ hD, walkDiffPairing_eq_tsum τ hD]
        simp only [GraphWalk.const_apply, SimpleGraph.WithGraphDist.ofVert_toVert,
          tsum_mul_right, τ.tsum_eq_one, one_mul]
      have hdist : walkDist τ (GraphWalk.const (G := G) x.toVert) (.const y.toVert) =
          dist x y := by
        rw [walkDist_def, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
        simp only [GraphWalk.const_apply, tsum_mul_right, τ.tsum_eq_one, one_mul]
      have hle := le_csSup hS_bdd ⟨.const x.toVert, .const y.toVert, Set.univ, hwne,
        by rw [hpair, hdist]⟩
      change |φ x - φ y| ≤ sSup S * dist x y
      rw [← hdist] at hle ⊢; exact (div_le_iff₀ (hdist_pos hwne)).mp hle

/-- **Section 3 Lemma (part (ii), unlabelled, line 433)**: Kantorovich–Rubinstein bound
$\sup_{\|\varphi\| \le 1} |\langle w_1 \circleddash w_2, \varphi \rangle| \le d_\tau(w_1,w_2)$. -/
theorem sSup_walkDiffPairing_le_walkDist (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (w₁ w₂ : GraphWalk G) : sSup { r : ℝ | ∃ φ : GraphEval G v₀,
      ‖φ‖ ≤ 1 ∧ r = |walkDiffPairing τ w₁ w₂ φ| } ≤ walkDist τ w₁ w₂ := by
  refine csSup_le ⟨0, 0, by simp, by simp [walkDiffPairing_def, walkPairing_def]⟩ ?_
  rintro _ ⟨φ, hφ, rfl⟩; rw [← walkDiffPairingSet_univ τ hD]
  exact (abs_walkDiffPairingSet_le_norm_mul_walkDist τ hD v₀ w₁ w₂ _ φ).trans
    ((mul_le_mul_of_nonneg_right hφ (walkDist_nonneg τ w₁ w₂)).trans_eq (one_mul _))

end DualityBrackets

/-! ### Arens–Eells Free Space $\mathcal{F}(G)$ and Walk Embeddings -/

section FreeSpace

variable {V : Type*} {G : SimpleGraph V} [Fact G.Connected]

/-- **Lemma 3.3 (summability)**: for $w \in W(G)$ and $A \subseteq \mathbb{N}$,
the series $\sum_{i \in A} \tau_i \delta_{w(i)}$ converges unconditionally in $\mathcal{F}(G)$. -/
theorem summable_walkEmbed_term (v₀ : V) (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) (w : GraphWalk G) : Summable (fun i : ℕ ↦ @ite _ (i ∈ A)
      (Classical.propDecidable _) (τ i • LipschitzFree.dirac
        (SimpleGraph.WithGraphDist.ofVert v₀) (.ofVert (w i))) (0 : GraphFreeSpace G v₀)) := by
  classical
  refine Summable.of_norm_bounded (τ.summable.mul_right (D : ℝ)) fun i ↦ ?_
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, norm_smul, Real.norm_eq_abs, abs_of_nonneg (τ.nonneg i),
      LipschitzFree.norm_dirac, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hD (w i) v₀) (τ.nonneg i)
  · simp [hi, mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)]

/-- **Lemma 3.3**: canonical embedding
$\iota_A : W(G) \to \mathcal{F}(G)$, $w \mapsto \sum_{i \in A} \tau_i \delta_{w(i)}$. -/
noncomputable def walkEmbed (v₀ : V) (τ : WeightSeq) (A : Set ℕ) (w : GraphWalk G) :
    GraphFreeSpace G v₀ := ∑' i : ℕ, @ite _ (i ∈ A) (Classical.propDecidable _)
  (τ i • LipschitzFree.dirac (SimpleGraph.WithGraphDist.ofVert v₀) (.ofVert (w i)))
  (0 : GraphFreeSpace G v₀)

/-- Definitional unfolding of `walkEmbed`. -/
theorem walkEmbed_def (v₀ : V) (τ : WeightSeq) (A : Set ℕ) (w : GraphWalk G) :
    walkEmbed v₀ τ A w = ∑' i : ℕ, @ite _ (i ∈ A) (Classical.propDecidable _)
      (τ i • LipschitzFree.dirac (SimpleGraph.WithGraphDist.ofVert v₀) (.ofVert (w i)))
      (0 : GraphFreeSpace G v₀) := by unfold walkEmbed; rfl

theorem walkEmbed_apply_eval {v₀ : V} (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) (w : GraphWalk G) (φ : GraphEval G v₀) :
    (LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ (walkEmbed v₀ τ A w) =
      ∑' i : ℕ, by classical exact if i ∈ A then τ i * φ (.ofVert (w i)) else 0 := by
  classical
  let ψ := (LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ
  change ψ (walkEmbed v₀ τ A w) = _
  rw [walkEmbed_def, ψ.map_tsum (summable_walkEmbed_term v₀ τ hD A w)]
  congr 1 with i; by_cases hi : i ∈ A <;> simp [ψ, hi, smul_eq_mul]

private theorem summable_ite_eval {v₀ : V} (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) (w : GraphWalk G) (φ : GraphEval G v₀) :
    Summable (fun i : ℕ ↦ by classical exact if i ∈ A then τ i * φ (.ofVert (w i)) else 0) := by
  classical
  refine Summable.of_norm_bounded (τ.summable.mul_right (‖φ‖ * (D : ℝ))) fun i ↦ ?_
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ.nonneg i)]
    exact mul_le_mul_of_nonneg_left (eval_apply_abs_le_diam φ hD (w i)) (τ.nonneg i)
  · simp [hi, mul_nonneg (τ.nonneg i) (mul_nonneg (norm_nonneg φ) (Nat.cast_nonneg _))]

theorem walkEmbed_sub_apply_eval {v₀ : V} (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) (w₁ w₂ : GraphWalk G) (φ : GraphEval G v₀) :
    (LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ
      (walkEmbed v₀ τ A w₁ - walkEmbed v₀ τ A w₂) = walkDiffPairingSet τ v₀ w₁ w₂ A φ := by
  classical
  rw [map_sub, walkEmbed_apply_eval τ hD, walkEmbed_apply_eval τ hD,
    walkDiffPairingSet_eq_indicator_tsum,
    ← (summable_ite_eval τ hD A w₁ φ).tsum_sub (summable_ite_eval τ hD A w₂ φ)]
  congr 1 with i; by_cases hi : i ∈ A <;> simp [hi, mul_sub]

/-- **Lemma 3.3 (Lipschitz estimate)**:
$\|\iota_A(w_1) - \iota_A(w_2)\|_{\mathcal{F}} \le d_\tau(w_1(A), w_2(A)) \le d_\tau(w_1, w_2)$. -/
theorem norm_walkEmbed_sub_le (v₀ : V) (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) (w₁ w₂ : GraphWalk G) : ‖walkEmbed v₀ τ A w₁ - walkEmbed v₀ τ A w₂‖ ≤
      seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
  let m : GraphFreeSpace G v₀ := walkEmbed v₀ τ A w₁ - walkEmbed v₀ τ A w₂
  obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector'' ℝ m
  let φ : GraphEval G v₀ := LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀) ψ
  have h1 : ‖m‖ ≤ |walkDiffPairingSet τ v₀ w₁ w₂ A φ| := by
    rw [← walkEmbed_sub_apply_eval τ hD]; simp only [φ, LinearIsometryEquiv.symm_apply_apply]
    exact hψ_val.symm.trans_le (le_abs_self _)
  exact h1.trans ((abs_walkDiffPairingSet_le_norm_mul_seqGraphDist τ hD v₀ w₁ w₂ A φ).trans
    ((mul_le_mul_of_nonneg_right (by simpa [φ] using hψ_norm)
      (seqGraphDist_nonneg τ _ _)).trans_eq (one_mul _)))

/-- **Lemma 3.3 (1-Lipschitz continuity)**:
$\iota_A : (W(G), d_\tau) \to \mathcal{F}(G)$ is Lipschitz with constant at most `1`. -/
theorem lipschitzWith_walkEmbed (v₀ : V) (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) : @LipschitzWith (GraphWalk G) (GraphFreeSpace G v₀)
      (walkMetricSpace τ hD).toPseudoEMetricSpace _ 1 (walkEmbed v₀ τ A) := by
  refine @LipschitzWith.of_dist_le_mul (GraphWalk G) (GraphFreeSpace G v₀)
    (walkMetricSpace τ hD).toPseudoMetricSpace _ 1 (walkEmbed v₀ τ A) fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, walkMetricSpace_dist]
  exact (norm_walkEmbed_sub_le v₀ τ hD A w₁ w₂).trans
    (seqGraphDist_walkRestrict_le_walkDist τ hD v₀ w₁ w₂ A)

/-- **Lemma 3.3 (continuity)**:
$\iota_A : (W(G), d_\tau) \to \mathcal{F}(G)$ is continuous. -/
theorem continuous_walkEmbed (v₀ : V) (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) : @Continuous (GraphWalk G) (GraphFreeSpace G v₀)
      (walkMetricSpace τ hD).toUniformSpace.toTopologicalSpace _ (walkEmbed v₀ τ A) :=
  @LipschitzWith.continuous (GraphWalk G) (GraphFreeSpace G v₀)
    (walkMetricSpace τ hD).toPseudoEMetricSpace _ 1 (walkEmbed v₀ τ A)
    (lipschitzWith_walkEmbed v₀ τ hD A)

/-- **Lemma 3.3 (Lipschitz seminorm bound)**:
$\|\iota_A\|_{\mathrm{Lip}} \le 1$. -/
theorem lipschitzSeminorm_walkEmbed_le (v₀ : V) (τ : WeightSeq) {D : ℕ} (hD : IsGraphBounded G D)
    (A : Set ℕ) : @Metric.lipschitzSeminorm (GraphWalk G) (GraphFreeSpace G v₀)
      (walkMetricSpace τ hD).toPseudoMetricSpace _ (walkEmbed v₀ τ A) ≤ 1 :=
  @Metric.lipschitzSeminorm_le_coe (GraphWalk G) (GraphFreeSpace G v₀)
    (walkMetricSpace τ hD).toPseudoMetricSpace _ (walkEmbed v₀ τ A) 1
    (lipschitzWith_walkEmbed v₀ τ hD A)

/-- **Remark 3.4 (line 526)**: duality formula
$\|\iota_A(w)\|_{\mathcal{F}} = \sup_{\|\varphi\| \le 1} |\langle \iota_A(w), \varphi \rangle|$. -/
theorem norm_walkEmbed_eq_sSup (v₀ : V) (τ : WeightSeq) (A : Set ℕ) (w : GraphWalk G) :
    ‖walkEmbed v₀ τ A w‖ = sSup { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
      r = |(LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ
        (walkEmbed v₀ τ A w)| } := by
  let m : GraphFreeSpace G v₀ := walkEmbed v₀ τ A w
  have hle_norm : ∀ φ : GraphEval G v₀, ‖φ‖ ≤ 1 →
      |(LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ m| ≤ ‖m‖ := by
    intro φ hφ
    let ψ := (LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ
    have hψ : ‖ψ‖ ≤ 1 := by simpa [ψ] using hφ
    have hop : |ψ m| ≤ ‖ψ‖ * ‖m‖ := by simpa [Real.norm_eq_abs] using ψ.le_opNorm m
    exact hop.trans ((mul_le_mul_of_nonneg_right hψ (norm_nonneg m)).trans_eq (one_mul _))
  refine le_antisymm ?_
    (csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ hle_norm φ hφ)
  obtain ⟨ψ, hψ_norm, hψ_val⟩ := exists_dual_vector'' ℝ m
  let φ : GraphEval G v₀ := LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀) ψ
  refine le_csSup ⟨‖m‖, by rintro _ ⟨φ', hφ', rfl⟩; exact hle_norm φ' hφ'⟩
    ⟨φ, by simpa [φ] using hψ_norm, ?_⟩
  change ‖m‖ = |(LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ m|
  simp [φ, hψ_val]

end FreeSpace

/-! ### Pointwise Walk-Evaluation Topology $T_p$ and Weak* Compactness -/

section PointwiseCompactness

variable {V : Type*} {G : SimpleGraph V} [Fact G.Connected]

/-- The topology $T_p$ on $E(G)$ of pointwise convergence of the evaluation maps
$\varphi \mapsto \langle w_1 \circleddash w_2 (A), \varphi \rangle$ for $w_1, w_2 \in W(G)$
and $A \subseteq \mathbb{N}$. -/
@[instance_reducible] noncomputable def walkPointwiseTopology (τ : WeightSeq) (v₀ : V) :
    TopologicalSpace (GraphEval G v₀) := TopologicalSpace.induced (fun φ : GraphEval G v₀ ↦
  fun p : GraphWalk G × GraphWalk G × Set ℕ ↦ walkDiffPairingSet τ v₀ p.1 p.2.1 p.2.2 φ)
  Pi.topologicalSpace

/-- Definitional unfolding of `walkPointwiseTopology`. -/
theorem walkPointwiseTopology_def (τ : WeightSeq) (v₀ : V) : walkPointwiseTopology (G := G) τ v₀ =
    TopologicalSpace.induced (fun φ : GraphEval G v₀ ↦ fun p : GraphWalk G × GraphWalk G × Set ℕ ↦
      walkDiffPairingSet τ v₀ p.1 p.2.1 p.2.2 φ) Pi.topologicalSpace := by
  unfold walkPointwiseTopology; rfl

/-- The weak* topology on $E(G)$ induced from `WeakDual ℝ (GraphFreeSpace G v₀)` via
`(LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm`. -/
@[instance_reducible] noncomputable def weakStarEvalTopology (v₀ : V) :
    TopologicalSpace (GraphEval G v₀) := TopologicalSpace.induced (fun φ : GraphEval G v₀ ↦
  StrongDual.toWeakDual ((LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ))
  inferInstance

/-- Definitional unfolding of `weakStarEvalTopology`. -/
theorem weakStarEvalTopology_def (v₀ : V) : weakStarEvalTopology (G := G) v₀ =
    TopologicalSpace.induced (fun φ : GraphEval G v₀ ↦
      StrongDual.toWeakDual ((LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ))
      inferInstance := by unfold weakStarEvalTopology; rfl

/-- The topology $T_p$ is Hausdorff because constant walks separate points of $E(G)$. -/
theorem t2Space_walkPointwiseTopology (τ : WeightSeq) (v₀ : V) :
    @T2Space (GraphEval G v₀) (walkPointwiseTopology τ v₀) := by
  let tP := walkPointwiseTopology (G := G) τ v₀
  let g : GraphEval G v₀ → (GraphWalk G × GraphWalk G × Set ℕ → ℝ) :=
    fun φ p ↦ walkDiffPairingSet τ v₀ p.1 p.2.1 p.2.2 φ
  have hinj : Function.Injective g := fun φ₁ φ₂ h ↦ by
    ext x
    have hpair := congrFun h (GraphWalk.const x.toVert, GraphWalk.const v₀, Set.univ)
    dsimp only [g] at hpair
    simpa only [walkDiffPairingSet_def, walkRestrict_univ, GraphWalk.const_apply,
      SimpleGraph.WithGraphDist.ofVert_toVert, LipZeroMap.map_basepoint, sub_zero,
      tsum_mul_right, τ.tsum_eq_one, one_mul] using hpair
  exact @Topology.IsEmbedding.t2Space (GraphEval G v₀) (GraphWalk G × GraphWalk G × Set ℕ → ℝ)
    tP Pi.topologicalSpace Pi.t2Space g ⟨⟨walkPointwiseTopology_def τ v₀⟩, hinj⟩

/-- Banach–Alaoglu compactness of the closed unit ball $B_{E(G)}$ in `weakStarEvalTopology v₀`. -/
theorem isCompact_closedBall_weakStarEvalTopology (v₀ : V) :
    @IsCompact (GraphEval G v₀) (weakStarEvalTopology v₀)
      (Metric.closedBall (0 : GraphEval G v₀) 1) := by
  let tW := weakStarEvalTopology (G := G) v₀
  let f : GraphEval G v₀ → WeakDual ℝ (GraphFreeSpace G v₀) := fun φ ↦
    StrongDual.toWeakDual ((LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ)
  have hind : @Topology.IsInducing (GraphEval G v₀) (WeakDual ℝ (GraphFreeSpace G v₀))
      tW inferInstance f := ⟨weakStarEvalTopology_def v₀⟩
  rw [@Topology.IsInducing.isCompact_iff (GraphEval G v₀) (WeakDual ℝ (GraphFreeSpace G v₀))
    tW inferInstance (Metric.closedBall (0 : GraphEval G v₀) 1) f hind]
  have himg : f '' Metric.closedBall (0 : GraphEval G v₀) 1 =
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (GraphFreeSpace G v₀)) 1 := by
    ext ψ; simp only [f, mem_image, Metric.mem_closedBall, dist_zero_right, mem_preimage]
    exact ⟨fun ⟨φ, hφ, h⟩ ↦ h ▸ by simpa using hφ, fun hψ ↦
      ⟨LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀) ψ.toStrongDual,
        by simpa using hψ, by simp⟩⟩
  rw [himg]; exact WeakDual.isCompact_closedBall 0 1

/-- The pointwise walk-evaluation topology $T_p$ is coarser than the weak* topology
`weakStarEvalTopology v₀` (i.e., `weakStarEvalTopology v₀ ≤ walkPointwiseTopology τ v₀`). -/
theorem weakStarEvalTopology_le_walkPointwiseTopology (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) :
    weakStarEvalTopology (G := G) v₀ ≤ walkPointwiseTopology τ v₀ := by
  let tW := weakStarEvalTopology (G := G) v₀
  let f : GraphEval G v₀ → WeakDual ℝ (GraphFreeSpace G v₀) := fun φ ↦
    StrongDual.toWeakDual ((LipschitzFree.dualEquiv G.WithGraphDist (.ofVert v₀)).symm φ)
  rw [walkPointwiseTopology_def, ← @continuous_iff_le_induced _ _ _ tW Pi.topologicalSpace]
  refine @continuous_pi (GraphEval G v₀) (GraphWalk G × GraphWalk G × Set ℕ)
    (fun _ ↦ ℝ) tW (fun _ ↦ inferInstance) _ fun ⟨w₁, w₂, A⟩ ↦ ?_
  have heq : (fun φ : GraphEval G v₀ ↦ walkDiffPairingSet τ v₀ w₁ w₂ A φ) =
      (fun φ : GraphEval G v₀ ↦ (f φ) (walkEmbed v₀ τ A w₁ - walkEmbed v₀ τ A w₂)) :=
    funext fun φ ↦ (walkEmbed_sub_apply_eval τ hD A w₁ w₂ φ).symm
  exact heq ▸ (WeakDual.eval_continuous _).comp
    ((show tW = TopologicalSpace.induced f inferInstance from weakStarEvalTopology_def v₀) ▸
      @continuous_induced_dom _ _ f inferInstance)

/-- **Theorem 3.5 (part (i))**: the closed unit ball $B_{E(G)}$ is compact in
the pointwise walk-evaluation topology $T_p$. -/
theorem isCompact_closedBall_walkPointwiseTopology (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) :
    @IsCompact (GraphEval G v₀) (walkPointwiseTopology τ v₀)
      (Metric.closedBall (0 : GraphEval G v₀) 1) := by
  simpa using @IsCompact.image (GraphEval G v₀) (GraphEval G v₀) (weakStarEvalTopology v₀)
    (walkPointwiseTopology τ v₀) (Metric.closedBall (0 : GraphEval G v₀) 1) id
    (isCompact_closedBall_weakStarEvalTopology v₀)
    ((@continuous_id_iff_le _ (weakStarEvalTopology v₀) (walkPointwiseTopology τ v₀)).mpr
      (weakStarEvalTopology_le_walkPointwiseTopology τ hD v₀))

/-- **Theorem 3.5 (part (ii))**: on the closed unit ball $B_{E(G)}$, the
pointwise walk-evaluation topology $T_p$ coincides with `weakStarEvalTopology v₀`. -/
theorem walkPointwiseTopology_eq_weakStar_on_closedBall (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) :
    @TopologicalSpace.induced (Metric.closedBall (0 : GraphEval G v₀) 1)
      (GraphEval G v₀) (↑) (walkPointwiseTopology τ v₀) =
    @TopologicalSpace.induced (Metric.closedBall (0 : GraphEval G v₀) 1)
      (GraphEval G v₀) (↑) (weakStarEvalTopology v₀) := by
  let B : Set (GraphEval G v₀) := Metric.closedBall 0 1
  let tW := weakStarEvalTopology (G := G) v₀
  let tP := walkPointwiseTopology (G := G) τ v₀
  let tBW : TopologicalSpace ↥B := TopologicalSpace.induced Subtype.val tW
  let tBP : TopologicalSpace ↥B := TopologicalSpace.induced Subtype.val tP
  have hcompB : @CompactSpace ↥B tBW :=
    (@isCompact_iff_compactSpace (GraphEval G v₀) tW B).mp
      (isCompact_closedBall_weakStarEvalTopology v₀)
  have ht2B : @T2Space ↥B tBP := @Topology.IsEmbedding.t2Space ↥B (GraphEval G v₀) tBP tP
    (t2Space_walkPointwiseTopology τ v₀) Subtype.val ⟨⟨rfl⟩, Subtype.val_injective⟩
  have hid : @Continuous ↥B ↥B tBW tBP id := (@continuous_id_iff_le ↥B tBW tBP).mpr
    fun _ ⟨t, ht, hs⟩ ↦ ⟨t, weakStarEvalTopology_le_walkPointwiseTopology τ hD v₀ t ht, hs⟩
  let h : @Homeomorph ↥B ↥B tBW tBP :=
    @Continuous.homeoOfEquivCompactToT2 ↥B ↥B tBW tBP hcompB ht2B (Equiv.refl ↥B) hid
  have hind := @Topology.IsInducing.eq_induced ↥B ↥B tBW tBP ⇑h
    (@Homeomorph.isInducing ↥B ↥B tBW tBP h)
  have hidf : (⇑h : ↥B → ↥B) = id :=
    funext fun _ ↦ by dsimp [h, Continuous.homeoOfEquivCompactToT2]; rfl
  rw [hidf, @induced_id ↥B tBP] at hind
  exact hind.symm

end PointwiseCompactness

end Papers.arxiv_2508_19709
