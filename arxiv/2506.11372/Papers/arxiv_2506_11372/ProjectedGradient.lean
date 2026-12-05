module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding,
   "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery", arXiv:2506.11372,
   https://arxiv.org/abs/2506.11372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import Papers.arxiv_2506_11372.Defs
public import Papers.arxiv_2506_11372.ProximalHalfVariation

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Lp.Reflexive

/-!
# Projected Gradient Method via Surrogate Functional and Radius Determination

Formalization of Section 5 of Long Li and Liang Ding,
"$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery" (`arXiv:2506.11372`),
proved under standard Lean axioms.

## Main declarations

* `eq_chebyshevProj_iff_inner_le_zero`, `norm_chebyshevProj_sub_le`, `projL1BallL2`,
  `projL1BallFin`: variational characterization, non-expansiveness, and $\ell_1$-ball projections
  in $\ell_2(\mathbb{N}, \mathbb{R})$ and $\mathbb{R}^n$ (Definition `\label{def5.1}`,
  Lemma `\label{lem5.2}`).
* `IsBallStationary`, `isBallStationary_iff_proj_fixedPoint`,
  `isBallStationary_of_isMinOn_smoothObj`: first-order stationarity and projected fixed-point
  condition (Lemma `\label{lem5.3}`, Eq. `\eqref{equ5.3}`, `\eqref{equ5.4}`).
* `surrogateObj_eq_half_mul_norm_sub_sq_add`, `strictConvexOn_surrogateObj`,
  `existsUnique_min_surrogateObj`, `isMinOn_surrogateObj_iff_eq_proj`: strict convexity, unique
  minimization, and closed-form projection formula for $\mathcal{S}_{\beta,\gamma}$
  (Lemmas `\label{lem5.4}`, Eq. `\eqref{equ5.5}`, `\eqref{equ5.6}`).
* `SatisfiesPGAssumption`, `pgStep`, `pgIter`, `pgIter_smoothObj_antitone`,
  `pgIter_summable_sq_diff`, `pgIter_tendsto_diff_zero`: descent and vanishing step-difference
  convergence (Algorithm `\label{alg3}`, Assumption `\label{ass5.6}`, Lemma `\label{lem5.7}`).
* `pgIter_exists_subseq_tendsto_stationary`, `mdpBisectStep`, `mdpBisectIter`, `mdpRadius`,
  `stability_ballStationary_fin`, `stability_ballStationary_fin_unique`: subsequence convergence,
  Morozov bisection guarantees, and stability of stationary points (Theorems `\label{the5.8}`,
  Algorithm `\label{alg4}`).
* `continuousOn_l1Norm_halfVariation`, `strictAntiOn_l1Norm_halfVariation`,
  `antitoneOn_l1Norm_halfVariation`, `tendsto_l1Norm_halfVariation_zero_right_ennreal`,
  `tendsto_l1Norm_halfVariation_zero_right`, `tendsto_l1Norm_halfVariation_atTop`,
  `projL1BallL2_eq_halfVariation_of_lt_l1Norm`,
  `projL1BallL2_eq_self_and_tendsto_halfVariation_of_l1Norm_le`: continuity, monotonicity, limits
  of $\|\mathbb{H}_\alpha(a)\|_{\ell_1}$, and equivalence of $\mathbb{P}_R$ and
  $\mathbb{H}_\alpha$ in $\ell_2(\mathbb{N}, \mathbb{R})$ (Lemmas `\label{lem5.10}`).

## Formalization Notes

In Lemma `\label{lem5.7}`, our proof uses the constraint-set bound directly without dividing by
$r = \|A^*A\|$. In Theorem `\label{the5.9}`, stability requires $y^{\delta_n} \to y^\delta$ and
holds even when $x^* = 0$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2506_11372

private theorem le_zero_of_forall_Ioc_le_mul {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → a ≤ t * b) : a ≤ 0 := by
  by_contra hpos; push Not at hpos
  let c : ℝ := |b| + 1
  have hc : 0 < c := by positivity
  let t : ℝ := min 1 (a / (2 * c))
  have ht0 : 0 < t := lt_min one_pos (by positivity)
  have htb : t * b ≤ t * c :=
    mul_le_mul_of_nonneg_left ((le_abs_self b).trans (by dsimp only [c]; linarith)) ht0.le
  have htc : t * c ≤ a / 2 := calc
    t * c ≤ (a / (2 * c)) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
    _ = a / 2 := by field_simp [hc.ne']
  linarith [h t ht0 (min_le_left _ _)]

/-! ### Part A: Hilbert-space Chebyshev projection and $\ell_1$-balls (Def. 5.1, Lemma 5.2) -/

section HilbertProjection

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Variational inequality characterization of the metric projection onto a convex Chebyshev set
in a real inner product space. -/
theorem eq_chebyshevProj_iff_inner_le_zero {C : Set X} (hconv : Convex ℝ C)
    (hC : NormedSpace.IsChebyshev C) {x p : X} :
    p = NormedSpace.chebyshevProj hC x ↔ p ∈ C ∧ ∀ ω ∈ C, ⟪ω - p, x - p⟫ ≤ 0 := by
  rw [NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le hC]
  refine and_congr_right fun hp ↦ ⟨fun hmin ω hω ↦ ?_, fun hvi ω hω ↦ ?_⟩
  · refine le_zero_of_forall_Ioc_le_mul (b := (1 / 2 : ℝ) * ‖ω - p‖ ^ 2) fun t ht0 ht1 ↦ ?_
    have hz : (1 - t) • p + t • ω ∈ C := hconv hp hω (by linarith) ht0.le (by ring)
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - ((1 - t) • p + t • ω)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ hz) 2
    have hsub : x - ((1 - t) • p + t • ω) = (x - p) - t • (ω - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hsub, norm_sub_sq_real (x - p) (t • (ω - p)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0.le, mul_pow, real_inner_comm (ω - p) (x - p)] at hsq
    have h2 : t * (2 * ⟪ω - p, x - p⟫ - t * ‖ω - p‖ ^ 2) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_right h2 ht0]
  · have hsub : x - ω = (x - p) - (ω - p) := by abel
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - ω‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real (x - p) (ω - p), real_inner_comm (ω - p) (x - p)]
      nlinarith [hvi ω hω, sq_nonneg ‖ω - p‖]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - ω)]

/-- The metric projection onto a convex Chebyshev set satisfies the obtuse-angle inequality. -/
theorem inner_sub_chebyshevProj_le_zero {C : Set X} (hconv : Convex ℝ C)
    (hC : NormedSpace.IsChebyshev C) (x : X) {ω : X} (hω : ω ∈ C) :
    ⟪ω - NormedSpace.chebyshevProj hC x, x - NormedSpace.chebyshevProj hC x⟫ ≤ 0 :=
  ((eq_chebyshevProj_iff_inner_le_zero hconv hC).mp rfl).2 ω hω

/-- Non-expansiveness of the metric projection onto a convex Chebyshev set in a real inner product
space. -/
theorem norm_chebyshevProj_sub_le {C : Set X} (hconv : Convex ℝ C)
    (hC : NormedSpace.IsChebyshev C) (x x' : X) :
    ‖NormedSpace.chebyshevProj hC x - NormedSpace.chebyshevProj hC x'‖ ≤ ‖x - x'‖ := by
  set p := NormedSpace.chebyshevProj hC x
  set p' := NormedSpace.chebyshevProj hC x'
  have h1 := inner_sub_chebyshevProj_le_zero hconv hC x (NormedSpace.chebyshevProj_mem hC x')
  have h2 := inner_sub_chebyshevProj_le_zero hconv hC x' (NormedSpace.chebyshevProj_mem hC x)
  have h1' : ⟪p - p', p - x⟫ ≤ 0 := by
    rw [show p - p' = -(p' - p) by abel, show p - x = -(x - p) by abel,
      inner_neg_left, inner_neg_right, neg_neg]
    exact h1
  have hsum : ⟪p - p', (p - p') - (x - x')⟫ ≤ 0 := by
    rw [show (p - p') - (x - x') = (p - x) + (x' - p') by abel, inner_add_right]; linarith
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hsum
  have hsq : ‖p - p'‖ * ‖p - p'‖ ≤ ‖p - p'‖ * ‖x - x'‖ := by
    linarith [sq ‖p - p'‖, real_inner_le_norm (p - p') (x - x')]
  by_cases h0 : ‖p - p'‖ = 0
  · rw [h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left hsq (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Continuity of the metric projection onto a convex Chebyshev set. -/
theorem continuous_chebyshevProj {C : Set X} (hconv : Convex ℝ C)
    (hC : NormedSpace.IsChebyshev C) : Continuous (NormedSpace.chebyshevProj hC) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x x' ↦ ?_).continuous
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using norm_chebyshevProj_sub_le hconv hC x x'

end HilbertProjection

section L1BallProjections

/-- The closed $\ell_1$-ball $B_R$ in $\ell_2(\mathbb{N}, \mathbb{R})$ is closed. -/
theorem isClosed_l1BallL2 (R : ℝ) : IsClosed (l1BallL2 R) := by
  rw [l1BallL2_def]
  exact lowerSemicontinuous_l1Norm.isClosed_preimage (ENNReal.ofReal R)

/-- The closed $\ell_1$-ball $B_R$ in $\ell_2(\mathbb{N}, \mathbb{R})$ is convex. -/
theorem convex_l1BallL2 (R : ℝ) : Convex ℝ (l1BallL2 R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_l1BallL2_iff] at hx hy ⊢
  calc l1Norm (a • x + b • y)
      ≤ l1Norm (a • x) + l1Norm (b • y) := l1Norm_add_le _ _
    _ = ‖a‖ₑ * l1Norm x + ‖b‖ₑ * l1Norm y := by rw [l1Norm_smul, l1Norm_smul]
    _ = ENNReal.ofReal a * l1Norm x + ENNReal.ofReal b * l1Norm y := by
        rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal R + ENNReal.ofReal b * ENNReal.ofReal R := by gcongr
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * ENNReal.ofReal R := by ring
    _ = ENNReal.ofReal (a + b) * ENNReal.ofReal R := by rw [ENNReal.ofReal_add ha hb]
    _ = ENNReal.ofReal R := by rw [hab, ENNReal.ofReal_one, one_mul]

/-- Every element of `l1BallL2 R` has $\ell_2$-norm at most $R$ (for $R \ge 0$). -/
theorem norm_le_of_mem_l1BallL2 {R : ℝ} (hR : 0 ≤ R) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ∈ l1BallL2 R) : ‖x‖ ≤ R := by
  rw [mem_l1BallL2_iff] at hx
  have hfin : l1Norm x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  have h1 : (l1Norm x).toReal ≤ R := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rwa [ENNReal.toReal_ofReal hR] at h2
  exact (norm_le_toReal_l1Norm hfin).trans h1

/-- Every closed $\ell_1$-ball $B_R$ ($R \ge 0$) in $\ell_2(\mathbb{N}, \mathbb{R})$ is a Chebyshev
set. -/
theorem isChebyshev_l1BallL2 {R : ℝ} (hR : 0 ≤ R) :
    NormedSpace.IsChebyshev (l1BallL2 R) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ l1BallL2 R := by
    rw [mem_l1BallL2_iff, l1Norm_zero, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_le_ofReal hR
  exact NormedSpace.isChebyshev_of_surjective_inclusionInDoubleDual
    (lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ) (p := 2) (by norm_num) (by norm_num))
    ⟨0, h0⟩ (isClosed_l1BallL2 R) (convex_l1BallL2 R)

/-- Metric projection $\mathbb{P}_R$ onto the closed $\ell_1$-ball $B_R$ in
$\ell_2(\mathbb{N}, \mathbb{R})$. -/
def projL1BallL2 {R : ℝ} (hR : 0 ≤ R) (x : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  NormedSpace.chebyshevProj (isChebyshev_l1BallL2 hR) x

/-- Definitional expansion of `projL1BallL2`. -/
theorem projL1BallL2_def {R : ℝ} (hR : 0 ≤ R) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    projL1BallL2 hR x = NormedSpace.chebyshevProj (isChebyshev_l1BallL2 hR) x := by rfl

theorem projL1BallL2_mem {R : ℝ} (hR : 0 ≤ R) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    projL1BallL2 hR x ∈ l1BallL2 R :=
  NormedSpace.chebyshevProj_mem (isChebyshev_l1BallL2 hR) x

/-- Variational characterization of the $\ell_1$-ball projection in
$\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem eq_projL1BallL2_iff {R : ℝ} (hR : 0 ≤ R) {x p : lp (fun _ : ℕ ↦ ℝ) 2} :
    p = projL1BallL2 hR x ↔ p ∈ l1BallL2 R ∧ ∀ ω ∈ l1BallL2 R, ⟪ω - p, x - p⟫ ≤ 0 := by
  rw [projL1BallL2_def]
  exact eq_chebyshevProj_iff_inner_le_zero (convex_l1BallL2 R) (isChebyshev_l1BallL2 hR)

/-- Non-expansiveness of the $\ell_1$-ball projection in $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem norm_projL1BallL2_sub_le {R : ℝ} (hR : 0 ≤ R) (x x' : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖projL1BallL2 hR x - projL1BallL2 hR x'‖ ≤ ‖x - x'‖ := by
  rw [projL1BallL2_def, projL1BallL2_def]
  exact norm_chebyshevProj_sub_le (convex_l1BallL2 R) (isChebyshev_l1BallL2 hR) x x'

theorem projL1BallL2_eq_self_of_mem {R : ℝ} (hR : 0 ≤ R) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ∈ l1BallL2 R) : projL1BallL2 hR x = x := by
  rw [projL1BallL2_def]
  exact NormedSpace.chebyshevProj_eq_self_of_mem (isChebyshev_l1BallL2 hR) hx

/-- The closed $\ell_1$-ball $B_R$ in `EuclideanSpace ℝ (Fin n)` is closed. -/
theorem isClosed_l1BallFin (n : ℕ) (R : ℝ) : IsClosed (l1BallFin n R) := by
  rw [l1BallFin_def]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, |x i|) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      continuous_abs.comp (EuclideanSpace.proj i).continuous
  exact isClosed_Iic.preimage hcont

/-- The closed $\ell_1$-ball $B_R$ in `EuclideanSpace ℝ (Fin n)` is convex. -/
theorem convex_l1BallFin (n : ℕ) (R : ℝ) : Convex ℝ (l1BallFin n R) := by
  intro x hx y hy a b ha hb hab
  rw [mem_l1BallFin_iff] at hx hy ⊢
  calc ∑ i : Fin n, |(a • x + b • y) i|
      ≤ ∑ i : Fin n, (a * |x i| + b * |y i|) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = a * |x i| + b * |y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ i : Fin n, |x i|) + b * (∑ i : Fin n, |y i|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * R + b * R := by nlinarith
    _ = R := by rw [← add_mul, hab, one_mul]

/-- Every element of `l1BallFin n R` has Euclidean norm at most $R$. -/
theorem norm_le_of_mem_l1BallFin {n : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ l1BallFin n R) : ‖x‖ ≤ R := by
  rw [mem_l1BallFin_iff] at hx
  have hsum_nonneg : 0 ≤ ∑ i : Fin n, |x i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hR : 0 ≤ R := hsum_nonneg.trans hx
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : Fin n, |x i|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin n, (x i) ^ 2
        = ∑ i : Fin n, |x i| * |x i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← sq, sq_abs]
      _ ≤ ∑ i : Fin n, |x i| * (∑ j : Fin n, |x j|) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
      _ = (∑ i : Fin n, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hsqR : ‖x‖ ^ 2 ≤ R ^ 2 := hsq.trans (pow_le_pow_left₀ hsum_nonneg hx 2)
  nlinarith [norm_nonneg x]

/-- Every closed $\ell_1$-ball $B_R$ in `EuclideanSpace ℝ (Fin n)` is compact. -/
theorem isCompact_l1BallFin (n : ℕ) (R : ℝ) : IsCompact (l1BallFin n R) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
    (isClosed_l1BallFin n R) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_l1BallFin hx

/-- Every closed $\ell_1$-ball $B_R$ ($R \ge 0$) in `EuclideanSpace ℝ (Fin n)` is a Chebyshev
set. -/
theorem isChebyshev_l1BallFin {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    NormedSpace.IsChebyshev (l1BallFin n R) :=
  (NormedSpace.isChebyshev_iff_isProximinal_of_convex (convex_l1BallFin n R)).mpr
    ((isCompact_l1BallFin n R).isProximinal ⟨0, zero_mem_l1BallFin hR⟩)

/-- Metric projection onto the closed $\ell_1$-ball $B_R$ in `EuclideanSpace ℝ (Fin n)`. -/
def projL1BallFin {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  NormedSpace.chebyshevProj (isChebyshev_l1BallFin hR) x

/-- Definitional expansion of `projL1BallFin`. -/
theorem projL1BallFin_def {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    projL1BallFin hR x = NormedSpace.chebyshevProj (isChebyshev_l1BallFin hR) x := by rfl

theorem projL1BallFin_mem {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    projL1BallFin hR x ∈ l1BallFin n R :=
  NormedSpace.chebyshevProj_mem (isChebyshev_l1BallFin hR) x

/-- Variational characterization of the $\ell_1$-ball projection in `EuclideanSpace ℝ (Fin n)`. -/
theorem eq_projL1BallFin_iff {n : ℕ} {R : ℝ} (hR : 0 ≤ R) {x p : EuclideanSpace ℝ (Fin n)} :
    p = projL1BallFin hR x ↔ p ∈ l1BallFin n R ∧ ∀ ω ∈ l1BallFin n R, ⟪ω - p, x - p⟫ ≤ 0 := by
  rw [projL1BallFin_def]
  exact eq_chebyshevProj_iff_inner_le_zero (convex_l1BallFin n R) (isChebyshev_l1BallFin hR)

/-- Non-expansiveness of the $\ell_1$-ball projection in `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_projL1BallFin_sub_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (x x' : EuclideanSpace ℝ (Fin n)) :
    ‖projL1BallFin hR x - projL1BallFin hR x'‖ ≤ ‖x - x'‖ := by
  rw [projL1BallFin_def, projL1BallFin_def]
  exact norm_chebyshevProj_sub_le (convex_l1BallFin n R) (isChebyshev_l1BallFin hR) x x'

theorem projL1BallFin_eq_self_of_mem {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ l1BallFin n R) : projL1BallFin hR x = x := by
  rw [projL1BallFin_def]
  exact NormedSpace.chebyshevProj_eq_self_of_mem (isChebyshev_l1BallFin hR) hx

end L1BallProjections

/-! ### Part B: First-order optimality, surrogate minimization, and PG descent
(Lemmas 5.3–5.5, Algorithm 3, Assumption 5.6, Lemma 5.7) -/

section ProjectedGradientGeneral

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- First-order stationarity condition on a convex constraint set $C$:
$\overline{\omega} \in C$ and
$\langle 2\beta \overline{\omega} - A^*(A\overline{\omega} - y), \omega - \overline{\omega}\rangle
\le 0$ for all $\omega \in C$. -/
def IsBallStationary (A : X →L[ℝ] Y) (y : Y) (β : ℝ) (C : Set X) (ωBar : X) : Prop :=
  ωBar ∈ C ∧ ∀ ω ∈ C, ⟪(2 * β) • ωBar - A.adjoint (A ωBar - y), ω - ωBar⟫ ≤ 0

/-- Definitional expansion of `IsBallStationary`. -/
theorem isBallStationary_def (A : X →L[ℝ] Y) (y : Y) (β : ℝ) (C : Set X) (ωBar : X) :
    IsBallStationary A y β C ωBar =
      (ωBar ∈ C ∧ ∀ ω ∈ C, ⟪(2 * β) • ωBar - A.adjoint (A ωBar - y), ω - ωBar⟫ ≤ 0) := by rfl

@[simp]
theorem isBallStationary_iff {A : X →L[ℝ] Y} {y : Y} {β : ℝ} {C : Set X} {ωBar : X} :
    IsBallStationary A y β C ωBar ↔
      ωBar ∈ C ∧ ∀ ω ∈ C, ⟪(2 * β) • ωBar - A.adjoint (A ωBar - y), ω - ωBar⟫ ≤ 0 := by rfl

private theorem pgStepArg_sub_self (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) (x : X) :
    (x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)) - x =
      (1 / (γ - 2 * β)) • ((2 * β) • x - A.adjoint (A x - y)) := by
  rw [smul_sub, smul_smul, show 1 / (γ - 2 * β) * (2 * β) = 2 * β / (γ - 2 * β) by ring]
  abel

private theorem pgStepArg_eq_scaled (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hγ : 2 * β < γ) (x : X) :
    x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y) =
      (γ / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y) := by
  have hne : γ - 2 * β ≠ 0 := by linarith
  have h1 : x + (2 * β / (γ - 2 * β)) • x = (γ / (γ - 2 * β)) • x := by
    rw [show x + (2 * β / (γ - 2 * β)) • x = (1 + 2 * β / (γ - 2 * β)) • x by
      rw [add_smul, one_smul]]
    congr 1; field_simp [hne]; ring
  rw [h1]

/-- Equivalence between ball stationarity and the projected gradient fixed-point equation for any
$\gamma > 2\beta$. -/
theorem isBallStationary_iff_proj_fixedPoint (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hγ : 2 * β < γ)
    {C : Set X} (hconv : Convex ℝ C) (hC : NormedSpace.IsChebyshev C) (ωBar : X) :
    IsBallStationary A y β C ωBar ↔
      NormedSpace.chebyshevProj hC
        (ωBar + (2 * β / (γ - 2 * β)) • ωBar - (1 / (γ - 2 * β)) • A.adjoint (A ωBar - y)) =
        ωBar := by
  rw [eq_comm, eq_chebyshevProj_iff_inner_le_zero hconv hC, isBallStationary_iff]
  have hpos : 0 < 1 / (γ - 2 * β) := one_div_pos.mpr (by linarith)
  refine and_congr_right fun _ ↦ forall₂_congr fun ω _ ↦ ?_
  rw [pgStepArg_sub_self, real_inner_smul_right, real_inner_comm]
  exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h,
    fun h ↦ nonpos_of_mul_nonpos_right h hpos⟩

/-- Every minimizer of `smoothObj A y β` over a convex set $C$ is stationary on $C$. -/
theorem isBallStationary_of_isMinOn_smoothObj (A : X →L[ℝ] Y) (y : Y) (β : ℝ)
    {C : Set X} (hconv : Convex ℝ C) {ωBar : X} (hωBar : ωBar ∈ C)
    (hmin : ∀ ω ∈ C, smoothObj A y β ωBar ≤ smoothObj A y β ω) :
    IsBallStationary A y β C ωBar := by
  refine ⟨hωBar, fun ω hω ↦ ?_⟩
  set d := ω - ωBar
  refine le_zero_of_forall_Ioc_le_mul (b := (1 / 2 : ℝ) * ‖A d‖ ^ 2 - β * ‖d‖ ^ 2)
    fun t ht0 ht1 ↦ ?_
  have hz : (1 - t) • ωBar + t • ω ∈ C := hconv hωBar hω (by linarith) ht0.le (by ring)
  have hlin : (1 - t) • ωBar + t • ω = ωBar + t • d := by
    dsimp only [d]; rw [sub_smul, one_smul, smul_sub]; abel
  have hle := hmin _ hz
  rw [hlin, smoothObj_def, smoothObj_def, map_add, map_smul,
    show A ωBar + t • A d - y = (A ωBar - y) + t • A d by abel,
    norm_add_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow, mul_pow,
    ← ContinuousLinearMap.adjoint_inner_left] at hle
  have hinner : ⟪(2 * β) • ωBar - A.adjoint (A ωBar - y), d⟫ =
      2 * β * ⟪ωBar, d⟫ - ⟪A.adjoint (A ωBar - y), d⟫ := by
    rw [inner_sub_left, real_inner_smul_left]
  have hmul : t * (⟪(2 * β) • ωBar - A.adjoint (A ωBar - y), d⟫ -
      t * ((1 / 2 : ℝ) * ‖A d‖ ^ 2 - β * ‖d‖ ^ 2)) ≤ 0 := by
    rw [hinner]; nlinarith
  linarith [nonpos_of_mul_nonpos_right hmul ht0]

/-- Every minimizer of `smoothObj A y β` over a convex Chebyshev set $C$ satisfies the projected
gradient fixed-point equation for all $\gamma > 2\beta$. -/
theorem proj_fixedPoint_of_isMinOn_smoothObj (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hγ : 2 * β < γ)
    {C : Set X} (hconv : Convex ℝ C) (hC : NormedSpace.IsChebyshev C) {ωBar : X}
    (hωBar : ωBar ∈ C) (hmin : ∀ ω ∈ C, smoothObj A y β ωBar ≤ smoothObj A y β ω) :
    NormedSpace.chebyshevProj hC
      (ωBar + (2 * β / (γ - 2 * β)) • ωBar - (1 / (γ - 2 * β)) • A.adjoint (A ωBar - y)) =
      ωBar :=
  (isBallStationary_iff_proj_fixedPoint A y hγ hconv hC ωBar).mp
    (isBallStationary_of_isMinOn_smoothObj A y β hconv hωBar hmin)

/-- Exact quadratic completion of the surrogate functional $\mathcal{S}_{\beta,\gamma}(\omega, x)$
for $\gamma > 2\beta$. -/
theorem surrogateObj_eq_half_mul_norm_sub_sq_add (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ}
    (hγ : 2 * β < γ) (ω x : X) :
    let z := x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)
    surrogateObj A y β γ ω x =
      ((γ - 2 * β) / 2) * ‖ω - z‖ ^ 2 +
        (surrogateObj A y β γ 0 x - ((γ - 2 * β) / 2) * ‖z‖ ^ 2) := by
  intro z
  have hne : γ - 2 * β ≠ 0 := by linarith
  have hinner_z : (γ - 2 * β) * ⟪ω, z⟫ = γ * ⟪ω, x⟫ - ⟪A ω, A x - y⟫ := by
    dsimp only [z]
    rw [pgStepArg_eq_scaled A y hγ x, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    field_simp [hne]
  rw [surrogateObj_def, surrogateObj_def, smoothObj_def, smoothObj_def,
    map_zero, zero_sub, sub_zero, sub_zero, norm_neg, norm_zero,
    norm_sub_sq_real (A ω) y, norm_sub_sq_real x ω, norm_sub_sq_real (A x) (A ω),
    norm_sub_sq_real ω z]
  have hA_inner : ⟪A ω, A x - y⟫ = ⟪A x, A ω⟫ - ⟪A ω, y⟫ := by
    rw [inner_sub_right, real_inner_comm (A ω) (A x)]
  rw [real_inner_comm ω x]
  linear_combination hinner_z - hA_inner

/-- Strict convexity of $\omega \mapsto \mathcal{S}_{\beta,\gamma}(\omega, x)$ on any convex set
for $\gamma > 2\beta$. -/
theorem strictConvexOn_surrogateObj (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hγ : 2 * β < γ)
    {C : Set X} (hconv : Convex ℝ C) (x : X) :
    StrictConvexOn ℝ C (fun ω ↦ surrogateObj A y β γ ω x) := by
  refine ⟨hconv, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  set z := x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)
  set c := (γ - 2 * β) / 2
  set K := surrogateObj A y β γ 0 x - c * ‖z‖ ^ 2
  have h_id : ∀ ω : X, surrogateObj A y β γ ω x = c * ‖ω - z‖ ^ 2 + K :=
    fun ω ↦ surrogateObj_eq_half_mul_norm_sub_sq_add A y hγ ω x
  dsimp only
  rw [h_id (a • u + b • v), h_id u, h_id v]
  have hcomb : (a • u + b • v) - z = a • (u - z) + b • (v - z) := calc
    (a • u + b • v) - z = (a • u + b • v) - (a + b) • z := by rw [hab, one_smul]
    _ = a • (u - z) + b • (v - z) := by rw [add_smul, smul_sub a u z, smul_sub b v z]; abel
  have hvar : ‖a • (u - z) + b • (v - z)‖ ^ 2 =
      a * ‖u - z‖ ^ 2 + b * ‖v - z‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
    have hdiff : u - v = (u - z) - (v - z) := by abel
    rw [norm_add_sq_real, hdiff, norm_sub_sq_real (u - z) (v - z), norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, mul_pow, mul_pow,
      real_inner_smul_left, real_inner_smul_right]
    linear_combination (a * ‖u - z‖ ^ 2 + b * ‖v - z‖ ^ 2) * hab
  have hpos : 0 < c * (a * b * ‖u - v‖ ^ 2) := by
    have : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    have : 0 < c := by dsimp only [c]; linarith
    positivity
  rw [hcomb, hvar]
  simp only [smul_eq_mul]
  have heq : a * (c * ‖u - z‖ ^ 2 + K) + b * (c * ‖v - z‖ ^ 2 + K) -
      (c * (a * ‖u - z‖ ^ 2 + b * ‖v - z‖ ^ 2 - a * b * ‖u - v‖ ^ 2) + K) =
      c * (a * b * ‖u - v‖ ^ 2) := by
    linear_combination K * hab
  linarith

/-- Characterization of minimizers of the surrogate functional
$\mathcal{S}_{\beta,\gamma}(\cdot, x)$ on a Chebyshev set as the projected gradient step. -/
theorem isMinOn_surrogateObj_iff_eq_proj (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hγ : 2 * β < γ)
    {C : Set X} (hC : NormedSpace.IsChebyshev C) (x : X) {ωBar : X} (hωBar : ωBar ∈ C) :
    (∀ ω ∈ C, surrogateObj A y β γ ωBar x ≤ surrogateObj A y β γ ω x) ↔
      ωBar = NormedSpace.chebyshevProj hC
        (x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)) := by
  set z := x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)
  have hcoeff : 0 < (γ - 2 * β) / 2 := by linarith
  rw [NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le hC, and_iff_right hωBar]
  refine forall₂_congr fun ω _ ↦ ?_
  rw [surrogateObj_eq_half_mul_norm_sub_sq_add A y hγ ωBar x,
    surrogateObj_eq_half_mul_norm_sub_sq_add A y hγ ω x,
    add_le_add_iff_right, mul_le_mul_iff_right₀ hcoeff, norm_sub_rev z ωBar, norm_sub_rev z ω]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg (ωBar - z), norm_nonneg (ω - z)],
    fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2⟩

/-- Existence and uniqueness of the global minimizer of $\omega \mapsto
\mathcal{S}_{\beta,\gamma}(\omega, x)$ on any Chebyshev set $C$ for $\gamma > 2\beta$. -/
theorem existsUnique_min_surrogateObj (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hγ : 2 * β < γ)
    {C : Set X} (hC : NormedSpace.IsChebyshev C) (x : X) :
    ∃! ωBar : X, ωBar ∈ C ∧ ∀ ω ∈ C, surrogateObj A y β γ ωBar x ≤ surrogateObj A y β γ ω x := by
  set z := x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)
  refine ⟨NormedSpace.chebyshevProj hC z, ⟨NormedSpace.chebyshevProj_mem hC z, ?_⟩, ?_⟩
  · exact (isMinOn_surrogateObj_iff_eq_proj A y hγ hC x
      (NormedSpace.chebyshevProj_mem hC z)).mpr rfl
  · rintro ω ⟨hω, hmin⟩
    exact (isMinOn_surrogateObj_iff_eq_proj A y hγ hC x hω).mp hmin

/-- Standing operator and stepsize assumptions for the surrogate-based projected gradient method:
$r = \|A^*A\| < 1$, $\|Ax\|_Y^2 \le \frac{\gamma r}{2} \|x\|_X^2$ for all $x$, and
$\gamma > 2\beta$. -/
def SatisfiesPGAssumption (A : X →L[ℝ] Y) (β γ : ℝ) : Prop :=
  ‖A.adjoint.comp A‖ < 1 ∧
    (∀ x : X, ‖A x‖ ^ 2 ≤ (γ * ‖A.adjoint.comp A‖ / 2) * ‖x‖ ^ 2) ∧ 2 * β < γ

/-- Definitional expansion of `SatisfiesPGAssumption`. -/
theorem satisfiesPGAssumption_def (A : X →L[ℝ] Y) (β γ : ℝ) :
    SatisfiesPGAssumption A β γ =
      (‖A.adjoint.comp A‖ < 1 ∧
        (∀ x : X, ‖A x‖ ^ 2 ≤ (γ * ‖A.adjoint.comp A‖ / 2) * ‖x‖ ^ 2) ∧ 2 * β < γ) := by rfl

@[simp]
theorem satisfiesPGAssumption_iff {A : X →L[ℝ] Y} {β γ : ℝ} :
    SatisfiesPGAssumption A β γ ↔
      ‖A.adjoint.comp A‖ < 1 ∧
        (∀ x : X, ‖A x‖ ^ 2 ≤ (γ * ‖A.adjoint.comp A‖ / 2) * ‖x‖ ^ 2) ∧ 2 * β < γ := by rfl

/-- One step of the surrogate-based projected gradient iteration on a Chebyshev set $C$. -/
def pgStep (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (x : X) : X :=
  NormedSpace.chebyshevProj hC
    (x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y))

/-- Definitional expansion of `pgStep`. -/
theorem pgStep_def (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (x : X) :
    pgStep A y β γ hC x = NormedSpace.chebyshevProj hC
      (x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)) := by rfl

theorem pgStep_mem (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (x : X) : pgStep A y β γ hC x ∈ C :=
  NormedSpace.chebyshevProj_mem hC _

/-- Iterates of the surrogate-based projected gradient method on a Chebyshev set $C$. -/
def pgIter (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (x₀ : X) (k : ℕ) : X :=
  (pgStep A y β γ hC)^[k] x₀

/-- Definitional expansion of `pgIter`. -/
theorem pgIter_def (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (x₀ : X) (k : ℕ) : pgIter A y β γ hC x₀ k = (pgStep A y β γ hC)^[k] x₀ := by rfl

@[simp]
theorem pgIter_zero (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (x₀ : X) : pgIter A y β γ hC x₀ 0 = x₀ := by
  rw [pgIter_def, Function.iterate_zero_apply]

theorem pgIter_succ (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (x₀ : X) (k : ℕ) :
    pgIter A y β γ hC x₀ (k + 1) = pgStep A y β γ hC (pgIter A y β γ hC x₀ k) := by
  rw [pgIter_def, pgIter_def, Function.iterate_succ_apply']

theorem pgIter_mem_of_pos (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X}
    (hC : NormedSpace.IsChebyshev C) (x₀ : X) {k : ℕ} (hk : 0 < k) :
    pgIter A y β γ hC x₀ k ∈ C := by
  cases k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m => rw [pgIter_succ]; exact pgStep_mem A y β γ hC _

theorem pgIter_mem (A : X →L[ℝ] Y) (y : Y) (β γ : ℝ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    {x₀ : X} (hx₀ : x₀ ∈ C) (k : ℕ) : pgIter A y β γ hC x₀ k ∈ C := by
  cases k with
  | zero => rwa [pgIter_zero]
  | succ m => exact pgIter_mem_of_pos A y β γ hC x₀ (Nat.succ_pos m)

private theorem pgStep_descent (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ}
    (hass : SatisfiesPGAssumption A β γ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    {x : X} (hx : x ∈ C) :
    smoothObj A y β (pgStep A y β γ hC x) +
        (γ * (2 - ‖A.adjoint.comp A‖) / 4) * ‖pgStep A y β γ hC x - x‖ ^ 2 ≤
      smoothObj A y β x := by
  rcases satisfiesPGAssumption_iff.mp hass with ⟨_, hA, hγ⟩
  set x' := pgStep A y β γ hC x
  have hmin : surrogateObj A y β γ x' x ≤ surrogateObj A y β γ x x :=
    ((isMinOn_surrogateObj_iff_eq_proj A y hγ hC x (pgStep_mem A y β γ hC x)).mpr rfl) x hx
  rw [surrogateObj_self, surrogateObj_def] at hmin
  have hA' : ‖A (x' - x)‖ ^ 2 ≤ (γ * ‖A.adjoint.comp A‖ / 2) * ‖x' - x‖ ^ 2 := hA (x' - x)
  have hnorm_eq : ‖x - x'‖ = ‖x' - x‖ := norm_sub_rev x x'
  have hAnorm_eq : ‖A x - A x'‖ = ‖A (x' - x)‖ := by rw [norm_sub_rev, ← map_sub]
  rw [hnorm_eq, hAnorm_eq] at hmin
  linarith

/-- Monotonicity of `smoothObj` along projected gradient iterates starting inside $C$. -/
theorem pgIter_smoothObj_antitone (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hβ : 0 ≤ β)
    (hass : SatisfiesPGAssumption A β γ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    {x₀ : X} (hx₀ : x₀ ∈ C) (k : ℕ) :
    smoothObj A y β (pgIter A y β γ hC x₀ (k + 1)) ≤
      smoothObj A y β (pgIter A y β γ hC x₀ k) := by
  rcases satisfiesPGAssumption_iff.mp hass with ⟨hr, _, hγ⟩
  have hdesc := pgStep_descent A y hass hC (pgIter_mem A y β γ hC hx₀ k)
  rw [← pgIter_succ] at hdesc
  have hc : 0 ≤ γ * (2 - ‖A.adjoint.comp A‖) / 4 := by
    have : 0 < γ := by linarith
    have : 0 < 2 - ‖A.adjoint.comp A‖ := by linarith
    positivity
  linarith [mul_nonneg hc (sq_nonneg ‖pgIter A y β γ hC x₀ (k + 1) - pgIter A y β γ hC x₀ k‖)]

/-- Square-summability of successive differences along projected gradient iterates on a bounded
Chebyshev set $C$. -/
theorem pgIter_summable_sq_diff (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hβ : 0 ≤ β)
    (hass : SatisfiesPGAssumption A β γ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ C, ‖z‖ ≤ R) (x₀ : X) :
    Summable fun k : ℕ ↦ ‖pgIter A y β γ hC x₀ (k + 1) - pgIter A y β γ hC x₀ k‖ ^ 2 := by
  rcases satisfiesPGAssumption_iff.mp hass with ⟨hr, _, hγ⟩
  obtain ⟨R, hR0, hR⟩ := hbdd
  let c : ℝ := γ * (2 - ‖A.adjoint.comp A‖) / 4
  have hc : 0 < c := by
    have : 0 < γ := by linarith
    have : 0 < 2 - ‖A.adjoint.comp A‖ := by linarith
    positivity
  set x₁ := pgStep A y β γ hC x₀
  have hx₁ : x₁ ∈ C := pgStep_mem A y β γ hC x₀
  have hshift : ∀ k : ℕ, pgIter A y β γ hC x₀ (k + 1) = pgIter A y β γ hC x₁ k := fun k ↦ by
    rw [pgIter_def, pgIter_def, Function.iterate_succ_apply]
  suffices hsum : Summable fun k : ℕ ↦
      ‖pgIter A y β γ hC x₁ (k + 1) - pgIter A y β γ hC x₁ k‖ ^ 2 by
    rw [← summable_nat_add_iff 1]
    exact hsum.congr fun k ↦ by rw [hshift k, hshift (k + 1)]
  refine summable_of_sum_range_le (c := (smoothObj A y β x₁ + β * R ^ 2) / c)
    (fun k ↦ sq_nonneg _) fun N ↦ ?_
  have htel : ∑ k ∈ Finset.range N,
      (smoothObj A y β (pgIter A y β γ hC x₁ k) -
        smoothObj A y β (pgIter A y β γ hC x₁ (k + 1))) =
      smoothObj A y β x₁ - smoothObj A y β (pgIter A y β γ hC x₁ N) := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hmul : c * ∑ k ∈ Finset.range N,
      ‖pgIter A y β γ hC x₁ (k + 1) - pgIter A y β γ hC x₁ k‖ ^ 2 ≤
      smoothObj A y β x₁ - smoothObj A y β (pgIter A y β γ hC x₁ N) := by
    rw [Finset.mul_sum, ← htel]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdesc := pgStep_descent A y hass hC (pgIter_mem A y β γ hC hx₁ k)
    rw [← pgIter_succ] at hdesc
    dsimp only [c]; linarith
  have hlow : -β * R ^ 2 ≤ smoothObj A y β (pgIter A y β γ hC x₁ N) := by
    rw [smoothObj_def]
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (hR _ (pgIter_mem A y β γ hC hx₁ N)) 2
    nlinarith [sq_nonneg ‖A (pgIter A y β γ hC x₁ N) - y‖]
  exact (le_div_iff₀' hc).mpr (by linarith)

/-- Successive iterate differences vanish in norm for projected gradient iterates on a bounded
Chebyshev set $C$. -/
theorem pgIter_tendsto_diff_zero (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ} (hβ : 0 ≤ β)
    (hass : SatisfiesPGAssumption A β γ) {C : Set X} (hC : NormedSpace.IsChebyshev C)
    (hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ C, ‖z‖ ≤ R) (x₀ : X) :
    Filter.Tendsto (fun k : ℕ ↦ ‖pgIter A y β γ hC x₀ (k + 1) - pgIter A y β γ hC x₀ k‖)
      Filter.atTop (nhds 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (pgIter_summable_sq_diff A y hβ hass hC hbdd x₀).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Specialization of objective descent to `l1BallL2 R` in $\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem pgIter_l1BallL2_smoothObj_antitone (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {β γ R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hass : SatisfiesPGAssumption A β γ)
    {x₀ : lp (fun _ : ℕ ↦ ℝ) 2} (hx₀ : x₀ ∈ l1BallL2 R) (k : ℕ) :
    smoothObj A y β (pgIter A y β γ (isChebyshev_l1BallL2 hR) x₀ (k + 1)) ≤
      smoothObj A y β (pgIter A y β γ (isChebyshev_l1BallL2 hR) x₀ k) :=
  pgIter_smoothObj_antitone A y hβ hass (isChebyshev_l1BallL2 hR) hx₀ k

/-- Specialization of vanishing step differences to `l1BallL2 R` in
$\ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem pgIter_l1BallL2_tendsto_diff_zero (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y)
    {β γ R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hass : SatisfiesPGAssumption A β γ)
    (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ‖pgIter A y β γ (isChebyshev_l1BallL2 hR) x₀ (k + 1) -
          pgIter A y β γ (isChebyshev_l1BallL2 hR) x₀ k‖)
      Filter.atTop (nhds 0) :=
  pgIter_tendsto_diff_zero A y hβ hass (isChebyshev_l1BallL2 hR)
    ⟨R, hR, fun _ hz ↦ norm_le_of_mem_l1BallL2 hR hz⟩ x₀

/-- Specialization of objective descent to `l1BallFin n R` in `EuclideanSpace ℝ (Fin n)`. -/
theorem pgIter_l1BallFin_smoothObj_antitone {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y) (y : Y)
    {β γ R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hass : SatisfiesPGAssumption A β γ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ l1BallFin n R) (k : ℕ) :
    smoothObj A y β (pgIter A y β γ (isChebyshev_l1BallFin hR) x₀ (k + 1)) ≤
      smoothObj A y β (pgIter A y β γ (isChebyshev_l1BallFin hR) x₀ k) :=
  pgIter_smoothObj_antitone A y hβ hass (isChebyshev_l1BallFin hR) hx₀ k

/-- Specialization of vanishing step differences to `l1BallFin n R` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem pgIter_l1BallFin_tendsto_diff_zero {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y) (y : Y)
    {β γ R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hass : SatisfiesPGAssumption A β γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ‖pgIter A y β γ (isChebyshev_l1BallFin hR) x₀ (k + 1) -
          pgIter A y β γ (isChebyshev_l1BallFin hR) x₀ k‖)
      Filter.atTop (nhds 0) :=
  pgIter_tendsto_diff_zero A y hβ hass (isChebyshev_l1BallFin hR)
    ⟨R, hR, fun _ hz ↦ norm_le_of_mem_l1BallFin hz⟩ x₀

/-! ### Part C: Subsequence convergence, Morozov bisection, and stability
(Theorems 5.8–5.9, Algorithm 4) -/

/-- Subsequence convergence of the projected gradient method on any compact convex Chebyshev set
to a stationary point. -/
theorem pgIter_exists_subseq_tendsto_stationary_of_isCompact (A : X →L[ℝ] Y) (y : Y) {β γ : ℝ}
    (hβ : 0 ≤ β) (hass : SatisfiesPGAssumption A β γ) {C : Set X} (hconv : Convex ℝ C)
    (hcompact : IsCompact C) (hC : NormedSpace.IsChebyshev C) {x₀ : X} (hx₀ : x₀ ∈ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar ∈ C,
      Filter.Tendsto (fun i ↦ pgIter A y β γ hC x₀ (φ i)) Filter.atTop (nhds xStar) ∧
      IsBallStationary A y β C xStar := by
  have hbdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ C, ‖z‖ ≤ R := by
    obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
    exact ⟨max R 0, le_max_right _ _, fun z hz ↦ (hR z hz).trans (le_max_left _ _)⟩
  have hdiff_zero : Filter.Tendsto
      (fun k ↦ pgIter A y β γ hC x₀ (k + 1) - pgIter A y β γ hC x₀ k)
      Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (pgIter_tendsto_diff_zero A y hβ hass hC hbdd x₀)
  obtain ⟨xStar, hxStar, φ, hφ_mono, hφ_tend⟩ :=
    hcompact.tendsto_subseq (pgIter_mem A y β γ hC hx₀)
  refine ⟨φ, hφ_mono, xStar, hxStar, hφ_tend, ?_⟩
  have hφ_succ : Filter.Tendsto (fun i ↦ pgIter A y β γ hC x₀ (φ i + 1))
      Filter.atTop (nhds xStar) := by
    have hadd := hφ_tend.add (hdiff_zero.comp hφ_mono.tendsto_atTop)
    rw [add_zero] at hadd
    exact hadd.congr fun i ↦ by dsimp only [Function.comp_apply]; abel
  have hγ : 2 * β < γ := (satisfiesPGAssumption_iff.mp hass).2.2
  rw [isBallStationary_iff_proj_fixedPoint A y hγ hconv hC xStar, eq_comm,
    eq_chebyshevProj_iff_inner_le_zero hconv hC]
  refine ⟨hxStar, fun ω hω ↦ ?_⟩
  let u : X → X := fun x ↦
    x + (2 * β / (γ - 2 * β)) • x - (1 / (γ - 2 * β)) • A.adjoint (A x - y)
  have hu_cont : Continuous u :=
    (continuous_id.add (continuous_id.const_smul _)).sub
      ((A.adjoint.continuous.comp (A.continuous.sub continuous_const)).const_smul _)
  have hvi : ∀ i : ℕ, ⟪ω - pgIter A y β γ hC x₀ (φ i + 1),
      u (pgIter A y β γ hC x₀ (φ i)) - pgIter A y β γ hC x₀ (φ i + 1)⟫ ≤ 0 := fun i ↦ by
    rw [pgIter_succ, pgStep_def]
    exact inner_sub_chebyshevProj_le_zero hconv hC (u (pgIter A y β γ hC x₀ (φ i))) hω
  exact le_of_tendsto
    ((tendsto_const_nhds.sub hφ_succ).inner (((hu_cont.tendsto xStar).comp hφ_tend).sub hφ_succ))
    (Filter.Eventually.of_forall hvi)

/-- Subsequence convergence of the projected gradient method on `l1BallFin n R` in
`EuclideanSpace ℝ (Fin n)` to a stationary point. -/
theorem pgIter_exists_subseq_tendsto_stationary {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (y : Y) {β γ R : ℝ} (hβ : 0 ≤ β) (hR : 0 ≤ R) (hass : SatisfiesPGAssumption A β γ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ l1BallFin n R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar ∈ l1BallFin n R,
      Filter.Tendsto (fun i ↦ pgIter A y β γ (isChebyshev_l1BallFin hR) x₀ (φ i))
        Filter.atTop (nhds xStar) ∧
      IsBallStationary A y β (l1BallFin n R) xStar :=
  pgIter_exists_subseq_tendsto_stationary_of_isCompact A y hβ hass
    (convex_l1BallFin n R) (isCompact_l1BallFin n R) (isChebyshev_l1BallFin hR) hx₀

/-- Stability of stationary points on a compact constraint set $C$ under perturbations
$y_k \to y$: every sequence of stationary points admits a convergent subsequence whose limit is
stationary for $y$. -/
theorem stability_ballStationary_of_isCompact (A : X →L[ℝ] Y) (β : ℝ) {C : Set X}
    (hcompact : IsCompact C) {y : Y} {ySeq : ℕ → Y}
    (hy : Filter.Tendsto ySeq Filter.atTop (nhds y)) {xStarSeq : ℕ → X}
    (hx : ∀ k : ℕ, IsBallStationary A (ySeq k) β C (xStarSeq k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar ∈ C,
      Filter.Tendsto (fun i ↦ xStarSeq (φ i)) Filter.atTop (nhds xStar) ∧
      IsBallStationary A y β C xStar := by
  obtain ⟨xStar, hxStar, φ, hφ_mono, hφ_tend⟩ :=
    hcompact.tendsto_subseq fun k ↦ (isBallStationary_iff.mp (hx k)).1
  refine ⟨φ, hφ_mono, xStar, hxStar, hφ_tend, hxStar, fun ω hω ↦ ?_⟩
  have hleft : Filter.Tendsto
      (fun i ↦ (2 * β) • xStarSeq (φ i) - A.adjoint (A (xStarSeq (φ i)) - ySeq (φ i)))
      Filter.atTop (nhds ((2 * β) • xStar - A.adjoint (A xStar - y))) :=
    (hφ_tend.const_smul (2 * β)).sub ((A.adjoint.continuous.tendsto _).comp
      (((A.continuous.tendsto _).comp hφ_tend).sub (hy.comp hφ_mono.tendsto_atTop)))
  exact le_of_tendsto (hleft.inner (tendsto_const_nhds.sub hφ_tend))
    (Filter.Eventually.of_forall fun i ↦ (isBallStationary_iff.mp (hx (φ i))).2 ω hω)

/-- Full-sequence convergence of stationary points on a compact constraint set $C$ when the limit
problem has a unique stationary point $x^*$. -/
theorem stability_ballStationary_of_isCompact_unique (A : X →L[ℝ] Y) (β : ℝ) {C : Set X}
    (hcompact : IsCompact C) {y : Y} {ySeq : ℕ → Y}
    (hy : Filter.Tendsto ySeq Filter.atTop (nhds y)) {xStarSeq : ℕ → X}
    (hx : ∀ k : ℕ, IsBallStationary A (ySeq k) β C (xStarSeq k)) {xStar : X}
    (huniq : ∀ z : X, IsBallStationary A y β C z → z = xStar) :
    Filter.Tendsto xStarSeq Filter.atTop (nhds xStar) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  let ψ : ℕ → ℕ := Nat.rec (hfreq 0).choose fun _ prev ↦ (hfreq (prev + 1)).choose
  have hψ_spec : ∀ i : ℕ, ε ≤ dist (xStarSeq (ψ i)) xStar := fun i ↦ by
    cases i with
    | zero => exact (hfreq 0).choose_spec.2
    | succ m => exact (hfreq (ψ m + 1)).choose_spec.2
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_succ_le (hfreq (ψ m + 1)).choose_spec.1
  obtain ⟨φ, _, z, _, hφ_tend, hz_stat⟩ :=
    stability_ballStationary_of_isCompact A β hcompact (hy.comp hψ_mono.tendsto_atTop)
      fun i ↦ hx (ψ i)
  rw [huniq z hz_stat] at hφ_tend
  have hdist0 : Filter.Tendsto (fun i ↦ dist (xStarSeq (ψ (φ i))) xStar)
      Filter.atTop (nhds 0) := by
    simpa only [dist_self] using hφ_tend.dist (tendsto_const_nhds (x := xStar))
  have hle : ε ≤ 0 := ge_of_tendsto hdist0 (Filter.Eventually.of_forall fun i ↦ hψ_spec (φ i))
  linarith

/-- Stability of stationary points on `l1BallFin n R` in `EuclideanSpace ℝ (Fin n)` under data
perturbations $y_k \to y$. -/
theorem stability_ballStationary_fin {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y) (β R : ℝ)
    {y : Y} {ySeq : ℕ → Y} (hy : Filter.Tendsto ySeq Filter.atTop (nhds y))
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k : ℕ, IsBallStationary A (ySeq k) β (l1BallFin n R) (xStarSeq k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar ∈ l1BallFin n R,
      Filter.Tendsto (fun i ↦ xStarSeq (φ i)) Filter.atTop (nhds xStar) ∧
      IsBallStationary A y β (l1BallFin n R) xStar :=
  stability_ballStationary_of_isCompact A β (isCompact_l1BallFin n R) hy hx

/-- Full-sequence stability of stationary points on `l1BallFin n R` when $x^*$ is the unique
stationary point for $y$. -/
theorem stability_ballStationary_fin_unique {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y)
    (β R : ℝ) {y : Y} {ySeq : ℕ → Y} (hy : Filter.Tendsto ySeq Filter.atTop (nhds y))
    {xStarSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ k : ℕ, IsBallStationary A (ySeq k) β (l1BallFin n R) (xStarSeq k))
    {xStar : EuclideanSpace ℝ (Fin n)}
    (huniq : ∀ z : EuclideanSpace ℝ (Fin n), IsBallStationary A y β (l1BallFin n R) z → z = xStar) :
    Filter.Tendsto xStarSeq Filter.atTop (nhds xStar) :=
  stability_ballStationary_of_isCompact_unique A β (isCompact_l1BallFin n R) hy hx huniq

end ProjectedGradientGeneral

section MorozovBisection

/-- One outer bisection step for Morozov's discrepancy principle on a radius bracket
$(R_{\min}, R_{\max})$ given a discrepancy evaluation map `disc`. When the midpoint discrepancy
lies inside $[\tau_1 \delta, \tau_2 \delta]$, the bracket locks at the accepted midpoint. -/
def mdpBisectStep (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) (bracket : ℝ × ℝ) : ℝ × ℝ :=
  let mid := (bracket.1 + bracket.2) / 2
  if disc mid < τ₁ * δ then (bracket.1, mid)
  else if τ₂ * δ < disc mid then (mid, bracket.2)
  else (mid, mid)

/-- Definitional expansion of `mdpBisectStep`. -/
theorem mdpBisectStep_def (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) (bracket : ℝ × ℝ) :
    mdpBisectStep disc τ₁ τ₂ δ bracket =
      let mid := (bracket.1 + bracket.2) / 2
      if disc mid < τ₁ * δ then (bracket.1, mid)
      else if τ₂ * δ < disc mid then (mid, bracket.2)
      else (mid, mid) := by rfl

/-- Each Morozov bisection step produces a nested sub-interval of the current bracket. -/
theorem mdpBisectStep_nested (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) {b : ℝ × ℝ} (hb : b.1 ≤ b.2) :
    b.1 ≤ (mdpBisectStep disc τ₁ τ₂ δ b).1 ∧
      (mdpBisectStep disc τ₁ τ₂ δ b).1 ≤ (mdpBisectStep disc τ₁ τ₂ δ b).2 ∧
      (mdpBisectStep disc τ₁ τ₂ δ b).2 ≤ b.2 := by
  rw [mdpBisectStep_def]
  dsimp only
  split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Each Morozov bisection step at least halves the bracket width. -/
theorem mdpBisectStep_width_le (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) {b : ℝ × ℝ} (hb : b.1 ≤ b.2) :
    (mdpBisectStep disc τ₁ τ₂ δ b).2 - (mdpBisectStep disc τ₁ τ₂ δ b).1 ≤ (b.2 - b.1) / 2 := by
  rw [mdpBisectStep_def]
  dsimp only
  split_ifs <;> linarith

/-- While the discrepancy principle is not yet satisfied at the midpoint, the bracket width halves
exactly. -/
theorem mdpBisectStep_width_eq (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) (b : ℝ × ℝ)
    (h : disc ((b.1 + b.2) / 2) < τ₁ * δ ∨ τ₂ * δ < disc ((b.1 + b.2) / 2)) :
    (mdpBisectStep disc τ₁ τ₂ δ b).2 - (mdpBisectStep disc τ₁ τ₂ δ b).1 = (b.2 - b.1) / 2 := by
  rw [mdpBisectStep_def]
  dsimp only
  split_ifs with h1 h2
  · ring
  · ring
  · rcases h with hlt | hgt
    · exact absurd hlt h1
    · exact absurd hgt h2

/-- Iterated Morozov discrepancy bisection brackets starting from `(Rmin, Rmax)`. -/
def mdpBisectIter (disc : ℝ → ℝ) (τ₁ τ₂ δ Rmin Rmax : ℝ) (j : ℕ) : ℝ × ℝ :=
  (mdpBisectStep disc τ₁ τ₂ δ)^[j] (Rmin, Rmax)

/-- Definitional expansion of `mdpBisectIter`. -/
theorem mdpBisectIter_def (disc : ℝ → ℝ) (τ₁ τ₂ δ Rmin Rmax : ℝ) (j : ℕ) :
    mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j = (mdpBisectStep disc τ₁ τ₂ δ)^[j] (Rmin, Rmax) := by
  rfl

@[simp]
theorem mdpBisectIter_zero (disc : ℝ → ℝ) (τ₁ τ₂ δ Rmin Rmax : ℝ) :
    mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax 0 = (Rmin, Rmax) := by
  rw [mdpBisectIter_def, Function.iterate_zero_apply]

theorem mdpBisectIter_succ (disc : ℝ → ℝ) (τ₁ τ₂ δ Rmin Rmax : ℝ) (j : ℕ) :
    mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax (j + 1) =
      mdpBisectStep disc τ₁ τ₂ δ (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j) := by
  rw [mdpBisectIter_def, mdpBisectIter_def, Function.iterate_succ_apply']

/-- Midpoint radius $R_j = (R_{\min,j} + R_{\max,j}) / 2$ at outer iteration $j$. -/
def mdpRadius (disc : ℝ → ℝ) (τ₁ τ₂ δ Rmin Rmax : ℝ) (j : ℕ) : ℝ :=
  let b := mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j
  (b.1 + b.2) / 2

/-- Definitional expansion of `mdpRadius`. -/
theorem mdpRadius_def (disc : ℝ → ℝ) (τ₁ τ₂ δ Rmin Rmax : ℝ) (j : ℕ) :
    mdpRadius disc τ₁ τ₂ δ Rmin Rmax j =
      ((mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).1 +
        (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).2) / 2 := by rfl

/-- The iterated brackets and midpoint radii remain inside $[R_{\min}, R_{\max}]$. -/
theorem mdpBisectIter_mem_Icc (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) {Rmin Rmax : ℝ} (hR : Rmin ≤ Rmax)
    (j : ℕ) :
    Rmin ≤ (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).1 ∧
      (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).1 ≤ mdpRadius disc τ₁ τ₂ δ Rmin Rmax j ∧
      mdpRadius disc τ₁ τ₂ δ Rmin Rmax j ≤ (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).2 ∧
      (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).2 ≤ Rmax := by
  have hnest : Rmin ≤ (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).1 ∧
      (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).1 ≤ (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).2 ∧
      (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).2 ≤ Rmax := by
    induction j with
    | zero =>
      rw [mdpBisectIter_zero]
      exact ⟨le_rfl, hR, le_rfl⟩
    | succ m ih =>
      rw [mdpBisectIter_succ]
      have hstep := mdpBisectStep_nested disc τ₁ τ₂ δ ih.2.1
      exact ⟨ih.1.trans hstep.1, hstep.2.1, hstep.2.2.trans ih.2.2⟩
  rw [mdpRadius_def]
  exact ⟨hnest.1, by linarith, by linarith, hnest.2.2⟩

/-- Geometric decay of the Morozov bisection bracket width:
$R_{\max,j} - R_{\min,j} \le (R_{\max} - R_{\min}) / 2^j$. -/
theorem mdpBisectIter_width_le (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) {Rmin Rmax : ℝ} (hR : Rmin ≤ Rmax)
    (j : ℕ) :
    (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).2 - (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).1 ≤
      (Rmax - Rmin) / (2 : ℝ) ^ j := by
  induction j with
  | zero => simp [mdpBisectIter_zero]
  | succ m ih =>
    rw [mdpBisectIter_succ]
    have hle := (mdpBisectIter_mem_Icc disc τ₁ τ₂ δ hR m)
    have hstep := mdpBisectStep_width_le disc τ₁ τ₂ δ (hle.2.1.trans hle.2.2.1)
    calc (mdpBisectStep disc τ₁ τ₂ δ (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax m)).2 -
          (mdpBisectStep disc τ₁ τ₂ δ (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax m)).1
        ≤ ((mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax m).2 -
            (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax m).1) / 2 := hstep
      _ ≤ ((Rmax - Rmin) / (2 : ℝ) ^ m) / 2 := by linarith
      _ = (Rmax - Rmin) / (2 : ℝ) ^ (m + 1) := by rw [div_div, pow_succ]

/-- The Morozov bisection bracket width converges to $0$. -/
theorem mdpBisectIter_width_tendsto_zero (disc : ℝ → ℝ) (τ₁ τ₂ δ : ℝ) {Rmin Rmax : ℝ}
    (hR : Rmin ≤ Rmax) :
    Filter.Tendsto
      (fun j : ℕ ↦
        (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).2 - (mdpBisectIter disc τ₁ τ₂ δ Rmin Rmax j).1)
      Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun j : ℕ ↦ (Rmax - Rmin) / (2 : ℝ) ^ j)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero, div_eq_mul_inv, inv_pow] using hpow.const_mul (Rmax - Rmin)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun j ↦ ?_)
    (mdpBisectIter_width_le disc τ₁ τ₂ δ hR)
  have hmem := mdpBisectIter_mem_Icc disc τ₁ τ₂ δ hR j
  linarith

end MorozovBisection

/-! ### Part D: Determination of the radius $R$ in $\ell_2(\mathbb{N}, \mathbb{R})$
(Lemmas 5.10–5.11) -/

section RadiusDetermination

private theorem eventually_abs_le_l2 (a : lp (fun _ : ℕ ↦ ℝ) 2) {τ : ℝ} (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ i ≥ N, |a i| ≤ τ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((summable_sq a).tendsto_atTop_zero (Iio_mem_nhds (sq_pos_of_pos hτ)))
  refine ⟨N, fun i hi ↦ ?_⟩
  have hlt : |a i| ^ 2 < τ ^ 2 := by simpa [sq_abs] using hN i hi
  nlinarith [abs_nonneg (a i)]

private theorem softExcessSum_eq_sum_range_of_ge (a : lp (fun _ : ℕ ↦ ℝ) 2) {N₁ N : ℕ} {τ₀ τ : ℝ}
    (hN₁ : ∀ i ≥ N₁, |a i| ≤ τ₀) (hN : N₁ ≤ N) (hτ : τ₀ ≤ τ) :
    softExcessSum a τ = ∑ i ∈ Finset.range N, max (|a i| - τ) 0 := by
  rw [softExcessSum_def]
  refine tsum_eq_sum fun i hi ↦ ?_
  have hge : N₁ ≤ i := hN.trans (Nat.le_of_not_lt (Finset.mem_range.not.mp hi))
  exact max_eq_right (sub_nonpos.mpr ((hN₁ i hge).trans hτ))

private theorem continuousOn_softExcessSum_l2 (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    ContinuousOn (softExcessSum a) (Set.Ioi 0) := by
  intro τ hτ
  have hτ_pos : 0 < τ := hτ
  obtain ⟨N, hN⟩ := eventually_abs_le_l2 a (half_pos hτ_pos)
  have hcont : Continuous (fun t : ℝ ↦ ∑ i ∈ Finset.range N, max (|a i| - t) 0) :=
    continuous_finsetSum (Finset.range N) fun i _ ↦
      (continuous_const.sub continuous_id).max continuous_const
  refine hcont.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_
    (softExcessSum_eq_sum_range_of_ge a hN le_rfl (by linarith : τ / 2 ≤ τ))
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : τ / 2 < τ))] with t ht
  exact softExcessSum_eq_sum_range_of_ge a hN le_rfl (le_of_lt ht)

private theorem exists_max_abs_l2 {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ≠ 0) :
    ∃ i₀ : ℕ, 0 < |a i₀| ∧ ∀ j : ℕ, |a j| ≤ |a i₀| := by
  have hex : ∃ j₀ : ℕ, a j₀ ≠ 0 := by
    by_contra h; push Not at h; exact ha (by ext j; exact h j)
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_pos : 0 < |a j₀| := abs_pos.mpr hj₀
  obtain ⟨N, hN⟩ := eventually_abs_le_l2 a hj₀_pos
  set s := Finset.range (max N (j₀ + 1))
  have hj₀_mem : j₀ ∈ s :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self j₀) (le_max_right N (j₀ + 1)))
  obtain ⟨i₀, _, hmax⟩ := s.exists_max_image (fun j ↦ |a j|) ⟨j₀, hj₀_mem⟩
  refine ⟨i₀, lt_of_lt_of_le hj₀_pos (hmax j₀ hj₀_mem), fun j ↦ ?_⟩
  by_cases hj : j ∈ s
  · exact hmax j hj
  · have hge : N ≤ j := (le_max_left _ _).trans (Nat.le_of_not_lt (Finset.mem_range.not.mp hj))
    exact (hN j hge).trans (hmax j₀ hj₀_mem)

private theorem softExcessSum_strictAntiOn_Ioc {a : lp (fun _ : ℕ ↦ ℝ) 2} {i₀ : ℕ} :
    StrictAntiOn (softExcessSum a) (Set.Ioc 0 |a i₀|) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  obtain ⟨N₁, hN₁⟩ := eventually_abs_le_l2 a hτ₁.1
  rw [softExcessSum_eq_sum_range_of_ge a hN₁ (le_max_left N₁ (i₀ + 1)) le_rfl,
    softExcessSum_eq_sum_range_of_ge a hN₁ (le_max_left N₁ (i₀ + 1)) hlt.le]
  refine Finset.sum_lt_sum (fun i _ ↦ max_le_max_right 0 (by linarith)) ?_
  refine ⟨i₀, Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i₀) (le_max_right _ _)), ?_⟩
  rw [max_eq_left (sub_nonneg.mpr (lt_of_lt_of_le hlt hτ₂.2).le),
    max_eq_left (sub_nonneg.mpr hτ₂.2)]
  linarith

private theorem softExcessSum_pos_of_lt_max {a : lp (fun _ : ℕ ↦ ℝ) 2} {i₀ : ℕ}
    {τ : ℝ} (hτ0 : 0 < τ) (hτM : τ < |a i₀|) : 0 < softExcessSum a τ := by
  obtain ⟨N₁, hN₁⟩ := eventually_abs_le_l2 a hτ0
  rw [softExcessSum_eq_sum_range_of_ge a hN₁ (le_max_left N₁ (i₀ + 1)) le_rfl]
  have hi₀ : i₀ ∈ Finset.range (max N₁ (i₀ + 1)) :=
    Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self i₀) (le_max_right _ _))
  have h1 : |a i₀| - τ ≤ max (|a i₀| - τ) 0 := le_max_left _ 0
  have h2 := Finset.single_le_sum (fun i _ ↦ le_max_right (|a i| - τ) 0) hi₀
  linarith

private theorem softExcessSum_eq_zero_of_max {a : lp (fun _ : ℕ ↦ ℝ) 2} {M : ℝ}
    (hmax : ∀ j : ℕ, |a j| ≤ M) : softExcessSum a M = 0 := by
  rw [softExcessSum_def]
  exact tsum_eq_sum (s := ∅) fun j _ ↦ max_eq_right (sub_nonpos.mpr (hmax j))

private theorem ofReal_softExcessSum_le_l1Norm (a : lp (fun _ : ℕ ↦ ℝ) 2) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal (softExcessSum a τ) ≤ l1Norm a := by
  obtain ⟨N, hN⟩ := eventually_abs_le_l2 a hτ
  rw [softExcessSum_eq_sum_range_of_ge a hN le_rfl le_rfl,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_max_right _ 0, l1Norm_def]
  calc ∑ i ∈ Finset.range N, ENNReal.ofReal (max (|a i| - τ) 0)
      ≤ ∑ i ∈ Finset.range N, ‖a i‖ₑ := Finset.sum_le_sum fun i _ ↦ by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal (max_le (by linarith) (abs_nonneg _))
    _ ≤ ∑' i : ℕ, ‖a i‖ₑ := sum_le_tsum (Finset.range N)

private theorem tendsto_ofReal_softExcessSum_zero_right (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    Filter.Tendsto (fun τ : ℝ ↦ ENNReal.ofReal (softExcessSum a τ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (l1Norm a)) := by
  rw [tendsto_order]
  refine ⟨fun B hB ↦ ?_, fun B hB ↦ ?_⟩
  · have hsup : l1Norm a = ⨆ s : Finset ℕ, ∑ i ∈ s, ‖a i‖ₑ := by
      rw [l1Norm_def, tsum_eq_iSup_sum]
    rw [hsup, lt_iSup_iff] at hB
    obtain ⟨s, hs⟩ := hB
    have hB_ne_top : B ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hs le_top)
    have hs_eq : ∑ i ∈ s, ‖a i‖ₑ = ENNReal.ofReal (∑ i ∈ s, |a i|) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ abs_nonneg _]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← ofReal_norm, Real.norm_eq_abs]
    have hreal_lt : B.toReal < ∑ i ∈ s, |a i| := by
      rw [hs_eq] at hs
      have h1 := (ENNReal.toReal_lt_toReal hB_ne_top ENNReal.ofReal_ne_top).mpr hs
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)] at h1
    let ε : ℝ := (∑ i ∈ s, |a i|) - B.toReal
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have hden : (0 : ℝ) < (s.card : ℝ) + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos hε hden)] with τ hτ
    obtain ⟨N₁, hN₁⟩ := eventually_abs_le_l2 a hτ.1
    set N := max N₁ (s.sup id + 1)
    have hs_sub : s ⊆ Finset.range N := fun i hi ↦ Finset.mem_range.mpr
      (lt_of_le_of_lt (Finset.le_sup (f := id) hi)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
    have hsum_N := softExcessSum_eq_sum_range_of_ge a hN₁ (le_max_left N₁ (s.sup id + 1)) le_rfl
    have hlow : B.toReal < softExcessSum a τ := by
      have h1 : ∑ i ∈ s, (|a i| - τ) ≤ ∑ i ∈ s, max (|a i| - τ) 0 :=
        Finset.sum_le_sum fun i _ ↦ le_max_left _ 0
      have h2 : ∑ i ∈ s, max (|a i| - τ) 0 ≤ softExcessSum a τ := by
        rw [hsum_N]
        exact Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun i _ _ ↦ le_max_right _ 0
      have h3 : ∑ i ∈ s, (|a i| - τ) = (∑ i ∈ s, |a i|) - (s.card : ℝ) * τ := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have h4 : (s.card : ℝ) * τ < ε := by
        calc (s.card : ℝ) * τ ≤ (s.card : ℝ) * (ε / ((s.card : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hτ.2.le (Nat.cast_nonneg _)
          _ < ((s.card : ℝ) + 1) * (ε / ((s.card : ℝ) + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)
          _ = ε := mul_div_cancel₀ ε hden.ne'
      dsimp only [ε] at h4; linarith
    rw [← ENNReal.ofReal_toReal hB_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlow)).mpr hlow
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact lt_of_le_of_lt (ofReal_softExcessSum_le_l1Norm a hτ) hB

private def alphaOfTau (a : lp (fun _ : ℕ ↦ ℝ) 2) (τ : ℝ) : ℝ :=
  τ / (2 * softExcessSum a τ)

private theorem alphaOfTau_strictMonoOn {a : lp (fun _ : ℕ ↦ ℝ) 2} {i₀ : ℕ} :
    StrictMonoOn (alphaOfTau a) (Set.Ioo 0 |a i₀|) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  dsimp only [alphaOfTau]
  have hS₁ : 0 < softExcessSum a τ₁ := softExcessSum_pos_of_lt_max hτ₁.1 hτ₁.2
  have hS₂ : 0 < softExcessSum a τ₂ := softExcessSum_pos_of_lt_max hτ₂.1 hτ₂.2
  have hS_lt := softExcessSum_strictAntiOn_Ioc ⟨hτ₁.1, hτ₁.2.le⟩ ⟨hτ₂.1, hτ₂.2.le⟩ hlt
  calc τ₁ / (2 * softExcessSum a τ₁)
      < τ₂ / (2 * softExcessSum a τ₁) := div_lt_div_of_pos_right hlt (by positivity)
    _ < τ₂ / (2 * softExcessSum a τ₂) :=
        div_lt_div_of_pos_left hτ₂.1 (by positivity) (by linarith)

private theorem alphaOfTau_pos {a : lp (fun _ : ℕ ↦ ℝ) 2} {i₀ : ℕ} {τ : ℝ}
    (hτ0 : 0 < τ) (hτM : τ < |a i₀|) : 0 < alphaOfTau a τ :=
  div_pos hτ0 (mul_pos two_pos (softExcessSum_pos_of_lt_max hτ0 hτM))

private theorem hvThreshold_mem_Ioo {α : ℝ} (hα : 0 < α) {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha : a ≠ 0) {i₀ : ℕ} (hmax : ∀ j : ℕ, |a j| ≤ |a i₀|) :
    hvThreshold α a ∈ Set.Ioo 0 |a i₀| := by
  refine ⟨hvThreshold_pos hα ha, ?_⟩
  obtain ⟨j, hj⟩ := exists_hvThreshold_lt_abs hα ha
  exact lt_of_lt_of_le hj (hmax j)

private theorem alphaOfTau_hvThreshold {α : ℝ} (hα : 0 < α) {a : lp (fun _ : ℕ ↦ ℝ) 2}
    (ha : a ≠ 0) {i₀ : ℕ} (hmax : ∀ j : ℕ, |a j| ≤ |a i₀|) :
    alphaOfTau a (hvThreshold α a) = α := by
  dsimp only [alphaOfTau]
  have hmem := hvThreshold_mem_Ioo hα ha hmax
  have hS_pos : 0 < softExcessSum a (hvThreshold α a) :=
    softExcessSum_pos_of_lt_max hmem.1 hmem.2
  rw [div_eq_iff (by positivity)]
  linarith [hvThreshold_spec hα ha]

private theorem hvThreshold_alphaOfTau {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ≠ 0) {i₀ : ℕ}
    {τ : ℝ} (hτ0 : 0 < τ) (hτM : τ < |a i₀|) :
    hvThreshold (alphaOfTau a τ) a = τ := by
  have hS_pos : 0 < softExcessSum a τ := softExcessSum_pos_of_lt_max hτ0 hτM
  symm
  refine (hvThreshold_unique (alphaOfTau_pos hτ0 hτM) ha).mp ⟨hτ0, ?_⟩
  dsimp only [alphaOfTau]; field_simp [hS_pos.ne']

private theorem hvThreshold_strictMonoOn {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ≠ 0) :
    StrictMonoOn (fun α : ℝ ↦ hvThreshold α a) (Set.Ioi 0) := by
  obtain ⟨i₀, _, hmax⟩ := exists_max_abs_l2 ha
  intro α₁ hα₁ α₂ hα₂ hlt
  by_contra hle; push Not at hle
  have hle_α := (alphaOfTau_strictMonoOn (a := a) (i₀ := i₀)).monotoneOn
    (hvThreshold_mem_Ioo hα₂ ha hmax) (hvThreshold_mem_Ioo hα₁ ha hmax) hle
  rw [alphaOfTau_hvThreshold hα₁ ha hmax, alphaOfTau_hvThreshold hα₂ ha hmax] at hle_α
  linarith

private theorem continuousOn_hvThreshold {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ≠ 0) :
    ContinuousOn (fun α : ℝ ↦ hvThreshold α a) (Set.Ioi 0) := by
  obtain ⟨i₀, _, hmax⟩ := exists_max_abs_l2 ha
  intro α₀ hα₀
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  set τ₀ := hvThreshold α₀ a
  have hτ₀ := hvThreshold_mem_Ioo hα₀ ha hmax
  let τ₁ : ℝ := max (τ₀ / 2) (τ₀ - ε / 2)
  let τ₂ : ℝ := min ((τ₀ + |a i₀|) / 2) (τ₀ + ε / 2)
  have hτ₁_pos : 0 < τ₁ := lt_of_lt_of_le (half_pos hτ₀.1) (le_max_left _ _)
  have hτ₁_lt : τ₁ < τ₀ := max_lt (by linarith [hτ₀.1]) (by linarith)
  have hτ₂_gt : τ₀ < τ₂ := lt_min (by linarith [hτ₀.2]) (by linarith)
  have hτ₂_lt : τ₂ < |a i₀| := lt_of_le_of_lt (min_le_left _ _) (by linarith [hτ₀.2])
  let α₁ : ℝ := alphaOfTau a τ₁
  let α₂ : ℝ := alphaOfTau a τ₂
  have hα₁_pos : 0 < α₁ := alphaOfTau_pos hτ₁_pos (hτ₁_lt.trans hτ₀.2)
  have hα₁_lt : α₁ < α₀ := by
    rw [← alphaOfTau_hvThreshold hα₀ ha hmax]
    exact alphaOfTau_strictMonoOn ⟨hτ₁_pos, hτ₁_lt.trans hτ₀.2⟩ hτ₀ hτ₁_lt
  have hα₂_gt : α₀ < α₂ := by
    rw [← alphaOfTau_hvThreshold hα₀ ha hmax]
    exact alphaOfTau_strictMonoOn hτ₀ ⟨hτ₀.1.trans hτ₂_gt, hτ₂_lt⟩ hτ₂_gt
  refine ⟨min (α₀ - α₁) (α₂ - α₀), lt_min (by linarith) (by linarith), fun α hα ↦ ?_⟩
  rw [Real.dist_eq] at hα ⊢
  have hα_gt : α₁ < α := by linarith [(abs_lt.mp hα).1, min_le_left (α₀ - α₁) (α₂ - α₀)]
  have hα_lt : α < α₂ := by linarith [(abs_lt.mp hα).2, min_le_right (α₀ - α₁) (α₂ - α₀)]
  have hα_pos : 0 < α := lt_trans hα₁_pos hα_gt
  have hlow : τ₁ < hvThreshold α a := by
    rw [← hvThreshold_alphaOfTau ha hτ₁_pos (hτ₁_lt.trans hτ₀.2)]
    exact hvThreshold_strictMonoOn ha hα₁_pos hα_pos hα_gt
  have hhigh : hvThreshold α a < τ₂ := by
    rw [← hvThreshold_alphaOfTau ha (hτ₀.1.trans hτ₂_gt) hτ₂_lt]
    exact hvThreshold_strictMonoOn ha hα_pos (lt_trans hα_pos hα_lt) hα_lt
  exact abs_lt.mpr ⟨by linarith [le_max_right (τ₀ / 2) (τ₀ - ε / 2)],
    by linarith [min_le_right ((τ₀ + |a i₀|) / 2) (τ₀ + ε / 2)]⟩

private theorem tendsto_hvThreshold_zero_right {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ≠ 0) :
    Filter.Tendsto (fun α : ℝ ↦ hvThreshold α a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨i₀, hi₀_pos, _⟩ := exists_max_abs_l2 ha
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let τ₀ : ℝ := min (ε / 2) (|a i₀| / 2)
  have hτ₀_pos : 0 < τ₀ := lt_min (half_pos hε) (half_pos hi₀_pos)
  have hτ₀_lt : τ₀ < |a i₀| := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨alphaOfTau a τ₀, alphaOfTau_pos hτ₀_pos hτ₀_lt, fun α hα hdist ↦ ?_⟩
  have hα_pos : 0 < α := hα
  rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos] at hdist
  have hlt : hvThreshold α a < τ₀ := by
    rw [← hvThreshold_alphaOfTau ha hτ₀_pos hτ₀_lt]
    exact hvThreshold_strictMonoOn ha hα_pos (alphaOfTau_pos hτ₀_pos hτ₀_lt) hdist
  rw [Real.dist_eq, sub_zero, abs_of_pos (hvThreshold_pos hα_pos ha)]
  linarith [min_le_left (ε / 2) (|a i₀| / 2)]

private theorem tendsto_hvThreshold_atTop {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ≠ 0) {i₀ : ℕ}
    (hi₀_pos : 0 < |a i₀|) (hmax : ∀ j : ℕ, |a j| ≤ |a i₀|) :
    Filter.Tendsto (fun α : ℝ ↦ hvThreshold α a) Filter.atTop (nhds |a i₀|) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let τ₀ : ℝ := max (|a i₀| / 2) (|a i₀| - ε / 2)
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le (half_pos hi₀_pos) (le_max_left _ _)
  have hτ₀_lt : τ₀ < |a i₀| := max_lt (by linarith) (by linarith)
  let α₀ : ℝ := alphaOfTau a τ₀
  have hα₀_pos : 0 < α₀ := alphaOfTau_pos hτ₀_pos hτ₀_lt
  refine ⟨α₀ + 1, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := by linarith
  have hlow : τ₀ < hvThreshold α a := by
    rw [← hvThreshold_alphaOfTau ha hτ₀_pos hτ₀_lt]
    exact hvThreshold_strictMonoOn ha hα₀_pos hα_pos (by linarith)
  have hhigh : hvThreshold α a < |a i₀| := (hvThreshold_mem_Ioo hα_pos ha hmax).2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (|a i₀| / 2) (|a i₀| - ε / 2)], by linarith⟩

private theorem erealAlphaL1Sq_eq_coe {α : ℝ} (hα : 0 < α) {x : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : l1Norm x ≠ ⊤) :
    erealAlphaL1Sq α x = ((α * (l1Norm x).toReal ^ 2 : ℝ) : EReal) := by
  rw [← toReal_erealAlphaL1Sq hα.le,
    EReal.coe_toReal ((erealAlphaL1Sq_ne_top_iff hα x).mpr hx) (erealAlphaL1Sq_ne_bot α x)]

/-- Continuity of $\alpha \mapsto \|\mathbb{H}_\alpha(a)\|_{\ell_1}$ on $(0, \infty)$. -/
theorem continuousOn_l1Norm_halfVariation (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    ContinuousOn (fun α : ℝ ↦ (l1Norm (halfVariation α a)).toReal) (Set.Ioi 0) := by
  by_cases ha : a = 0
  · subst ha
    simpa only [halfVariation_zero, l1Norm_zero, ENNReal.toReal_zero] using continuousOn_const
  · exact ((continuousOn_softExcessSum_l2 a).comp (continuousOn_hvThreshold ha)
      fun α hα ↦ hvThreshold_pos hα ha).congr fun α hα ↦ toReal_l1Norm_halfVariation hα ha

/-- Strict monotonicity of $\alpha \mapsto \|\mathbb{H}_\alpha(a)\|_{\ell_1}$ on $(0, \infty)$
for every nonzero $a \in \ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem strictAntiOn_l1Norm_halfVariation {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : a ≠ 0) :
    StrictAntiOn (fun α : ℝ ↦ (l1Norm (halfVariation α a)).toReal) (Set.Ioi 0) := by
  obtain ⟨i₀, _, hmax⟩ := exists_max_abs_l2 ha
  intro α₁ hα₁ α₂ hα₂ hlt
  dsimp only
  rw [toReal_l1Norm_halfVariation hα₁ ha, toReal_l1Norm_halfVariation hα₂ ha]
  have hmem₁ := hvThreshold_mem_Ioo hα₁ ha hmax
  have hmem₂ := hvThreshold_mem_Ioo hα₂ ha hmax
  exact softExcessSum_strictAntiOn_Ioc ⟨hmem₁.1, hmem₁.2.le⟩ ⟨hmem₂.1, hmem₂.2.le⟩
    (hvThreshold_strictMonoOn ha hα₁ hα₂ hlt)

/-- Monotonicity of $\alpha \mapsto \|\mathbb{H}_\alpha(a)\|_{\ell_1}$ on $(0, \infty)$. -/
theorem antitoneOn_l1Norm_halfVariation (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    AntitoneOn (fun α : ℝ ↦ (l1Norm (halfVariation α a)).toReal) (Set.Ioi 0) := by
  by_cases ha : a = 0
  · subst ha
    simpa only [halfVariation_zero, l1Norm_zero, ENNReal.toReal_zero] using antitoneOn_const
  · exact (strictAntiOn_l1Norm_halfVariation ha).antitoneOn

/-- Extended-real right limit $\lim_{\alpha \to 0^+} \|\mathbb{H}_\alpha(a)\|_{\ell_1} =
\|a\|_{\ell_1}$ in $[0, \infty]$ for every $a \in \ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem tendsto_l1Norm_halfVariation_zero_right_ennreal (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    Filter.Tendsto (fun α : ℝ ↦ l1Norm (halfVariation α a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (l1Norm a)) := by
  by_cases ha : a = 0
  · subst ha
    simpa only [halfVariation_zero, l1Norm_zero] using tendsto_const_nhds
  · have hτ_within : Filter.Tendsto (fun α : ℝ ↦ hvThreshold α a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_hvThreshold_zero_right ha)
        (by filter_upwards [self_mem_nhdsWithin] with α hα; exact hvThreshold_pos hα ha)
    refine ((tendsto_ofReal_softExcessSum_zero_right a).comp hτ_within).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    change ENNReal.ofReal (softExcessSum a (hvThreshold α a)) = l1Norm (halfVariation α a)
    rw [← toReal_l1Norm_halfVariation hα ha,
      ENNReal.ofReal_toReal (isSparse_halfVariation α a).l1Norm_ne_top]

/-- Real right limit $\lim_{\alpha \to 0^+} \|\mathbb{H}_\alpha(a)\|_{\ell_1} = \|a\|_{\ell_1}$
whenever $\|a\|_{\ell_1} < \infty$. -/
theorem tendsto_l1Norm_halfVariation_zero_right {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : l1Norm a ≠ ⊤) :
    Filter.Tendsto (fun α : ℝ ↦ (l1Norm (halfVariation α a)).toReal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (l1Norm a).toReal) :=
  ((ENNReal.continuousAt_toReal ha).tendsto).comp
    (tendsto_l1Norm_halfVariation_zero_right_ennreal a)

/-- Limit $\lim_{\alpha \to \infty} \|\mathbb{H}_\alpha(a)\|_{\ell_1} = 0$ for every
$a \in \ell_2(\mathbb{N}, \mathbb{R})$. -/
theorem tendsto_l1Norm_halfVariation_atTop (a : lp (fun _ : ℕ ↦ ℝ) 2) :
    Filter.Tendsto (fun α : ℝ ↦ (l1Norm (halfVariation α a)).toReal) Filter.atTop (nhds 0) := by
  by_cases ha : a = 0
  · subst ha
    simpa only [halfVariation_zero, l1Norm_zero, ENNReal.toReal_zero] using tendsto_const_nhds
  · obtain ⟨i₀, hi₀_pos, hmax⟩ := exists_max_abs_l2 ha
    have hcontM : ContinuousAt (softExcessSum a) |a i₀| :=
      (continuousOn_softExcessSum_l2 a |a i₀| hi₀_pos).continuousAt (Ioi_mem_nhds hi₀_pos)
    have hcomp := (hcontM.tendsto).comp (tendsto_hvThreshold_atTop ha hi₀_pos hmax)
    rw [softExcessSum_eq_zero_of_max hmax] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with α hα
    exact (toReal_l1Norm_halfVariation hα ha).symm

/-- Whenever $\|a\|_{\ell_1} < \infty$, $\mathbb{H}_\alpha(a) \to a$ strongly in
$\ell_2(\mathbb{N}, \mathbb{R})$ as $\alpha \to 0^+$. -/
theorem tendsto_halfVariation_zero_right {a : lp (fun _ : ℕ ↦ ℝ) 2} (ha : l1Norm a ≠ ⊤) :
    Filter.Tendsto (fun α : ℝ ↦ halfVariation α a) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) := by
  have hnorm_sq : Filter.Tendsto (fun α : ℝ ↦ ‖halfVariation α a - a‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hupper : Filter.Tendsto (fun α : ℝ ↦ 2 * α * (l1Norm a).toReal ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
      simpa only [mul_zero, zero_mul] using (h1.const_mul 2).mul_const ((l1Norm a).toReal ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun α ↦ sq_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα_pos : 0 < α := hα
    have hmin := (isMinOn_halfVariation hα_pos a).1 a
    rw [erealAlphaL1Sq_eq_coe hα_pos (isSparse_halfVariation α a).l1Norm_ne_top,
      erealAlphaL1Sq_eq_coe hα_pos ha, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hpen : 0 ≤ α * (l1Norm (halfVariation α a)).toReal ^ 2 := by positivity
    linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hsqrt.congr fun α ↦ Real.sqrt_sq (norm_nonneg _))

/-- If $\alpha > 0$ satisfies $\|\mathbb{H}_\alpha(a)\|_{\ell_1} = R$ ($R \ge 0$), then
$\mathbb{P}_R(a) = \mathbb{H}_\alpha(a)$. -/
theorem projL1BallL2_eq_halfVariation_of_l1Norm_eq {a : lp (fun _ : ℕ ↦ ℝ) 2} {R α : ℝ}
    (hR : 0 ≤ R) (hα : 0 < α) (heq : l1Norm (halfVariation α a) = ENNReal.ofReal R) :
    projL1BallL2 hR a = halfVariation α a := by
  symm
  rw [projL1BallL2_def,
    NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le (isChebyshev_l1BallL2 hR)]
  refine ⟨by rw [mem_l1BallL2_iff, heq], fun x hx ↦ ?_⟩
  rw [mem_l1BallL2_iff] at hx
  have hmin := (isMinOn_halfVariation hα a).1 x
  rw [erealAlphaL1Sq_eq_coe hα (by rw [heq]; exact ENNReal.ofReal_ne_top),
    erealAlphaL1Sq_eq_coe hα (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hbx : (l1Norm x).toReal ≤ (l1Norm (halfVariation α a)).toReal := by
    rw [heq]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  have hsq_l1 := pow_le_pow_left₀ ENNReal.toReal_nonneg hbx 2
  have hsq : ‖halfVariation α a - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 := by nlinarith
  rw [norm_sub_rev a (halfVariation α a), norm_sub_rev a x]
  nlinarith [norm_nonneg (halfVariation α a - a), norm_nonneg (x - a)]

/-- Existence and uniqueness of $\alpha > 0$ with $\|\mathbb{H}_\alpha(a)\|_{\ell_1} = R$
whenever $0 < R$ and $R < \|a\|_{\ell_1}$, together with $\mathbb{P}_R(a) = \mathbb{H}_\alpha(a)$.
-/
theorem projL1BallL2_eq_halfVariation_of_lt_l1Norm {a : lp (fun _ : ℕ ↦ ℝ) 2} {R : ℝ}
    (hRpos : 0 < R) (hlt : ENNReal.ofReal R < l1Norm a) :
    (∃! α : ℝ, 0 < α ∧ l1Norm (halfVariation α a) = ENNReal.ofReal R) ∧
      ∀ α : ℝ, 0 < α → l1Norm (halfVariation α a) = ENNReal.ofReal R →
        projL1BallL2 hRpos.le a = halfVariation α a := by
  have ha : a ≠ 0 := by intro h0; rw [h0, l1Norm_zero] at hlt; exact not_lt_bot hlt
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hev : ∀ᶠ α : ℝ in nhdsWithin 0 (Set.Ioi 0), ENNReal.ofReal R < l1Norm (halfVariation α a) :=
    tendsto_l1Norm_halfVariation_zero_right_ennreal a (Ioi_mem_nhds hlt)
  obtain ⟨α₁, hα₁_lt, hα₁_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hα₁_real : R < (l1Norm (halfVariation α₁ a)).toReal := by
    have h1 := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (isSparse_halfVariation α₁ a).l1Norm_ne_top).mpr hα₁_lt
    rwa [ENNReal.toReal_ofReal hRpos.le] at h1
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (tendsto_l1Norm_halfVariation_atTop a (Iio_mem_nhds hRpos))
  let α₂ : ℝ := max α₁ M
  have hcont := (continuousOn_l1Norm_halfVariation a).mono
    fun α (hα : α ∈ Set.Icc α₁ α₂) ↦ lt_of_lt_of_le hα₁_pos hα.1
  obtain ⟨αStar, hαStar_mem, hαStar_eq⟩ := intermediate_value_Icc' (le_max_left α₁ M) hcont
    ⟨(hM α₂ (le_max_right _ _)).le, hα₁_real.le⟩
  have hαStar_pos : 0 < αStar := lt_of_lt_of_le hα₁_pos hαStar_mem.1
  have hαStar_enn : l1Norm (halfVariation αStar a) = ENNReal.ofReal R := by
    rw [← hαStar_eq, ENNReal.ofReal_toReal (isSparse_halfVariation αStar a).l1Norm_ne_top]
  refine ⟨⟨αStar, ⟨hαStar_pos, hαStar_enn⟩, fun α ⟨hα_pos, hα_enn⟩ ↦ ?_⟩,
    fun α hα heq ↦ projL1BallL2_eq_halfVariation_of_l1Norm_eq hRpos.le hα heq⟩
  exact (strictAntiOn_l1Norm_halfVariation ha).injOn hα_pos hαStar_pos (by rw [hα_enn, hαStar_enn])

/-- When $\|a\|_{\ell_1} \le R$, the $\ell_1$-ball projection fixes $a$ and
$\mathbb{H}_\alpha(a) \to a$ in $\ell_2(\mathbb{N}, \mathbb{R})$ as $\alpha \to 0^+$. -/
theorem projL1BallL2_eq_self_and_tendsto_halfVariation_of_l1Norm_le {a : lp (fun _ : ℕ ↦ ℝ) 2}
    {R : ℝ} (hR : 0 ≤ R) (hle : l1Norm a ≤ ENNReal.ofReal R) :
    projL1BallL2 hR a = a ∧
      Filter.Tendsto (fun α : ℝ ↦ halfVariation α a) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) :=
  ⟨projL1BallL2_eq_self_of_mem hR ((mem_l1BallL2_iff).mpr hle),
    tendsto_halfVariation_zero_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)⟩

end RadiusDetermination

end Papers.arxiv_2506_11372
