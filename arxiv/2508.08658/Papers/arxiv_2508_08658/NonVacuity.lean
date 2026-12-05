module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runhua Wang, Qing Ling, Hoi-To Wai, Zhi
   Tian, "Byzantine-Resilient Decentralized Online Resource Allocation", arXiv:2508.08658,
   https://arxiv.org/abs/2508.08658. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08658.AggregationIos
public import Papers.arxiv_2508_08658.AggregationProperty1
public import Papers.arxiv_2508_08658.AttackFree
public import Papers.arxiv_2508_08658.ByzantineResilient

import Mathlib.Tactic.FinCases

/-!
# Joint Intended-Domain Non-Vacuity and Finite-Graph Witness Helpers (`arXiv:2508.08658`)

Provides finite-graph, 1D Euclidean projection, and `AssumptionOne`/`AssumptionTwo` witness
constructors together with four joint intended-domain non-vacuity theorems establishing that
`theorem_one`, `theorem_two`, `CTM`, `IOS(ARC)`, and `SCC(ARC)` apply on nontrivial graphs with
positive costs and nonempty Byzantine agent sets.

All declarations lie strictly inside `Papers.«arxiv-2508.08658»` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `vec1`, `metricProj_closedBall_vec1_ge`, `metricProj_closedBall_vec1_le`,
  `linear1_hasGradientAt`, `linear1_gradient`: 1D Euclidean projection and gradient lemmas.
- `top_fin_connected`, `top_fin_induce_connected`, `avgMat_doublyStochastic`,
  `assumptionTwo_top_avgMat`, `assumptionOne_closedBall_linear1`, `weightedAgg_propertyOne_two`,
  `frobNorm_sq_eq_sum`: reusable finite-network witness builders for `Errata.lean` and
  `ErrataAggregation.lean`.
- `theorem_one_nonvacuous`, `theorem_two_nonvacuous`, `ctm_iosArc_propertyOneTwo_nonvacuous`,
  `sccArc_propertyOneTwo_nonvacuous`: joint intended-domain non-vacuity witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2508_08658

open Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### 1. 1D Euclidean, Matrix, and Graph Witness Helpers -/

section WitnessHelpers

private lemma fold_max_zero_le {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ}
    (h0 : 0 ≤ B) (hf : ∀ x ∈ s, f x ≤ B) : s.fold max (0 : ℝ) f ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a t ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hf a (Finset.mem_insert_self _ _))
        (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Canonical 1-dimensional Euclidean vector embedding `x : ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def vec1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![x]

/-- Coordinate evaluation of `vec1`. -/
theorem vec1_apply (x : ℝ) : (vec1 x).ofLp 0 = x := rfl

/-- Definitional formula for `vec1`. -/
theorem vec1_def (x : ℝ) : vec1 x = WithLp.toLp 2 ![x] := rfl

/-- Negation of a `vec1` vector. -/
theorem vec1_neg (x : ℝ) : -vec1 x = vec1 (-x) := by
  ext k; fin_cases k; simp [vec1]

/-- Zero vector in `EuclideanSpace ℝ (Fin 1)` expressed as `vec1 0`. -/
theorem vec1_zero : vec1 0 = 0 := by ext k; fin_cases k; rfl

/-- Addition of `vec1` vectors. -/
theorem vec1_add (x y : ℝ) : vec1 x + vec1 y = vec1 (x + y) := by
  ext k; fin_cases k; simp [vec1]

/-- Subtraction of `vec1` vectors. -/
theorem vec1_sub (x y : ℝ) : vec1 x - vec1 y = vec1 (x - y) := by
  ext k; fin_cases k; simp [vec1]

/-- Scalar multiplication of a `vec1` vector. -/
theorem vec1_smul (a x : ℝ) : a • vec1 x = vec1 (a * x) := by
  ext k; fin_cases k; simp [vec1]

/-- Euclidean norm in dimension `1` equals `|x.ofLp 0|`. -/
theorem norm_finOne (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  have hsq : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg x, abs_nonneg (x.ofLp 0)]

/-- Norm of `vec1 x`. -/
theorem norm_vec1 (x : ℝ) : ‖vec1 x‖ = |x| := by
  rw [norm_finOne, vec1_apply]

/-- Squared norm of `vec1 x`. -/
theorem norm_vec1_sq (x : ℝ) : ‖vec1 x‖ ^ 2 = x ^ 2 := by
  rw [norm_vec1, sq_abs]

private lemma inner_vec1 (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- Projection of `vec1 x` onto `closedBall 0 r` when `r ≤ x` equals `vec1 r`. -/
theorem metricProj_closedBall_vec1_ge {r x : ℝ} (hr : 0 ≤ r) (hx : r ≤ x) :
    Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) (vec1 x) =
      vec1 r := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 r
  have hne : Ω.Nonempty := ⟨0, Metric.mem_closedBall_self hr⟩
  have hcl : IsClosed Ω := Metric.isClosed_closedBall
  have hcv : Convex ℝ Ω := convex_closedBall 0 r
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact Optimization.metricProj_eq_self (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right, norm_vec1, abs_of_nonneg hr]))
  · let q := Optimization.metricProj Ω (vec1 x)
    have hq_norm : |q.ofLp 0| ≤ r := by
      rw [← norm_finOne]
      simpa [Ω, dist_zero_right] using Optimization.metricProj_mem hne hcl hcv (vec1 x)
    have hqr : q.ofLp 0 ≤ r := (abs_le.mp hq_norm).2
    have hr_mem : vec1 r ∈ Ω := by
      change dist (vec1 r) 0 ≤ r; rw [dist_zero_right, norm_vec1, abs_of_nonneg hr]
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hcl hcv (vec1 x) hr_mem
    change ⟪vec1 x - q, vec1 r - q⟫_ℝ ≤ 0 at hvi
    rw [inner_vec1] at hvi
    simp only [PiLp.sub_apply, vec1_apply] at hvi
    have hrq : r - q.ofLp 0 ≤ 0 := nonpos_of_mul_nonpos_right hvi (by linarith)
    have hq0 : q.ofLp 0 = r := by linarith
    ext k; fin_cases k; exact hq0

/-- Projection of `vec1 x` onto `closedBall 0 r` when `x ≤ -r` equals `vec1 (-r)`. -/
theorem metricProj_closedBall_vec1_le {r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ -r) :
    Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) r) (vec1 x) =
      vec1 (-r) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 r
  have hne : Ω.Nonempty := ⟨0, Metric.mem_closedBall_self hr⟩
  have hcl : IsClosed Ω := Metric.isClosed_closedBall
  have hcv : Convex ℝ Ω := convex_closedBall 0 r
  rcases eq_or_lt_of_le hx with hrx | hlt
  · rw [hrx]
    exact Optimization.metricProj_eq_self (Metric.mem_closedBall.mpr (by
      rw [dist_zero_right, norm_vec1, abs_neg, abs_of_nonneg hr]))
  · let q := Optimization.metricProj Ω (vec1 x)
    have hq_norm : |q.ofLp 0| ≤ r := by
      rw [← norm_finOne]
      simpa [Ω, dist_zero_right] using Optimization.metricProj_mem hne hcl hcv (vec1 x)
    have hqr : -r ≤ q.ofLp 0 := (abs_le.mp hq_norm).1
    have hmr_mem : vec1 (-r) ∈ Ω := by
      change dist (vec1 (-r)) 0 ≤ r
      rw [dist_zero_right, norm_vec1, abs_neg, abs_of_nonneg hr]
    have hvi := Optimization.inner_sub_metricProj_le_zero hne hcl hcv (vec1 x) hmr_mem
    change ⟪vec1 x - q, vec1 (-r) - q⟫_ℝ ≤ 0 at hvi
    rw [inner_vec1] at hvi
    simp only [PiLp.sub_apply, vec1_apply] at hvi
    have hrq : 0 ≤ -r - q.ofLp 0 := nonneg_of_mul_nonpos_right hvi (by linarith)
    have hq0 : q.ofLp 0 = -r := by linarith
    ext k; fin_cases k; exact hq0

private lemma linear1_hasGradientAt (c : ℝ) (P : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun Q : EuclideanSpace ℝ (Fin 1) ↦ c * Q.ofLp 0) (vec1 c) P := by
  rw [hasGradientAt_iff_tendsto]
  have hz : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ‖y - P‖⁻¹ * ‖c * y.ofLp 0 - c * P.ofLp 0 - ⟪vec1 c, y - P⟫_ℝ‖) = fun _ ↦ 0 :=
    funext fun y ↦ by
      rw [inner_vec1, vec1_apply, PiLp.sub_apply]
      have h0 : c * y.ofLp 0 - c * P.ofLp 0 - c * (y.ofLp 0 - P.ofLp 0) = 0 := by ring
      rw [h0, norm_zero, mul_zero]
  change Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦
    ‖y - P‖⁻¹ * ‖c * y.ofLp 0 - c * P.ofLp 0 - ⟪vec1 c, y - P⟫_ℝ‖) (nhds P) (nhds 0)
  rw [hz]
  exact tendsto_const_nhds

/-- Gradient of the linear functional `Q ↦ c * Q.ofLp 0`. -/
theorem linear1_gradient (c : ℝ) (P : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun Q : EuclideanSpace ℝ (Fin 1) ↦ c * Q.ofLp 0) P = vec1 c :=
  (linear1_hasGradientAt c P).gradient

private lemma linear1_convexOn (c : ℝ) (s : Set (EuclideanSpace ℝ (Fin 1))) (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun Q : EuclideanSpace ℝ (Fin 1) ↦ c * Q.ofLp 0) :=
  ⟨hs, fun x _ y _ a b _ _ _ ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩

private lemma quad1_hasGradientAt (P : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun Q : EuclideanSpace ℝ (Fin 1) ↦ Q.ofLp 0 + (1 / 2 : ℝ) * Q.ofLp 0 ^ 2)
      (vec1 (1 + P.ofLp 0)) P := by
  rw [hasGradientAt_iff_tendsto]
  have hbd : ∀ y : EuclideanSpace ℝ (Fin 1),
      ‖y - P‖⁻¹ * |(y.ofLp 0 + (1 / 2 : ℝ) * y.ofLp 0 ^ 2) -
          (P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2) -
          ⟪vec1 (1 + P.ofLp 0), y - P⟫_ℝ| ≤ (1 / 2 : ℝ) * ‖y - P‖ := fun y ↦ by
    rw [inner_vec1, vec1_apply, PiLp.sub_apply]
    have hid : (y.ofLp 0 + (1 / 2 : ℝ) * y.ofLp 0 ^ 2) - (P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2) -
        (1 + P.ofLp 0) * (y.ofLp 0 - P.ofLp 0) = (1 / 2 : ℝ) * (y.ofLp 0 - P.ofLp 0) ^ 2 := by
      ring
    have hsq : (y.ofLp 0 - P.ofLp 0) ^ 2 = ‖y - P‖ ^ 2 := by
      rw [norm_finOne (y - P), PiLp.sub_apply, sq_abs]
    rw [hid, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_sq, hsq, sq,
      mul_left_comm]
    by_cases h0 : ‖y - P‖ = 0
    · simp [h0]
    · rw [← mul_assoc ‖y - P‖⁻¹ ‖y - P‖ ‖y - P‖, inv_mul_cancel₀ h0, one_mul]
  have hsub : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ y - P) (nhds P) (nhds (P - P)) :=
    Filter.tendsto_id.sub tendsto_const_nhds
  have ht : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖y - P‖)
      (nhds P) (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsub.norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (abs_nonneg _)) hbd

private lemma quad1_convexOn (s : Set (EuclideanSpace ℝ (Fin 1))) (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun Q : EuclideanSpace ℝ (Fin 1) ↦ Q.ofLp 0 + (1 / 2 : ℝ) * Q.ofLp 0 ^ 2) :=
  ⟨hs, fun x _ y _ a b ha hb hab ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 - (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 =
        a * b * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [show a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 =
        (a + b) * (a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2) by rw [hab, one_mul]]
      ring
    have hsq : (a * x.ofLp 0 + b * y.ofLp 0) ^ 2 ≤ a * x.ofLp 0 ^ 2 + b * y.ofLp 0 ^ 2 := by
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 0 - y.ofLp 0))]
    linarith⟩

/-- Complete graph on nonempty `Fin n` is connected. -/
theorem top_fin_connected (n : ℕ) [NeZero n] : (⊤ : SimpleGraph (Fin n)).Connected :=
  ⟨fun u v ↦ (eq_or_ne u v).elim (· ▸ .refl _) fun h ↦ SimpleGraph.Adj.reachable h⟩

/-- Any nonempty induced subgraph of the complete graph on `Fin n` is connected. -/
theorem top_fin_induce_connected {n : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty) :
    ((⊤ : SimpleGraph (Fin n)).induce (H : Set (Fin n))).Connected :=
  @SimpleGraph.Connected.mk _ _ (fun u v ↦ (eq_or_ne u v).elim (· ▸ .refl _) fun h ↦
    SimpleGraph.Adj.reachable (Subtype.coe_ne_coe.mpr h)) ⟨⟨hH.choose, hH.choose_spec⟩⟩

/-- Normalized averaging matrix `avgMat (Fin n)` is doubly stochastic for `n ≥ 1`. -/
theorem avgMat_doublyStochastic (n : ℕ) [NeZero n] :
    avgMat (Fin n) ∈ doublyStochastic ℝ (Fin n) := by
  rw [mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic,
    Matrix.mem_rowStochastic_iff_sum, Matrix.mem_colStochastic_iff_sum]
  refine ⟨⟨fun _ _ ↦ by simp [avgMat_apply], fun i ↦ by simp [avgMat_apply]⟩,
    ⟨fun _ _ ↦ by simp [avgMat_apply], fun j ↦ by simp [avgMat_apply]⟩⟩

/-- Construct `AssumptionTwo` on `⊤` over `Fin n` with `Etilde = avgMat (Fin n)`. -/
theorem assumptionTwo_top_avgMat {n : ℕ} [NeZero n] (H : Finset (Fin n)) (hH : H.Nonempty)
    (E : Matrix ↥H ↥H ℝ) (hE : E ∈ Matrix.rowStochastic ℝ ↥H)
    (hκ : l2OpNorm (E - avgMat ↥H * E) ^ 2 < 1) :
    AssumptionTwo (⊤ : SimpleGraph (Fin n)) H (avgMat (Fin n)) E 0
      (l2OpNorm (E - avgMat ↥H * E) ^ 2) := by
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n))
  refine ⟨top_fin_connected n, top_fin_induce_connected H hH, avgMat_doublyStochastic n,
    fun u v ↦ ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl, fun _ ↦ by
      simpa [avgMat_apply] using hpos⟩, hE, ?_, zero_lt_one, rfl, hκ⟩
  open scoped Matrix.Norms.L2Operator in simp [l2OpNorm_def]

/-- Construct `AssumptionOne` on `closedBall 0 r` with linear local costs `c i * P.ofLp 0`. -/
theorem assumptionOne_closedBall_linear1 {V : Type*} [Fintype V] (H : Finset V)
    (c : V → ℝ) {r φ F ψTilde ψ : ℝ} (hr : 0 < r) (hF : 0 < F) (hφ : 0 < φ)
    (hψT : 0 < ψTilde) (hψ : 0 < ψ)
    (hc_φ : ∀ i : V, |c i| ≤ φ) (hF_bd : ∀ i : V, |c i| * r ≤ F)
    (hψT_bd : r / (Fintype.card V : ℝ) ≤ ψTilde) (hψ_bd : r / (H.card : ℝ) ≤ ψ) :
    AssumptionOne (d := 1) (fun _ ↦ Metric.closedBall 0 r)
      (fun i _ P ↦ c i * P.ofLp 0) (fun _ ↦ 0) H F (2 * r) φ ψTilde ψ := by
  refine ⟨hF, by positivity, hφ, hψT, hψ,
    fun _ ↦ ⟨0, Metric.mem_closedBall_self hr.le⟩,
    fun _ ↦ isCompact_closedBall 0 r, fun _ ↦ convex_closedBall 0 r,
    fun i _ ↦ linear1_convexOn (c i) _ (convex_closedBall 0 r),
    fun i _ P _ ↦ (linear1_hasGradientAt (c i) P).differentiableAt,
    fun i _ P hP ↦ ?_, fun _ x hx y hy ↦ ?_, fun i _ P _ ↦ ?_,
    fun _ _ P hP ↦ ?_, fun _ _ P hP ↦ ?_⟩
  · have hPr : |P.ofLp 0| ≤ r := by
      rw [← norm_finOne]; simpa [Metric.mem_closedBall, dist_zero_right] using hP
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hPr (abs_nonneg _)).trans (hF_bd i)
  · have hx' : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact (norm_sub_le x y).trans (by linarith)
  · rw [linear1_gradient, norm_vec1]; exact hc_φ i
  · have hP' : ‖P‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hP
    rw [Gtilde_def, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (Fintype.card V : ℝ)⁻¹ * ‖P‖
        ≤ (Fintype.card V : ℝ)⁻¹ * r :=
          mul_le_mul_of_nonneg_left hP' (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = r / (Fintype.card V : ℝ) := by ring
      _ ≤ ψTilde := hψT_bd
  · have hP' : ‖P‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hP
    rw [Gbenign_def, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (H.card : ℝ)⁻¹ * ‖P‖
        ≤ (H.card : ℝ)⁻¹ * r :=
          mul_le_mul_of_nonneg_left hP' (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = r / (H.card : ℝ) := by ring
      _ ≤ ψ := hψ_bd

private lemma assumptionOne_closedBall_quad1 {V : Type*} [Fintype V] (H : Finset V)
    {ψTilde ψ : ℝ} (hψT : 0 < ψTilde) (hψ : 0 < ψ)
    (hψT_bd : 1 / (Fintype.card V : ℝ) ≤ ψTilde) (hψ_bd : 1 / (H.card : ℝ) ≤ ψ) :
    AssumptionOne (d := 1) (fun _ ↦ Metric.closedBall 0 1)
      (fun _ _ P ↦ P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2) (fun _ ↦ 0) H (3 / 2) 2 2 ψTilde ψ := by
  refine ⟨by norm_num, by norm_num, by norm_num, hψT, hψ,
    fun _ ↦ ⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    fun _ ↦ isCompact_closedBall 0 1, fun _ ↦ convex_closedBall 0 1,
    fun _ _ ↦ quad1_convexOn _ (convex_closedBall 0 1),
    fun _ _ P _ ↦ (quad1_hasGradientAt P).differentiableAt,
    fun _ _ P hP ↦ ?_, fun _ x hx y hy ↦ ?_, fun _ _ P hP ↦ ?_,
    fun _ _ P hP ↦ ?_, fun _ _ P hP ↦ ?_⟩
  · have hPr : |P.ofLp 0| ≤ 1 := by
      rw [← norm_finOne]; simpa [Metric.mem_closedBall, dist_zero_right] using hP
    have hsq : |P.ofLp 0 ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hPr
    calc |P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2|
        ≤ |P.ofLp 0| + |(1 / 2 : ℝ) * P.ofLp 0 ^ 2| := abs_add_le _ _
      _ = |P.ofLp 0| + (1 / 2 : ℝ) * |P.ofLp 0 ^ 2| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ 1 + (1 / 2 : ℝ) * 1 := by linarith
      _ = 3 / 2 := by norm_num
  · have hx' : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    exact (norm_sub_le x y).trans (by linarith)
  · have hPr : |P.ofLp 0| ≤ 1 := by
      rw [← norm_finOne]; simpa [Metric.mem_closedBall, dist_zero_right] using hP
    rw [(quad1_hasGradientAt P).gradient, norm_vec1]
    exact (abs_add_le 1 (P.ofLp 0)).trans (by norm_num; linarith)
  · have hP' : ‖P‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hP
    rw [Gtilde_def, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (Fintype.card V : ℝ)⁻¹ * ‖P‖
        ≤ (Fintype.card V : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hP' (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 / (Fintype.card V : ℝ) := by ring
      _ ≤ ψTilde := hψT_bd
  · have hP' : ‖P‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hP
    rw [Gbenign_def, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (H.card : ℝ)⁻¹ * ‖P‖
        ≤ (H.card : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hP' (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = 1 / (H.card : ℝ) := by ring
      _ ≤ ψ := hψ_bd

/-- Exact benign weighted average satisfies `PropertyOne` with `ρ = 0` and `PropertyTwo`. -/
theorem weightedAgg_propertyOne_two {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) (H : Finset V) (E : Matrix ↥H ↥H ℝ)
    (hE_pos : ∀ i j : ↥H, j ∈ benignClosedNbrs G H i → 0 < E i j ∧ E i j ≤ 1)
    (hE_zero : ∀ i j : ↥H, j ∉ benignClosedNbrs G H i → E i j = 0)
    (hE_row : ∀ i : ↥H, ∑ j : ↥H, E i j = 1) :
    let agg : ↥H → EuclideanSpace ℝ (Fin d) → (V → EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d) :=
      fun i selfVal msg ↦ ∑ j : ↥H, E i j • (if j = i then selfVal else msg j.1)
    PropertyOne G H agg 0 E ∧ PropertyTwo G H agg := by
  intro agg
  refine ⟨⟨le_rfl, hE_pos, hE_zero, hE_row, fun i lam msg hmsg ↦ ?_⟩, fun i lam msg hmsg ↦ ?_⟩
  · have heq : agg i (lam i) msg = ∑ j : ↥H, E i j • lam j :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> [subst h; rw [hmsg j]]; rfl
    rw [heq, sub_self, norm_zero, sq, zero_mul, zero_mul]
  · have heq : agg i (lam i) msg = ∑ j ∈ benignClosedNbrs G H i, E i j • lam j := by
      dsimp only [agg]
      rw [← Finset.sum_subset (Finset.subset_univ (benignClosedNbrs G H i)) fun j _ hj ↦ by
        rw [hE_zero i j hj, zero_smul]]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs with h <;> [subst h; rw [hmsg j]]; rfl
    let B := (benignClosedNbrs G H i).sup' ⟨i, self_mem_benignClosedNbrs G H i⟩ fun j ↦ ‖lam j‖
    rw [heq]
    calc ‖∑ j ∈ benignClosedNbrs G H i, E i j • lam j‖
        ≤ ∑ j ∈ benignClosedNbrs G H i, ‖E i j • lam j‖ := norm_sum_le _ _
      _ = ∑ j ∈ benignClosedNbrs G H i, E i j * ‖lam j‖ := Finset.sum_congr rfl fun j hj ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hE_pos i j hj).1.le]
      _ ≤ ∑ j ∈ benignClosedNbrs G H i, E i j * B := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ ‖lam k‖) hj) (hE_pos i j hj).1.le
      _ = (∑ j ∈ benignClosedNbrs G H i, E i j) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by
          rw [Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hE_zero i j hj, hE_row i,
            one_mul]

/-- Entrywise expansion of `frobNorm A ^ 2`. -/
theorem frobNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_def]
  change ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul]
  · rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

end WitnessHelpers

/-! ### 2. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint intended-domain non-vacuity of `theorem_one`: exhibits a connected `4`-agent network with
non-constant strongly convex costs, nonzero constraint diameter `R = 2`, and instantaneous optima,
applying `theorem_one` to produce concrete `C₁, C₂ > 0`. -/
theorem theorem_one_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (H : Finset V) (Ω : V → Set (EuclideanSpace ℝ (Fin 1)))
      (C : V → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (D : ℕ → EuclideanSpace ℝ (Fin 1))
      (Etilde : Matrix V V ℝ) (E : Matrix ↥H ↥H ℝ) (F R φ ψTilde ψ κtilde κ γ c : ℝ)
      (Pstar : ℕ → ↥(Finset.univ : Finset V) → EuclideanSpace ℝ (Fin 1)),
      1 < Fintype.card V ∧ 0 < R ∧
      AssumptionOne Ω C D H F R φ ψTilde ψ ∧ AssumptionTwo G H Etilde E κtilde κ ∧
      D 0 = 0 ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < c ∧ c < (1 - γ) / 4 ∧
      (∀ t : ℕ, 1 ≤ t → IsInstOptimal Finset.univ Ω C (Gtilde V D) t (Pstar t)) ∧
      (∀ i : ↥(Finset.univ : Finset V), Pstar 0 i ∈ Ω i.1) ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
        let α : ℝ := (T : ℝ) ^ ((γ - 1) / 2)
        let β : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
        let θ : ℝ := (T : ℝ) ^ (-c)
        dynamicRegret Finset.univ C (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) Pstar T ≤
            C₁ * (T : ℝ) ^ ((1 + γ) / 2 + 2 * c) ∧
          constraintViolation Finset.univ (Gtilde V D)
              (fun t i ↦ alg1Primal Ω C D Etilde α β θ t i.1) T ≤
            C₂ * (T : ℝ) ^ max (1 - c / 2) ((3 + γ) / 4 + c / 2) := by
  let H : Finset (Fin 4) := Finset.univ
  have hH_ne : H.Nonempty := ⟨0, Finset.mem_univ _⟩
  have hH_card : H.card = 4 := by decide
  let E : Matrix ↥H ↥H ℝ := avgMat ↥H
  have hE_row : E ∈ Matrix.rowStochastic ℝ ↥H := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by simp [E, avgMat_apply], fun i ↦ ?_⟩
    dsimp only [E]
    simp only [avgMat_apply, Fintype.card_coe, hH_card, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    norm_num
  have hκ0 : l2OpNorm (E - avgMat ↥H * E) ^ 2 = 0 := by
    have hmul : avgMat ↥H * E = E := by
      have : Nonempty ↥H := ⟨⟨0, Finset.mem_univ _⟩⟩
      dsimp only [E]; rw [avgMat_mul_self]
    rw [hmul, sub_self, l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in simp
  have hA2 := assumptionTwo_top_avgMat H hH_ne E hE_row (by rw [hκ0]; exact zero_lt_one)
  have hA1 := assumptionOne_closedBall_quad1 (V := Fin 4) H (ψTilde := 1 / 4) (ψ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [H])
  let Ω : Fin 4 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1
  let C : Fin 4 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ _ P ↦ P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2
  let D : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let Pstar : ℕ → ↥(Finset.univ : Finset (Fin 4)) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hPstar : ∀ t : ℕ, 1 ≤ t → IsInstOptimal Finset.univ Ω C (Gtilde (Fin 4) D) t (Pstar t) := by
    intro t _
    refine ⟨fun _ ↦ Metric.mem_closedBall_self zero_le_one, by simp [Gtilde_def, Pstar, D],
      fun Q _ hQ_sum ↦ ?_⟩
    have hsum0 : ∑ i : ↥(Finset.univ : Finset (Fin 4)), Q i = 0 := by
      simp only [Gtilde_def, D, sub_zero, ← Finset.smul_sum] at hQ_sum
      exact (smul_eq_zero_iff_right (by norm_num : ((4 : ℝ)⁻¹) ≠ 0)).mp hQ_sum
    have hcoord0 : ∑ i : ↥(Finset.univ : Finset (Fin 4)), (Q i).ofLp 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hsum0
    simp only [Pstar, C, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Finset.sum_add_distrib, hcoord0, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hVar : ∃ C_v ≥ 0, ∀ T : ℕ, 1 ≤ T → ∑ t ∈ Finset.Icc 1 T,
      ∑ i : ↥(Finset.univ : Finset (Fin 4)), ‖Pstar t i - Pstar (t - 1) i‖ ≤
        C_v * (T : ℝ) ^ (0 : ℝ) :=
    ⟨0, le_rfl, fun _ _ ↦ by simp [Pstar]⟩
  exact ⟨Fin 4, inferInstance, inferInstance, ⊤, inferInstance, H, Ω, C, D, avgMat (Fin 4), E,
    3 / 2, 2, 2, 1 / 4, 1 / 4, 0, l2OpNorm (E - avgMat ↥H * E) ^ 2, 0, 1 / 8, Pstar,
    by decide, by norm_num, hA1, hA2, rfl, le_rfl, zero_lt_one, by norm_num, by norm_num,
    hPstar, fun _ ↦ Metric.mem_closedBall_self zero_le_one,
    theorem_one hA1 hA2 rfl le_rfl (by norm_num) (by norm_num) hPstar
      (fun _ ↦ Metric.mem_closedBall_self zero_le_one) hVar⟩

/-- Joint intended-domain non-vacuity of `theorem_two`: exhibits a `5`-agent graph with nonempty
Byzantine set `B = {4}` (`H = {0, 1, 2, 3}`), nonzero strongly convex costs, adversarial
`byzMsg = 100`, and benign weighted aggregation (`ρ = 0`, `κ = 0`), applying `theorem_two` to
produce explicit finite-horizon regret and violation coefficients `C₁, C₂ > 0`. -/
theorem theorem_two_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj)
      (H : Finset V) (Ω : V → Set (EuclideanSpace ℝ (Fin 1)))
      (C : V → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (D : ℕ → EuclideanSpace ℝ (Fin 1))
      (Etilde : Matrix V V ℝ) (E : Matrix ↥H ↥H ℝ)
      (agg : ↥H → EuclideanSpace ℝ (Fin 1) → (V → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1))
      (byzMsg : ℕ → ↥H → V → EuclideanSpace ℝ (Fin 1))
      (F R φ ψTilde ψ κtilde κ ρ γ θ : ℝ) (Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin 1)),
      H.card < Fintype.card V ∧ 0 < R ∧
      PropertyOne G H agg ρ E ∧ PropertyTwo G H agg ∧
      AssumptionOne Ω C D H F R φ ψTilde ψ ∧ AssumptionTwo G H Etilde E κtilde κ ∧
      D 0 = 0 ∧ 0 < θ ∧ 0 ≤ γ ∧ γ < 1 ∧ ρ ≤ (1 - κ) ^ 2 / (64 * (H.card : ℝ)) ∧
      (∀ t : ℕ, 1 ≤ t → IsInstOptimal H Ω C (Gbenign H D) t (Pstar t)) ∧
      (∀ i : ↥H, Pstar 0 i ∈ Ω i.1) ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ T : ℕ, 1 ≤ T →
        let α : ℝ := (T : ℝ) ^ ((γ - 1) / 2)
        let β : ℝ := (T : ℝ) ^ (-(1 / 2 : ℝ))
        dynamicRegret H C (alg2Primal H Ω C D agg byzMsg α β θ) Pstar T ≤
            C₁ * ((ρ + skewness H E) * ((T : ℝ) / θ) + (T : ℝ) ^ ((1 + γ) / 2) / θ ^ 2) ∧
          constraintViolation H (Gbenign H D) (alg2Primal H Ω C D agg byzMsg α β θ) T ≤
            C₂ * ((ρ + skewness H E) * (T : ℝ) + Real.sqrt θ * (T : ℝ) +
              (T : ℝ) ^ ((3 + γ) / 4) / Real.sqrt θ) := by
  let H : Finset (Fin 5) := {0, 1, 2, 3}
  have hH_ne : H.Nonempty := ⟨0, by simp [H]⟩
  have hH_card : H.card = 4 := by decide
  let E : Matrix ↥H ↥H ℝ := avgMat ↥H
  have hE_row : E ∈ Matrix.rowStochastic ℝ ↥H := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by simp [E, avgMat_apply], fun i ↦ ?_⟩
    dsimp only [E]
    simp only [avgMat_apply, Fintype.card_coe, hH_card, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    norm_num
  have hκ0 : l2OpNorm (E - avgMat ↥H * E) ^ 2 = 0 := by
    have hmul : avgMat ↥H * E = E := by
      have : Nonempty ↥H := ⟨⟨0, by simp [H]⟩⟩
      dsimp only [E]; rw [avgMat_mul_self]
    rw [hmul, sub_self, l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in simp
  have hA2 := assumptionTwo_top_avgMat H hH_ne E hE_row (by rw [hκ0]; exact zero_lt_one)
  rw [hκ0] at hA2
  have hagg := weightedAgg_propertyOne_two (d := 1) (⊤ : SimpleGraph (Fin 5)) H E
    (fun i j _ ↦ ⟨by simp [E, avgMat_apply, hH_card], by norm_num [E, avgMat_apply, hH_card]⟩)
    (fun i j hj ↦ absurd ((mem_benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H i j).mpr
      ((eq_or_ne j i).elim .inr fun hne ↦ .inl (Subtype.coe_ne_coe.mpr hne.symm))) hj)
    (fun i ↦ (Matrix.mem_rowStochastic_iff_sum.mp hE_row).2 i)
  have hA1 := assumptionOne_closedBall_quad1 (V := Fin 5) H (ψTilde := 1 / 5) (ψ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [hH_card])
  let Ω : Fin 5 → Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Metric.closedBall 0 1
  let C : Fin 5 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ _ P ↦ P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2
  let D : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let agg : ↥H → EuclideanSpace ℝ (Fin 1) → (Fin 5 → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) :=
    fun i selfVal msg ↦ ∑ j : ↥H, E i j • (if j = i then selfVal else msg j.1)
  let byzMsg : ℕ → ↥H → Fin 5 → EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ vec1 100
  let Pstar : ℕ → ↥H → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hPstar : ∀ t : ℕ, 1 ≤ t → IsInstOptimal H Ω C (Gbenign H D) t (Pstar t) := by
    intro t _
    refine ⟨fun _ ↦ Metric.mem_closedBall_self zero_le_one, by simp [Gbenign_def, Pstar, D],
      fun Q _ hQ_sum ↦ ?_⟩
    have hsum0 : ∑ i : ↥H, Q i = 0 := by
      simp only [Gbenign_def, D, sub_zero, ← Finset.smul_sum] at hQ_sum
      exact (smul_eq_zero_iff_right (by norm_num [hH_card] : ((H.card : ℝ)⁻¹) ≠ 0)).mp hQ_sum
    have hcoord0 : ∑ i : ↥H, (Q i).ofLp 0 = 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hsum0
    simp only [Pstar, C, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Finset.sum_add_distrib, hcoord0, zero_add]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
  have hVar : ∃ C_v ≥ 0, ∀ T : ℕ, 1 ≤ T → ∑ t ∈ Finset.Icc 1 T, ∑ i : ↥H,
      ‖Pstar t i - Pstar (t - 1) i‖ ≤ C_v * (T : ℝ) ^ (0 : ℝ) :=
    ⟨0, le_rfl, fun _ _ ↦ by simp [Pstar]⟩
  exact ⟨Fin 5, inferInstance, inferInstance, ⊤, inferInstance, H, Ω, C, D, avgMat (Fin 5), E,
    agg, byzMsg, 3 / 2, 2, 2, 1 / 5, 1 / 4, 0, 0, 0, 0, 1 / 4, Pstar,
    by norm_num [hH_card], by norm_num, hagg.1, hagg.2, hA1, hA2, rfl, by norm_num, le_rfl,
    zero_lt_one, by norm_num [hH_card], hPstar, fun _ ↦ Metric.mem_closedBall_self zero_le_one,
    theorem_two hagg.1 hagg.2 hA1 hA2 rfl (by norm_num) le_rfl
      (by norm_num [hH_card]) hPstar (fun _ ↦ Metric.mem_closedBall_self zero_le_one) hVar⟩

private lemma κ_benignAdjMatrix_fin5_lt_one :
    let H : Finset (Fin 5) := {0, 1, 2, 3}
    l2OpNorm (benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H (avgMat (Fin 5)) -
      avgMat ↥H * benignAdjMatrix ⊤ H (avgMat (Fin 5))) ^ 2 < 1 := by
  intro H
  have hH_card : H.card = 4 := by decide
  have hE_ds := avgMat_doublyStochastic 5
  have hE_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hE_ds).1
  have hpos : ∀ u v : Fin 5, 0 < avgMat (Fin 5) u v ↔ (⊤ : SimpleGraph (Fin 5)).Adj u v ∨ u = v :=
    fun u v ↦ ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl, fun _ ↦ by simp [avgMat_apply]⟩
  have h1 := pow_le_pow_left₀ (l2OpNorm_nonneg _)
    (l2OpNorm_le_frobNorm (benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H (avgMat (Fin 5)) -
      avgMat ↥H * benignAdjMatrix ⊤ H (avgMat (Fin 5)))) 2
  refine h1.trans_lt ?_
  rw [frobNorm_sq_eq_sum]
  have hcol : benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H (avgMat (Fin 5)) ∈
      Matrix.colStochastic ℝ ↥H := by
    rw [Matrix.mem_colStochastic_iff_sum]
    refine ⟨fun i j ↦ (benignAdjMatrix_pos_of_mem ⊤ H hE_row hpos
      ((mem_benignClosedNbrs ⊤ H i j).mpr ((eq_or_ne j i).elim .inr fun hne ↦
        .inl (Subtype.coe_ne_coe.mpr hne.symm)))).1.le, fun j ↦ ?_⟩
    have hsym : ∀ a c : ↥H, benignAdjMatrix ⊤ H (avgMat (Fin 5)) a c =
        benignAdjMatrix ⊤ H (avgMat (Fin 5)) c a := fun a c ↦ by
      rcases eq_or_ne a c with rfl | hac
      · rfl
      · simp only [benignAdjMatrix_offDiag _ _ _ hac, benignAdjMatrix_offDiag _ _ _ hac.symm,
          avgMat_apply]
        have h1 : (⊤ : SimpleGraph (Fin 5)).Adj a.1 c.1 ↔
            (⊤ : SimpleGraph (Fin 5)).Adj c.1 a.1 := (⊤ : SimpleGraph (Fin 5)).adj_comm a.1 c.1
        simp [h1]
    simpa [hsym] using benignAdjMatrix_row_sum ⊤ H hE_row hpos j
  rw [avgMat_mul_of_colStochastic hcol]
  have hle_pt : ∀ i j : ↥H,
      (benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H (avgMat (Fin 5)) i j -
        avgMat ↥H i j) ^ 2 ≤ 9 / 400 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      rw [benignAdjMatrix_diag, avgMat_apply, avgMat_apply, Fintype.card_coe, hH_card,
        Fintype.card_fin]
      have hcnt : (((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1).filter (· ∉ H)).card = 1 := by
        have hi := i.2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with h | h | h | h <;> rw [h] <;> decide
      simp only [avgMat_apply, Fintype.card_fin, Finset.sum_const, hcnt, nsmul_eq_mul]
      norm_num
    · have hadj : (⊤ : SimpleGraph (Fin 5)).Adj i.1 j.1 := Subtype.coe_ne_coe.mpr hij
      rw [benignAdjMatrix_offDiag ⊤ H (avgMat (Fin 5)) hij]
      simp only [hadj, ↓reduceIte, avgMat_apply, Fintype.card_coe, hH_card, Fintype.card_fin]
      norm_num
  have hsum_bd : ∑ i : ↥H, ∑ j : ↥H,
      (benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H (avgMat (Fin 5)) i j -
        avgMat ↥H i j) ^ 2 ≤ ∑ _i : ↥H, ∑ _j : ↥H, (9 / 400 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle_pt i j
  refine hsum_bd.trans_lt ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hH_card, nsmul_eq_mul]
  norm_num

/-- Joint intended-domain non-vacuity of `CTM` and `IOS(ARC)` `PropertyOne` and `PropertyTwo`:
on `K₅` with `H = {0, 1, 2, 3}` (`B = {4}` nonempty, `bᵢ = 1`, `2 bᵢ < |Nᵢ| = 4`, `Wᵢ = 1/5 < 1/3`),
`AssumptionOne`, `AssumptionTwo`, `PropertyOne`, and `PropertyTwo` hold simultaneously for both
`ctmAggregate` (`d = 1`) and `iosArcAggregate` (`d = 2`). -/
theorem ctm_iosArc_propertyOneTwo_nonvacuous :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (H : Finset (Fin 5))
      (Ω : Fin 5 → Set (EuclideanSpace ℝ (Fin 1)))
      (C : Fin 5 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (D : ℕ → EuclideanSpace ℝ (Fin 1))
      (Etilde : Matrix (Fin 5) (Fin 5) ℝ) (b : ↥H → ℕ)
      (F R φ ψTilde ψ κtilde κ_ctm κ_ios : ℝ),
      H.card < Fintype.card (Fin 5) ∧
      (∀ i : ↥H, 0 < b i ∧ 2 * b i < (G.neighborFinset i.1).card) ∧
      AssumptionOne Ω C D H F R φ ψTilde ψ ∧
      AssumptionTwo G H Etilde (ctmUniformMatrix G H) κtilde κ_ctm ∧
      AssumptionTwo G H Etilde (benignAdjMatrix G H Etilde) κtilde κ_ios ∧
      PropertyOne (d := 1) G H (ctmAggregate G H b)
        (ctmContractionConst G H b) (ctmUniformMatrix G H) ∧
      PropertyTwo (d := 1) G H (ctmAggregate G H b) ∧
      PropertyOne (d := 2) G H (iosArcAggregate G H Etilde b)
        (iosArcContractionConst G H Etilde b) (benignAdjMatrix G H Etilde) ∧
      PropertyTwo (d := 2) G H (iosArcAggregate G H Etilde b) := by
  let H : Finset (Fin 5) := {0, 1, 2, 3}
  have hH_ne : H.Nonempty := ⟨0, by simp [H]⟩
  have hH_card : H.card = 4 := by decide
  let b : ↥H → ℕ := fun _ ↦ 1
  have hb_eq : ∀ i : ↥H, b i = (((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1).filter
      (· ∉ H)).card := fun i ↦ by
    have hi := i.2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h | h <;> rw [h] <;> decide
  have hb_half : ∀ i : ↥H, 2 * b i ≤ ((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1).card :=
    fun i ↦ by
      have hi := i.2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h | h <;> rw [h] <;> decide
  have hb_strict : ∀ i : ↥H, b i = 0 ∨
      2 * b i < ((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1).card := fun i ↦ .inr (by
    have hi := i.2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h | h <;> rw [h] <;> decide)
  have hW : ∀ i : ↥H, iosMaxByzWeight (⊤ : SimpleGraph (Fin 5)) (avgMat (Fin 5)) b i < 1 / 3 := by
    intro i
    rw [iosMaxByzWeight_def]
    refine (fold_max_zero_le _ _ (by norm_num : (0 : ℝ) ≤ 1 / 5) fun S hS ↦ ?_).trans_lt
      (by norm_num)
    rw [Finset.mem_powersetCard] at hS
    simp only [avgMat_apply, Fintype.card_fin, Finset.sum_const, nsmul_eq_mul, hS.2, b]
    norm_num
  have hP1_ctm : PropertyOne (d := 1) (⊤ : SimpleGraph (Fin 5)) H (ctmAggregate ⊤ H b)
      (ctmContractionConst ⊤ H b) (ctmUniformMatrix ⊤ H) :=
    lemma_ctm_propertyOne ⊤ H b hb_eq hb_half
  have hP2_ctm : PropertyTwo (d := 1) (⊤ : SimpleGraph (Fin 5)) H (ctmAggregate ⊤ H b) :=
    lemma_eleven ⊤ H b (fun i ↦ (hb_eq i).symm.le) hb_half
  have hE_ds := avgMat_doublyStochastic 5
  have hE_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hE_ds).1
  have hpos : ∀ u v : Fin 5, 0 < avgMat (Fin 5) u v ↔ (⊤ : SimpleGraph (Fin 5)).Adj u v ∨ u = v :=
    fun u v ↦ ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl, fun _ ↦ by simp [avgMat_apply]⟩
  have hP1_ios : PropertyOne (d := 2) (⊤ : SimpleGraph (Fin 5)) H
      (iosArcAggregate ⊤ H (avgMat (Fin 5)) b) (iosArcContractionConst ⊤ H (avgMat (Fin 5)) b)
      (benignAdjMatrix ⊤ H (avgMat (Fin 5))) :=
    lemma_iosArc_propertyOne ⊤ H (avgMat (Fin 5)) b hE_row hpos (fun i ↦ (hb_eq i).symm.le)
      (fun i ↦ (hb_half i).trans' (by omega)) hb_strict hW
  have hP2_ios : PropertyTwo (d := 2) (⊤ : SimpleGraph (Fin 5)) H
      (iosArcAggregate ⊤ H (avgMat (Fin 5)) b) :=
    lemma_thirteen ⊤ H (avgMat (Fin 5)) b
      (Matrix.mem_rowStochastic_iff_sum.mp hE_row).1 (fun i ↦ (hb_eq i).symm.le)
  have hκ_ctm : l2OpNorm (ctmUniformMatrix (⊤ : SimpleGraph (Fin 5)) H -
      avgMat ↥H * ctmUniformMatrix ⊤ H) ^ 2 < 1 := by
    have hzero : ctmUniformMatrix (⊤ : SimpleGraph (Fin 5)) H = avgMat ↥H := by
      ext i j
      have hj : j ∈ benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H i :=
        (mem_benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H i j).mpr
          ((eq_or_ne j i).elim .inr fun hne ↦ .inl (Subtype.coe_ne_coe.mpr hne.symm))
      rw [ctmUniformMatrix_apply_of_mem ⊤ H hj, avgMat_apply]
      have hcard : (benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H i).card = 4 := by
        have huniv : benignClosedNbrs (⊤ : SimpleGraph (Fin 5)) H i = Finset.univ := by
          ext k; simp only [mem_benignClosedNbrs, Finset.mem_univ, iff_true]
          exact (eq_or_ne k i).elim .inr fun hne ↦ .inl (Subtype.coe_ne_coe.mpr hne.symm)
        rw [huniv, Finset.card_univ, Fintype.card_coe, hH_card]
      rw [hcard, Fintype.card_coe, hH_card]
    have : Nonempty ↥H := ⟨⟨0, by simp [H]⟩⟩
    rw [hzero, avgMat_mul_self, sub_self, l2OpNorm_def]
    open scoped Matrix.Norms.L2Operator in simp
  have hA1 := assumptionOne_closedBall_quad1 (V := Fin 5) H (ψTilde := 1 / 5) (ψ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [hH_card])
  have hA2_ctm := assumptionTwo_top_avgMat H hH_ne (ctmUniformMatrix ⊤ H)
    hP1_ctm.rowStochastic hκ_ctm
  have hA2_ios := assumptionTwo_top_avgMat H hH_ne (benignAdjMatrix ⊤ H (avgMat (Fin 5)))
    hP1_ios.rowStochastic κ_benignAdjMatrix_fin5_lt_one
  exact ⟨⊤, inferInstance, H, fun _ ↦ Metric.closedBall 0 1,
    fun _ _ P ↦ P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2, fun _ ↦ 0, avgMat (Fin 5), b,
    3 / 2, 2, 2, 1 / 5, 1 / 4, 0, _, _,
    by norm_num [hH_card], fun i ↦ ⟨by simp [b], (hb_strict i).resolve_left (by simp [b])⟩,
    hA1, hA2_ctm, hA2_ios, hP1_ctm, hP2_ctm, hP1_ios, hP2_ios⟩

/-- Joint intended-domain non-vacuity of `SCC(ARC)` (`lemma_sccArc_repaired` and `lemma_twelve`):
on `K₅` with `H = {0, 1, 2, 3}` (`B = {4}` nonempty, `bᵢ = 1`, `2 bᵢ < |Nᵢ| = 4`), `AssumptionOne`
and `AssumptionTwo` hold simultaneously with `PropertyTwo` (for any nonnegative `τ`) and all five
repaired `PropertyOne` contraction conditions at the ideal `SCC(ARC)` threshold in dimension `2`. -/
theorem sccArc_propertyOneTwo_nonvacuous :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj) (H : Finset (Fin 5))
      (Ω : Fin 5 → Set (EuclideanSpace ℝ (Fin 1)))
      (C : Fin 5 → ℕ → EuclideanSpace ℝ (Fin 1) → ℝ) (D : ℕ → EuclideanSpace ℝ (Fin 1))
      (Etilde : Matrix (Fin 5) (Fin 5) ℝ) (b : ↥H → ℕ)
      (F R φ ψTilde ψ κtilde κ_scc : ℝ),
      H.card < Fintype.card (Fin 5) ∧
      (∀ i : ↥H, 0 < b i ∧ 2 * b i < (G.neighborFinset i.1).card) ∧
      AssumptionOne Ω C D H F R φ ψTilde ψ ∧
      AssumptionTwo G H Etilde (benignAdjMatrix G H Etilde) κtilde κ_scc ∧
      (∀ (τ : ↥H → ℝ), (∀ i : ↥H, 0 ≤ τ i) →
        PropertyTwo (d := 2) G H (sccArcAggregate G H Etilde τ b)) ∧
      (∀ (i : ↥H) (lam : ↥H → EuclideanSpace ℝ (Fin 2)) (msg : Fin 5 → EuclideanSpace ℝ (Fin 2)),
        (∀ j : ↥H, msg j.1 = lam j) →
        let y : ↥H → EuclideanSpace ℝ (Fin 2) :=
          fun j ↦ if j = i then lam i else arcClip (G.neighborFinset i.1) (b i) msg j.1
        let τ : ↥H → ℝ := fun k ↦ sccIdealThreshold G H Etilde k y
        let E := benignAdjMatrix G H Etilde
        let ρ := sccArcContractionConst G H Etilde b
        (∀ k : ↥H, 0 ≤ τ k) ∧
        0 ≤ ρ ∧
        (∀ u v : ↥H, v ∈ benignClosedNbrs G H u → 0 < E u v ∧ E u v ≤ 1) ∧
        (∀ u v : ↥H, v ∉ benignClosedNbrs G H u → E u v = 0) ∧
        (∀ u : ↥H, ∑ v : ↥H, E u v = 1) ∧
        ‖sccArcAggregate G H Etilde τ b i (lam i) msg - ∑ j : ↥H, E i j • lam j‖ ^ 2 ≤
          ρ * ∑ j : ↥H, E i j * ‖lam j - ∑ k : ↥H, E i k • lam k‖ ^ 2) := by
  let H : Finset (Fin 5) := {0, 1, 2, 3}
  have hH_ne : H.Nonempty := ⟨0, by simp [H]⟩
  have hH_card : H.card = 4 := by decide
  let b : ↥H → ℕ := fun _ ↦ 1
  have hb_eq : ∀ i : ↥H, b i = (((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1).filter
      (· ∉ H)).card := fun i ↦ by
    have hi := i.2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h | h <;> rw [h] <;> decide
  have hB_ne : ∀ i : ↥H, (((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1).filter
      (· ∉ H)).Nonempty := fun i ↦ Finset.card_pos.mp (by rw [← hb_eq i]; simp [b])
  have hb_half : ∀ i : ↥H, 2 * b i < ((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1).card :=
    fun i ↦ by
      have hi := i.2; simp only [H, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h | h | h <;> rw [h] <;> decide
  have hE_ds := avgMat_doublyStochastic 5
  have hE_row := (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hE_ds).1
  have hpos : ∀ u v : Fin 5, 0 < avgMat (Fin 5) u v ↔ (⊤ : SimpleGraph (Fin 5)).Adj u v ∨ u = v :=
    fun u v ↦ ⟨fun _ ↦ (eq_or_ne u v).elim .inr .inl, fun _ ↦ by simp [avgMat_apply]⟩
  have hE_benign_row : benignAdjMatrix (⊤ : SimpleGraph (Fin 5)) H (avgMat (Fin 5)) ∈
      Matrix.rowStochastic ℝ ↥H :=
    benignAdjMatrix_rowStochastic ⊤ H hE_row hpos
  have hA1 := assumptionOne_closedBall_quad1 (V := Fin 5) H (ψTilde := 1 / 5) (ψ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [hH_card])
  have hA2_scc := assumptionTwo_top_avgMat H hH_ne (benignAdjMatrix ⊤ H (avgMat (Fin 5)))
    hE_benign_row κ_benignAdjMatrix_fin5_lt_one
  refine ⟨⊤, inferInstance, H, fun _ ↦ Metric.closedBall 0 1,
    fun _ _ P ↦ P.ofLp 0 + (1 / 2 : ℝ) * P.ofLp 0 ^ 2, fun _ ↦ 0, avgMat (Fin 5), b,
    3 / 2, 2, 2, 1 / 5, 1 / 4, 0, _, by norm_num [hH_card],
    fun i ↦ ⟨by simp [b], hb_half i⟩, hA1, hA2_scc,
    fun τ hτ ↦ lemma_twelve ⊤ H (avgMat (Fin 5)) τ b hE_row hτ (fun i ↦ (hb_eq i).symm.le),
    fun i lam msg hmsg ↦ ?_⟩
  let y : ↥H → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ if j = i then lam i else arcClip ((⊤ : SimpleGraph (Fin 5)).neighborFinset i.1)
      (b i) msg j.1
  let τ : ↥H → ℝ := fun k ↦ sccIdealThreshold ⊤ H (avgMat (Fin 5)) k y
  exact ⟨fun k ↦ sccIdealThreshold_nonneg ⊤ H (avgMat (Fin 5)) k y,
    lemma_sccArc_repaired ⊤ H (avgMat (Fin 5)) τ b hE_row hpos hB_ne
      (fun k ↦ (hb_eq k).symm.le) hb_half i lam msg hmsg rfl⟩

end NonVacuity

end Papers.arxiv_2508_08658
