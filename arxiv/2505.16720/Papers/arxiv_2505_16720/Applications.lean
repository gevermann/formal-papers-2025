module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnús M. Halldórsson, Nicolaos Matsakis,
   Pavel Veselý, "Streaming Diameter of High-Dimensional Points", arXiv:2505.16720,
   https://arxiv.org/abs/2505.16720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16720.GuardedBallCover
public import Papers.arxiv_2505_16720.ChanPathak
public import CslibFrontier.Computability.Streaming.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Applications of the Guarded Ball Cover (Section 4 of arXiv:2505.16720)

This module formalizes all four streaming applications from Section 4 of Halldórsson, Matsakis,
and Veselý (`arXiv:2505.16720`), packaged both as direct theorems on `gbcRun` and as one-pass
`Cslib.Streaming.Algorithm` instances:

* **Farthest Neighbor (`FN`)** and **Farthest Pair / Diameter (`FP`)** (**Corollary 6**):
  `gbcFarthestNeighbor`, `gbcFNStreamingAlg`, `GBCFPState`, `gbcFPStreamingAlg`, and
  `guardedBallCover_fn_fp_corollary`, achieving `(√2 + ε)`-FN and `(√2 + ε)`-FP using
  `O((1 / ε ^ 2) * log (1 / ε))` stored points.
* **Minimum Enclosing Ball (`MEB`)** (**Corollary 8**):
  `gbcApproxMEB`, `gbcMEBStreamingAlg`, and `guardedBallCover_meb_corollary`, achieving
  `(1.22 + ε)`-MEB via Theorem 7 (`chan_pathak_meb_union_radius_le`) using
  `O((1 / ε ^ 2) * log (1 / ε))` stored points.
* **Coreset for Minimum Enclosing Ball (`coreset`)** (**Corollary 9 / `cor:new4`**):
  `gbcCoresetStreamingAlg` and `guardedBallCover_coreset_corollary`, proving that the stored
  guard set `Q` is a `(√2 + ε)`-coreset for `MEB(S)` using `O((1 / ε ^ 2) * log (1 / ε))`
  stored points.
-/

public section

namespace Papers.arxiv_2505_16720

open scoped BigOperators

/-! ### 1. Shared Geometric and Trace Helpers -/

/-- Every point stored in `st.coreset` belongs to the set `seen` of stream points processed so
far. -/
theorem GBCTrace.coreset_subset_seen {E : Type*} [PseudoMetricSpace E]
    {ε : ℝ} {p₁ : E} {seen : Set E} {st : GBCState E}
    (tr : GBCTrace ε p₁ seen st) :
    (st.coreset : Set E) ⊆ seen := by
  intro x hx
  have hx' : x ∈ st.coreset := Finset.mem_coe.mp hx
  rw [GBCState.mem_coreset_iff, tr.first_eq] at hx'
  rcases hx' with rfl | ⟨B, hB, rfl⟩
  · exact tr.first_mem_seen
  · rw [← tr.balls_eq, List.mem_map] at hB
    rcases hB with ⟨rec, hrec, rfl⟩
    have hrec_meb := tr.rec_meb rec (tr.mem_history_of_mem_surviving hrec)
    exact hrec_meb.2.2.2.2 (Finset.mem_coe.mpr hrec_meb.2.2.2.1)

/-- Elementary inequality `a + (1 + δ) * r ≤ (√2 + δ) * d` whenever `a^2 + r^2 ≤ d^2` and
`0 ≤ a, r, d, δ`. -/
private theorem add_one_add_mul_le_sqrt_two_add {a r d δ : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hsq : a ^ 2 + r ^ 2 ≤ d ^ 2) :
    a + (1 + δ) * r ≤ (Real.sqrt 2 + δ) * d := by
  have hr_le_d : r ≤ d := by nlinarith [sq_nonneg a]
  have hsum_sq : (a + r) ^ 2 ≤ (Real.sqrt 2 * d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith [sq_nonneg (a - r)]
  have hsum_le : a + r ≤ Real.sqrt 2 * d := by
    have h1 : 0 ≤ a + r := by linarith
    have h2 : 0 ≤ Real.sqrt 2 * d := by positivity
    nlinarith
  nlinarith

/-- Elementary algebraic absorption: for `δ ∈ (0, 1]`,
`(√2 + δ) * (1 + δ ^ 2 / 39) ≤ √2 + 2 * δ`. -/
private theorem sqrt_two_add_mul_one_add_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (Real.sqrt 2 + δ) * (1 + δ ^ 2 / 39) ≤ Real.sqrt 2 + 2 * δ := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hδ3 : δ ^ 3 ≤ δ := by nlinarith [sq_nonneg δ]
  nlinarith

/-- If `x` is any point in `E` and `R` bounds `dist x q` for every `q ∈ st.coreset`, then the
largest historical radius `r_m` satisfies `39 / 40 * r_m ≤ R` (for `δ ∈ (0, 1]`). -/
private theorem head_radius_le_of_coreset_dist_le {E : Type*} [PseudoMetricSpace E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {p₁ : E} {seen : Set E} {st : GBCState E}
    (tr : GBCTrace δ p₁ seen st) {x : E} {R : ℝ}
    (hR : ∀ q ∈ st.coreset, dist x q ≤ R) :
    39 / 40 * (tr.history.head tr.history_ne).ball.radius ≤ R := by
  let hd := tr.history.head tr.history_ne
  have hhd_mem : hd ∈ tr.history := List.head_mem tr.history_ne
  have hhd_meb := (tr.rec_meb hd hhd_mem).2.1
  have hsub : (hd.source : Set E) ⊆ Metric.closedBall x (R + δ ^ 2 * hd.ball.radius / 40) := by
    intro y hy
    have hy' : y ∈ hd.source := Finset.mem_coe.mp hy
    rw [Metric.mem_closedBall, dist_comm]
    rcases tr.source_approx_coreset hd hhd_mem y hy' with hyQ | hyp₁
    · have hyR : dist x y ≤ R := hR y hyQ
      have hnn : 0 ≤ δ ^ 2 * hd.ball.radius / 40 := by
        have := hhd_meb.radius_nonneg
        positivity
      linarith
    · have hp₁Q : p₁ ∈ st.coreset := tr.first_eq ▸ st.firstPoint_mem_coreset
      have hp₁R : dist x p₁ ≤ R := hR p₁ hp₁Q
      have htri : dist x y ≤ dist x p₁ + dist p₁ y := dist_triangle x p₁ y
      rw [dist_comm p₁ y] at htri
      linarith
  have hr_le : hd.ball.radius ≤ R + δ ^ 2 * hd.ball.radius / 40 := hhd_meb.le_radius hsub
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hr_nn : 0 ≤ hd.ball.radius := hhd_meb.radius_nonneg
  nlinarith

/-- Core distance-approximation lemma shared by Farthest Neighbor and Coreset for MEB:
if `∀ q ∈ st.coreset, dist x q ≤ R` (with `0 ≤ R`), then every `p ∈ seen` satisfies
`dist x p ≤ (√2 + 2 * δ) * R`. -/
private theorem dist_le_sqrt_two_add_two_mul_of_coreset_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {p₁ : E} {seen : Set E} {st : GBCState E}
    (tr : GBCTrace δ p₁ seen st) {x : E} {R : ℝ} (hR_nn : 0 ≤ R)
    (hR : ∀ q ∈ st.coreset, dist x q ≤ R) :
    ∀ p ∈ seen, dist x p ≤ (Real.sqrt 2 + 2 * δ) * R := by
  intro p hp
  obtain ⟨B, hB, hpB⟩ := mem_expandedUnion_iff.mp (tr.covers hp)
  rw [← tr.balls_eq, List.mem_map] at hB
  rcases hB with ⟨rec, hrec_surv, rfl⟩
  have hrec_hist : rec ∈ tr.history := tr.mem_history_of_mem_surviving hrec_surv
  have hrec_meb := tr.rec_meb rec hrec_hist
  obtain ⟨z, hz_mem, _, hpyth⟩ :=
    exists_boundary_dist_sq_ge_of_isMinEnclosingBall
      (Finset.coe_nonempty.mpr hrec_meb.1) rec.source.finite_toSet.isCompact hrec_meb.2.1 x
  have hxp_le_z : dist x p ≤ (Real.sqrt 2 + δ) * dist x z := by
    have htri : dist x p ≤ dist x rec.ball.center + (1 + δ) * rec.ball.radius := by
      have h1 : dist x p ≤ dist x rec.ball.center + dist rec.ball.center p := dist_triangle _ _ _
      have h2 : dist p rec.ball.center ≤ (1 + δ) * rec.ball.radius := Metric.mem_closedBall.mp hpB
      rw [dist_comm rec.ball.center p] at h1
      linarith
    have h2 := add_one_add_mul_le_sqrt_two_add
      (dist_nonneg (x := x) (y := rec.ball.center)) hrec_meb.2.1.radius_nonneg
      (dist_nonneg (x := x) (y := z)) hδ0.le hpyth
    exact htri.trans h2
  have hrm := head_radius_le_of_coreset_dist_le hδ0 hδ1 tr hR
  have hz_bound : dist x z ≤ (1 + δ ^ 2 / 39) * R := by
    rcases tr.source_approx_coreset rec hrec_hist z (Finset.mem_coe.mp hz_mem) with hzQ | hzp₁
    · have hzR : dist x z ≤ R := hR z hzQ
      have hnn : 0 ≤ δ ^ 2 / 39 * R := by positivity
      linarith
    · have hp₁Q : p₁ ∈ st.coreset := tr.first_eq ▸ st.firstPoint_mem_coreset
      have hp₁R : dist x p₁ ≤ R := hR p₁ hp₁Q
      have htri : dist x z ≤ dist x p₁ + dist p₁ z := dist_triangle x p₁ z
      rw [dist_comm p₁ z] at htri
      have hclose : δ ^ 2 * (tr.history.head tr.history_ne).ball.radius / 40 ≤ δ ^ 2 / 39 * R := by
        nlinarith [sq_nonneg δ]
      linarith
  have hcomb : dist x p ≤ (Real.sqrt 2 + δ) * (1 + δ ^ 2 / 39) * R := by
    have hfac_nn : 0 ≤ Real.sqrt 2 + δ := by positivity
    calc dist x p ≤ (Real.sqrt 2 + δ) * dist x z := hxp_le_z
      _ ≤ (Real.sqrt 2 + δ) * ((1 + δ ^ 2 / 39) * R) :=
          mul_le_mul_of_nonneg_left hz_bound hfac_nn
      _ = (Real.sqrt 2 + δ) * (1 + δ ^ 2 / 39) * R := by ring
  have habs := sqrt_two_add_mul_one_add_le hδ0.le hδ1
  exact hcomb.trans (mul_le_mul_of_nonneg_right habs hR_nn)

/-- Inclusion of closed balls in a real inner product space implies `dist c₁ c₂ + r₁ ≤ r₂`
whenever `E` is nontrivial and `0 ≤ r₁`. -/
private theorem dist_add_le_of_closedBall_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hsub : Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂) :
    dist c₁ c₂ + r₁ ≤ r₂ := by
  by_cases hceq : c₁ = c₂
  · subst hceq
    rw [dist_self, zero_add]
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let y : E := c₁ + (r₁ / ‖w‖) • w
    have hy1 : y ∈ Metric.closedBall c₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr₁ (norm_nonneg w)), div_mul_cancel₀ _ hwn, le_rfl]
    have hy2 : dist y c₁ ≤ r₂ := Metric.mem_closedBall.mp (hsub hy1)
    rw [dist_eq_norm] at hy2
    simp only [y, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr₁ (norm_nonneg w)), div_mul_cancel₀ _ hwn] at hy2
    exact hy2
  · let v : E := c₁ - c₂
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hceq
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let y : E := c₁ + (r₁ / ‖v‖) • v
    have hy1 : y ∈ Metric.closedBall c₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [y, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hvn.le),
        div_mul_cancel₀ _ hvn.ne', le_rfl]
    have hy2 : dist y c₂ ≤ r₂ := Metric.mem_closedBall.mp (hsub hy1)
    have hydist : dist y c₂ = dist c₁ c₂ + r₁ := by
      rw [dist_eq_norm, dist_eq_norm]
      have hrew : y - c₂ = (1 + r₁ / ‖v‖) • v := by
        simp only [y, v, add_smul, one_smul]
        abel
      rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + r₁ / ‖v‖)]
      have : (1 + r₁ / ‖v‖) * ‖v‖ = ‖v‖ + r₁ := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hvn.ne']
      simpa [v] using this
    linarith

/-! ### 2. Farthest Neighbor Queries and Diameter / Farthest Pair (Corollary 6) -/

/-- A point in a nonempty finite set `Q` maximizing `dist x q` over `q ∈ Q`. -/
noncomputable def farthestInFinset {E : Type*} [PseudoMetricSpace E]
    (Q : Finset E) (hQ : Q.Nonempty) (x : E) : E :=
  Classical.choose (Finset.exists_max_image Q (fun q ↦ dist x q) hQ)

/-- `farthestInFinset Q hQ x` belongs to `Q`. -/
theorem farthestInFinset_mem {E : Type*} [PseudoMetricSpace E]
    (Q : Finset E) (hQ : Q.Nonempty) (x : E) :
    farthestInFinset Q hQ x ∈ Q :=
  (Classical.choose_spec (Finset.exists_max_image Q (fun q ↦ dist x q) hQ)).1

/-- Every `q ∈ Q` satisfies `dist x q ≤ dist x (farthestInFinset Q hQ x)`. -/
theorem dist_le_farthestInFinset {E : Type*} [PseudoMetricSpace E]
    (Q : Finset E) (hQ : Q.Nonempty) (x : E) :
    ∀ q ∈ Q, dist x q ≤ dist x (farthestInFinset Q hQ x) :=
  (Classical.choose_spec (Finset.exists_max_image Q (fun q ↦ dist x q) hQ)).2

/-- Farthest-neighbor query on a `GBCState`: returns `argmax_{q ∈ Q} dist x q`. -/
noncomputable def gbcFarthestNeighbor {E : Type*} [PseudoMetricSpace E]
    (st : GBCState E) (x : E) : E :=
  farthestInFinset st.coreset st.coreset_nonempty x

/-- `gbcFarthestNeighbor st x` always belongs to `st.coreset`. -/
theorem gbcFarthestNeighbor_mem_coreset {E : Type*} [PseudoMetricSpace E]
    (st : GBCState E) (x : E) :
    gbcFarthestNeighbor st x ∈ st.coreset :=
  farthestInFinset_mem st.coreset st.coreset_nonempty x

/-- Unscaled FN guarantee: running GBC with parameter `δ ∈ (0, 1]` yields a `(√2 + 2 * δ)`-FN
for every query point `x ∈ E`. -/
theorem gbc_farthestNeighbor_approx_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p₁ : E) (rest : List E) (x : E) :
    IsApproxFN (Real.sqrt 2 + 2 * δ) {p | p ∈ p₁ :: rest} x
      (gbcFarthestNeighbor (gbcRun δ p₁ rest) x) := by
  let tr := gbcRunTrace hδ0 hδ1 p₁ rest
  let st := gbcRun δ p₁ rest
  rw [isApproxFN_iff]
  refine ⟨tr.coreset_subset_seen (Finset.mem_coe.mpr (gbcFarthestNeighbor_mem_coreset st x)), ?_⟩
  exact dist_le_sqrt_two_add_two_mul_of_coreset_bound hδ0 hδ1 tr dist_nonneg
    (dist_le_farthestInFinset st.coreset st.coreset_nonempty x)

/-- One-pass streaming algorithm (`Cslib.Streaming.Algorithm`) answering `(√2 + ε)`-FN queries
using the Guarded Ball Cover with internal parameter `ε / 2`. -/
@[expose] noncomputable def gbcFNStreamingAlg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) : Cslib.Streaming.Algorithm (Option (GBCState E)) E (E → E) where
  init := none
  update := gbcStepOpt (ε / 2)
  output ost x :=
    match ost with
    | none => x
    | some st => gbcFarthestNeighbor st x

/-- Initial state of `gbcFNStreamingAlg ε` is `none`. -/
theorem gbcFNStreamingAlg_init {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] (ε : ℝ) :
    (gbcFNStreamingAlg (E := E) ε).init = none :=
  rfl

/-- Updating `gbcFNStreamingAlg ε` from `none` initializes the Guarded Ball Cover with `p`. -/
theorem gbcFNStreamingAlg_update_none {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] (ε : ℝ) (p : E) :
    (gbcFNStreamingAlg (E := E) ε).update none p = some (gbcInit p) :=
  rfl

/-- Updating `gbcFNStreamingAlg ε` from `some st` applies `gbcStep (ε / 2)`. -/
theorem gbcFNStreamingAlg_update_some {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (st : GBCState E) (p : E) :
    (gbcFNStreamingAlg (E := E) ε).update (some st) p = some (gbcStep (ε / 2) st p) :=
  rfl

/-- State of `gbcFNStreamingAlg ε` on the empty stream is `none`. -/
theorem gbcFNStreamingAlg_state_nil {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] (ε : ℝ) :
    (gbcFNStreamingAlg (E := E) ε).state [] = none :=
  rfl

/-- State of `gbcFNStreamingAlg ε` on `p₁ :: rest` is `some (gbcRun (ε / 2) p₁ rest)`. -/
theorem gbcFNStreamingAlg_state_cons {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (p₁ : E) (rest : List E) :
    (gbcFNStreamingAlg ε).state (p₁ :: rest) = some (gbcRun (ε / 2) p₁ rest) :=
  foldl_gbcStepOpt_cons (ε / 2) p₁ rest

/-- Output of `gbcFNStreamingAlg ε` on `some st` is `gbcFarthestNeighbor st`. -/
theorem gbcFNStreamingAlg_output_some {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (st : GBCState E) (x : E) :
    (gbcFNStreamingAlg ε).output (some st) x = gbcFarthestNeighbor st x :=
  rfl

/-- Running `gbcFNStreamingAlg ε` on any nonempty stream `p₁ :: rest` answers `(√2 + ε)`-FN for
every query point `x ∈ E`. -/
theorem gbcFNStreamingAlg_approx {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p₁ : E) (rest : List E) (x : E) :
    IsApproxFN (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest} x
      ((gbcFNStreamingAlg ε).run (p₁ :: rest) x) := by
  have hst : (gbcFNStreamingAlg ε).state (p₁ :: rest) = some (gbcRun (ε / 2) p₁ rest) :=
    foldl_gbcStepOpt_cons (ε / 2) p₁ rest
  change IsApproxFN (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest} x
    ((gbcFNStreamingAlg ε).output ((gbcFNStreamingAlg ε).state (p₁ :: rest)) x)
  rw [hst]
  have h := gbc_farthestNeighbor_approx_two (δ := ε / 2) (by linarith) (by linarith) p₁ rest x
  have hmul : Real.sqrt 2 + 2 * (ε / 2) = Real.sqrt 2 + ε := by ring
  simpa only [gbcFNStreamingAlg, hmul] using h

/-- Streaming state for Diameter / Farthest Pair: the Guarded Ball Cover state together with the
best pair `(a, b)` of stream points seen so far. -/
@[ext]
structure GBCFPState (E : Type*) where
  /-- The underlying Guarded Ball Cover state. -/
  gbc : GBCState E
  /-- The farthest pair observed during the stream. -/
  bestPair : E × E

/-- The set of input points stored in a `GBCFPState`: the coreset `Q` plus the endpoints of
`bestPair`. -/
noncomputable def GBCFPState.storedPoints {E : Type*} (st : GBCFPState E) : Finset E := by
  classical
  exact insert st.bestPair.1 (insert st.bestPair.2 st.gbc.coreset)

/-- Membership characterization for `GBCFPState.storedPoints`. -/
theorem GBCFPState.mem_storedPoints_iff {E : Type*} {st : GBCFPState E} {x : E} :
    x ∈ st.storedPoints ↔ x = st.bestPair.1 ∨ x = st.bestPair.2 ∨ x ∈ st.gbc.coreset := by
  classical
  simp [GBCFPState.storedPoints]

/-- The number of points stored in a `GBCFPState` is at most `st.gbc.coreset.card + 2`. -/
theorem GBCFPState.storedPoints_card_le {E : Type*} (st : GBCFPState E) :
    st.storedPoints.card ≤ st.gbc.coreset.card + 2 := by
  classical
  have h1 : st.storedPoints.card ≤ (insert st.bestPair.2 st.gbc.coreset).card + 1 :=
    Finset.card_insert_le _ _
  have h2 : (insert st.bestPair.2 st.gbc.coreset).card ≤ st.gbc.coreset.card + 1 :=
    Finset.card_insert_le _ _
  omega

/-- Initial `GBCFPState` after the first point `p₁`. -/
@[expose] def gbcFPInit {E : Type*} (p₁ : E) : GBCFPState E :=
  ⟨gbcInit p₁, (p₁, p₁)⟩

/-- The only point stored in `gbcFPInit p₁` is `p₁`. -/
theorem mem_storedPoints_gbcFPInit {E : Type*} (p₁ : E) :
    ∀ x ∈ (gbcFPInit p₁).storedPoints, x = p₁ := by
  intro x hx
  rw [GBCFPState.mem_storedPoints_iff] at hx
  rcases hx with rfl | rfl | hx
  · rfl
  · rfl
  · exact mem_coreset_gbcInit p₁ x hx

/-- One step of the Guarded Ball Cover diameter / farthest-pair algorithm on arriving point `p`. -/
noncomputable def gbcFPStep {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (δ : ℝ) (st : GBCFPState E) (p : E) : GBCFPState E := by
  classical
  let gbc' := gbcStep δ st.gbc p
  let q' := gbcFarthestNeighbor gbc' p
  let best' := if dist st.bestPair.1 st.bestPair.2 < dist p q' then (p, q') else st.bestPair
  exact ⟨gbc', best'⟩

/-- One step of the farthest-pair algorithm only retains previously stored points or adds `p`. -/
theorem gbcFPStep_storedPoints_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (δ : ℝ) (st : GBCFPState E) (p : E) :
    ∀ x ∈ (gbcFPStep δ st p).storedPoints, x = p ∨ x ∈ st.storedPoints := by
  intro x hx
  rw [GBCFPState.mem_storedPoints_iff] at hx
  have hgbc_sub : ∀ y ∈ (gbcStep δ st.gbc p).coreset, y = p ∨ y ∈ st.gbc.coreset :=
    gbcStep_coreset_subset δ st.gbc p
  have hq_mem : gbcFarthestNeighbor (gbcStep δ st.gbc p) p = p ∨
      gbcFarthestNeighbor (gbcStep δ st.gbc p) p ∈ st.gbc.coreset :=
    hgbc_sub _ (gbcFarthestNeighbor_mem_coreset _ p)
  rcases hx with hx1 | hx2 | hxQ
  · simp only [gbcFPStep] at hx1
    split_ifs at hx1
    · exact Or.inl hx1
    · exact Or.inr (GBCFPState.mem_storedPoints_iff.mpr (Or.inl hx1))
  · simp only [gbcFPStep] at hx2
    split_ifs at hx2
    · rw [hx2]
      rcases hq_mem with hqp | hq
      · exact Or.inl hqp
      · exact Or.inr (GBCFPState.mem_storedPoints_iff.mpr (Or.inr (Or.inr hq)))
    · exact Or.inr (GBCFPState.mem_storedPoints_iff.mpr (Or.inr (Or.inl hx2)))
  · have hmem : x = p ∨ x ∈ st.gbc.coreset := by
      have hxQ' : x ∈ (gbcStep δ st.gbc p).coreset := by simpa [gbcFPStep] using hxQ
      exact hgbc_sub x hxQ'
    rcases hmem with rfl | hx_old
    · exact Or.inl rfl
    · exact Or.inr (GBCFPState.mem_storedPoints_iff.mpr (Or.inr (Or.inr hx_old)))

/-- Running the farthest-pair algorithm on a nonempty stream `p₁ :: rest`. -/
@[expose] noncomputable def gbcFPRun {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (δ : ℝ) (p₁ : E) (rest : List E) : GBCFPState E :=
  rest.foldl (gbcFPStep δ) (gbcFPInit p₁)

/-- Option-wrapped streaming transition for `GBCFPState`. -/
@[expose] noncomputable def gbcFPStepOpt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (δ : ℝ) (ost : Option (GBCFPState E)) (p : E) : Option (GBCFPState E) :=
  match ost with
  | none => some (gbcFPInit p)
  | some st => some (gbcFPStep δ st p)

/-- Running `gbcFPStepOpt` on `p₁ :: rest` produces `some (gbcFPRun δ p₁ rest)`. -/
theorem foldl_gbcFPStepOpt_cons {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (δ : ℝ) (p₁ : E) (rest : List E) :
    (p₁ :: rest).foldl (gbcFPStepOpt δ) none = some (gbcFPRun δ p₁ rest) := by
  have hgen : ∀ (st : GBCFPState E) (xs : List E),
      xs.foldl (gbcFPStepOpt δ) (some st) = some (xs.foldl (gbcFPStep δ) st) := by
    intro st xs
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih => exact ih (gbcFPStep δ st x)
  exact hgen (gbcFPInit p₁) rest

/-- Projection lemma: the `.gbc` field of `gbcFPRun δ p₁ rest` is identically `gbcRun δ p₁ rest`. -/
theorem gbcFPRun_gbc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (δ : ℝ) (p₁ : E) (rest : List E) :
    (gbcFPRun δ p₁ rest).gbc = gbcRun δ p₁ rest := by
  have hgen : ∀ (st : GBCFPState E) (xs : List E),
      (xs.foldl (gbcFPStep δ) st).gbc = xs.foldl (gbcStep δ) st.gbc := by
    intro st xs
    induction xs generalizing st with
    | nil => rfl
    | cons x xs ih => exact ih (gbcFPStep δ st x)
  exact hgen (gbcFPInit p₁) rest

/-- Unscaled FP guarantee: `gbcFPRun δ p₁ rest` maintains a `(√2 + 2 * δ)`-FP of the stream. -/
theorem gbc_farthestPair_approx_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p₁ : E) (rest : List E) :
    IsApproxFP (Real.sqrt 2 + 2 * δ) {p | p ∈ p₁ :: rest} (gbcFPRun δ p₁ rest).bestPair := by
  have hrev : ∀ (xs : List E),
      IsApproxFP (Real.sqrt 2 + 2 * δ) {p | p ∈ p₁ :: xs} (gbcFPRun δ p₁ xs).bestPair := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil =>
      rw [isApproxFP_iff]
      refine ⟨by simp [gbcFPRun, gbcFPInit], by simp [gbcFPRun, gbcFPInit], ?_⟩
      intro u hu v hv
      simp only [Set.mem_ofPred_eq, List.mem_singleton] at hu hv
      subst hu; subst hv
      rw [dist_self]
      have hfac : 0 ≤ Real.sqrt 2 + 2 * δ := by positivity
      exact mul_nonneg hfac dist_nonneg
    | append_singleton xs p ih =>
      have hfold : gbcFPRun δ p₁ (xs ++ [p]) = gbcFPStep δ (gbcFPRun δ p₁ xs) p := by
        simp [gbcFPRun, List.foldl_append]
      rw [hfold]
      let st := gbcFPRun δ p₁ xs
      have hgbc' : gbcStep δ st.gbc p = gbcRun δ p₁ (xs ++ [p]) := by
        rw [gbcFPRun_gbc, gbcRun_append_singleton]
      let q' := gbcFarthestNeighbor (gbcStep δ st.gbc p) p
      have hfn : IsApproxFN (Real.sqrt 2 + 2 * δ) {y | y ∈ p₁ :: (xs ++ [p])} p q' := by
        simpa only [q', hgbc'] using gbc_farthestNeighbor_approx_two hδ0 hδ1 p₁ (xs ++ [p]) p
      have hfn' := (isApproxFN_iff _ _ _ _).mp hfn
      have hih := (isApproxFP_iff _ _ _).mp ih
      have hsub : {y | y ∈ p₁ :: xs} ⊆ {y | y ∈ p₁ :: (xs ++ [p])} := by
        intro y hy
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hy ⊢
        rcases hy with rfl | hxs
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hxs)
      have hmem_pair : (gbcFPStep δ st p).bestPair.1 ∈ {y | y ∈ p₁ :: (xs ++ [p])} ∧
          (gbcFPStep δ st p).bestPair.2 ∈ {y | y ∈ p₁ :: (xs ++ [p])} := by
        simp only [gbcFPStep]
        split_ifs
        · exact ⟨by simp, hfn'.1⟩
        · exact ⟨hsub hih.1, hsub hih.2.1⟩
      have hdist_old : dist st.bestPair.1 st.bestPair.2 ≤
          dist (gbcFPStep δ st p).bestPair.1 (gbcFPStep δ st p).bestPair.2 := by
        simp only [gbcFPStep]
        split_ifs with hlt
        · exact hlt.le
        · exact le_rfl
      have hdist_new : dist p q' ≤
          dist (gbcFPStep δ st p).bestPair.1 (gbcFPStep δ st p).bestPair.2 := by
        simp only [gbcFPStep]
        split_ifs with hlt
        · exact le_rfl
        · exact le_of_not_gt hlt
      rw [isApproxFP_iff]
      refine ⟨hmem_pair.1, hmem_pair.2, ?_⟩
      intro u hu v hv
      have hfac_nn : 0 ≤ Real.sqrt 2 + 2 * δ := by positivity
      have hu_cases : u ∈ {y | y ∈ p₁ :: xs} ∨ u = p := by
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hu ⊢
        tauto
      have hv_cases : v ∈ {y | y ∈ p₁ :: xs} ∨ v = p := by
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.mem_append] at hv ⊢
        tauto
      rcases hu_cases with hu_old | rfl
      · rcases hv_cases with hv_old | rfl
        · exact (hih.2.2 u hu_old v hv_old).trans (mul_le_mul_of_nonneg_left hdist_old hfac_nn)
        · rw [dist_comm]
          exact (hfn'.2 u hu).trans (mul_le_mul_of_nonneg_left hdist_new hfac_nn)
      · exact (hfn'.2 v hv).trans (mul_le_mul_of_nonneg_left hdist_new hfac_nn)
  exact hrev rest

/-- One-pass streaming algorithm (`Cslib.Streaming.Algorithm`) maintaining a `(√2 + ε)`-FP
using the Guarded Ball Cover with internal parameter `ε / 2`. -/
@[expose] noncomputable def gbcFPStreamingAlg {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) : Cslib.Streaming.Algorithm (Option (GBCFPState E)) E (E × E) where
  init := none
  update := gbcFPStepOpt (ε / 2)
  output ost :=
    match ost with
    | none => (default, default)
    | some st => st.bestPair

/-- Initial state of `gbcFPStreamingAlg ε` is `none`. -/
theorem gbcFPStreamingAlg_init {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] (ε : ℝ) :
    (gbcFPStreamingAlg (E := E) ε).init = none :=
  rfl

/-- Updating `gbcFPStreamingAlg ε` from `none` initializes with `gbcFPInit p`. -/
theorem gbcFPStreamingAlg_update_none {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] (ε : ℝ) (p : E) :
    (gbcFPStreamingAlg (E := E) ε).update none p = some (gbcFPInit p) :=
  rfl

/-- Updating `gbcFPStreamingAlg ε` from `some st` applies `gbcFPStep (ε / 2)`. -/
theorem gbcFPStreamingAlg_update_some {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (st : GBCFPState E) (p : E) :
    (gbcFPStreamingAlg (E := E) ε).update (some st) p = some (gbcFPStep (ε / 2) st p) :=
  rfl

/-- State of `gbcFPStreamingAlg ε` on the empty stream is `none`. -/
theorem gbcFPStreamingAlg_state_nil {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] (ε : ℝ) :
    (gbcFPStreamingAlg (E := E) ε).state [] = none :=
  rfl

/-- State of `gbcFPStreamingAlg ε` on `p₁ :: rest` is `some (gbcFPRun (ε / 2) p₁ rest)`. -/
theorem gbcFPStreamingAlg_state_cons {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (p₁ : E) (rest : List E) :
    (gbcFPStreamingAlg ε).state (p₁ :: rest) = some (gbcFPRun (ε / 2) p₁ rest) :=
  foldl_gbcFPStepOpt_cons (ε / 2) p₁ rest

/-- Output of `gbcFPStreamingAlg ε` on `some st` is `st.bestPair`. -/
theorem gbcFPStreamingAlg_output_some {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) (st : GBCFPState E) :
    (gbcFPStreamingAlg ε).output (some st) = st.bestPair :=
  rfl

/-- Running `gbcFPStreamingAlg ε` on any nonempty stream `p₁ :: rest` outputs a `(√2 + ε)`-FP. -/
theorem gbcFPStreamingAlg_approx {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (p₁ : E) (rest : List E) :
    IsApproxFP (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest}
      ((gbcFPStreamingAlg ε).run (p₁ :: rest)) := by
  have hst : (gbcFPStreamingAlg ε).state (p₁ :: rest) = some (gbcFPRun (ε / 2) p₁ rest) :=
    foldl_gbcFPStepOpt_cons (ε / 2) p₁ rest
  change IsApproxFP (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest}
    ((gbcFPStreamingAlg ε).output ((gbcFPStreamingAlg ε).state (p₁ :: rest)))
  rw [hst]
  have h := gbc_farthestPair_approx_two (δ := ε / 2) (by linarith) (by linarith) p₁ rest
  have hmul : Real.sqrt 2 + 2 * (ε / 2) = Real.sqrt 2 + ε := by ring
  simpa only [gbcFPStreamingAlg, hmul] using h

/-- **Corollary 6** (Section 4 of `arXiv:2505.16720`):
For any `0 < ε ≤ 1 / 2` and any nonempty stream `p₁ :: rest` in a proper real inner product
space `E`, the Guarded Ball Cover (with internal parameter `ε / 2`) stores
`O((1 / ε ^ 2) * log (1 / ε))` points (explicitly at most `680 * (1 / ε ^ 2) * log (1 / ε)` for
FN and at most `684 * (1 / ε ^ 2) * log (1 / ε)` for FP), answers `(√2 + ε)`-FN for every
query point `x : E`, and maintains a `(√2 + ε)`-FP of the stream. -/
theorem guardedBallCover_fn_fp_corollary {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (p₁ : E) (rest : List E) :
    let stFN := gbcRun (ε / 2) p₁ rest
    let stFP := gbcFPRun (ε / 2) p₁ rest
    (stFN.coreset.card : ℝ) ≤ 680 * (1 / ε ^ 2) * Real.log (1 / ε) ∧
    (stFP.storedPoints.card : ℝ) ≤ 684 * (1 / ε ^ 2) * Real.log (1 / ε) ∧
    (∀ x : E, IsApproxFN (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest} x (gbcFarthestNeighbor stFN x)) ∧
    IsApproxFP (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest} stFP.bestPair := by
  intro stFN stFP
  have hδ0 : 0 < ε / 2 := by linarith
  have hδhalf : ε / 2 ≤ 1 / 2 := by linarith
  have hcard := (guardedBallCover_card_le_log hδ0 hδhalf p₁ rest).2
  have h2le : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log zero_lt_two h2le
  have hlog2_lb : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos zero_lt_two
    norm_num at h
    exact h
  have hlog_inv : Real.log (1 / (ε / 2)) ≤ 2 * Real.log (1 / ε) := by
    have hrew : 1 / (ε / 2) = 2 * (1 / ε) := by ring
    rw [hrew, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hFN_card : (stFN.coreset.card : ℝ) ≤ 680 * (1 / ε ^ 2) * Real.log (1 / ε) := by
    have hrew : 85 * (1 / (ε / 2) ^ 2) * Real.log (1 / (ε / 2)) =
        340 * (1 / ε ^ 2) * Real.log (1 / (ε / 2)) := by ring
    rw [hrew] at hcard
    have hmul : 340 * (1 / ε ^ 2) * Real.log (1 / (ε / 2)) ≤
        340 * (1 / ε ^ 2) * (2 * Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left hlog_inv (by positivity)
    linarith
  have hFP_card : (stFP.storedPoints.card : ℝ) ≤ 684 * (1 / ε ^ 2) * Real.log (1 / ε) := by
    have hle : (stFP.storedPoints.card : ℝ) ≤ (stFP.gbc.coreset.card : ℝ) + 2 := by
      exact_mod_cast stFP.storedPoints_card_le
    rw [gbcFPRun_gbc] at hle
    have h2_le : (2 : ℝ) ≤ 4 * (1 / ε ^ 2) * Real.log (1 / ε) := by
      have hinv2 : (4 : ℝ) ≤ 1 / ε ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hε0)]
        nlinarith
      have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (1 / ε) := hlog2_lb.trans hlog2_le
      nlinarith
    linarith
  have hFN : ∀ x : E,
      IsApproxFN (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest} x (gbcFarthestNeighbor stFN x) := by
    intro x
    have h := gbc_farthestNeighbor_approx_two hδ0 (by linarith) p₁ rest x
    have hmul : Real.sqrt 2 + 2 * (ε / 2) = Real.sqrt 2 + ε := by ring
    rwa [hmul] at h
  have hFP : IsApproxFP (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest} stFP.bestPair := by
    have h := gbc_farthestPair_approx_two hδ0 (by linarith) p₁ rest
    have hmul : Real.sqrt 2 + 2 * (ε / 2) = Real.sqrt 2 + ε := by ring
    rwa [hmul] at h
  exact ⟨hFN_card, hFP_card, hFN, hFP⟩

/-! ### 3. Minimum Enclosing Ball (Corollary 8) -/

/-- The union of the unexpanded guarded balls `⋃ B ∈ st.balls, B.ball`. -/
def ballUnion {E : Type*} [PseudoMetricSpace E] (balls : List (GuardedBall E)) : Set E :=
  ⋃ B ∈ balls, B.ball

/-- For a valid `GBCState` with nonempty `balls` and nonnegative radii, `ballUnion st.balls` is
nonempty and compact in a `ProperSpace`. -/
private theorem ballUnion_nonempty_isCompact {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    {balls : List (GuardedBall E)} (hne : balls ≠ [])
    (hnn : ∀ B ∈ balls, 0 ≤ B.radius) :
    (ballUnion balls).Nonempty ∧ IsCompact (ballUnion balls) := by
  constructor
  · obtain ⟨B, tl, hEq⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨B.center, Set.mem_iUnion₂.mpr ⟨B, by simp [hEq], ?_⟩⟩
    rw [GuardedBall.mem_ball_iff, dist_self]
    exact hnn B (by simp [hEq])
  · exact Set.Finite.isCompact_biUnion (List.finite_toSet balls) fun B _ ↦
      isCompact_closedBall B.center B.radius

/-- Output ball `(center, radius)` for `(1.22 + ε)`-MEB from a `GBCState` with internal parameter
`δ`: compute `(c, r) = MEB(⋃_{B ∈ ℬ} B)` and return `(c, (1 + δ) * r)`. -/
noncomputable def gbcApproxMEB {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (δ : ℝ) (st : GBCState E) : E × ℝ := by
  classical
  by_cases h : st.balls ≠ [] ∧ ∀ B ∈ st.balls, 0 ≤ B.radius
  · have hnc := ballUnion_nonempty_isCompact h.1 h.2
    exact (compactMebCenter (ballUnion st.balls) hnc.1 hnc.2,
      (1 + δ) * compactMebRadius (ballUnion st.balls) hnc.1 hnc.2)
  · exact (st.firstPoint, 0)

/-- One-pass streaming algorithm (`Cslib.Streaming.Algorithm`) maintaining a `(1.22 + ε)`-MEB
using the Guarded Ball Cover with internal parameter `ε / 4`. -/
@[expose] noncomputable def gbcMEBStreamingAlg {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) : Cslib.Streaming.Algorithm (Option (GBCState E)) E (E × ℝ) where
  init := none
  update := gbcStepOpt (ε / 4)
  output ost :=
    match ost with
    | none => (default, 0)
    | some st => gbcApproxMEB (ε / 4) st

/-- **Corollary 8** (Section 4 of `arXiv:2505.16720`, unscaled version):
Running the Guarded Ball Cover with parameter `δ ∈ (0, 1]` and outputting
`(c, (1 + δ) * r) = (1 + δ) · MEB(⋃_{B ∈ ℬ} B)` yields an `((1 + δ) * (1.22 + δ))`-MEB of the
stream. -/
theorem gbc_approxMEB_unscaled {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p₁ : E) (rest : List E) :
    let st := gbcRun δ p₁ rest
    let out := gbcApproxMEB δ st
    IsApproxMEB ((1 + δ) * (61 / 50 + δ)) {p | p ∈ p₁ :: rest} out.1 out.2 := by
  intro st out
  let tr := gbcRunTrace hδ0 hδ1 p₁ rest
  have hsurv_ne : tr.surviving ≠ [] := by
    rcases tr.head_surviving with ⟨tl, htl⟩
    simp [htl]
  have hballs_ne : st.balls ≠ [] := by
    rw [← tr.balls_eq]
    simp [hsurv_ne]
  have hballs_nn : ∀ B ∈ st.balls, 0 ≤ B.radius := by
    intro B hB
    rw [← tr.balls_eq, List.mem_map] at hB
    rcases hB with ⟨rec, hrec, rfl⟩
    exact (tr.rec_meb rec (tr.mem_history_of_mem_surviving hrec)).2.1.radius_nonneg
  have hnc := ballUnion_nonempty_isCompact hballs_ne hballs_nn
  let cU : E := compactMebCenter (ballUnion st.balls) hnc.1 hnc.2
  let rU : ℝ := compactMebRadius (ballUnion st.balls) hnc.1 hnc.2
  have hU_meb : IsMinEnclosingBall (ballUnion st.balls) cU rU :=
    isMinEnclosingBall_compactMeb hnc.1 hnc.2
  have hout_eq : out = (cU, (1 + δ) * rU) := by
    simp only [out, gbcApproxMEB]
    exact dite_eq_left_of_eq_true (eq_true ⟨hballs_ne, hballs_nn⟩)
  rw [hout_eq, isApproxMEB_iff]
  constructor
  · -- Coverage: `{p | p ∈ p₁ :: rest} ⊆ Metric.closedBall cU ((1 + δ) * rU)`.
    intro x hx
    obtain ⟨B, hB, hxB⟩ := mem_expandedUnion_iff.mp (tr.covers hx)
    rw [Metric.mem_closedBall]
    by_cases hnt : Nontrivial E
    · have hB_sub : Metric.closedBall B.center B.radius ⊆ Metric.closedBall cU rU := by
        intro y hy
        exact hU_meb.subset (Set.mem_iUnion₂.mpr ⟨B, hB, hy⟩)
      have hdist_c : dist B.center cU + B.radius ≤ rU :=
        dist_add_le_of_closedBall_subset (hballs_nn B hB) hB_sub
      have hrB_le : B.radius ≤ rU := by linarith [dist_nonneg (x := B.center) (y := cU)]
      have hxB' : dist x B.center ≤ (1 + δ) * B.radius := Metric.mem_closedBall.mp hxB
      have htri : dist x cU ≤ dist x B.center + dist B.center cU := dist_triangle x B.center cU
      nlinarith
    · rw [not_nontrivial_iff_subsingleton] at hnt
      rw [Subsingleton.elim x cU, dist_self]
      have := hU_meb.radius_nonneg
      positivity
  · -- Radius bound via Theorem 7 (`chan_pathak_meb_union_radius_le`).
    intro cS rS hS_meb
    let recs : List (GBCRecord E) := tr.surviving.reverse
    let u : ℕ := recs.length
    have hu : 0 < u := by
      simp only [u, recs, List.length_reverse]
      exact List.length_pos_of_ne_nil hsurv_ne
    let K : Fin u → Set E := fun i ↦ (recs[i].source : Set E)
    let cs : Fin u → E := fun i ↦ recs[i].ball.center
    let rs : Fin u → ℝ := fun i ↦ recs[i].ball.radius
    have hmem_hist : ∀ i : Fin u, recs[i] ∈ tr.history := fun i ↦
      tr.mem_history_of_mem_surviving (List.mem_reverse.mp (List.getElem_mem i.isLt))
    have hK_ne : ∀ i, (K i).Nonempty := fun i ↦
      Finset.coe_nonempty.mpr (tr.rec_meb recs[i] (hmem_hist i)).1
    have hK_comp : ∀ i, IsCompact (K i) := fun i ↦
      recs[i].source.finite_toSet.isCompact
    have hK_sub : ∀ i, K i ⊆ {p | p ∈ p₁ :: rest} := fun i ↦
      (tr.rec_meb recs[i] (hmem_hist i)).2.2.2.2
    have hB_meb : ∀ i, IsMinEnclosingBall (K i) (cs i) (rs i) := fun i ↦
      (tr.rec_meb recs[i] (hmem_hist i)).2.1
    have hpw_expon_rev : recs.Pairwise
        (fun bOld bNew ↦ (1 + δ ^ 2 / 8) * bOld.ball.radius ≤ bNew.ball.radius) := by
      simpa only [recs, List.pairwise_reverse] using
        tr.history_expon.sublist tr.surviving_sublist
    have hmono : Monotone rs := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hpair := List.pairwise_iff_getElem.mp hpw_expon_rev i.val j.val i.isLt j.isLt hlt
        change (1 + δ ^ 2 / 8) * rs i ≤ rs j at hpair
        have hr_nn : 0 ≤ rs i := (hB_meb i).radius_nonneg
        nlinarith [sq_nonneg δ]
    have hpw_inc_rev : recs.Pairwise
        (fun bOld bNew ↦ (bOld.source : Set E) ⊆ bNew.ball.expanded δ) := by
      simpa only [recs, List.pairwise_reverse] using
        tr.source_subset_later_expanded.sublist tr.surviving_sublist
    have hinc : ∀ i j : Fin u, i < j → K i ⊆ Metric.closedBall (cs j) ((1 + δ) * rs j) := by
      intro i j hij
      exact List.pairwise_iff_getElem.mp hpw_inc_rev i.val j.val i.isLt j.isLt hij
    have hunion_eq : (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) = ballUnion st.balls := by
      ext x
      simp only [Set.mem_iUnion, ballUnion, GuardedBall.ball_eq_closedBall, cs, rs]
      constructor
      · rintro ⟨i, hi⟩
        have hmem_surv : recs[i] ∈ tr.surviving := List.mem_reverse.mp (List.getElem_mem i.isLt)
        have hmem_balls : recs[i].ball ∈ st.balls := by
          rw [← tr.balls_eq]; exact List.mem_map_of_mem hmem_surv
        exact ⟨recs[i].ball, hmem_balls, hi⟩
      · rintro ⟨B, hB, hxB⟩
        rw [← tr.balls_eq, List.mem_map] at hB
        rcases hB with ⟨rec, hrec, rfl⟩
        have hrec_rev : rec ∈ recs := List.mem_reverse.mpr hrec
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hrec_rev
        exact ⟨⟨k, hk⟩, by simpa [hget] using hxB⟩
    have hU_meb' : IsMinEnclosingBall (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) cU rU := by
      rwa [hunion_eq]
    have hcp := chan_pathak_meb_union_radius_le hu hδ0.le hS_meb hK_ne hK_comp hK_sub
      hB_meb hmono hinc hU_meb'
    have h1 : (1 + δ) * rU ≤ (1 + δ) * ((61 / 50 + δ) * rS) :=
      mul_le_mul_of_nonneg_left hcp (by linarith)
    linarith [show (1 + δ) * ((61 / 50 + δ) * rS) = ((1 + δ) * (61 / 50 + δ)) * rS by ring]

/-- **Corollary 8** (Section 4 of `arXiv:2505.16720`):
For any `0 < ε ≤ 1 / 2` and any nonempty stream `p₁ :: rest` in a proper real inner product
space `E`, the Guarded Ball Cover (with internal parameter `ε / 4`) stores
`O((1 / ε ^ 2) * log (1 / ε))` points (explicitly at most `4080 * (1 / ε ^ 2) * log (1 / ε)`)
and maintains a `(1.22 + ε)`-MEB of the stream. -/
theorem guardedBallCover_meb_corollary {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (p₁ : E) (rest : List E) :
    let st := gbcRun (ε / 4) p₁ rest
    let out := gbcApproxMEB (ε / 4) st
    (st.coreset.card : ℝ) ≤ 4080 * (1 / ε ^ 2) * Real.log (1 / ε) ∧
    IsApproxMEB (61 / 50 + ε) {p | p ∈ p₁ :: rest} out.1 out.2 := by
  intro st out
  have hδ0 : 0 < ε / 4 := by linarith
  have hδhalf : ε / 4 ≤ 1 / 2 := by linarith
  have hcard := (guardedBallCover_card_le_log hδ0 hδhalf p₁ rest).2
  have h2le : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log zero_lt_two h2le
  have hlog_inv : Real.log (1 / (ε / 4)) ≤ 3 * Real.log (1 / ε) := by
    have hrew : 1 / (ε / 4) = 2 * (2 * (1 / ε)) := by ring
    rw [hrew, Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hcard_bound : (st.coreset.card : ℝ) ≤ 4080 * (1 / ε ^ 2) * Real.log (1 / ε) := by
    have hrew : 85 * (1 / (ε / 4) ^ 2) * Real.log (1 / (ε / 4)) =
        1360 * (1 / ε ^ 2) * Real.log (1 / (ε / 4)) := by ring
    rw [hrew] at hcard
    have hmul : 1360 * (1 / ε ^ 2) * Real.log (1 / (ε / 4)) ≤
        1360 * (1 / ε ^ 2) * (3 * Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left hlog_inv (by positivity)
    linarith
  have hmeb_unscaled := gbc_approxMEB_unscaled hδ0 (by linarith) p₁ rest
  have hmeb : IsApproxMEB (61 / 50 + ε) {p | p ∈ p₁ :: rest} out.1 out.2 := by
    rw [isApproxMEB_iff] at hmeb_unscaled ⊢
    refine ⟨hmeb_unscaled.1, ?_⟩
    intro cS rS hS_meb
    have h1 := hmeb_unscaled.2 cS rS hS_meb
    have hfac : (1 + ε / 4) * (61 / 50 + ε / 4) ≤ 61 / 50 + ε := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right hfac hS_meb.radius_nonneg)
  exact ⟨hcard_bound, hmeb⟩

/-- Running `gbcMEBStreamingAlg ε` on any nonempty stream `p₁ :: rest` outputs a `(1.22 + ε)`-MEB
for all `0 < ε ≤ 1 / 2`. -/
theorem gbcMEBStreamingAlg_approx {E : Type*} [Inhabited E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (p₁ : E) (rest : List E) :
    let out := (gbcMEBStreamingAlg ε).run (p₁ :: rest)
    IsApproxMEB (61 / 50 + ε) {p | p ∈ p₁ :: rest} out.1 out.2 := by
  have hst : (gbcMEBStreamingAlg ε).state (p₁ :: rest) = some (gbcRun (ε / 4) p₁ rest) :=
    foldl_gbcStepOpt_cons (ε / 4) p₁ rest
  change IsApproxMEB (61 / 50 + ε) {p | p ∈ p₁ :: rest}
    ((gbcMEBStreamingAlg ε).output ((gbcMEBStreamingAlg ε).state (p₁ :: rest))).1
    ((gbcMEBStreamingAlg ε).output ((gbcMEBStreamingAlg ε).state (p₁ :: rest))).2
  rw [hst]
  exact (guardedBallCover_meb_corollary hε0 hεhalf p₁ rest).2

/-! ### 4. Coreset for Minimum Enclosing Ball (Corollary 9 / `cor:new4`) -/

/-- One-pass streaming algorithm (`Cslib.Streaming.Algorithm`) maintaining a `(√2 + ε)`-coreset
for MEB using the Guarded Ball Cover with internal parameter `ε / 2`. -/
@[expose] noncomputable def gbcCoresetStreamingAlg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (ε : ℝ) : Cslib.Streaming.Algorithm (Option (GBCState E)) E (Finset E) where
  init := none
  update := gbcStepOpt (ε / 2)
  output ost :=
    match ost with
    | none => ∅
    | some st => st.coreset

/-- Unscaled coreset guarantee: for `δ ∈ (0, 1]`, the guard set `(gbcRun δ p₁ rest).coreset` is
a `(√2 + 2 * δ)`-coreset for the MEB of `p₁ :: rest`. -/
theorem gbc_coreset_approx_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (p₁ : E) (rest : List E) :
    IsApproxCoreset (Real.sqrt 2 + 2 * δ) {p | p ∈ p₁ :: rest}
      ((gbcRun δ p₁ rest).coreset : Set E) := by
  let tr := gbcRunTrace hδ0 hδ1 p₁ rest
  let st := gbcRun δ p₁ rest
  let cQ := finsetMebCenter st.coreset st.coreset_nonempty
  let rQ := finsetMebRadius st.coreset st.coreset_nonempty
  have hQ_meb : IsMinEnclosingBall (st.coreset : Set E) cQ rQ :=
    isMinEnclosingBall_finsetMeb st.coreset_nonempty
  rw [isApproxCoreset_iff]
  refine ⟨tr.coreset_subset_seen, cQ, rQ, hQ_meb, ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_comm]
  refine dist_le_sqrt_two_add_two_mul_of_coreset_bound hδ0 hδ1 tr hQ_meb.radius_nonneg ?_ y hy
  intro q hq
  rw [dist_comm]
  exact hQ_meb.dist_le (Finset.mem_coe.mpr hq)

/-- **Corollary 9** (`cor:new4` in `arXiv:2505.16720`):
For any `0 < ε ≤ 1 / 2` and any nonempty stream `p₁ :: rest` in a proper real inner product
space `E`, the Guarded Ball Cover (with internal parameter `ε / 2`) maintains a
`(√2 + ε)`-coreset `Q` for `MEB(S)` containing `O((1 / ε ^ 2) * log (1 / ε))` points
(explicitly at most `680 * (1 / ε ^ 2) * log (1 / ε)`). -/
theorem guardedBallCover_coreset_corollary {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (p₁ : E) (rest : List E) :
    let Q := (gbcRun (ε / 2) p₁ rest).coreset
    (Q.card : ℝ) ≤ 680 * (1 / ε ^ 2) * Real.log (1 / ε) ∧
    IsApproxCoreset (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest} (Q : Set E) := by
  intro Q
  have hcard := (guardedBallCover_fn_fp_corollary hε0 hεhalf p₁ rest).1
  have hcor := gbc_coreset_approx_two (δ := ε / 2) (by linarith) (by linarith) p₁ rest
  have hmul : Real.sqrt 2 + 2 * (ε / 2) = Real.sqrt 2 + ε := by ring
  rw [hmul] at hcor
  exact ⟨hcard, hcor⟩

/-- Running `gbcCoresetStreamingAlg ε` on any nonempty stream `p₁ :: rest` outputs a
`(√2 + ε)`-coreset for `MEB(S)` for all `0 < ε ≤ 1 / 2`. -/
theorem gbcCoresetStreamingAlg_approx {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {ε : ℝ} (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) (p₁ : E) (rest : List E) :
    IsApproxCoreset (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest}
      (((gbcCoresetStreamingAlg ε).run (p₁ :: rest) : Finset E) : Set E) := by
  have hst : (gbcCoresetStreamingAlg ε).state (p₁ :: rest) = some (gbcRun (ε / 2) p₁ rest) :=
    foldl_gbcStepOpt_cons (ε / 2) p₁ rest
  change IsApproxCoreset (Real.sqrt 2 + ε) {p | p ∈ p₁ :: rest}
    (((gbcCoresetStreamingAlg ε).output ((gbcCoresetStreamingAlg ε).state (p₁ :: rest)) :
      Finset E) : Set E)
  rw [hst]
  exact (guardedBallCover_coreset_corollary hε0 hεhalf p₁ rest).2

end Papers.arxiv_2505_16720
