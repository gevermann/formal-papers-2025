module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rivka Gitik, Alejandro Cohen, "Variable
   Min-Cut Max-Flow Bounds and Algorithms in Finite Regime", arXiv:2507.14852 (v1),
   https://arxiv.org/abs/2507.14852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2507_14852.MinCutStability
public import Papers.arxiv_2507_14852.ThroughputBounds

/-!
# Stability Forcing Algorithm and AR-RLNC Achievability

This module formalizes Sections VI and VII of Gitik and Cohen, *Variable Min-Cut Max-Flow Bounds
and Algorithms in Finite Regime* (`arXiv:2507.14852v1`), covering single-path and multi-path
deviation tuning (`σ`), tie-breaking virtual edges, computational complexity `O(|E|^2 + |V|)`,
worst-case asymptotic convergence `η^{max} → η^{mean}`, minimum-cut invariance conditions, and
group-coded AR-RLNC achievability.

## Main declarations

* `Papers.arxiv_2507_14852.midpointSigma`, `normMinRate_midpointSigma_eq`,
  `normMaxRate_midpointSigma_eq`, `forcedEdgeSigma`: Deviation parameter tuning equalizing
  adjacent bounds at `(r_1^{mean} + r_2^{mean}) / 2` and separating downstream path edges while
  preserving `normMeanRate`.
* `Papers.arxiv_2507_14852.virtualTieMaxRate`, `virtualTieMinRate`: Virtual bottleneck bounds
  for multiple edges tied at the minimum mean rate.
* `Papers.arxiv_2507_14852.sharedEdgeSigma`: Minimum-`σ` selection maximizing `normMinRate`
  when a non-cut edge lies on paths to multiple cut edges.
* `Papers.arxiv_2507_14852.minRate_sort_order_counterexample`: Counterexample showing sorting
  non-bottleneck edges by initial `r_i^{min}` instead of `r_i^{mean}` can invert edge order and
  force `σ < 0`.
* `Papers.arxiv_2507_14852.stabilityAlgorithmSteps`, `stabilityAlgorithmSteps_le`:
  `O(|E|^2 + |V|)` step bound for the two-DFS and bottleneck-adjustment algorithm.
* `Papers.arxiv_2507_14852.adjustedCutMaxRate`, `worstCase_etaMax_sub_etaMean_le`,
  `tendsto_worstCase_adjustedCutMaxRate`: Worst-case convergence of adjusted maximum throughput
  to `η^{mean}` as the bottleneck gap `ε → 0⁺`.
* `Papers.arxiv_2507_14852.disjointPaths_mean_minCut_invariant`,
  `generalGraph_mean_minCut_not_invariant_counterexample`: Sufficiency of the path-dominance
  condition on edge-disjoint paths and a four-vertex counterexample on general graphs.
* `Papers.arxiv_2507_14852.arRlncGroupEncode`, `arRlnc_group_decodable`, `groupBitSize`,
  `arRlncGroupCount`: Matrix recovery and monotonic group-size selection for AR-RLNC.

## Source correspondence

* `main.tex`, Section VI:
  Single-path midpoint tuning and downstream adjustments (L329–348), tie-breaking virtual edge
  (L349), general graph traversal and multi-path shared edge `σ_i` selection (L351–354),
  runtime `O(|E|^2 + |V|)` (L359–365), worst-case convergence `\ref{theorem:worstCase}` and
  Remark `\ref{remark:asymptotic}` (L370–386), minimum-cut invariance theorem (L390–396).
* `main.tex`, Section VII:
  RLNC and group-based AR-RLNC encoding (L406–420), group bit budget `(l + δ) n` and throughput
  target selection (L422–427).

## Formalization Notes

* Single-path ordering (L329): Ordering `{e_2, …, e_m}` by initial `r_i^{min}(1)` rather than
  `r_i^{mean}` can place a high-variance, higher-mean edge before a low-variance, lower-mean edge
  (`minRate_sort_order_counterexample`).
* Worst-case gap sign (`\ref{theorem:worstCase}`, L378): The source writes
  `r_j^{mean} + ε = r_i^{mean}` for `e_i ∈ MC(t⁻)` and path edge `e_j`, which would contradict
  `e_i` being the bottleneck for `ε > 0`; we formalize the intended `r_j^{mean} = r_i^{mean} + ε`
  (and general `|r_j^{mean} - r_i^{mean}| ≤ ε`) perturbation.
* Minimum-cut invariance on general graphs (L390–396): While valid on edge-disjoint $s$–$d$ path
  topologies (`disjointPaths_mean_minCut_invariant`), on general graphs every edge on every $s$–$d$
  path through `e_j ∈ MC` can maintain `r_i^{mean} ≥ r_j^{mean}` while an unrelated cut becomes
  strictly smaller (`generalGraph_mean_minCut_not_invariant_counterexample`).
-/

public section

open Filter Finset Matrix TauCeti

namespace Papers.arxiv_2507_14852

section StabilityForcingAlgorithm

variable {V : Type*}

/-- Midpoint deviation parameter `σ = (rMean₂ - rMean₁) * RTT₂ / (2 * √var₂)` (L334)
equalizing `r₁^{max}` and `r₂^{min}` at `(rMean₁ + rMean₂) / 2`. -/
noncomputable def midpointSigma (rMean₁ rMean₂ var₂ : ℝ) (rtt₂ : ℕ) : ℝ :=
  (rMean₂ - rMean₁) * (rtt₂ : ℝ) / (2 * Real.sqrt var₂)

theorem midpointSigma_def (rMean₁ rMean₂ var₂ : ℝ) (rtt₂ : ℕ) :
    midpointSigma rMean₁ rMean₂ var₂ rtt₂ =
      (rMean₂ - rMean₁) * (rtt₂ : ℝ) / (2 * Real.sqrt var₂) := by rfl

lemma midpointSigma_nonneg {rMean₁ rMean₂ : ℝ} (hmean : rMean₁ ≤ rMean₂) (var₂ : ℝ) (rtt₂ : ℕ) :
    0 ≤ midpointSigma rMean₁ rMean₂ var₂ rtt₂ := by
  rw [midpointSigma_def]
  have hdiff : 0 ≤ rMean₂ - rMean₁ := sub_nonneg.mpr hmean
  positivity

/-- Setting `σ₂ = midpointSigma r₁^{mean} r₂^{mean} var₂ rtt₂` places `r₂^{min}` at the midpoint
`(r₁^{mean} + r₂^{mean}) / 2` (L332, L336). -/
theorem normMinRate_midpointSigma_eq (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e₁ e₂ : Sym2 V)
    (hvar₂ : 0 < var e₂) (hrtt₂ : 0 < rtt e₂) :
    normMinRate G rPrev var rtt
        (midpointSigma (normMeanRate G rPrev rtt e₁) (normMeanRate G rPrev rtt e₂)
          (var e₂) (rtt e₂)) e₂ =
      (normMeanRate G rPrev rtt e₁ + normMeanRate G rPrev rtt e₂) / 2 := by
  rw [normMinRate_def, midpointSigma_def]
  have hsq : Real.sqrt (var e₂) ≠ 0 := (Real.sqrt_pos.mpr hvar₂).ne'
  have hr : (rtt e₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrtt₂.ne'
  field_simp
  ring

/-- Setting `σ₁ = midpointSigma r₁^{mean} r₂^{mean} var₁ rtt₁` places `r₁^{max}` at the midpoint
`(r₁^{mean} + r₂^{mean}) / 2` (L338). -/
theorem normMaxRate_midpointSigma_eq (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e₁ e₂ : Sym2 V)
    (hvar₁ : 0 < var e₁) (hrtt₁ : 0 < rtt e₁) :
    normMaxRate G rPrev var rtt
        (midpointSigma (normMeanRate G rPrev rtt e₁) (normMeanRate G rPrev rtt e₂)
          (var e₁) (rtt e₁)) e₁ =
      (normMeanRate G rPrev rtt e₁ + normMeanRate G rPrev rtt e₂) / 2 := by
  rw [normMaxRate_def, midpointSigma_def]
  have hsq : Real.sqrt (var e₁) ≠ 0 := (Real.sqrt_pos.mpr hvar₁).ne'
  have hr : (rtt e₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hrtt₁.ne'
  field_simp
  ring

/-- Both midpoint-tuned edges meet at `normMaxRate ... σ₁ e₁ = normMinRate ... σ₂ e₂`. -/
theorem normMaxRate_eq_normMinRate_at_midpointSigma (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (e₁ e₂ : Sym2 V)
    (hvar₁ : 0 < var e₁) (hrtt₁ : 0 < rtt e₁) (hvar₂ : 0 < var e₂) (hrtt₂ : 0 < rtt e₂) :
    normMaxRate G rPrev var rtt
        (midpointSigma (normMeanRate G rPrev rtt e₁) (normMeanRate G rPrev rtt e₂)
          (var e₁) (rtt e₁)) e₁ =
      normMinRate G rPrev var rtt
        (midpointSigma (normMeanRate G rPrev rtt e₁) (normMeanRate G rPrev rtt e₂)
          (var e₂) (rtt e₂)) e₂ := by
  rw [normMaxRate_midpointSigma_eq G rPrev var rtt e₁ e₂ hvar₁ hrtt₁,
    normMinRate_midpointSigma_eq G rPrev var rtt e₁ e₂ hvar₂ hrtt₂]

/-- Downstream edge deviation parameter `σ_k = min 1 ((rMean_k - targetMax) * RTT_k / √var_k)`
(L347), shrinking `σ_k` below `1` only when needed so `r_k^{min}(σ_k) ≥ targetMax`. -/
noncomputable def forcedEdgeSigma (targetMax rMeanₖ varₖ : ℝ) (rttₖ : ℕ) : ℝ :=
  min 1 ((rMeanₖ - targetMax) * (rttₖ : ℝ) / Real.sqrt varₖ)

theorem forcedEdgeSigma_def (targetMax rMeanₖ varₖ : ℝ) (rttₖ : ℕ) :
    forcedEdgeSigma targetMax rMeanₖ varₖ rttₖ =
      min 1 ((rMeanₖ - targetMax) * (rttₖ : ℝ) / Real.sqrt varₖ) := by rfl

lemma forcedEdgeSigma_nonneg {targetMax rMeanₖ : ℝ} (hle : targetMax ≤ rMeanₖ)
    (varₖ : ℝ) (rttₖ : ℕ) :
    0 ≤ forcedEdgeSigma targetMax rMeanₖ varₖ rttₖ := by
  rw [forcedEdgeSigma_def]
  have hdiff : 0 ≤ rMeanₖ - targetMax := sub_nonneg.mpr hle
  exact le_min zero_le_one (by positivity)

lemma forcedEdgeSigma_le_one (targetMax rMeanₖ varₖ : ℝ) (rttₖ : ℕ) :
    forcedEdgeSigma targetMax rMeanₖ varₖ rttₖ ≤ 1 := by
  rw [forcedEdgeSigma_def]
  exact min_le_left _ _

/-- Applying `forcedEdgeSigma` guarantees `targetMax ≤ normMinRate ... σ_k e_k`. -/
theorem targetMax_le_normMinRate_forcedEdgeSigma (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {targetMax : ℝ} {eₖ : Sym2 V}
    (hvarₖ : 0 < var eₖ) (hrttₖ : 0 < rtt eₖ) :
    targetMax ≤ normMinRate G rPrev var rtt
      (forcedEdgeSigma targetMax (normMeanRate G rPrev rtt eₖ) (var eₖ) (rtt eₖ)) eₖ := by
  rw [normMinRate_def, forcedEdgeSigma_def]
  have hsq_pos : 0 < Real.sqrt (var eₖ) := Real.sqrt_pos.mpr hvarₖ
  have hr_pos : (0 : ℝ) < rtt eₖ := Nat.cast_pos.mpr hrttₖ
  have hfactor_nonneg : 0 ≤ Real.sqrt (var eₖ) / (rtt eₖ : ℝ) := by positivity
  have hmin_le : min 1 ((normMeanRate G rPrev rtt eₖ - targetMax) * (rtt eₖ : ℝ) /
      Real.sqrt (var eₖ)) ≤
      (normMeanRate G rPrev rtt eₖ - targetMax) * (rtt eₖ : ℝ) / Real.sqrt (var eₖ) :=
    min_le_right _ _
  have hmul : min 1 ((normMeanRate G rPrev rtt eₖ - targetMax) * (rtt eₖ : ℝ) /
      Real.sqrt (var eₖ)) * Real.sqrt (var eₖ) / (rtt eₖ : ℝ) ≤
      ((normMeanRate G rPrev rtt eₖ - targetMax) * (rtt eₖ : ℝ) / Real.sqrt (var eₖ)) *
        Real.sqrt (var eₖ) / (rtt eₖ : ℝ) := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right hmin_le hfactor_nonneg
  have hcancel : ((normMeanRate G rPrev rtt eₖ - targetMax) * (rtt eₖ : ℝ) / Real.sqrt (var eₖ)) *
      Real.sqrt (var eₖ) / (rtt eₖ : ℝ) = normMeanRate G rPrev rtt eₖ - targetMax := by
    field_simp [hsq_pos.ne', hr_pos.ne']
  linarith

/-- When `normMinRate ... 1 e_k` already exceeds `targetMax`, `forcedEdgeSigma` leaves `σ_k = 1`
unchanged. -/
theorem forcedEdgeSigma_eq_one_of_targetMax_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {targetMax : ℝ} {eₖ : Sym2 V}
    (hvarₖ : 0 < var eₖ) (hrttₖ : 0 < rtt eₖ)
    (hle : targetMax ≤ normMinRate G rPrev var rtt 1 eₖ) :
    forcedEdgeSigma targetMax (normMeanRate G rPrev rtt eₖ) (var eₖ) (rtt eₖ) = 1 := by
  rw [forcedEdgeSigma_def, min_eq_left_iff]
  rw [normMinRate_def, one_mul] at hle
  have hsq_pos : 0 < Real.sqrt (var eₖ) := Real.sqrt_pos.mpr hvarₖ
  have hr_pos : (0 : ℝ) < rtt eₖ := Nat.cast_pos.mpr hrttₖ
  have h1 : Real.sqrt (var eₖ) / (rtt eₖ : ℝ) ≤ normMeanRate G rPrev rtt eₖ - targetMax := by
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg hr_pos.le hsq_pos.le)
  have hleft : (Real.sqrt (var eₖ) / (rtt eₖ : ℝ)) * ((rtt eₖ : ℝ) / Real.sqrt (var eₖ)) = 1 := by
    field_simp [hsq_pos.ne', hr_pos.ne']
  have hright : (normMeanRate G rPrev rtt eₖ - targetMax) * ((rtt eₖ : ℝ) / Real.sqrt (var eₖ)) =
      (normMeanRate G rPrev rtt eₖ - targetMax) * (rtt eₖ : ℝ) / Real.sqrt (var eₖ) := by ring
  linarith

/-- Tuning `σ` on any edge leaves `normMeanRate` unchanged (Remark `\ref{remark:asymptotic}`,
L381–383). -/
theorem normMeanRate_preserved_under_sigma (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ₁ σ₂ : ℝ) (e : Sym2 V) :
    (normMaxRate G rPrev var rtt σ₁ e + normMinRate G rPrev var rtt σ₁ e) / 2 =
      normMeanRate G rPrev rtt e ∧
    (normMaxRate G rPrev var rtt σ₂ e + normMinRate G rPrev var rtt σ₂ e) / 2 =
      normMeanRate G rPrev rtt e := by
  rw [normMaxRate_def, normMinRate_def, normMaxRate_def, normMinRate_def]
  constructor <;> linarith

/-- Virtual bottleneck upper rate for a nonempty set `Tied` of edges sharing minimum mean rate
`rMean₁` and RTT `rtt₁`, using the smallest variance among `Tied` (L349). -/
noncomputable def virtualTieMaxRate (rMean₁ : ℝ) {Tied : Finset (Sym2 V)} (hTied : Tied.Nonempty)
    (var : Sym2 V → ℝ) (rtt₁ : ℕ) (σ : ℝ) : ℝ :=
  rMean₁ + σ * Real.sqrt (Tied.inf' hTied var) / (rtt₁ : ℝ)

theorem virtualTieMaxRate_def (rMean₁ : ℝ) {Tied : Finset (Sym2 V)} (hTied : Tied.Nonempty)
    (var : Sym2 V → ℝ) (rtt₁ : ℕ) (σ : ℝ) :
    virtualTieMaxRate rMean₁ hTied var rtt₁ σ =
      rMean₁ + σ * Real.sqrt (Tied.inf' hTied var) / (rtt₁ : ℝ) := by rfl

/-- Virtual bottleneck lower rate for a nonempty set `Tied` of edges sharing minimum mean rate
`rMean₁` and RTT `rtt₁`, using the largest variance among `Tied` (L349). -/
noncomputable def virtualTieMinRate (rMean₁ : ℝ) {Tied : Finset (Sym2 V)} (hTied : Tied.Nonempty)
    (var : Sym2 V → ℝ) (rtt₁ : ℕ) (σ : ℝ) : ℝ :=
  rMean₁ - σ * Real.sqrt (Tied.sup' hTied var) / (rtt₁ : ℝ)

theorem virtualTieMinRate_def (rMean₁ : ℝ) {Tied : Finset (Sym2 V)} (hTied : Tied.Nonempty)
    (var : Sym2 V → ℝ) (rtt₁ : ℕ) (σ : ℝ) :
    virtualTieMinRate rMean₁ hTied var rtt₁ σ =
      rMean₁ - σ * Real.sqrt (Tied.sup' hTied var) / (rtt₁ : ℝ) := by rfl

/-- The virtual tie-breaking lower rate never exceeds the virtual tie-breaking upper rate for
`0 ≤ σ`. -/
theorem virtualTieMinRate_le_virtualTieMaxRate (rMean₁ : ℝ) {Tied : Finset (Sym2 V)}
    (hTied : Tied.Nonempty) (var : Sym2 V → ℝ) (rtt₁ : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    virtualTieMinRate rMean₁ hTied var rtt₁ σ ≤ virtualTieMaxRate rMean₁ hTied var rtt₁ σ := by
  rw [virtualTieMinRate_def, virtualTieMaxRate_def]
  have h1 : 0 ≤ σ * Real.sqrt (Tied.sup' hTied var) / (rtt₁ : ℝ) := by positivity
  have h2 : 0 ≤ σ * Real.sqrt (Tied.inf' hTied var) / (rtt₁ : ℝ) := by positivity
  linarith

/-- Separating `virtualTieMaxRate ≤ normMinRate ... σ_k e_k` separates every tied edge `e ∈ Tied`
whose upper rate is capped by `virtualTieMaxRate` (e.g., equal variance or variance-scaled `σ`). -/
theorem virtualTieMaxRate_separates_tied (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {rMean₁ : ℝ} {Tied : Finset (Sym2 V)}
    (hTied : Tied.Nonempty) {rtt₁ : ℕ} {σ σ_k : ℝ} {e_k : Sym2 V}
    (hsep : virtualTieMaxRate rMean₁ hTied var rtt₁ σ ≤ normMinRate G rPrev var rtt σ_k e_k)
    {σ_tie : Sym2 V → ℝ}
    (hcap : ∀ e ∈ Tied,
      normMaxRate G rPrev var rtt (σ_tie e) e ≤ virtualTieMaxRate rMean₁ hTied var rtt₁ σ) :
    ∀ e ∈ Tied, normMaxRate G rPrev var rtt (σ_tie e) e ≤ normMinRate G rPrev var rtt σ_k e_k :=
  fun e he ↦ (hcap e he).trans hsep

/-- When all tied edges share identical variance `v₀` and RTT `rtt₁`, `virtualTieMaxRate` equals
`normMaxRate` on every tied edge, so `virtualTieMaxRate ≤ normMinRate ... σ_k e_k` directly
separates every tied edge with the same `σ`. -/
theorem virtualTieMaxRate_eq_normMaxRate_of_const_var (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {rMean₁ v₀ : ℝ} {Tied : Finset (Sym2 V)}
    (hTied : Tied.Nonempty) {rtt₁ : ℕ} (σ : ℝ)
    (hmean : ∀ e ∈ Tied, normMeanRate G rPrev rtt e = rMean₁)
    (hvar : ∀ e ∈ Tied, var e = v₀) (hrtt : ∀ e ∈ Tied, rtt e = rtt₁)
    {e : Sym2 V} (he : e ∈ Tied) :
    normMaxRate G rPrev var rtt σ e = virtualTieMaxRate rMean₁ hTied var rtt₁ σ := by
  have hinf : Tied.inf' hTied var = v₀ := by
    apply le_antisymm
    · exact (Finset.inf'_le var he).trans (le_of_eq (hvar e he))
    · exact Finset.le_inf' hTied var fun e' he' ↦ le_of_eq (hvar e' he').symm
  rw [normMaxRate_def, virtualTieMaxRate_def, hmean e he, hvar e he, hrtt e he, hinf]

/-- Multi-path shared edge deviation parameter `σ_i = min_{e_j ∈ J} σ_path e_j` (L354),
maximizing `r_i^{min}(σ_i)` across all cut edges `e_j ∈ J` whose paths share `e_i`. -/
def sharedEdgeSigma (J : Finset (Sym2 V)) (hJ : J.Nonempty) (σ_path : Sym2 V → ℝ) : ℝ :=
  J.inf' hJ σ_path

theorem sharedEdgeSigma_def (J : Finset (Sym2 V)) (hJ : J.Nonempty) (σ_path : Sym2 V → ℝ) :
    sharedEdgeSigma J hJ σ_path = J.inf' hJ σ_path := by rfl

lemma sharedEdgeSigma_nonneg {J : Finset (Sym2 V)} (hJ : J.Nonempty) {σ_path : Sym2 V → ℝ}
    (hnonneg : ∀ e_j ∈ J, 0 ≤ σ_path e_j) :
    0 ≤ sharedEdgeSigma J hJ σ_path :=
  Finset.le_inf' hJ σ_path hnonneg

/-- Choosing `σ_i = sharedEdgeSigma J hJ σ_path` maximizes `normMinRate` over `J` and guarantees
`targetMax e_j ≤ normMinRate ... σ_i e_i` for every cut edge `e_j ∈ J` simultaneously (L354). -/
theorem normMinRate_sharedEdgeSigma_ge (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {J : Finset (Sym2 V)} (hJ : J.Nonempty)
    (σ_path : Sym2 V → ℝ) (e_i : Sym2 V) {e_j : Sym2 V} (hej : e_j ∈ J) :
    normMinRate G rPrev var rtt (σ_path e_j) e_i ≤
      normMinRate G rPrev var rtt (sharedEdgeSigma J hJ σ_path) e_i := by
  rw [normMinRate_def, normMinRate_def, sharedEdgeSigma_def]
  have hle : J.inf' hJ σ_path ≤ σ_path e_j := Finset.inf'_le σ_path hej
  have hfac : 0 ≤ Real.sqrt (var e_i) / (rtt e_i : ℝ) := by positivity
  have hmul : J.inf' hJ σ_path * Real.sqrt (var e_i) / (rtt e_i : ℝ) ≤
      σ_path e_j * Real.sqrt (var e_i) / (rtt e_i : ℝ) := by
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_right hle hfac
  linarith

theorem sharedEdgeSigma_separates_all (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {J : Finset (Sym2 V)} (hJ : J.Nonempty)
    {σ_path targetMax : Sym2 V → ℝ} (e_i : Sym2 V)
    (hsep : ∀ e_j ∈ J, targetMax e_j ≤ normMinRate G rPrev var rtt (σ_path e_j) e_i) :
    ∀ e_j ∈ J, targetMax e_j ≤
      normMinRate G rPrev var rtt (sharedEdgeSigma J hJ σ_path) e_i :=
  fun e_j hej ↦ (hsep e_j hej).trans
    (normMinRate_sharedEdgeSigma_ge G rPrev var rtt hJ σ_path e_i hej)

private def pathFourGraph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      cases h1⟩

private theorem pathFourGraph_adj (u v : Fin 4) :
    pathFourGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl

private instance instDecidableRelPathFourGraphAdj : DecidableRel pathFourGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (pathFourGraph_adj u v).symm

private lemma pathFourGraph_edgeFinset :
    pathFourGraph.edgeFinset = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathFourGraph_adj]
    fin_cases u <;> fin_cases v <;> simp

/-- **Sorting-order counterexample (Section VI-A, L329 erratum)**: on a 3-edge path
`0 - 1 - 2 - 3` with valid Bernoulli link parameters, `r₁^{mean} < r₂^{mean} < r₃^{mean}` yet
`r₃^{min}(1) < r₂^{min}(1)`. Sorting `{e₂, e₃}` by initial `r_i^{min}(1)` processes `e₃` before
`e₂`, setting `r₁^{max}` to `(r₁^{mean} + r₃^{mean}) / 2 > r₂^{mean}`, which forces `σ₂ < 0` on
`e₂` (and whenever `r₂^{mean} < r₁^{mean}`, `midpointSigma` itself is strictly negative). -/
theorem minRate_sort_order_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (_ : Fintype G.edgeSet) (p : Sym2 (Fin 4) → ℝ)
      (rtt : Sym2 (Fin 4) → ℕ),
      (∀ e ∈ G.edgeSet, 0 ≤ p e ∧ p e ≤ 1) ∧ (∀ e ∈ G.edgeSet, 0 < rtt e) ∧
      normMeanRate G (linkMeanBase p) rtt s(0, 1) <
        normMeanRate G (linkMeanBase p) rtt s(1, 2) ∧
      normMeanRate G (linkMeanBase p) rtt s(1, 2) <
        normMeanRate G (linkMeanBase p) rtt s(2, 3) ∧
      normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(2, 3) <
        normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(1, 2) ∧
      normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(2, 3) <
        normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 1) ∧
      normMeanRate G (linkMeanBase p) rtt s(1, 2) <
        (normMeanRate G (linkMeanBase p) rtt s(0, 1) +
          normMeanRate G (linkMeanBase p) rtt s(2, 3)) / 2 ∧
      midpointSigma (normMeanRate G (linkMeanBase p) rtt s(1, 2))
        (normMeanRate G (linkMeanBase p) rtt s(0, 1))
        (linkVar p rtt s(0, 1)) (rtt s(0, 1)) < 0 := by
  let G : SimpleGraph (Fin 4) := pathFourGraph
  let p : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) then 1 / 2 else if e = s(1, 2) then 49 / 100 else 979 / 1000
  let rtt : Sym2 (Fin 4) → ℕ := fun e ↦ if e = s(2, 3) then 4 else 100
  have he01 : s((0 : Fin 4), 1) ∈ G.edgeFinset := by
    rw [pathFourGraph_edgeFinset]; simp
  have hmaxRtt : maxRtt G rtt = 100 := by
    apply le_antisymm
    · obtain ⟨e, _, hmax⟩ := exists_mem_maxRtt_eq G ⟨s((0 : Fin 4), 1), he01⟩ rtt
      rw [← hmax]; dsimp [rtt]; split_ifs <;> omega
    · have h100 : rtt s((0 : Fin 4), 1) = 100 := by simp [rtt]
      rw [← h100]; exact le_maxRtt_of_mem G he01
  have hmean01 : normMeanRate G (linkMeanBase p) rtt s(0, 1) = 1 / 2 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hmean12 : normMeanRate G (linkMeanBase p) rtt s(1, 2) = 51 / 100 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hmean23 : normMeanRate G (linkMeanBase p) rtt s(2, 3) = 525 / 1000 := by
    simp [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p, rtt]; norm_num
  have hvar01 : linkVar p rtt s(0, 1) = 25 := by
    simp [linkVar_def, p, rtt]; norm_num
  have hvar12 : linkVar p rtt s(1, 2) = 2499 / 100 := by
    simp [linkVar_def, p, rtt]; norm_num
  have hvar23 : linkVar p rtt s(2, 3) = 82236 / 1000000 := by
    simp [linkVar_def, p, rtt]; norm_num
  have hsqrt25 : Real.sqrt 25 = 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have hmax01 : normMaxRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(0, 1) = 55 / 100 := by
    simp only [normMaxRate_def, hmean01, hvar01, hsqrt25, rtt,
      show s((0 : Fin 4), 1) ≠ s(2, 3) by simp, ↓reduceIte, Nat.cast_ofNat, one_mul]
    norm_num
  have hmin12_gt : (46 / 100 : ℝ) <
      normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(1, 2) := by
    simp only [normMinRate_def, hmean12, hvar12, rtt,
      show s((1 : Fin 4), 2) ≠ s(2, 3) by simp, ↓reduceIte, Nat.cast_ofNat, one_mul]
    have hsq : Real.sqrt (2499 / 100) < 5 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hmin23_lt :
      normMinRate G (linkMeanBase p) (linkVar p rtt) rtt 1 s(2, 3) ≤ 455 / 1000 := by
    simp only [normMinRate_def, hmean23, hvar23, rtt, ↓reduceIte, Nat.cast_ofNat, one_mul]
    have hsq : 28 / 100 ≤ Real.sqrt (82236 / 1000000) := by
      rw [show (28 / 100 : ℝ) = Real.sqrt ((28 / 100) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hdiv : (28 / 100 : ℝ) / 4 ≤ Real.sqrt (82236 / 1000000) / 4 :=
      div_le_div_of_nonneg_right hsq (by norm_num)
    calc
      (525 / 1000 : ℝ) - Real.sqrt (82236 / 1000000) / 4
        ≤ 525 / 1000 - (28 / 100) / 4 := sub_le_sub_left hdiv _
      _ = 455 / 1000 := by norm_num
  have hmid_neg :
      midpointSigma (normMeanRate G (linkMeanBase p) rtt s(1, 2))
        (normMeanRate G (linkMeanBase p) rtt s(0, 1))
        (linkVar p rtt s(0, 1)) (rtt s(0, 1)) < 0 := by
    simp only [midpointSigma_def, hmean12, hmean01, hvar01, hsqrt25, rtt,
      show s((0 : Fin 4), 1) ≠ s(2, 3) by simp, ↓reduceIte, Nat.cast_ofNat]
    norm_num
  refine ⟨G, inferInstance, p, rtt,
    fun e _ ↦ by dsimp [p]; split_ifs <;> norm_num,
    fun e _ ↦ by dsimp [rtt]; split_ifs <;> omega,
    ?_, ?_, ?_, ?_, ?_, hmid_neg⟩ <;> linarith

end StabilityForcingAlgorithm

section ComplexityAndAsymptotics

variable {V : Type*}

/-- Computable step counter `2 * (|V| + |E|) + 2 * (|E| * |MC|)` for the stability-forcing
algorithm: two DFS traversals (`2 * (|V| + |E|)`) plus bottleneck scan and `σ` updates across
cut edges (`2 * |E| * |MC|`) (Section VI-B, L359–365). -/
def stabilityAlgorithmSteps (numV numE numMC : ℕ) : ℕ :=
  2 * (numV + numE) + 2 * (numE * numMC)

theorem stabilityAlgorithmSteps_def (numV numE numMC : ℕ) :
    stabilityAlgorithmSteps numV numE numMC = 2 * (numV + numE) + 2 * (numE * numMC) := by rfl

/-- `O(|E|^2 + |V|)` upper bound on `stabilityAlgorithmSteps` whenever `numMC ≤ numE`. -/
theorem stabilityAlgorithmSteps_le {numV numE numMC : ℕ} (hMC : numMC ≤ numE) :
    stabilityAlgorithmSteps numV numE numMC ≤ 2 * numV + 2 * numE + 2 * numE ^ 2 ∧
      stabilityAlgorithmSteps numV numE numMC ≤ 4 * (numE ^ 2 + numV) := by
  rw [stabilityAlgorithmSteps_def]
  have hmul : numE * numMC ≤ numE ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left numE hMC
  have he : numE ≤ numE ^ 2 := by
    cases numE with
    | zero => simp
    | succ n =>
      rw [sq]
      exact Nat.le_mul_self (n + 1)
  omega

/-- Graph-level `O(|E|^2 + |V|)` step bound for any subset `MC ⊆ G.edgeFinset`. -/
theorem stabilityAlgorithmSteps_graph_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {MC : Finset (Sym2 V)} (hMC : MC ⊆ G.edgeFinset) :
    stabilityAlgorithmSteps (Fintype.card V) G.edgeFinset.card MC.card ≤
      4 * (G.edgeFinset.card ^ 2 + Fintype.card V) :=
  (stabilityAlgorithmSteps_le (Finset.card_le_card hMC)).2

/-- Sum of adjusted normalized single-link upper rates across cut `MC` under parameters `σ`. -/
noncomputable def adjustedCutMaxRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : Sym2 V → ℝ)
    (MC : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ MC, normMaxRate G rPrev var rtt (σ e) e

theorem adjustedCutMaxRate_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : Sym2 V → ℝ)
    (MC : Finset (Sym2 V)) :
    adjustedCutMaxRate G rPrev var rtt σ MC =
      ∑ e ∈ MC, normMaxRate G rPrev var rtt (σ e) e := by rfl

/-- Aggregate cut upper rate with per-link adjusted deviation parameters `σ`. -/
noncomputable def adjustedCutAggregateMaxRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : Sym2 V → ℝ)
    (MC : Finset (Sym2 V)) : ℝ :=
  cutMeanRate G rPrev rtt MC +
    Real.sqrt (∑ e ∈ MC, (σ e) ^ 2 * var e) / (∑ e ∈ MC, (rtt e : ℝ))

theorem adjustedCutAggregateMaxRate_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) (σ : Sym2 V → ℝ)
    (MC : Finset (Sym2 V)) :
    adjustedCutAggregateMaxRate G rPrev var rtt σ MC =
      cutMeanRate G rPrev rtt MC +
        Real.sqrt (∑ e ∈ MC, (σ e) ^ 2 * var e) / (∑ e ∈ MC, (rtt e : ℝ)) := by rfl

theorem cutMeanRate_le_adjustedCutMaxRate (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {σ : Sym2 V → ℝ} {MC : Finset (Sym2 V)}
    (hσ : ∀ e ∈ MC, 0 ≤ σ e) :
    cutMeanRate G rPrev rtt MC ≤ adjustedCutMaxRate G rPrev var rtt σ MC := by
  rw [cutMeanRate_def, adjustedCutMaxRate_def]
  exact Finset.sum_le_sum fun e he ↦ normMeanRate_le_normMaxRate G (hσ e he) e

/-- **Worst-case throughput gap bound (`\ref{theorem:worstCase}`, L370–379)**: when every edge
`e ∈ MC` is tuned against a competing path edge whose normalized mean rate lies within
`[normMeanRate e, normMeanRate e + ε]` (`0 ≤ ε`), the adjusted upper cut rate satisfies
`0 ≤ adjustedCutMaxRate - etaMean ≤ |MC| * (ε / 2)`. -/
theorem worstCase_etaMax_sub_etaMean_le [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} {S₀ : Finset V}
    (hMin : IsMinCut G s d (normMeanRate G rPrev rtt) S₀)
    {ε : ℝ} {rComp : Sym2 V → ℝ}
    (hcomp_lo : ∀ e ∈ cutEdges G S₀, normMeanRate G rPrev rtt e ≤ rComp e)
    (hcomp_hi : ∀ e ∈ cutEdges G S₀, rComp e ≤ normMeanRate G rPrev rtt e + ε)
    (hvar : ∀ e ∈ cutEdges G S₀, 0 < var e)
    (hrtt : ∀ e ∈ cutEdges G S₀, 0 < rtt e) :
    let σ := fun e ↦ midpointSigma (normMeanRate G rPrev rtt e) (rComp e) (var e) (rtt e)
    0 ≤ adjustedCutMaxRate G rPrev var rtt σ (cutEdges G S₀) - etaMean G rPrev rtt s d ∧
      adjustedCutMaxRate G rPrev var rtt σ (cutEdges G S₀) - etaMean G rPrev rtt s d ≤
        ((cutEdges G S₀).card : ℝ) * (ε / 2) := by
  intro σ
  have hMin' := (isMinCut_iff_sum G s d (normMeanRate G rPrev rtt) S₀).mp hMin
  have hsd : s ≠ d := fun h ↦ by
    have hadm := (isAdmissibleCut_iff s d S₀).mp hMin'.1
    exact hadm.2 (h ▸ hadm.1)
  have heta : etaMean G rPrev rtt s d = cutMeanRate G rPrev rtt (cutEdges G S₀) := by
    apply le_antisymm (etaMean_le_cutMeanRate G rPrev rtt hMin'.1)
    obtain ⟨T, hT, hTeq⟩ := exists_admissibleCut_eq_etaMean G rPrev rtt hsd
    rw [← hTeq, cutMeanRate_def, cutMeanRate_def]
    exact hMin'.2 T hT
  rw [heta]
  refine ⟨sub_nonneg.mpr (cutMeanRate_le_adjustedCutMaxRate G rPrev var rtt
    fun e he ↦ midpointSigma_nonneg (hcomp_lo e he) (var e) (rtt e)), ?_⟩
  rw [adjustedCutMaxRate_def, cutMeanRate_def, ← Finset.sum_sub_distrib]
  have hterm : ∀ e ∈ cutEdges G S₀,
      normMaxRate G rPrev var rtt (σ e) e - normMeanRate G rPrev rtt e ≤ ε / 2 := by
    intro e he
    rw [normMaxRate_def]
    have hsq_pos : 0 < Real.sqrt (var e) := Real.sqrt_pos.mpr (hvar e he)
    have hr_pos : (0 : ℝ) < rtt e := Nat.cast_pos.mpr (hrtt e he)
    have heq : σ e * Real.sqrt (var e) / (rtt e : ℝ) =
        (rComp e - normMeanRate G rPrev rtt e) / 2 := by
      dsimp [σ]
      rw [midpointSigma_def]
      field_simp [hsq_pos.ne', hr_pos.ne']
    linarith [hcomp_hi e he]
  calc
    ∑ e ∈ cutEdges G S₀, (normMaxRate G rPrev var rtt (σ e) e - normMeanRate G rPrev rtt e)
      ≤ ∑ _ ∈ cutEdges G S₀, (ε / 2) := Finset.sum_le_sum hterm
    _ = ((cutEdges G S₀).card : ℝ) * (ε / 2) := by simp

/-- **Worst-case asymptotic convergence (`\ref{theorem:worstCase}`, L370–375)**: under the exact
worst-case perturbation `r_j^{mean} = r_i^{mean} + ε` (`ε > 0`) on every edge of `MC(t⁻)`, the
adjusted maximum throughput converges to `η^{mean}` as `ε → 0⁺`. -/
theorem tendsto_worstCase_adjustedCutMaxRate [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} {S₀ : Finset V}
    (hMin : IsMinCut G s d (normMeanRate G rPrev rtt) S₀)
    (hvar : ∀ e ∈ cutEdges G S₀, 0 < var e)
    (hrtt : ∀ e ∈ cutEdges G S₀, 0 < rtt e) :
    Tendsto
      (fun ε : ℝ ↦ adjustedCutMaxRate G rPrev var rtt
        (fun e ↦ midpointSigma (normMeanRate G rPrev rtt e)
          (normMeanRate G rPrev rtt e + ε) (var e) (rtt e))
        (cutEdges G S₀))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (etaMean G rPrev rtt s d)) := by
  let g : ℝ → ℝ := fun ε ↦ etaMean G rPrev rtt s d + ((cutEdges G S₀).card : ℝ) * (ε / 2)
  have hg_tend : Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (nhds (etaMean G rPrev rtt s d)) := by
    have hcont : Continuous g := by fun_prop
    have hg0 : g 0 = etaMean G rPrev rtt s d := by simp [g]
    rw [← hg0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tend ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hb := worstCase_etaMax_sub_etaMean_le G rPrev var rtt hMin
      (rComp := fun e ↦ normMeanRate G rPrev rtt e + ε)
      (fun _ _ ↦ by linarith) (fun _ _ ↦ le_rfl) hvar hrtt
    dsimp only at hb
    linarith [hb.1]
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hb := worstCase_etaMax_sub_etaMean_le G rPrev var rtt hMin
      (rComp := fun e ↦ normMeanRate G rPrev rtt e + ε)
      (fun _ _ ↦ by linarith) (fun _ _ ↦ le_rfl) hvar hrtt
    dsimp only at hb
    dsimp only [g]
    linarith [hb.2]

end ComplexityAndAsymptotics

section MinCutInvariance

variable {V : Type*}

/-- **Minimum-cut invariance on edge-disjoint paths (Section VI-B, L390–396)**: on a family of
pairwise edge-disjoint `s`–`d` paths covering `cutEdges G S₀` with one cut edge `e₀ i` per path,
if `0 ≤ normMeanRate` on all edges and `normMeanRate ... (e₀ i) ≤ normMeanRate ... e` for every
other edge `e` on `P i`, then `S₀` remains a minimum cut under `normMeanRate`. -/
theorem disjointPaths_mean_minCut_invariant [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s d : V} (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {S₀ : Finset V}
    (hS₀ : IsAdmissibleCut s d S₀) {ι : Type*} [Fintype ι] (P : ι → G.Path s d)
    (hdisj : Pairwise fun i j ↦ ∀ e, e ∈ (P i).1.edges → e ∉ (P j).1.edges)
    (e₀ : ι → Sym2 V) (he₀_path : ∀ i, e₀ i ∈ (P i).1.edges)
    (he₀_cut : ∀ i, e₀ i ∈ cutEdges G S₀) (hcov : cutEdges G S₀ ⊆ Finset.univ.image e₀)
    (hnonneg : ∀ e ∈ G.edgeSet, 0 ≤ normMeanRate G rPrev rtt e)
    (hdom : ∀ i, ∀ e ∈ (P i).1.edges,
      normMeanRate G rPrev rtt (e₀ i) ≤ normMeanRate G rPrev rtt e) :
    IsMinCut G s d (normMeanRate G rPrev rtt) S₀ := by
  let w := normMeanRate G rPrev rtt
  have hstab := disjointPaths_bottleNeck_stable G hS₀ P hdisj e₀ he₀_path he₀_cut hcov hnonneg
    fun i e hep _ ↦ hdom i e hep
  obtain ⟨S, hSmin, hSeq⟩ :=
    (isMinCutStable_def G s d w w (cutEdges G S₀)).mp hstab (edgeSupported G w)
      (isValidRealization_edgeSupported fun _ _ ↦ ⟨le_rfl, le_rfl⟩)
  rw [isMinCut_iff_sum] at hSmin ⊢
  refine ⟨hS₀, fun T hT ↦ ?_⟩
  have hle := hSmin.2 T hT
  have hsum_eq : ∀ U : Finset V,
      ∑ e ∈ cutEdges G U, edgeSupported G w e = ∑ e ∈ cutEdges G U, w e := fun U ↦
    Finset.sum_congr rfl fun e he ↦
      edgeSupported_apply_of_mem w (SimpleGraph.mem_edgeFinset.mp (cutEdges_subset_edgeFinset U he))
  rw [hsum_eq S, hsum_eq T, hSeq] at hle
  exact hle

/-- **Bottleneck violation criterion (L395)**: if an admissible cut `T` replaces a cut edge
`e_j ∈ cutEdges G S₀` with an edge `e ∉ cutEdges G S₀` satisfying
`normMeanRate e < normMeanRate e_j`, then
`cutMeanRate ... (cutEdges G T) < cutMeanRate ... (cutEdges G S₀)` and `S₀` is no longer a
minimum cut. -/
theorem not_isMinCut_of_strictly_smaller_replacement [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (rPrev : Sym2 V → ℝ) (rtt : Sym2 V → ℕ)
    {s d : V} {S₀ T : Finset V}
    (hT : IsAdmissibleCut s d T) {e_j e : Sym2 V}
    (hej : e_j ∈ cutEdges G S₀) (he_not : e ∉ cutEdges G S₀)
    (hrep : cutEdges G T = insert e ((cutEdges G S₀).erase e_j))
    (hlt : normMeanRate G rPrev rtt e < normMeanRate G rPrev rtt e_j) :
    cutMeanRate G rPrev rtt (cutEdges G T) < cutMeanRate G rPrev rtt (cutEdges G S₀) ∧
      ¬ IsMinCut G s d (normMeanRate G rPrev rtt) S₀ := by
  have he_not_erase : e ∉ (cutEdges G S₀).erase e_j :=
    fun hmem ↦ he_not (Finset.mem_of_mem_erase hmem)
  have hsum_T : cutMeanRate G rPrev rtt (cutEdges G T) =
      normMeanRate G rPrev rtt e +
        ∑ x ∈ (cutEdges G S₀).erase e_j, normMeanRate G rPrev rtt x := by
    rw [cutMeanRate_def, hrep, Finset.sum_insert he_not_erase]
  have hsum_S0 : cutMeanRate G rPrev rtt (cutEdges G S₀) =
      normMeanRate G rPrev rtt e_j +
        ∑ x ∈ (cutEdges G S₀).erase e_j, normMeanRate G rPrev rtt x := by
    rw [cutMeanRate_def, ← Finset.add_sum_erase _ _ hej]
  have hcut_lt : cutMeanRate G rPrev rtt (cutEdges G T) <
      cutMeanRate G rPrev rtt (cutEdges G S₀) := by linarith
  refine ⟨hcut_lt, fun hMin ↦ ?_⟩
  have hle := ((isMinCut_iff_sum G s d (normMeanRate G rPrev rtt) S₀).mp hMin).2 T hT
  rw [← cutMeanRate_def, ← cutMeanRate_def] at hle
  linarith

private lemma wheatstone_edgeFinset_local :
    wheatstoneGraph.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, wheatstoneGraph_adj]
    fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_admissible_local {S : Finset (Fin 4)}
    (hS : IsAdmissibleCut (0 : Fin 4) 3 S) :
    S = {0} ∨ S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 1, 2} := by
  rw [isAdmissibleCut_iff] at hS
  by_cases h1 : (1 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S
  · right; right; right; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]
  · right; left; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]
  · right; right; left; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]
  · left; ext x; fin_cases x <;> simp [hS.1, hS.2, h1, h2]

private lemma wheatstone_cutEdges_0_local :
    cutEdges wheatstoneGraph {0} = {s(0, 1), s(0, 2)} := by
  ext e; rw [mem_cutEdges_iff, wheatstone_edgeFinset_local]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_cutEdges_01_local :
    cutEdges wheatstoneGraph {0, 1} = {s(0, 2), s(1, 2), s(1, 3)} := by
  ext e; rw [mem_cutEdges_iff, wheatstone_edgeFinset_local]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_cutEdges_02_local :
    cutEdges wheatstoneGraph {0, 2} = {s(0, 1), s(1, 2), s(2, 3)} := by
  ext e; rw [mem_cutEdges_iff, wheatstone_edgeFinset_local]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

private lemma wheatstone_cutEdges_012_local :
    cutEdges wheatstoneGraph {0, 1, 2} = {s(1, 3), s(2, 3)} := by
  ext e; rw [mem_cutEdges_iff, wheatstone_edgeFinset_local]
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.crosses_mk_iff]; fin_cases u <;> fin_cases v <;> simp

/-- **General-graph counterexample to minimum-cut invariance (Section VI-B, L390–396 erratum)**:
on `wheatstoneGraph` (`s = 0`, `d = 3`, uniform `RTT = 1`), `S₀ = {0, 1}` with cut edges
`MC = {s(0, 2), s(1, 2), s(1, 3)}` is the unique minimum cut under `p₁`, and after updating to `p₂`
every edge `e_i` in the graph (hence on every `0`–`3` path through `e_j ∈ MC`) still satisfies
`normMeanRate e_j ≤ normMeanRate e_i`, yet `{0}` has strictly smaller mean cut rate than `{0, 1}`
so `S₀` is no longer a minimum cut. -/
theorem generalGraph_mean_minCut_not_invariant_counterexample :
    ∃ (p₁ p₂ : Sym2 (Fin 4) → ℝ) (rtt : Sym2 (Fin 4) → ℕ),
      (∀ e ∈ wheatstoneGraph.edgeSet, 0 ≤ p₁ e ∧ p₁ e ≤ 1) ∧
      (∀ e ∈ wheatstoneGraph.edgeSet, 0 ≤ p₂ e ∧ p₂ e ≤ 1) ∧
      (∀ e ∈ wheatstoneGraph.edgeSet, 0 < rtt e) ∧
      IsMinCut wheatstoneGraph 0 3 (normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt) {0, 1} ∧
      (∀ e_j ∈ cutEdges wheatstoneGraph {0, 1}, ∀ e_i ∈ wheatstoneGraph.edgeSet,
        normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt e_j ≤
          normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt e_i) ∧
      cutMeanRate wheatstoneGraph (linkMeanBase p₂) rtt (cutEdges wheatstoneGraph {0}) <
        cutMeanRate wheatstoneGraph (linkMeanBase p₂) rtt (cutEdges wheatstoneGraph {0, 1}) ∧
      ¬ IsMinCut wheatstoneGraph 0 3
        (normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt) {0, 1} := by
  let p₁ : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(2, 3) then 0 else 7 / 10
  let p₂ : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) ∨ e = s(2, 3) then 6 / 10 else 7 / 10
  let rtt : Sym2 (Fin 4) → ℕ := fun _ ↦ 1
  have hmaxRtt : maxRtt wheatstoneGraph rtt = 1 := by
    apply le_antisymm
    · obtain ⟨e, _, hmax⟩ := exists_mem_maxRtt_eq wheatstoneGraph
        (⟨s((0 : Fin 4), 1), by rw [wheatstone_edgeFinset_local]; simp⟩ :
          wheatstoneGraph.edgeFinset.Nonempty) rtt
      rw [← hmax]
    · exact le_maxRtt_of_mem wheatstoneGraph (rtt := rtt) (e := s((0 : Fin 4), 1))
        (by rw [wheatstone_edgeFinset_local]; simp)
  have hmean₁ : ∀ e, normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt e =
      if e = s(0, 1) ∨ e = s(2, 3) then 1 else 3 / 10 := by
    intro e
    simp only [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p₁, rtt,
      Nat.cast_one, div_one]
    split_ifs <;> norm_num
  have hmean₂ : ∀ e, normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt e =
      if e = s(0, 1) ∨ e = s(2, 3) then 4 / 10 else 3 / 10 := by
    intro e
    simp only [normMeanRate_def, linkMeanBase_def, rttFactor_def, hmaxRtt, p₂, rtt,
      Nat.cast_one, div_one]
    split_ifs <;> norm_num
  have hmean₁_01 : normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt s(0, 1) = 1 := by
    rw [hmean₁]; simp
  have hmean₁_23 : normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt s(2, 3) = 1 := by
    rw [hmean₁]; simp
  have hmean₁_02 : normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt s(0, 2) = 3 / 10 := by
    rw [hmean₁, ite_eq_right_iff.mpr (by simp)]
  have hmean₁_12 : normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt s(1, 2) = 3 / 10 := by
    rw [hmean₁, ite_eq_right_iff.mpr (by simp)]
  have hmean₁_13 : normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt s(1, 3) = 3 / 10 := by
    rw [hmean₁, ite_eq_right_iff.mpr (by simp)]
  have hmin₁ : IsMinCut wheatstoneGraph 0 3
      (normMeanRate wheatstoneGraph (linkMeanBase p₁) rtt) {0, 1} := by
    rw [isMinCut_iff_sum]
    refine ⟨(isAdmissibleCut_iff _ _ _).mpr ⟨by simp, by simp⟩, fun T hT ↦ ?_⟩
    rw [wheatstone_cutEdges_01_local, Finset.sum_insert (by simp), Finset.sum_pair (by simp),
      hmean₁_02, hmean₁_12, hmean₁_13]
    rcases wheatstone_admissible_local hT with rfl | rfl | rfl | rfl
    · rw [wheatstone_cutEdges_0_local, Finset.sum_pair (by simp), hmean₁_01, hmean₁_02]; norm_num
    · rw [wheatstone_cutEdges_01_local, Finset.sum_insert (by simp), Finset.sum_pair (by simp),
        hmean₁_02, hmean₁_12, hmean₁_13]
    · rw [wheatstone_cutEdges_02_local, Finset.sum_insert (by simp), Finset.sum_pair (by simp),
        hmean₁_01, hmean₁_12, hmean₁_23]; norm_num
    · rw [wheatstone_cutEdges_012_local, Finset.sum_pair (by simp), hmean₁_13, hmean₁_23]; norm_num
  have hdom₂ : ∀ e_j ∈ cutEdges wheatstoneGraph {0, 1}, ∀ e_i ∈ wheatstoneGraph.edgeSet,
      normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt e_j ≤
        normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt e_i := by
    intro e_j hej e_i _
    rw [wheatstone_cutEdges_01_local] at hej
    have hej_val : normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt e_j = 3 / 10 := by
      rw [hmean₂]
      rcases Finset.mem_insert.mp hej with rfl | hmem
      · simp
      · rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · simp
        · rw [Finset.mem_singleton.mp hmem']; simp
    rw [hej_val, hmean₂]
    split_ifs <;> norm_num
  have hlt₂ :
      cutMeanRate wheatstoneGraph (linkMeanBase p₂) rtt (cutEdges wheatstoneGraph {0}) <
        cutMeanRate wheatstoneGraph (linkMeanBase p₂) rtt (cutEdges wheatstoneGraph {0, 1}) := by
    rw [cutMeanRate_def, cutMeanRate_def, wheatstone_cutEdges_0_local,
      wheatstone_cutEdges_01_local, Finset.sum_pair (by simp), Finset.sum_insert (by simp),
      Finset.sum_pair (by simp)]
    simp only [hmean₂]; split_ifs <;> norm_num
  have hnot₂ : ¬ IsMinCut wheatstoneGraph 0 3
      (normMeanRate wheatstoneGraph (linkMeanBase p₂) rtt) {0, 1} := by
    intro hMin
    have h0adm : IsAdmissibleCut (0 : Fin 4) 3 {0} :=
      (isAdmissibleCut_iff _ _ _).mpr ⟨Finset.mem_singleton_self _, by simp⟩
    have hle := ((isMinCut_iff_sum _ _ _ _ _).mp hMin).2 {0} h0adm
    rw [← cutMeanRate_def, ← cutMeanRate_def] at hle
    linarith
  exact ⟨p₁, p₂, rtt,
    fun e _ ↦ by dsimp [p₁]; split_ifs <;> norm_num,
    fun e _ ↦ by dsimp [p₂]; split_ifs <;> norm_num,
    fun e _ ↦ by dsimp [rtt]; omega,
    hmin₁, hdom₂, hlt₂, hnot₂⟩

end MinCutInvariance

section AchievabilityARRLNC

/-- AR-RLNC group linear encoding `E_t^i = ∑_{j=1}^n ρ_{t,j}^i P_{(i-1)n + j}` (Section VII,
L418) represented as matrix-vector multiplication `R *ᵥ P` over a commutative ring `F`. -/
def arRlncGroupEncode {n : ℕ} {F : Type*} [CommRing F]
    (R : Matrix (Fin n) (Fin n) F) (P : Fin n → F) : Fin n → F :=
  R.mulVec P

theorem arRlncGroupEncode_def {n : ℕ} {F : Type*} [CommRing F]
    (R : Matrix (Fin n) (Fin n) F) (P : Fin n → F) :
    arRlncGroupEncode R P = R.mulVec P := by rfl

@[simp]
theorem arRlncGroupEncode_apply {n : ℕ} {F : Type*} [CommRing F]
    (R : Matrix (Fin n) (Fin n) F) (P : Fin n → F) (t : Fin n) :
    arRlncGroupEncode R P t = ∑ j : Fin n, R t j * P j := by
  rw [arRlncGroupEncode_def, Matrix.mulVec, dotProduct]

/-- **AR-RLNC group decodability (Section VII, L412, L420)**: once `n` coded packets with
nonsingular coefficient matrix (`IsUnit R.det`) arrive for group `I`, multiplying by `R⁻¹`
uniquely recovers the `n` source packets `P`. -/
theorem arRlnc_group_decodable {n : ℕ} {F : Type*} [CommRing F]
    {R : Matrix (Fin n) (Fin n) F} (hdet : IsUnit R.det) (P : Fin n → F) :
    R⁻¹.mulVec (arRlncGroupEncode R P) = P ∧
      ∀ P', arRlncGroupEncode R P' = arRlncGroupEncode R P → P' = P := by
  have hinv : R⁻¹.mulVec (arRlncGroupEncode R P) = P := by
    rw [arRlncGroupEncode_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hdet,
      Matrix.one_mulVec]
  refine ⟨hinv, fun P' hEq ↦ ?_⟩
  have h1 := congr_arg R⁻¹.mulVec hEq
  rw [hinv] at h1
  have hinv' : R⁻¹.mulVec (arRlncGroupEncode R P') = P' := by
    rw [arRlncGroupEncode_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hdet,
      Matrix.one_mulVec]
  rwa [hinv'] at h1

/-- Zero-padded packet sequence of length `μ * n` formed from `N` source packets `P : Fin N → F`
(`L414`: when `μ * n ≠ N`, zero padding is applied beyond index `N`). -/
def arRlncZeroPad {N μ n : ℕ} {F : Type*} [Zero F] (P : Fin N → F)
    (i : Fin μ) (j : Fin n) : F :=
  if h : i.val * n + j.val < N then P ⟨i.val * n + j.val, h⟩ else 0

/-- Group-partition index `(i, j) ↦ i * n + j` covering every packet `k < N` whenever
`N ≤ μ * n` and `0 < n` (L414). -/
theorem arRlnc_group_partition_index {N μ n : ℕ} (hn : 0 < n) (hN : N ≤ μ * n) :
    (∀ k : Fin N, ∃ (i : Fin μ) (j : Fin n), i.val * n + j.val = k.val) ∧
      Function.Injective (fun p : Fin μ × Fin n ↦ p.1.val * n + p.2.val) := by
  refine ⟨fun k ↦ ?_, fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq ↦ ?_⟩
  · have hdiv : k.val / n < μ := by
      rw [Nat.div_lt_iff_lt_mul hn]
      exact lt_of_lt_of_le k.isLt hN
    refine ⟨⟨k.val / n, hdiv⟩, ⟨k.val % n, Nat.mod_lt k.val hn⟩, ?_⟩
    simpa [Nat.mul_comm] using Nat.div_add_mod k.val n
  · dsimp only at hEq
    have hj : j₁.val = j₂.val := by
      have hmod := congr_arg (· % n) hEq
      rw [add_comm (i₁.val * n), add_comm (i₂.val * n)] at hmod
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₁.isLt,
        Nat.mod_eq_of_lt j₂.isLt] at hmod
      exact hmod
    have hi : i₁.val = i₂.val := by
      have hdiv := congr_arg (· / n) hEq
      rw [add_comm (i₁.val * n), add_comm (i₂.val * n)] at hdiv
      simp only [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j₁.isLt,
        Nat.div_eq_of_lt j₂.isLt, zero_add] at hdiv
      exact hdiv
    exact Prod.ext (Fin.ext hi) (Fin.ext hj)

/-- Group bit payload `(l + δ) * n` for packet length `l`, metadata `δ`, and `n` packets per
group (Section VII, L422). -/
def groupBitSize (l δ : ℝ) (n : ℕ) : ℝ :=
  (l + δ) * (n : ℝ)

theorem groupBitSize_def (l δ : ℝ) (n : ℕ) :
    groupBitSize l δ n = (l + δ) * (n : ℝ) := by rfl

/-- Target group packet count `n(B) = B / (l + δ)` solving `(l + δ) * n = B` (L424). -/
noncomputable def arRlncGroupCount (l δ B : ℝ) : ℝ :=
  B / (l + δ)

theorem arRlncGroupCount_def (l δ B : ℝ) :
    arRlncGroupCount l δ B = B / (l + δ) := by rfl

theorem groupBitSize_arRlncGroupCount {l δ : ℝ} (hld : l + δ ≠ 0) (B : ℝ) :
    (l + δ) * arRlncGroupCount l δ B = B := by
  rw [arRlncGroupCount_def]
  exact mul_div_cancel₀ B hld

theorem arRlncGroupCount_mono {l δ B₁ B₂ : ℝ} (hld : 0 < l + δ) (hB : B₁ ≤ B₂) :
    arRlncGroupCount l δ B₁ ≤ arRlncGroupCount l δ B₂ := by
  rw [arRlncGroupCount_def, arRlncGroupCount_def]
  exact div_le_div_of_nonneg_right hB hld.le

theorem arRlncGroupCount_strictMono {l δ B₁ B₂ : ℝ} (hld : 0 < l + δ) (hB : B₁ < B₂) :
    arRlncGroupCount l δ B₁ < arRlncGroupCount l δ B₂ := by
  rw [arRlncGroupCount_def, arRlncGroupCount_def]
  exact div_lt_div_of_pos_right hB hld

/-- **AR-RLNC throughput-regime group-size ordering (Section VII, L424–426)**: for positive
per-packet bit size `0 < l + δ`, the target group size `n(B) = B / (l + δ)` satisfies
`n(η^{min}) ≤ n(η^{mean}) ≤ n(η^{max})` and `n(η^{min}_{stable}) ≤ n(η^{max}_{stable})`, with
strict inequalities whenever the corresponding throughput bounds are strictly separated. -/
theorem arRlnc_groupCount_throughput_ordering {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (rPrev var : Sym2 V → ℝ) (rtt : Sym2 V → ℕ) {s d : V} (hsd : s ≠ d)
    (C₀ : Finset (Sym2 V)) {l δ : ℝ} (hld : 0 < l + δ) :
    (arRlncGroupCount l δ (etaMin G rPrev var rtt s d) ≤
        arRlncGroupCount l δ (etaMean G rPrev rtt s d) ∧
      arRlncGroupCount l δ (etaMean G rPrev rtt s d) ≤
        arRlncGroupCount l δ (etaMax G rPrev var rtt s d)) ∧
    (arRlncGroupCount l δ (etaMinStable G rPrev var rtt C₀) ≤
        arRlncGroupCount l δ (etaMaxStable G rPrev var rtt C₀)) ∧
    (etaMinStable G rPrev var rtt C₀ < etaMaxStable G rPrev var rtt C₀ →
      arRlncGroupCount l δ (etaMinStable G rPrev var rtt C₀) <
        arRlncGroupCount l δ (etaMaxStable G rPrev var rtt C₀)) := by
  refine ⟨⟨arRlncGroupCount_mono hld (etaMin_le_etaMean G rPrev var rtt hsd),
      arRlncGroupCount_mono hld (etaMean_le_etaMax G rPrev var rtt hsd)⟩,
    arRlncGroupCount_mono hld (etaMinStable_le_etaMaxStable G rPrev var rtt C₀),
    fun hlt ↦ arRlncGroupCount_strictMono hld hlt⟩

end AchievabilityARRLNC

end Papers.arxiv_2507_14852
