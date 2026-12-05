module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Semih Kara, Yasin Sonmez, Can Kizilkale, Alex Kurzhanskiy, Nuno C. Martins, and Murat Arcak,
"Congestion Reduction in EV Charger Placement Using Traffic Equilibrium Models",
arXiv:2512.12081 (v1), https://arxiv.org/abs/2512.12081. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Statistics.Dependence.Correlation
public import Papers.arxiv_2512_12081.CalibrationAndRecovery
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-$k$ Route Reconstruction, Evaluation Metrics, Monte Carlo Mean, and Joint Witness

This module formalizes Step 4 and the evaluation metrics in Sections V-C, V-D, VI-C, and VI-D of
`2025_version.tex` (`arXiv:2512.12081v1`): top-$k$ route selection
and progressive link-flow reconstruction, flow coverage, link-level MAE, MSE, RMSE, and Pearson
correlation across directed links, empirical Monte Carlo sample averaging across simulation runs,
and a joint three-vertex non-vacuity witness.

## Main declarations

- **Top-$k$ route selection, progressive reconstruction, coverage, MAE/RMSE, and correlation**:
  `Papers.arxiv_2512_12081.topKRoutes`, `Papers.arxiv_2512_12081.topKRoutes_zero`,
  `Papers.arxiv_2512_12081.topKRoutes_card`, `Papers.arxiv_2512_12081.topKRoutes_mono`,
  `Papers.arxiv_2512_12081.topKRoutes_eq_univ`,
  `Papers.arxiv_2512_12081.topKRoutes_dominates_outside`,
  `Papers.arxiv_2512_12081.reconstructedLinkFlow`,
  `Papers.arxiv_2512_12081.reconstructedLinkFlow_empty`,
  `Papers.arxiv_2512_12081.reconstructedLinkFlow_univ`,
  `Papers.arxiv_2512_12081.reconstructedLinkFlow_nonneg`,
  `Papers.arxiv_2512_12081.reconstructedLinkFlow_mono`,
  `Papers.arxiv_2512_12081.reconstructedLinkFlow_le_routeLinkMul`,
  `Papers.arxiv_2512_12081.flowCoverage`, `Papers.arxiv_2512_12081.flowCoverage_nonneg`,
  `Papers.arxiv_2512_12081.flowCoverage_le_one`,
  `Papers.arxiv_2512_12081.flowCoverage_mono`,
  `Papers.arxiv_2512_12081.flowCoverage_eq_one_of_eq`,
  `Papers.arxiv_2512_12081.linkMAE`, `Papers.arxiv_2512_12081.linkMSE`,
  `Papers.arxiv_2512_12081.linkRMSE`, `Papers.arxiv_2512_12081.linkMAE_nonneg`,
  `Papers.arxiv_2512_12081.linkMSE_nonneg`, `Papers.arxiv_2512_12081.linkRMSE_nonneg`,
  `Papers.arxiv_2512_12081.linkMAE_eq_zero_iff`,
  `Papers.arxiv_2512_12081.linkMSE_eq_zero_iff`,
  `Papers.arxiv_2512_12081.linkRMSE_eq_zero_iff`,
  `Papers.arxiv_2512_12081.linkMSE_eq_routeRecoveryObj_div`,
  `Papers.arxiv_2512_12081.linkMAE_le_linkRMSE`,
  `Papers.arxiv_2512_12081.linkCorr`, `Papers.arxiv_2512_12081.linkCorr_comm`,
  `Papers.arxiv_2512_12081.abs_linkCorr_le_one`, `Papers.arxiv_2512_12081.linkCorr_mem_Icc`,
  `Papers.arxiv_2512_12081.linkCorr_self`.
- **Monte Carlo sample averaging and joint three-vertex non-vacuity witness**:
  `Papers.arxiv_2512_12081.monteCarloMean`, `Papers.arxiv_2512_12081.monteCarloMean_const`,
  `Papers.arxiv_2512_12081.monteCarloMean_nonneg`,
  `Papers.arxiv_2512_12081.monteCarloMean_mono`,
  `Papers.arxiv_2512_12081.monteCarloMean_add`, `Papers.arxiv_2512_12081.monteCarloMean_smul`,
  `Papers.arxiv_2512_12081.monteCarloMean_le_iff_sum_le`,
  `Papers.arxiv_2512_12081.exists_bpr_routeRecovery_witness_fin3`.

## Source correspondence

Formalizes Sections V-D.1, V-D.2, VI-C, and VI-D (`\label{sec:ne-route-assignments}`, lines
754–860) of
`2025_version.tex` (`arXiv:2512.12081v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_12081

open Finset

/-! ### Section 1: Top-$k$ Route Reconstruction, Coverage, MAE, RMSE, and Correlation -/

section TopKAndEvaluation

/-- Index set of the `min k M` routes with largest flow magnitudes in `fVec`, ordered via the
stable descending sort `Tuple.sortDesc fVec` (Sections V-C and VI-C). -/
noncomputable def topKRoutes {M : ℕ} (fVec : Fin M → ℝ) (k : ℕ) : Finset (Fin M) :=
  (Finset.univ.filter fun i : Fin M ↦ i.1 < k).image (Tuple.sortDesc fVec)

theorem topKRoutes_def {M : ℕ} (fVec : Fin M → ℝ) (k : ℕ) :
    topKRoutes fVec k =
      (Finset.univ.filter fun i : Fin M ↦ i.1 < k).image (Tuple.sortDesc fVec) := rfl

/-- Selecting `k = 0` routes yields the empty route set. -/
@[simp] theorem topKRoutes_zero {M : ℕ} (fVec : Fin M → ℝ) :
    topKRoutes fVec 0 = ∅ := by ext r; simp [topKRoutes_def]

/-- The top-$k$ route set contains `min k M` routes. -/
theorem topKRoutes_card {M : ℕ} (fVec : Fin M → ℝ) (k : ℕ) :
    (topKRoutes fVec k).card = min k M := by
  rw [topKRoutes_def, Finset.card_image_of_injective _ (Tuple.sortDesc fVec).injective]
  have himg : (Finset.univ.filter fun i : Fin M ↦ i.1 < k).image Fin.val =
      Finset.range (min k M) := by
    ext n; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i, hik, h⟩ ↦ h ▸ ⟨hik, i.2⟩, fun ⟨hnk, hnM⟩ ↦ ⟨⟨n, hnM⟩, hnk, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]

/-- Increasing `k` monotonically enlarges `topKRoutes fVec k`. -/
theorem topKRoutes_mono {M : ℕ} (fVec : Fin M → ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    topKRoutes fVec k₁ ⊆ topKRoutes fVec k₂ := by
  rw [topKRoutes_def, topKRoutes_def]
  exact Finset.image_subset_image fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk⟩

/-- When `M ≤ k`, `topKRoutes fVec k` recovers all `M` candidate routes. -/
theorem topKRoutes_eq_univ {M : ℕ} (fVec : Fin M → ℝ) {k : ℕ} (hk : M ≤ k) :
    topKRoutes fVec k = Finset.univ := by
  ext r; simp only [topKRoutes_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact ⟨(Tuple.sortDesc fVec).symm r, lt_of_lt_of_le ((Tuple.sortDesc fVec).symm r).2 hk,
    (Tuple.sortDesc fVec).apply_symm_apply r⟩

/-- Every route inside `topKRoutes fVec k` has flow magnitude at least as large as every route
outside `topKRoutes fVec k`. -/
theorem topKRoutes_dominates_outside {M : ℕ} (fVec : Fin M → ℝ) (k : ℕ) {r r' : Fin M}
    (hr : r ∈ topKRoutes fVec k) (hr' : r' ∉ topKRoutes fVec k) :
    fVec r' ≤ fVec r := by
  rw [topKRoutes_def, Finset.mem_image] at hr hr'
  rcases hr with ⟨i, hi, rfl⟩
  have hi_lt : i.1 < k := (Finset.mem_filter.mp hi).2
  set j := (Tuple.sortDesc fVec).symm r'
  have hj_eq : Tuple.sortDesc fVec j = r' := (Tuple.sortDesc fVec).apply_symm_apply r'
  have hj_ge : k ≤ j.1 := by
    by_contra hlt; push Not at hlt
    exact hr' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩, hj_eq⟩
  rw [← hj_eq]
  exact Tuple.antitone_sortDesc fVec (Fin.le_iff_val_le_val.mpr (by omega))

/-- Link flow vector reconstructed from a selected subset `K ⊆ Fin M` of routes (Section VI-C). -/
def reconstructedLinkFlow {V : Type*} {Q : V → V → Type*} {M : ℕ}
    (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ) (K : Finset (Fin M)) (l : LinkId Q) : ℝ :=
  ∑ r ∈ K, R l r * fVec r

theorem reconstructedLinkFlow_def {V : Type*} {Q : V → V → Type*} {M : ℕ}
    (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ) (K : Finset (Fin M)) (l : LinkId Q) :
    reconstructedLinkFlow R fVec K l = ∑ r ∈ K, R l r * fVec r := rfl

/-- Reconstructing from the empty route subset yields zero link flow. -/
@[simp] theorem reconstructedLinkFlow_empty {V : Type*} {Q : V → V → Type*} {M : ℕ}
    (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ) (l : LinkId Q) :
    reconstructedLinkFlow R fVec ∅ l = 0 := by simp [reconstructedLinkFlow_def]

/-- Reconstructing from all routes `Finset.univ` equals the full matrix–vector product `R fVec`.
-/
@[simp] theorem reconstructedLinkFlow_univ {V : Type*} {Q : V → V → Type*} {M : ℕ}
    (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ) (l : LinkId Q) :
    reconstructedLinkFlow R fVec Finset.univ l = routeLinkMul R fVec l := by
  rw [reconstructedLinkFlow_def, routeLinkMul_def]

/-- Reconstructed link flow is nonnegative when `R` and `fVec` have nonnegative entries. -/
theorem reconstructedLinkFlow_nonneg {V : Type*} {Q : V → V → Type*} {M : ℕ}
    (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ)
    (hR : ∀ l r, 0 ≤ R l r) (hf : ∀ r, 0 ≤ fVec r) (K : Finset (Fin M)) (l : LinkId Q) :
    0 ≤ reconstructedLinkFlow R fVec K l :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hR l r) (hf r)

/-- Reconstructed link flow is monotone in the selected route subset `K` when `R, fVec ≥ 0`. -/
theorem reconstructedLinkFlow_mono {V : Type*} {Q : V → V → Type*} {M : ℕ}
    (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ)
    (hR : ∀ l r, 0 ≤ R l r) (hf : ∀ r, 0 ≤ fVec r)
    {K₁ K₂ : Finset (Fin M)} (hK : K₁ ⊆ K₂) (l : LinkId Q) :
    reconstructedLinkFlow R fVec K₁ l ≤ reconstructedLinkFlow R fVec K₂ l :=
  Finset.sum_le_sum_of_subset_of_nonneg hK fun r _ _ ↦ mul_nonneg (hR l r) (hf r)

/-- Any partial route subset reconstructs at most the full link flow `routeLinkMul R fVec`. -/
theorem reconstructedLinkFlow_le_routeLinkMul {V : Type*} {Q : V → V → Type*} {M : ℕ}
    (R : LinkId Q → Fin M → ℝ) (fVec : Fin M → ℝ)
    (hR : ∀ l r, 0 ≤ R l r) (hf : ∀ r, 0 ≤ fVec r) (K : Finset (Fin M)) (l : LinkId Q) :
    reconstructedLinkFlow R fVec K l ≤ routeLinkMul R fVec l :=
  (reconstructedLinkFlow_mono R fVec hR hf (Finset.subset_univ K) l).trans_eq
    (reconstructedLinkFlow_univ R fVec l)

/-- Fraction of total equilibrium link flow captured by the reconstructed link flow `xRec`
relative to `xStar` (Sections V-C and VI-C). -/
noncomputable def flowCoverage {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (xRec xStar : LinkId Q → ℝ) : ℝ :=
  (∑ l : LinkId Q, xRec l) / (∑ l : LinkId Q, xStar l)

theorem flowCoverage_def {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    flowCoverage xRec xStar = (∑ l : LinkId Q, xRec l) / (∑ l : LinkId Q, xStar l) := rfl

/-- Flow coverage is nonnegative whenever `xRec` and `xStar` are linkwise nonnegative. -/
theorem flowCoverage_nonneg {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {xRec xStar : LinkId Q → ℝ} (hxRec : ∀ l, 0 ≤ xRec l) (hxStar : ∀ l, 0 ≤ xStar l) :
    0 ≤ flowCoverage xRec xStar :=
  div_nonneg (Finset.sum_nonneg fun l _ ↦ hxRec l) (Finset.sum_nonneg fun l _ ↦ hxStar l)

/-- Flow coverage is at most `1` whenever `xRec ≤ xStar` linkwise and `0 ≤ xStar`. -/
theorem flowCoverage_le_one {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {xRec xStar : LinkId Q → ℝ} (hle : ∀ l, xRec l ≤ xStar l) (hxStar : ∀ l, 0 ≤ xStar l) :
    flowCoverage xRec xStar ≤ 1 :=
  div_le_one_of_le₀ (Finset.sum_le_sum fun l _ ↦ hle l) (Finset.sum_nonneg fun l _ ↦ hxStar l)

/-- Flow coverage is monotone increasing in `xRec` when `0 ≤ xStar`. -/
theorem flowCoverage_mono {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    {xRec₁ xRec₂ xStar : LinkId Q → ℝ} (hle : ∀ l, xRec₁ l ≤ xRec₂ l)
    (hxStar : ∀ l, 0 ≤ xStar l) :
    flowCoverage xRec₁ xStar ≤ flowCoverage xRec₂ xStar :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun l _ ↦ hle l)
    (Finset.sum_nonneg fun l _ ↦ hxStar l)

/-- Exact reconstruction (`xRec = xStar`) achieves `flowCoverage = 1` when total flow is nonzero.
-/
theorem flowCoverage_eq_one_of_eq {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {xRec xStar : LinkId Q → ℝ} (heq : xRec = xStar)
    (hne : (∑ l : LinkId Q, xStar l) ≠ 0) :
    flowCoverage xRec xStar = 1 := by rw [flowCoverage_def, heq, div_self hne]

/-- Mean absolute error (MAE) between reconstructed link flows `xRec` and target link flows
`xStar` across all directed links. -/
noncomputable def linkMAE {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) : ℝ :=
  (∑ l : LinkId Q, |xRec l - xStar l|) / (Fintype.card (LinkId Q) : ℝ)

theorem linkMAE_def {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    linkMAE xRec xStar = (∑ l : LinkId Q, |xRec l - xStar l|) / (Fintype.card (LinkId Q) : ℝ) :=
  rfl

/-- Mean squared error (MSE) between reconstructed link flows `xRec` and target link flows
`xStar` across all directed links. -/
noncomputable def linkMSE {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) : ℝ :=
  (∑ l : LinkId Q, (xRec l - xStar l) ^ 2) / (Fintype.card (LinkId Q) : ℝ)

theorem linkMSE_def {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    linkMSE xRec xStar =
      (∑ l : LinkId Q, (xRec l - xStar l) ^ 2) / (Fintype.card (LinkId Q) : ℝ) := rfl

/-- Root mean squared error (RMSE) between reconstructed link flows `xRec` and target link flows
`xStar` across all directed links (Section VI-C). -/
noncomputable def linkRMSE {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) : ℝ :=
  Real.sqrt (linkMSE xRec xStar)

theorem linkRMSE_def {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    linkRMSE xRec xStar = Real.sqrt (linkMSE xRec xStar) := rfl

/-- `linkMAE` is always nonnegative. -/
theorem linkMAE_nonneg {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) : 0 ≤ linkMAE xRec xStar :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

/-- `linkMSE` is always nonnegative. -/
theorem linkMSE_nonneg {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) : 0 ≤ linkMSE xRec xStar :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- `linkRMSE` is always nonnegative. -/
theorem linkRMSE_nonneg {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) : 0 ≤ linkRMSE xRec xStar := Real.sqrt_nonneg _

/-- On a network with at least one link, `linkMAE xRec xStar = 0` iff `xRec = xStar`. -/
theorem linkMAE_eq_zero_iff {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [Nonempty (LinkId Q)] (xRec xStar : LinkId Q → ℝ) :
    linkMAE xRec xStar = 0 ↔ xRec = xStar := by
  have hcard : (Fintype.card (LinkId Q) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [linkMAE_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp only [Finset.mem_univ, true_imp_iff, abs_eq_zero, sub_eq_zero, funext_iff]

/-- On a network with at least one link, `linkMSE xRec xStar = 0` iff `xRec = xStar`. -/
theorem linkMSE_eq_zero_iff {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [Nonempty (LinkId Q)] (xRec xStar : LinkId Q → ℝ) :
    linkMSE xRec xStar = 0 ↔ xRec = xStar := by
  have hcard : (Fintype.card (LinkId Q) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [linkMSE_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, true_imp_iff, sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- On a network with at least one link, `linkRMSE xRec xStar = 0` iff `xRec = xStar`. -/
theorem linkRMSE_eq_zero_iff {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    [Nonempty (LinkId Q)] (xRec xStar : LinkId Q → ℝ) :
    linkRMSE xRec xStar = 0 ↔ xRec = xStar := by
  rw [linkRMSE_def, Real.sqrt_eq_zero (linkMSE_nonneg xRec xStar), linkMSE_eq_zero_iff]

/-- `linkMSE` for `routeLinkMul R fVec` equals `routeRecoveryObj R xStar fVec` divided by the
number of directed links. -/
theorem linkMSE_eq_routeRecoveryObj_div {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {M : ℕ} (R : LinkId Q → Fin M → ℝ) (xStar : LinkId Q → ℝ)
    (fVec : Fin M → ℝ) :
    linkMSE (routeLinkMul R fVec) xStar =
      routeRecoveryObj R xStar fVec / (Fintype.card (LinkId Q) : ℝ) := rfl

/-- **Cauchy–Schwarz inequality between MAE and RMSE**: across all directed links,
`linkMAE xRec xStar ≤ linkRMSE xRec xStar`. -/
theorem linkMAE_le_linkRMSE {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    linkMAE xRec xStar ≤ linkRMSE xRec xStar := by
  rcases Nat.eq_zero_or_pos (Fintype.card (LinkId Q)) with h0 | hpos
  · simp [linkMAE_def, linkRMSE_def, linkMSE_def, h0]
  · set C : ℝ := (Fintype.card (LinkId Q) : ℝ)
    have hC : 0 < C := Nat.cast_pos.mpr hpos
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun l : LinkId Q ↦ |xRec l - xStar l|) (fun _ ↦ (1 : ℝ))
    have h1 : (∑ l : LinkId Q, |xRec l - xStar l| * (1 : ℝ)) =
        ∑ l : LinkId Q, |xRec l - xStar l| := by simp
    have h2 : (∑ l : LinkId Q, |xRec l - xStar l| ^ 2) =
        ∑ l : LinkId Q, (xRec l - xStar l) ^ 2 := by simp [sq_abs]
    have h3 : (∑ _ : LinkId Q, (1 : ℝ) ^ 2) = C := by simp [C]
    rw [h1, h2, h3] at hcs; rw [linkMAE_def, linkRMSE_def, linkMSE_def]
    calc (∑ l : LinkId Q, |xRec l - xStar l|) / C
        ≤ (Real.sqrt (∑ l : LinkId Q, (xRec l - xStar l) ^ 2) * Real.sqrt C) / C :=
          div_le_div_of_nonneg_right hcs hC.le
      _ = (Real.sqrt (∑ l : LinkId Q, (xRec l - xStar l) ^ 2) * Real.sqrt C) /
            (Real.sqrt C * Real.sqrt C) := by rw [Real.mul_self_sqrt hC.le]
      _ = Real.sqrt (∑ l : LinkId Q, (xRec l - xStar l) ^ 2) / Real.sqrt C :=
          mul_div_mul_right _ _ (Real.sqrt_pos.mpr hC).ne'
      _ = Real.sqrt ((∑ l : LinkId Q, (xRec l - xStar l) ^ 2) / C) :=
          (Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) C).symm

/-- Uniform empirical probability measure on the finite link set `LinkId Q`. -/
noncomputable abbrev unifLinkMeasure {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] : @MeasureTheory.Measure (LinkId Q) ⊤ :=
  @MeasureTheory.Measure.uniformOfFinset (LinkId Q) ⊤ Finset.univ

/-- Pearson correlation coefficient between reconstructed link flows `xRec` and target link
flows `xStar` under the uniform empirical measure on `LinkId Q` (Section VI-C, line 799). -/
noncomputable def linkCorr {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) : ℝ :=
  @ProbabilityTheory.pearsonCorr (LinkId Q) ⊤ xRec xStar unifLinkMeasure

theorem linkCorr_def {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    linkCorr xRec xStar =
      @ProbabilityTheory.pearsonCorr (LinkId Q) ⊤ xRec xStar unifLinkMeasure := rfl

/-- `linkCorr` is symmetric in `xRec` and `xStar`. -/
theorem linkCorr_comm {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    linkCorr xRec xStar = linkCorr xStar xRec :=
  @ProbabilityTheory.pearsonCorr_comm (LinkId Q) ⊤ xRec xStar unifLinkMeasure

/-- The absolute value of `linkCorr` is bounded by `1`. -/
theorem abs_linkCorr_le_one {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    |linkCorr xRec xStar| ≤ 1 := by
  have hFin : @MeasureTheory.IsFiniteMeasure (LinkId Q) ⊤ unifLinkMeasure :=
    ⟨by
      simp only [unifLinkMeasure, MeasureTheory.Measure.uniformOfFinset_apply,
        Set.mem_univ, Finset.filter_true]
      by_cases h0 : (Finset.univ : Finset (LinkId Q)).card = 0
      · simp [h0]
      · exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr h0)⟩
  have hX : @MeasureTheory.MemLp (LinkId Q) ℝ ⊤ _ _ xRec 2 unifLinkMeasure :=
    @MeasureTheory.MemLp.of_discrete (LinkId Q) ℝ ⊤ 2 unifLinkMeasure _ xRec _ _ hFin
  have hY : @MeasureTheory.MemLp (LinkId Q) ℝ ⊤ _ _ xStar 2 unifLinkMeasure :=
    @MeasureTheory.MemLp.of_discrete (LinkId Q) ℝ ⊤ 2 unifLinkMeasure _ xStar _ _ hFin
  exact @ProbabilityTheory.abs_pearsonCorr_le_one (LinkId Q) ⊤ xRec xStar unifLinkMeasure
    hFin hX hY

/-- `linkCorr` always lies in `[-1, 1]`. -/
theorem linkCorr_mem_Icc {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xRec xStar : LinkId Q → ℝ) :
    linkCorr xRec xStar ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_linkCorr_le_one xRec xStar)

/-- Self-correlation equals `1` whenever `xStar` has positive empirical variance across links. -/
theorem linkCorr_self {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (xStar : LinkId Q → ℝ)
    (hVar : 0 < @ProbabilityTheory.variance (LinkId Q) ⊤ xStar unifLinkMeasure) :
    linkCorr xStar xStar = 1 := by
  have hFin : @MeasureTheory.IsFiniteMeasure (LinkId Q) ⊤ unifLinkMeasure :=
    ⟨by
      simp only [unifLinkMeasure, MeasureTheory.Measure.uniformOfFinset_apply,
        Set.mem_univ, Finset.filter_true]
      by_cases h0 : (Finset.univ : Finset (LinkId Q)).card = 0
      · simp [h0]
      · exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr h0)⟩
  have hX : @MeasureTheory.MemLp (LinkId Q) ℝ ⊤ _ _ xStar 2 unifLinkMeasure :=
    @MeasureTheory.MemLp.of_discrete (LinkId Q) ℝ ⊤ 2 unifLinkMeasure _ xStar _ _ hFin
  exact @ProbabilityTheory.pearsonCorr_self (LinkId Q) ⊤ xStar unifLinkMeasure hX hVar

/-! ### Section 2: Monte Carlo Sample Averaging -/

/-- Empirical Monte Carlo sample mean `(1 / M) * ∑_{m=1}^M X_m` over `M` independent simulation
runs (Sections V-D.1, V-D.2, and VI-D). -/
noncomputable def monteCarloMean {M : ℕ} (samples : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, samples m) / (M : ℝ)

theorem monteCarloMean_def {M : ℕ} (samples : Fin M → ℝ) :
    monteCarloMean samples = (∑ m : Fin M, samples m) / (M : ℝ) := rfl

/-- The Monte Carlo mean of a constant sample vector equals that constant when `M ≠ 0`. -/
theorem monteCarloMean_const {M : ℕ} [NeZero M] (c : ℝ) :
    monteCarloMean (fun _ : Fin M ↦ c) = c := by
  rw [monteCarloMean_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (NeZero.ne M))]

/-- The Monte Carlo mean of nonnegative samples is nonnegative. -/
theorem monteCarloMean_nonneg {M : ℕ} {samples : Fin M → ℝ} (h : ∀ m, 0 ≤ samples m) :
    0 ≤ monteCarloMean samples :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ h _) (Nat.cast_nonneg M)

/-- The Monte Carlo mean is monotone in the sample vector. -/
theorem monteCarloMean_mono {M : ℕ} {samples₁ samples₂ : Fin M → ℝ}
    (h : ∀ m, samples₁ m ≤ samples₂ m) :
    monteCarloMean samples₁ ≤ monteCarloMean samples₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ ↦ h m) (Nat.cast_nonneg M)

/-- The Monte Carlo mean is additive in the sample vector. -/
theorem monteCarloMean_add {M : ℕ} (samples₁ samples₂ : Fin M → ℝ) :
    monteCarloMean (samples₁ + samples₂) = monteCarloMean samples₁ + monteCarloMean samples₂ := by
  rw [monteCarloMean_def, monteCarloMean_def, monteCarloMean_def, ← add_div,
    ← Finset.sum_add_distrib]; rfl

/-- The Monte Carlo mean commutes with scalar multiplication. -/
theorem monteCarloMean_smul {M : ℕ} (c : ℝ) (samples : Fin M → ℝ) :
    monteCarloMean (c • samples) = c * monteCarloMean samples := by
  simp only [monteCarloMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

/-- For `M ≠ 0`, `monteCarloMean samples ≤ bound` iff `∑ m, samples m ≤ (M : ℝ) * bound`. -/
theorem monteCarloMean_le_iff_sum_le {M : ℕ} [NeZero M] (samples : Fin M → ℝ) (bound : ℝ) :
    monteCarloMean samples ≤ bound ↔ ∑ m : Fin M, samples m ≤ (M : ℝ) * bound := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [monteCarloMean_def, div_le_iff₀ hM, mul_comm]

end TopKAndEvaluation

/-! ### Section 3: Joint Three-Vertex Non-Vacuity Witness -/

section Witness

private abbrev MethodRoadPred (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

private def MethodRoadHom (u v : Fin 3) : Type := PLift (MethodRoadPred u v)

private instance instDecidableEqMethodRoadHom (u v : Fin 3) :
    DecidableEq (MethodRoadHom u v) := by unfold MethodRoadHom; infer_instance
private instance instFintypeMethodRoadHom (u v : Fin 3) :
    Fintype (MethodRoadHom u v) := by unfold MethodRoadHom; infer_instance
private instance instSubsingletonMethodRoadHom (u v : Fin 3) :
    Subsingleton (MethodRoadHom u v) := by unfold MethodRoadHom; infer_instance

private def me01 : MethodRoadHom 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
private def me12 : MethodRoadHom 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private def me02 : MethodRoadHom 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

private lemma method_hom_lt {u v : Fin 3} (e : MethodRoadHom u v) : u.1 < v.1 := by
  have hd := e.down; fin_cases u <;> fin_cases v <;> simp_all [MethodRoadPred]

private lemma method_walk_val_le {u v : Fin 3} (w : TauCeti.ArrowWalk MethodRoadHom u v) :
    u.1 ≤ v.1 := by
  induction w with
  | nil => exact le_rfl
  | cons _ e ih => exact ih.trans (method_hom_lt e).le

private lemma method_walk_self_eq_nil {u : Fin 3} (w : TauCeti.ArrowWalk MethodRoadHom u u) :
    w = TauCeti.ArrowWalk.nil u := by
  cases w with
  | nil => rfl
  | cons w' e => have := method_walk_val_le w'; have := method_hom_lt e; omega

private lemma method_walk_0_1_eq (w : TauCeti.ArrowWalk MethodRoadHom 0 1) :
    w = (TauCeti.ArrowWalk.nil 0).cons me01 := by
  cases w with | cons w' e =>
    rename_i u
    have hu : u = 0 := by have hd := e.down; fin_cases u <;> simp_all [MethodRoadPred]
    subst hu; rw [method_walk_self_eq_nil w', @Subsingleton.elim (MethodRoadHom 0 1) _ e me01]

private lemma method_walk_1_2_eq (w : TauCeti.ArrowWalk MethodRoadHom 1 2) :
    w = (TauCeti.ArrowWalk.nil 1).cons me12 := by
  cases w with | cons w' e =>
    rename_i u
    have hu : u = 1 := by
      have := method_walk_val_le w'; have hd := e.down; fin_cases u <;> simp_all [MethodRoadPred]
    subst hu; rw [method_walk_self_eq_nil w', @Subsingleton.elim (MethodRoadHom 1 2) _ e me12]

private lemma method_walk_0_2_eq (w : TauCeti.ArrowWalk MethodRoadHom 0 2) :
    w = (TauCeti.ArrowWalk.nil 0).cons me02 ∨
      w = ((TauCeti.ArrowWalk.nil 0).cons me01).cons me12 := by
  cases w with | cons w' e =>
    rename_i u
    have hu : u = 0 ∨ u = 1 := by
      have hd := e.down; fin_cases u <;> simp_all [MethodRoadPred]
    rcases hu with rfl | rfl
    · left; rw [method_walk_self_eq_nil w', @Subsingleton.elim (MethodRoadHom 0 2) _ e me02]
    · right; rw [method_walk_0_1_eq w', @Subsingleton.elim (MethodRoadHom 1 2) _ e me12]

private def mp01 : TauCeti.SimplePath MethodRoadHom 0 1 :=
  TauCeti.SimplePath.single me01 (by decide)
private def mp12 : TauCeti.SimplePath MethodRoadHom 1 2 :=
  TauCeti.SimplePath.single me12 (by decide)
private def mp02 : TauCeti.SimplePath MethodRoadHom 0 2 :=
  TauCeti.SimplePath.single me02 (by decide)
private def mp012 : TauCeti.SimplePath MethodRoadHom 0 2 :=
  ⟨((TauCeti.ArrowWalk.nil (0 : Fin 3)).cons me01).cons me12, by
    rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons,
      TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩

private abbrev methodS : Finset (Fin 3) := {1}
private abbrev methodV1 : ↥methodS := ⟨1, Finset.mem_singleton_self 1⟩
private abbrev methodO : Fin 1 → Fin 3 := fun _ ↦ 0
private abbrev methodD : Fin 1 → Fin 3 := fun _ ↦ 2

private def mrDirect : Route MethodRoadHom methodS 0 2 := .nonCharging mp02
private def mrVia1 : Route MethodRoadHom methodS 0 2 := .nonCharging mp012
private def mrChg : Route MethodRoadHom methodS 0 2 := .charging methodV1 mp01 mp12

private lemma mrDirect_ne_mrVia1 : mrDirect ≠ mrVia1 := by
  intro h; have hlen := congrArg (fun r ↦ r.linkList.length) h
  simp [mrDirect, mrVia1, mp02, mp012] at hlen

private lemma mrDirect_ne_mrChg : mrDirect ≠ mrChg := by
  intro h; have hu := congrArg Route.usesCharger h
  rw [mrDirect, mrChg, Route.usesCharger_nonCharging, Route.usesCharger_charging] at hu
  exact Bool.false_ne_true hu

private lemma mrVia1_ne_mrChg : mrVia1 ≠ mrChg := by
  intro h; have hu := congrArg Route.usesCharger h
  rw [mrVia1, mrChg, Route.usesCharger_nonCharging, Route.usesCharger_charging] at hu
  exact Bool.false_ne_true hu

private lemma method_route_0_2_eq (r : Route MethodRoadHom methodS 0 2) :
    r = mrDirect ∨ r = mrVia1 ∨ r = mrChg := by
  cases r with
  | nonCharging p =>
      rcases method_walk_0_2_eq p.1 with h | h
      · exact Or.inl (congrArg Route.nonCharging (Subtype.ext h))
      · exact Or.inr (Or.inl (congrArg Route.nonCharging (Subtype.ext h)))
  | charging w p₁ p₂ =>
      have hw : w = methodV1 := Subtype.ext (Finset.mem_singleton.mp w.2); subst hw
      have hp₁ : p₁ = mp01 := Subtype.ext (method_walk_0_1_eq p₁.1)
      have hp₂ : p₂ = mp12 := Subtype.ext (method_walk_1_2_eq p₂.1)
      rw [hp₁, hp₂]; exact Or.inr (Or.inr rfl)

private lemma method_feasibleRoutes_F1 :
    feasibleRoutes MethodRoadHom methodS 0 2 .F1 = {mrDirect, mrVia1} := by
  have hd : mrDirect.usesCharger = false := rfl
  have hv : mrVia1.usesCharger = false := rfl
  have hc : mrChg.usesCharger = true := rfl
  ext r; rw [mem_feasibleRoutes, Route.isAllowedFor_F1, Finset.mem_insert, Finset.mem_singleton]
  rcases method_route_0_2_eq r with rfl | rfl | rfl
  · simp [hd]
  · simp [hv]
  · simp [hc, mrDirect_ne_mrChg.symm, mrVia1_ne_mrChg.symm]

private lemma method_feasibleRoutes_F2 :
    feasibleRoutes MethodRoadHom methodS 0 2 .F2 = {mrChg} := by
  have hd : mrDirect.usesCharger = false := rfl
  have hv : mrVia1.usesCharger = false := rfl
  have hc : mrChg.usesCharger = true := rfl
  ext r; rw [mem_feasibleRoutes, Route.isAllowedFor_F2, Finset.mem_singleton]
  rcases method_route_0_2_eq r with rfl | rfl | rfl
  · simp [hd, mrDirect_ne_mrChg]
  · simp [hv, mrVia1_ne_mrChg]
  · simp [hc]

private lemma method_feasibleRoutes_F3 :
    feasibleRoutes MethodRoadHom methodS 0 2 .F3 = {mrDirect, mrVia1, mrChg} := by
  ext r; rw [mem_feasibleRoutes, Route.isAllowedFor_F3, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  rcases method_route_0_2_eq r with rfl | rfl | rfl <;> simp

private noncomputable def methodLibFn :
    Fin 6 → Σ _ : Fin 1, Σ t : AgentCategory,
      ↥(feasibleRoutes MethodRoadHom methodS 0 2 t)
  | ⟨0, _⟩ => ⟨0, .F1, ⟨mrDirect, by rw [method_feasibleRoutes_F1]; simp⟩⟩
  | ⟨1, _⟩ => ⟨0, .F3, ⟨mrVia1, by rw [method_feasibleRoutes_F3]; simp⟩⟩
  | ⟨2, _⟩ => ⟨0, .F3, ⟨mrChg, by rw [method_feasibleRoutes_F3]; simp⟩⟩
  | ⟨3, _⟩ => ⟨0, .F2, ⟨mrChg, by rw [method_feasibleRoutes_F2]; simp⟩⟩
  | ⟨4, _⟩ => ⟨0, .F1, ⟨mrVia1, by rw [method_feasibleRoutes_F1]; simp⟩⟩
  | ⟨5, _⟩ => ⟨0, .F3, ⟨mrDirect, by rw [method_feasibleRoutes_F3]; simp⟩⟩

private lemma methodLibFn_bijective : Function.Bijective methodLibFn := by
  refine ⟨fun m₁ m₂ h ↦ ?_, fun ⟨i, t, ⟨r, hr⟩⟩ ↦ ?_⟩
  · fin_cases m₁ <;> fin_cases m₂ <;> simp only [methodLibFn, Sigma.mk.inj_iff, heq_eq_eq,
      Subtype.mk.injEq, reduceCtorEq, and_false, false_and, true_and] at h
    all_goals
      first
      | rfl
      | exact False.elim (mrDirect_ne_mrVia1 h)
      | exact False.elim (mrDirect_ne_mrVia1.symm h)
      | exact False.elim (mrDirect_ne_mrChg h)
      | exact False.elim (mrDirect_ne_mrChg.symm h)
      | exact False.elim (mrVia1_ne_mrChg h)
      | exact False.elim (mrVia1_ne_mrChg.symm h)
  · fin_cases i; rcases method_route_0_2_eq r with rfl | rfl | rfl
    · cases t
      · exact ⟨0, rfl⟩
      · rw [method_feasibleRoutes_F2, Finset.mem_singleton] at hr
        exact False.elim (mrDirect_ne_mrChg hr)
      · exact ⟨5, rfl⟩
    · cases t
      · exact ⟨4, rfl⟩
      · rw [method_feasibleRoutes_F2, Finset.mem_singleton] at hr
        exact False.elim (mrVia1_ne_mrChg hr)
      · exact ⟨1, rfl⟩
    · cases t
      · rw [method_feasibleRoutes_F1, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with h | h
        · exact False.elim (mrDirect_ne_mrChg h.symm)
        · exact False.elim (mrVia1_ne_mrChg h.symm)
      · exact ⟨3, rfl⟩
      · exact ⟨2, rfl⟩

private noncomputable def methodLibEquiv :
    Fin 6 ≃ Σ _ : Fin 1, Σ t : AgentCategory,
      ↥(feasibleRoutes MethodRoadHom methodS 0 2 t) :=
  Equiv.ofBijective methodLibFn methodLibFn_bijective

private lemma methodLibEquiv_apply (m : Fin 6) : methodLibEquiv m = methodLibFn m :=
  Equiv.ofBijective_apply methodLibFn methodLibFn_bijective m

private def methodFft : TauCeti.Assignment MethodRoadHom ℝ :=
  fun u v _ ↦ if u = 0 ∧ v = 2 then 5 else 1
private def methodCap : TauCeti.Assignment MethodRoadHom ℝ := fun _ _ _ ↦ 1
private def methodA : TauCeti.Assignment MethodRoadHom ℝ := fun _ _ _ ↦ 1
private def methodB : TauCeti.Assignment MethodRoadHom ℝ := fun _ _ _ ↦ 2
private def methodChargerDelay : Fin 3 → ℝ → ℝ := fun _ x ↦ 1 + x
private def methodBenefit : Fin 1 → ℝ := fun _ ↦ 2

private noncomputable def methodDemand : Fin 1 → AgentCategory → ℝ :=
  fun _ t ↦ match t with | .F1 => 6 / 5 | .F2 => 2 / 5 | .F3 => 7 / 5

private noncomputable def methodRouteFlow :
    RouteFlow MethodRoadHom methodS methodO methodD :=
  fun _ t r ↦
    match t with
    | .F1 => if r = mrDirect then 1 else if r = mrVia1 then 1 / 5 else 0
    | .F2 => if r = mrChg then 2 / 5 else 0
    | .F3 => if r = mrVia1 then 4 / 5 else if r = mrChg then 3 / 5 else 0

private noncomputable def methodLF : LinkFlow MethodRoadHom methodS 1 :=
  routeFlowToLinkFlow methodRouteFlow
private noncomputable def methodLibCand :
    Fin 6 → Σ _ : Fin 1, AgentCategory × Route MethodRoadHom methodS 0 2 :=
  fun m ↦ ⟨(methodLibEquiv m).1, (methodLibEquiv m).2.1, (methodLibEquiv m).2.2.1⟩
private noncomputable def methodR : LinkId MethodRoadHom → Fin 6 → ℝ :=
  routeLinkMatrix methodLibCand
private noncomputable def methodXStar : LinkId MethodRoadHom → ℝ :=
  fun l ↦ methodLF.totalLinkFlow l.2.2
private noncomputable def methodFVec : Fin 6 → ℝ :=
  fun m ↦ methodRouteFlow (methodLibEquiv m).1 (methodLibEquiv m).2.1 (methodLibEquiv m).2.2.1

private lemma methodLibCand_def :
    methodLibCand =
      fun m ↦ ⟨(methodLibEquiv m).1, (methodLibEquiv m).2.1, (methodLibEquiv m).2.2.1⟩ :=
  rfl
private lemma methodR_def : methodR = routeLinkMatrix methodLibCand := rfl
private lemma methodXStar_def : methodXStar = fun l ↦ methodLF.totalLinkFlow l.2.2 := rfl
private lemma methodFVec_def :
    methodFVec = fun m ↦
      methodRouteFlow (methodLibEquiv m).1 (methodLibEquiv m).2.1 (methodLibEquiv m).2.2.1 :=
  rfl

private lemma method_sum_links (g : LinkId MethodRoadHom → ℝ) :
    (∑ l : LinkId MethodRoadHom, g l) =
      g ⟨0, 1, me01⟩ + g ⟨1, 2, me12⟩ + g ⟨0, 2, me02⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_three]
  simp only [Fintype.sum_sigma, Fin.sum_univ_three]
  have hempty : ∀ {u v : Fin 3}, ¬ MethodRoadPred u v →
      (∑ e : MethodRoadHom u v, g ⟨u, v, e⟩) = 0 :=
    fun h ↦ Finset.sum_eq_zero fun e _ ↦ False.elim (h e.down)
  have hsingle : ∀ {u v : Fin 3} (e₀ : MethodRoadHom u v),
      (∑ e : MethodRoadHom u v, g ⟨u, v, e⟩) = g ⟨u, v, e₀⟩ :=
    fun e₀ ↦ Finset.sum_eq_single e₀ (fun e _ hne ↦ False.elim (hne (Subsingleton.elim e e₀)))
      (fun h ↦ False.elim (h (Finset.mem_univ e₀)))
  rw [hempty (by decide), hsingle me01, hsingle me02,
    hempty (by decide), hempty (by decide), hsingle me12,
    hempty (by decide), hempty (by decide), hempty (by decide)]
  ring

private lemma single_hom_apply {u₁ v₁ u₂ v₂ : Fin 3} (e₁ : MethodRoadHom u₁ v₁)
    (e₂ : MethodRoadHom u₂ v₂) :
    TauCeti.Assignment.single e₁ (1 : ℝ) e₂ = if u₂ = u₁ ∧ v₂ = v₁ then 1 else 0 := by
  rw [TauCeti.Assignment.single_apply]
  by_cases h : u₂ = u₁ ∧ v₂ = v₁
  · rcases h with ⟨rfl, rfl⟩; simp [Subsingleton.elim e₂ e₁]
  · have hne : (⟨u₂, v₂, e₂⟩ : Σ a b, MethodRoadHom a b) ≠ ⟨u₁, v₁, e₁⟩ :=
      fun heq ↦ h ⟨congrArg Sigma.fst heq,
        congrArg (fun p : Σ a, Σ b, MethodRoadHom a b ↦ p.2.1) heq⟩
    simp [hne, h]

private lemma mrDirect_linkWeight {u v : Fin 3} (e : MethodRoadHom u v) :
    mrDirect.linkWeight e = if u = 0 ∧ v = 2 then 1 else 0 := by
  simp only [mrDirect, Route.linkWeight_nonCharging, mp02, TauCeti.SimplePath.single_val,
    TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
    zero_add, single_hom_apply]

private lemma mrVia1_linkWeight {u v : Fin 3} (e : MethodRoadHom u v) :
    mrVia1.linkWeight e =
      (if u = 0 ∧ v = 1 then 1 else 0) + (if u = 1 ∧ v = 2 then 1 else 0) := by
  simp only [mrVia1, Route.linkWeight_nonCharging, mp012, TauCeti.walkAssignment_cons,
    TauCeti.walkAssignment_nil, Pi.add_apply, zero_add, single_hom_apply]

private lemma mrChg_linkWeight {u v : Fin 3} (e : MethodRoadHom u v) :
    mrChg.linkWeight e =
      (if u = 0 ∧ v = 1 then 1 else 0) + (if u = 1 ∧ v = 2 then 1 else 0) := by
  simp only [mrChg, Route.linkWeight_charging, mp01, mp12, TauCeti.SimplePath.single_val,
    TauCeti.walkAssignment_cons, TauCeti.walkAssignment_nil, Pi.add_apply, Pi.zero_apply,
    zero_add, single_hom_apply]

private lemma method_sum_feasible (t : AgentCategory)
    (g : Route MethodRoadHom methodS 0 2 → ℝ) :
    (∑ r ∈ feasibleRoutes MethodRoadHom methodS 0 2 t, g r) =
      match t with
      | .F1 => g mrDirect + g mrVia1
      | .F2 => g mrChg
      | .F3 => g mrDirect + g mrVia1 + g mrChg := by
  cases t with
  | F1 => rw [method_feasibleRoutes_F1, Finset.sum_pair mrDirect_ne_mrVia1]
  | F2 => rw [method_feasibleRoutes_F2, Finset.sum_singleton]
  | F3 =>
      have hnot : mrDirect ∉ ({mrVia1, mrChg} : Finset (Route MethodRoadHom methodS 0 2)) := by
        simp [mrDirect_ne_mrVia1, mrDirect_ne_mrChg]
      rw [method_feasibleRoutes_F3, Finset.sum_insert hnot,
        Finset.sum_pair mrVia1_ne_mrChg, add_assoc]

private lemma method_linkFlow_vals :
    linkFlowOfRoute methodRouteFlow me01 = 2 ∧
    linkFlowOfRoute methodRouteFlow me12 = 2 ∧
    linkFlowOfRoute methodRouteFlow me02 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [linkFlowOfRoute_apply, Fin.sum_univ_one, sum_agentCategory]
    simp only [method_sum_feasible, methodRouteFlow, mrDirect_linkWeight, mrVia1_linkWeight,
      mrChg_linkWeight, mrDirect_ne_mrVia1, mrDirect_ne_mrVia1.symm, mrDirect_ne_mrChg,
      mrVia1_ne_mrChg.symm, ↓reduceIte]
    norm_num

private lemma method_chargerFlow_methodV1 :
    chargerFlowOfRoute methodRouteFlow methodV1 = 1 := by
  rw [chargerFlowOfRoute_def, Fin.sum_univ_one, sum_agentCategory]
  simp only [chargerFlowOfRouteByCat_def, method_sum_feasible, methodRouteFlow, mrDirect, mrVia1,
    mrChg, Route.chargerWeight_nonCharging, Route.chargerWeight_charging, ↓reduceIte]
  norm_num

private lemma method_routeCost_eval (t : AgentCategory) (r : Route MethodRoadHom methodS 0 2) :
    routeCost (bprLinkDelay methodFft methodCap methodA methodB)
      methodChargerDelay methodBenefit methodRouteFlow 0 t r =
      match t with
      | .F1 => if r = mrChg then 12 else 10
      | .F2 => if r = mrChg then 12 else 10
      | .F3 => 10 := by
  have hlink : ∀ r' : Route MethodRoadHom methodS 0 2,
      (∑ u, ∑ v, ∑ e : MethodRoadHom u v,
        r'.linkWeight e * bprLinkDelay methodFft methodCap methodA methodB e
          (linkFlowOfRoute methodRouteFlow e)) =
      r'.linkWeight me01 * bprLinkDelay methodFft methodCap methodA methodB me01
          (linkFlowOfRoute methodRouteFlow me01) +
        r'.linkWeight me12 * bprLinkDelay methodFft methodCap methodA methodB me12
          (linkFlowOfRoute methodRouteFlow me12) +
        r'.linkWeight me02 * bprLinkDelay methodFft methodCap methodA methodB me02
          (linkFlowOfRoute methodRouteFlow me02) := by
    intro r'
    have hsig :
        (∑ u, ∑ v, ∑ e : MethodRoadHom u v,
          r'.linkWeight e * bprLinkDelay methodFft methodCap methodA methodB e
            (linkFlowOfRoute methodRouteFlow e)) =
        ∑ l : LinkId MethodRoadHom,
          r'.linkWeight l.2.2 * bprLinkDelay methodFft methodCap methodA methodB l.2.2
            (linkFlowOfRoute methodRouteFlow l.2.2) := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun u _ ↦
        (Fintype.sum_sigma (fun y : Σ v, MethodRoadHom u v ↦
          r'.linkWeight y.2 * bprLinkDelay methodFft methodCap methodA methodB y.2
            (linkFlowOfRoute methodRouteFlow y.2))).symm
    rw [hsig, method_sum_links]
  have hchg : ∀ r' : Route MethodRoadHom methodS 0 2,
      (∑ c : ↥methodS, r'.chargerWeight c *
        methodChargerDelay c.1 (chargerFlowOfRoute methodRouteFlow c)) =
      r'.chargerWeight methodV1 *
        methodChargerDelay methodV1.1 (chargerFlowOfRoute methodRouteFlow methodV1) :=
    fun _ ↦ Finset.sum_eq_single methodV1
      (fun c _ hc ↦ False.elim (hc (Subtype.ext (Finset.mem_singleton.mp c.2))))
      (fun h ↦ False.elim (h (Finset.mem_univ methodV1)))
  have hb01 : bprLinkDelay methodFft methodCap methodA methodB me01 2 = 5 := by
    rw [bprLinkDelay_apply, bprDelay_def]; norm_num [methodFft, methodCap, methodA, methodB]
  have hb12 : bprLinkDelay methodFft methodCap methodA methodB me12 2 = 5 := by
    rw [bprLinkDelay_apply, bprDelay_def]; norm_num [methodFft, methodCap, methodA, methodB]
  have hb02 : bprLinkDelay methodFft methodCap methodA methodB me02 1 = 10 := by
    rw [bprLinkDelay_apply, bprDelay_def]; norm_num [methodFft, methodCap, methodA, methodB]
  rw [routeCost_def, hlink, hchg, method_linkFlow_vals.1, method_linkFlow_vals.2.1,
    method_linkFlow_vals.2.2, method_chargerFlow_methodV1, hb01, hb12, hb02]
  have hw_d : mrDirect.linkWeight me01 = 0 ∧ mrDirect.linkWeight me12 = 0 ∧
      mrDirect.linkWeight me02 = 1 := by simp [mrDirect_linkWeight]
  have hw_v : mrVia1.linkWeight me01 = 1 ∧ mrVia1.linkWeight me12 = 1 ∧
      mrVia1.linkWeight me02 = 0 := by simp [mrVia1_linkWeight]
  have hw_c : mrChg.linkWeight me01 = 1 ∧ mrChg.linkWeight me12 = 1 ∧
      mrChg.linkWeight me02 = 0 := by simp [mrChg_linkWeight]
  have hcw_d : mrDirect.chargerWeight methodV1 = 0 := rfl
  have hcw_v : mrVia1.chargerWeight methodV1 = 0 := rfl
  have hcw_c : mrChg.chargerWeight methodV1 = 1 := by simp [mrChg, Route.chargerWeight_charging]
  have hu_d : mrDirect.usesCharger = false := rfl
  have hu_v : mrVia1.usesCharger = false := rfl
  have hu_c : mrChg.usesCharger = true := rfl
  rcases method_route_0_2_eq r with rfl | rfl | rfl
  · cases t
    · simp only [hw_d, hcw_d, mrDirect_ne_mrChg, ↓reduceIte]; norm_num
    · simp only [hw_d, hcw_d, mrDirect_ne_mrChg, ↓reduceIte]; norm_num
    · simp only [hw_d, hcw_d, hu_d, Bool.false_eq_true, ↓reduceIte]; norm_num
  · cases t
    · simp only [hw_v, hcw_v, mrVia1_ne_mrChg, ↓reduceIte]; norm_num
    · simp only [hw_v, hcw_v, mrVia1_ne_mrChg, ↓reduceIte]; norm_num
    · simp only [hw_v, hcw_v, hu_v, Bool.false_eq_true, ↓reduceIte]; norm_num
  · cases t
    · simp only [hw_c, hcw_c, methodChargerDelay, ↓reduceIte]; norm_num
    · simp only [hw_c, hcw_c, methodChargerDelay, ↓reduceIte]; norm_num
    · simp only [hw_c, hcw_c, hu_c, ↓reduceIte, methodChargerDelay, methodBenefit]; norm_num

private lemma method_routeFlow_feasible_and_wardrop :
    IsFeasibleRouteFlow methodDemand methodRouteFlow ∧
    IsWardropEquilibrium (bprLinkDelay methodFft methodCap methodA methodB)
      methodChargerDelay methodBenefit methodRouteFlow := by
  refine ⟨?_, ?_⟩
  · rw [isFeasibleRouteFlow_iff]
    refine ⟨fun i t r ↦ ?_, fun i t r hr ↦ ?_, fun i t ↦ ?_⟩
    · fin_cases i; cases t <;> simp only [methodRouteFlow] <;> split_ifs <;> norm_num
    · fin_cases i; cases t
      · rw [method_feasibleRoutes_F1] at hr
        rcases method_route_0_2_eq r with rfl | rfl | rfl
        · simp at hr
        · simp at hr
        · simp [methodRouteFlow, mrDirect_ne_mrChg.symm, mrVia1_ne_mrChg.symm]
      · rw [method_feasibleRoutes_F2] at hr
        rcases method_route_0_2_eq r with rfl | rfl | rfl
        · simp [methodRouteFlow, mrDirect_ne_mrChg]
        · simp [methodRouteFlow, mrVia1_ne_mrChg]
        · simp at hr
      · rw [method_feasibleRoutes_F3] at hr
        rcases method_route_0_2_eq r with rfl | rfl | rfl <;> simp at hr
    · fin_cases i; cases t
      · simp [method_sum_feasible, methodRouteFlow, methodDemand, mrDirect_ne_mrVia1.symm]
        norm_num
      · simp [method_feasibleRoutes_F2, methodRouteFlow, methodDemand]
      · simp [method_sum_feasible, methodRouteFlow, methodDemand, mrDirect_ne_mrVia1,
          mrDirect_ne_mrChg, mrVia1_ne_mrChg.symm]; norm_num
  · intro i t r₁ hr₁ r₂ hr₂ _
    fin_cases i
    change routeCost (bprLinkDelay methodFft methodCap methodA methodB) methodChargerDelay
        methodBenefit methodRouteFlow 0 t r₁ ≤
      routeCost (bprLinkDelay methodFft methodCap methodA methodB) methodChargerDelay
        methodBenefit methodRouteFlow 0 t r₂
    rw [method_routeCost_eval t r₁, method_routeCost_eval t r₂]
    cases t
    · rw [method_feasibleRoutes_F1, Finset.mem_insert, Finset.mem_singleton] at hr₁ hr₂
      rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;>
        simp [mrDirect_ne_mrChg, mrVia1_ne_mrChg]
    · rw [method_feasibleRoutes_F2, Finset.mem_singleton] at hr₁ hr₂; subst hr₁ hr₂; exact le_rfl
    · exact le_rfl

private lemma methodFVec_eval (m : Fin 6) :
    methodFVec m = match m with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => 4 / 5
      | ⟨2, _⟩ => 3 / 5
      | ⟨3, _⟩ => 2 / 5
      | ⟨4, _⟩ => 1 / 5
      | ⟨5, _⟩ => 0 := by
  rw [methodFVec, methodLibEquiv_apply]
  fin_cases m <;> dsimp only [methodLibFn, methodRouteFlow]
  all_goals
    norm_num [mrDirect_ne_mrVia1, mrDirect_ne_mrVia1.symm, mrDirect_ne_mrChg,
      mrDirect_ne_mrChg.symm, mrVia1_ne_mrChg, mrVia1_ne_mrChg.symm]

private lemma method_topK_sets :
    topKRoutes methodFVec 1 = {0} ∧
    topKRoutes methodFVec 3 = {0, 1, 2} ∧
    topKRoutes methodFVec 5 = {0, 1, 2, 3, 4} := by
  have hsort : Tuple.sortDesc methodFVec = Equiv.refl (Fin 6) := by
    symm; rw [Tuple.eq_sortDesc_iff]
    refine ⟨fun i j hij ↦ ?_, fun _ _ hij _ ↦ hij⟩
    have hij' : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    fin_cases i <;> fin_cases j <;> simp only [Function.comp_apply, Equiv.coe_refl, id_eq,
      methodFVec_eval] at hij' ⊢ <;> (first | omega | norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [topKRoutes_def, hsort]; ext i; fin_cases i <;> simp
  · rw [topKRoutes_def, hsort]; ext i; fin_cases i <;> simp
  · rw [topKRoutes_def, hsort]; ext i; fin_cases i <;> simp

private lemma method_witness_recovery_and_topK :
    IsFeasibleRouteRecovery methodLibCand methodDemand methodLF.chargerDemand methodFVec ∧
    routeRecoveryObj methodR methodXStar methodFVec = 0 ∧
    linkMAE (routeLinkMul methodR methodFVec) methodXStar = 0 ∧
    linkRMSE (routeLinkMul methodR methodFVec) methodXStar = 0 ∧
    flowCoverage (routeLinkMul methodR methodFVec) methodXStar = 1 ∧
    0 < flowCoverage (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1))
      methodXStar ∧
    flowCoverage (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1))
      methodXStar <
      flowCoverage (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 3))
        methodXStar ∧
    flowCoverage (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 3))
      methodXStar < 1 ∧
    0 < linkRMSE (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1))
      methodXStar ∧
    reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5) = methodXStar ∧
    flowCoverage (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5))
      methodXStar = 1 ∧
    linkMAE (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5))
      methodXStar = 0 ∧
    linkRMSE (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5))
      methodXStar = 0 ∧
    linkCorr (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5))
      methodXStar ∈ Set.Icc (-1) 1 := by
  obtain ⟨hf_feas, _⟩ := method_routeFlow_feasible_and_wardrop
  have hlink_eq : linkFlowOfRoute methodRouteFlow = methodLF.totalLinkFlow :=
    (totalLinkFlow_routeFlowToLinkFlow hf_feas).symm
  have hxStar_vals :
      methodXStar ⟨0, 1, me01⟩ = 2 ∧ methodXStar ⟨1, 2, me12⟩ = 2 ∧
        methodXStar ⟨0, 2, me02⟩ = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · change methodLF.totalLinkFlow me01 = 2; rw [← hlink_eq]; exact method_linkFlow_vals.1
    · change methodLF.totalLinkFlow me12 = 2; rw [← hlink_eq]; exact method_linkFlow_vals.2.1
    · change methodLF.totalLinkFlow me02 = 1; rw [← hlink_eq]; exact method_linkFlow_vals.2.2
  have hxStar_sum : (∑ l : LinkId MethodRoadHom, methodXStar l) = 5 := by
    rw [method_sum_links methodXStar, hxStar_vals.1, hxStar_vals.2.1, hxStar_vals.2.2]; norm_num
  have hmul_eq : routeLinkMul methodR methodFVec = methodXStar := by
    funext l
    rw [methodR_def, methodLibCand_def, methodFVec_def, methodXStar_def, ← hlink_eq]
    dsimp only
    exact (linkFlowOfRoute_eq_routeLinkMul methodLibEquiv methodRouteFlow l).symm
  have hne_link : Nonempty (LinkId MethodRoadHom) := ⟨⟨0, 1, me01⟩⟩
  have hrec_full : routeRecoveryObj methodR methodXStar methodFVec = 0 :=
    (routeRecoveryObj_eq_zero_iff _ _ _).mpr fun l ↦ congrFun hmul_eq l
  have hmae_full : linkMAE (routeLinkMul methodR methodFVec) methodXStar = 0 :=
    (@linkMAE_eq_zero_iff _ _ _ _ hne_link _ _).mpr hmul_eq
  have hrmse_full : linkRMSE (routeLinkMul methodR methodFVec) methodXStar = 0 :=
    (@linkRMSE_eq_zero_iff _ _ _ _ hne_link _ _).mpr hmul_eq
  have hcov_full : flowCoverage (routeLinkMul methodR methodFVec) methodXStar = 1 :=
    flowCoverage_eq_one_of_eq hmul_eq (by rw [hxStar_sum]; norm_num)
  have hrec_feas : IsFeasibleRouteRecovery methodLibCand methodDemand methodLF.chargerDemand
      methodFVec := by
    have hcd : ∀ i t c, methodLF.chargerDemand i t c =
        chargerFlowOfRouteByCat methodRouteFlow i t c :=
      fun i t c ↦ (totalChargerFlow_routeFlowToLinkFlow hf_feas).1 i t c
    refine ⟨fun m ↦ hf_feas.nonneg _ _ _, fun i t ↦ ?_, fun i t c ↦ ?_⟩
    · have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      rw [methodLibCand_def, methodFVec_def]
      exact (sum_routeSetOD_eq methodLibEquiv 0 t
        (fun x ↦ methodRouteFlow x.1 x.2.1 x.2.2)).trans (hf_feas.sum_eq 0 t)
    · have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      rw [methodLibCand_def, methodFVec_def, sum_routeSetCharger_eq methodLibEquiv 0 t c
        (fun x ↦ methodRouteFlow x.1 x.2.1 x.2.2), hcd 0 t c, chargerFlowOfRouteByCat_def,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      cases x <;> simp [Route.chargerWeight_def]
  have hR_eval : ∀ (m : Fin 6) (l : LinkId MethodRoadHom),
      methodR l m = (methodLibFn m).2.2.1.linkWeight l.2.2 := by
    intro m l; rw [methodR, routeLinkMatrix_def]
    change (methodLibEquiv m).2.2.1.linkWeight l.2.2 = _; rw [methodLibEquiv_apply]
  obtain ⟨hk1_set, hk3_set, hk5_set⟩ := method_topK_sets
  have hw_d : mrDirect.linkWeight me01 = 0 ∧ mrDirect.linkWeight me12 = 0 ∧
      mrDirect.linkWeight me02 = 1 := by simp [mrDirect_linkWeight]
  have hw_v : mrVia1.linkWeight me01 = 1 ∧ mrVia1.linkWeight me12 = 1 ∧
      mrVia1.linkWeight me02 = 0 := by simp [mrVia1_linkWeight]
  have hw_c : mrChg.linkWeight me01 = 1 ∧ mrChg.linkWeight me12 = 1 ∧
      mrChg.linkWeight me02 = 0 := by simp [mrChg_linkWeight]
  have hrec1_vals :
      reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1) ⟨0, 1, me01⟩ = 0 ∧
      reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1) ⟨1, 2, me12⟩ = 0 ∧
      reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1) ⟨0, 2, me02⟩ = 1 := by
    simp only [reconstructedLinkFlow_def, hk1_set, Finset.sum_singleton, hR_eval, methodFVec_eval,
      methodLibFn, hw_d]; norm_num
  have hcov1 : flowCoverage
      (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1)) methodXStar = 1 / 5 := by
    rw [flowCoverage_def, method_sum_links, hxStar_sum, hrec1_vals.1, hrec1_vals.2.1,
      hrec1_vals.2.2]; norm_num
  have hrec3_vals :
      reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 3) ⟨0, 1, me01⟩ = 7 / 5 ∧
      reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 3) ⟨1, 2, me12⟩ = 7 / 5 ∧
      reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 3) ⟨0, 2, me02⟩ = 1 := by
    have h012 : ({0, 1, 2} : Finset (Fin 6)) = insert 0 (insert 1 ({2} : Finset (Fin 6))) := rfl
    have h0_not : (0 : Fin 6) ∉ insert 1 ({2} : Finset (Fin 6)) := by decide
    have h1_not : (1 : Fin 6) ∉ ({2} : Finset (Fin 6)) := by decide
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [reconstructedLinkFlow_def, hk3_set, h012, Finset.sum_insert h0_not,
        Finset.sum_insert h1_not, Finset.sum_singleton, hR_eval 0, hR_eval 1, hR_eval 2,
        methodFVec_eval 0, methodFVec_eval 1, methodFVec_eval 2]
      simp only [methodLibFn, hw_d, hw_v, hw_c]; norm_num
  have hcov3 : flowCoverage
      (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 3)) methodXStar =
        19 / 25 := by
    rw [flowCoverage_def, method_sum_links, hxStar_sum, hrec3_vals.1, hrec3_vals.2.1,
      hrec3_vals.2.2]; norm_num
  have hcov13 : flowCoverage
      (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1)) methodXStar <
      flowCoverage
        (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 3)) methodXStar := by
    rw [hcov1, hcov3]; norm_num
  have hrmse1_pos : 0 < linkRMSE
      (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 1)) methodXStar := by
    rw [linkRMSE_def, Real.sqrt_pos, linkMSE_def, method_sum_links,
      hrec1_vals.1, hrec1_vals.2.1, hrec1_vals.2.2, hxStar_vals.1, hxStar_vals.2.1,
      hxStar_vals.2.2]
    have hcard : 0 < (Fintype.card (LinkId MethodRoadHom) : ℝ) :=
      Nat.cast_pos.mpr (@Fintype.card_pos _ _ hne_link)
    positivity
  have hrec5_eq :
      reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5) = methodXStar := by
    have h5univ : ∀ l : LinkId MethodRoadHom,
        reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5) l =
          routeLinkMul methodR methodFVec l := by
      intro l; rw [reconstructedLinkFlow_def, routeLinkMul_def]
      refine Finset.sum_subset (Finset.subset_univ (topKRoutes methodFVec 5)) fun m _ hm ↦ ?_
      have hm5 : m = 5 := by rw [hk5_set] at hm; fin_cases m <;> simp_all
      subst hm5; rw [methodFVec_eval 5, mul_zero]
    funext l; rw [h5univ l, congrFun hmul_eq l]
  have hcov5 : flowCoverage
      (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5)) methodXStar = 1 :=
    flowCoverage_eq_one_of_eq hrec5_eq (by rw [hxStar_sum]; norm_num)
  have hmae5 : linkMAE
      (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5)) methodXStar = 0 :=
    (@linkMAE_eq_zero_iff _ _ _ _ hne_link _ _).mpr hrec5_eq
  have hrmse5 : linkRMSE
      (reconstructedLinkFlow methodR methodFVec (topKRoutes methodFVec 5)) methodXStar = 0 :=
    (@linkRMSE_eq_zero_iff _ _ _ _ hne_link _ _).mpr hrec5_eq
  exact ⟨hrec_feas, hrec_full, hmae_full, hrmse_full, hcov_full,
    (by rw [hcov1]; norm_num), hcov13, (by rw [hcov3]; norm_num),
    hrmse1_pos, hrec5_eq, hcov5, hmae5, hrmse5, linkCorr_mem_Icc _ _⟩

/-- **Joint non-vacuity witness on a three-vertex multi-link network**: jointly instantiates
strictly positive quadratic BPR parameters (`b = 2 > 0`) with zero empirical calibration loss,
a `(CP)` global minimizer `lf` and Wardrop equilibrium `f` with unique equilibrium link flows,
exact zero-residual route-flow recovery (`routeRecoveryObj = 0`, `linkMAE = 0`, `linkRMSE = 0`,
`flowCoverage = 1`), progressive top-$k$ reconstruction (`k = 1`, `k = 3`, `k = 5`), Pearson
correlation bounds, and Monte Carlo sample averaging. -/
theorem exists_bpr_routeRecovery_witness_fin3 :
    ∃ (Q : Fin 3 → Fin 3 → Type) (_ : ∀ u v, Fintype (Q u v)) (_ : ∀ u v, DecidableEq (Q u v))
      (S : Finset (Fin 3)) (O D : Fin 1 → Fin 3)
      (fft cap a b : TauCeti.Assignment Q ℝ)
      (dCharger : Fin 3 → ℝ → ℝ) (benefit : Fin 1 → ℝ) (q : Fin 1 → AgentCategory → ℝ)
      (lf : LinkFlow Q S 1) (f : RouteFlow Q S O D)
      (lib : Fin 6 ≃ Σ i : Fin 1, Σ t : AgentCategory, ↥(feasibleRoutes Q S (O i) (D i) t))
      (fVec : Fin 6 → ℝ),
      let libCand : Fin 6 → Σ i : Fin 1, AgentCategory × Route Q S (O i) (D i) :=
        fun m ↦ ⟨(lib m).1, (lib m).2.1, (lib m).2.2.1⟩
      let R := routeLinkMatrix libCand
      let xStar : LinkId Q → ℝ := fun l ↦ lf.totalLinkFlow l.2.2
      (∀ u v (e : Q u v), 0 < fft e ∧ 0 < cap e ∧ 0 < a e ∧ 0 < b e) ∧
      (∀ u v (e : Q u v),
        bprFittingLoss (fun k : Fin 3 ↦ ((k : ℝ), bprDelay (fft e) (cap e) (a e) (b e) (k : ℝ)))
          (fft e) (cap e) (a e) (b e) = 0) ∧
      IsFeasibleLinkFlow O D q lf ∧
      IsMinOn (cpObjective (bprLinkDelay fft cap a b) dCharger benefit)
        {lf' | IsFeasibleLinkFlow O D q lf'} lf ∧
      IsFeasibleRouteFlow q f ∧
      IsWardropEquilibrium (bprLinkDelay fft cap a b) dCharger benefit f ∧
      linkFlowOfRoute f = lf.totalLinkFlow ∧
      chargerFlowOfRoute f = lf.totalChargerFlow ∧
      (∀ f' : RouteFlow Q S O D,
        IsFeasibleRouteFlow q f' →
        IsWardropEquilibrium (bprLinkDelay fft cap a b) dCharger benefit f' →
        linkFlowOfRoute f' = lf.totalLinkFlow) ∧
      IsFeasibleRouteRecovery libCand q lf.chargerDemand fVec ∧
      routeRecoveryObj R xStar fVec = 0 ∧
      linkMAE (routeLinkMul R fVec) xStar = 0 ∧
      linkRMSE (routeLinkMul R fVec) xStar = 0 ∧
      flowCoverage (routeLinkMul R fVec) xStar = 1 ∧
      0 < flowCoverage (reconstructedLinkFlow R fVec (topKRoutes fVec 1)) xStar ∧
      flowCoverage (reconstructedLinkFlow R fVec (topKRoutes fVec 1)) xStar <
        flowCoverage (reconstructedLinkFlow R fVec (topKRoutes fVec 3)) xStar ∧
      flowCoverage (reconstructedLinkFlow R fVec (topKRoutes fVec 3)) xStar < 1 ∧
      0 < linkRMSE (reconstructedLinkFlow R fVec (topKRoutes fVec 1)) xStar ∧
      reconstructedLinkFlow R fVec (topKRoutes fVec 5) = xStar ∧
      flowCoverage (reconstructedLinkFlow R fVec (topKRoutes fVec 5)) xStar = 1 ∧
      linkMAE (reconstructedLinkFlow R fVec (topKRoutes fVec 5)) xStar = 0 ∧
      linkRMSE (reconstructedLinkFlow R fVec (topKRoutes fVec 5)) xStar = 0 ∧
      linkCorr (reconstructedLinkFlow R fVec (topKRoutes fVec 5)) xStar ∈ Set.Icc (-1) 1 ∧
      monteCarloMean (fun _ : Fin 3 ↦ (10 : ℝ)) = 10 := by
  have hbpr_pos : ∀ u v (e : MethodRoadHom u v),
      0 < methodFft e ∧ 0 < methodCap e ∧ 0 < methodA e ∧ 0 < methodB e := by
    intro u v _; refine ⟨?_, by norm_num [methodCap], by norm_num [methodA], by norm_num [methodB]⟩
    dsimp only [methodFft]; split_ifs <;> norm_num
  have hfit : ∀ u v (e : MethodRoadHom u v),
      bprFittingLoss (fun k : Fin 3 ↦
        ((k : ℝ), bprDelay (methodFft e) (methodCap e) (methodA e) (methodB e) (k : ℝ)))
        (methodFft e) (methodCap e) (methodA e) (methodB e) = 0 :=
    fun _ _ _ ↦ (bprFittingLoss_eq_zero_iff _ _ _ _ _).mpr fun _ ↦ rfl
  obtain ⟨hf_feas, hf_eq⟩ := method_routeFlow_feasible_and_wardrop
  have hdLink_nn : ∀ ⦃u v : Fin 3⦄ (e : MethodRoadHom u v) {x : ℝ}, 0 ≤ x →
      0 ≤ bprLinkDelay methodFft methodCap methodA methodB e x :=
    fun u v e _ hx ↦ bprDelay_nonneg (hbpr_pos u v e).1.le (hbpr_pos u v e).2.1
      (hbpr_pos u v e).2.2.1.le hx
  have hdLink_mono : ∀ ⦃u v : Fin 3⦄ (e : MethodRoadHom u v),
      MonotoneOn (bprLinkDelay methodFft methodCap methodA methodB e) (Set.Ici 0) :=
    fun u v e ↦ monotoneOn_bprDelay (hbpr_pos u v e).1.le (hbpr_pos u v e).2.1
      (hbpr_pos u v e).2.2.1.le (hbpr_pos u v e).2.2.2.le
  have hdCharger_mono : ∀ c : ↥methodS, MonotoneOn (methodChargerDelay c.1) (Set.Ici 0) :=
    fun _ x _ y _ hxy ↦ by change 1 + x ≤ 1 + y; linarith
  have hf_min := isMinOn_of_isWardropEquilibrium hdLink_mono hdCharger_mono hf_feas hf_eq
  have hlf_feas := isFeasibleLinkFlow_routeFlowToLinkFlow hf_feas
  have hlf_min := isMinOn_routeFlowToLinkFlow_of_isMinOn hdLink_nn hdLink_mono hf_feas hf_min
  have hlink_eq := (totalLinkFlow_routeFlowToLinkFlow hf_feas).symm
  have hchg_eq := (totalChargerFlow_routeFlowToLinkFlow hf_feas).2.symm
  have huniq : ∀ f' : RouteFlow MethodRoadHom methodS methodO methodD,
      IsFeasibleRouteFlow methodDemand f' →
      IsWardropEquilibrium (bprLinkDelay methodFft methodCap methodA methodB)
        methodChargerDelay methodBenefit f' →
      linkFlowOfRoute f' = methodLF.totalLinkFlow := by
    intro f' hf' heq'
    exact (bpr_wardrop_linkFlow_unique methodBenefit
      (fun u v e ↦ (hbpr_pos u v e).1) (fun u v e ↦ (hbpr_pos u v e).2.1)
      (fun u v e ↦ (hbpr_pos u v e).2.2.1) (fun u v e ↦ (hbpr_pos u v e).2.2.2)
      hdCharger_mono hf_feas hf' hf_eq heq').symm.trans hlink_eq
  obtain ⟨hrec_feas, hrec_full, hmae_full, hrmse_full, hcov_full,
    hcov1_pos, hcov1_lt3, hcov3_lt1, hrmse1_pos, hrec5_eq, hcov5, hmae5, hrmse5, hcorr5⟩ :=
    method_witness_recovery_and_topK
  exact ⟨MethodRoadHom, instFintypeMethodRoadHom, instDecidableEqMethodRoadHom,
    methodS, methodO, methodD, methodFft, methodCap, methodA, methodB,
    methodChargerDelay, methodBenefit, methodDemand,
    methodLF, methodRouteFlow, methodLibEquiv, methodFVec,
    hbpr_pos, hfit, hlf_feas, hlf_min, hf_feas, hf_eq, hlink_eq, hchg_eq, huniq,
    hrec_feas, hrec_full, hmae_full, hrmse_full, hcov_full,
    hcov1_pos, hcov1_lt3, hcov3_lt1, hrmse1_pos, hrec5_eq, hcov5, hmae5, hrmse5, hcorr5,
    monteCarloMean_const 10⟩

end Witness

end Papers.arxiv_2512_12081
