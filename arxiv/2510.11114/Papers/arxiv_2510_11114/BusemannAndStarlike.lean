module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Alan P Jose, "Rough
   isometry between Gromov hyperbolic spaces and unbounded uniformization", arXiv:2510.11114,
   https://arxiv.org/abs/2510.11114. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import PaperLib.Topology.MetricSpace.GromovBoundary.Compactification
public import PaperLib.Topology.MetricSpace.GromovBoundary.QuasiGeodesicRay

import TauCeti.Topology.EMetricSpace.Ascoli

/-!
# Gromov Boundary, Busemann Functions, and Rough Starlikeness

This module formalizes the sequential Gromov boundary basepoint invariance, extended Gromov
products and Väisälä's sandwich inequalities, Busemann functions $b_{\xi, o}(x)$ and their
quasi-Lipschitz and basepoint-change estimates, rough starlikeness with respect to a boundary
point, boundary maps induced by rough isometries and rough similarities, and invariance of rough
starlikeness under rough isometries between proper geodesic Gromov hyperbolic spaces from
Allu–Jose (`arXiv:2510.11114v1`).

## Main declarations

- `isGromovSeq_iff_of_basepoint`, `gromovSeqEquiv_iff_of_basepoint`,
  `boundaryChangeBasepoint`: basepoint invariance of Gromov sequences and the canonical
  equivalence $\partial_\infty X_{o_1} \simeq \partial_\infty X_{o_2}$.
- `seqPointLiminf`, `seqPointLimsup`, `seqPairLimsup`, `pointBoundaryGromovProduct`,
  `infBoundaryGromovProduct`, `vaisala_gromovProduct_sandwich`: extended Gromov products and
  Väisälä's representative sandwich bounds.
- `busemannFn`, `busemannFn_apply_base`, `abs_busemannFn_sub_dist_sub_le`,
  `abs_busemannFn_sub_le_add_ten_delta`, `abs_busemannFn_changeBasepoint_le`: Busemann function
  $b_{\xi, o}(x) = (\xi \mid o)_x - (\xi \mid x)_o$ and its fundamental distance and
  basepoint estimates.
- `IsGeodesicLineJoining`, `IsRoughlyStarlike`, `exists_geodesicLineJoining_of_ne`,
  `IsRoughlyStarlike.of_roughIsometry`: $K$-rough starlikeness with respect to a boundary point
  $\xi \in \partial_\infty X$, existence of bi-infinite geodesic lines joining distinct boundary
  points in proper geodesic Gromov hyperbolic spaces, and transfer of rough starlikeness along
  rough isometries.
- `mapGromovBoundary`, `mapGromovBoundaryRoughSimilarity`, `busemannFn_sub_le_dist`,
  `abs_busemannFn_sub_le_dist`, `abs_busemannFn_sub_map_le`: boundary maps under rough isometries
  and rough similarities, and Lipschitz and rough-isometry bounds
  for Busemann functions.

## Source correspondence

- `\label{allu_jose_004_002}`: `seqPointLiminf`, `seqPointLimsup`, `seqPairLimsup`,
  `pointBoundaryGromovProduct`, `infBoundaryGromovProduct`, `vaisala_gromovProduct_sandwich`.
- `\label{allu_jose_004_003aa}`: `busemannFn`, `busemannFn_apply_base`,
  `abs_busemannFn_sub_dist_sub_le`, `abs_busemannFn_sub_le_add_ten_delta`,
  `abs_busemannFn_changeBasepoint_le`.
- `\label{allu_jose_004_008}`: `IsGromovSeq.map_roughIsometry`,
  `GromovSeqEquiv.map_roughIsometry`, `mapGromovBoundary`, `mapGromovBoundary_mk`,
  `IsGromovSeq.map_roughSimilarity`, `GromovSeqEquiv.map_roughSimilarity`,
  `mapGromovBoundaryRoughSimilarity`, `mapGromovBoundaryRoughSimilarity_mk`.
- `\label{allu_jose_004_009a}`: `busemannFn_sub_le_dist`, `abs_busemannFn_sub_le_dist`,
  `abs_busemannFn_sub_map_le`.
- `\label{allu_jose_004_024a}` (Section 4, lines 716–718 of `arXiv:2510.11114v1`):
  `exists_geodesicLineJoining_of_ne`, `IsRoughlyStarlike.of_roughIsometry`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter Set Topology
open scoped ENNReal

/-! ### Gromov Boundary Basepoint Invariance -/

section BasepointInvariance

private lemma abs_gromovProduct_sub_basepoint_le {X : Type*} [PseudoMetricSpace X]
    (o₁ o₂ x y : X) : |Metric.gromovProduct o₁ x y - Metric.gromovProduct o₂ x y| ≤ dist o₁ o₂ := by
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, abs_le]
  have h1 := dist_triangle o₁ o₂ x
  have h2 := dist_triangle o₁ o₂ y
  have h3 := dist_triangle o₂ o₁ x
  have h4 := dist_triangle o₂ o₁ y
  rw [dist_comm o₂ o₁] at h3 h4
  exact ⟨by linarith, by linarith⟩

private lemma isGromovSeq_of_basepoint {X : Type*} [PseudoMetricSpace X]
    {o₁ o₂ : X} {u : ℕ → X} (hu : Metric.IsGromovSeq o₁ u) : Metric.IsGromovSeq o₂ u := fun M ↦
  let ⟨N, hN⟩ := hu (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o₁ o₂ (u m) (u n))).1
    linarith [hN m hm n hn]⟩

private lemma gromovSeqEquiv_of_basepoint {X : Type*} [PseudoMetricSpace X]
    {o₁ o₂ : X} {u v : ℕ → X} (huv : Metric.GromovSeqEquiv o₁ u v) :
    Metric.GromovSeqEquiv o₂ u v := fun M ↦
  let ⟨N, hN⟩ := huv (M + dist o₁ o₂)
  ⟨N, fun m hm n hn ↦ by
    have h := (abs_sub_le_iff.mp (abs_gromovProduct_sub_basepoint_le o₁ o₂ (u m) (v n))).1
    linarith [hN m hm n hn]⟩

/-- Gromov convergence of a sequence is independent of the choice of basepoint. -/
theorem isGromovSeq_iff_of_basepoint {X : Type*} [PseudoMetricSpace X]
    (o₁ o₂ : X) (u : ℕ → X) :
    Metric.IsGromovSeq o₁ u ↔ Metric.IsGromovSeq o₂ u :=
  ⟨isGromovSeq_of_basepoint, isGromovSeq_of_basepoint⟩

/-- Gromov equivalence of two sequences is independent of the choice of basepoint. -/
theorem gromovSeqEquiv_iff_of_basepoint {X : Type*} [PseudoMetricSpace X]
    (o₁ o₂ : X) (u v : ℕ → X) :
    Metric.GromovSeqEquiv o₁ u v ↔ Metric.GromovSeqEquiv o₂ u v :=
  ⟨gromovSeqEquiv_of_basepoint, gromovSeqEquiv_of_basepoint⟩

/-- Canonical basepoint-change equivalence between sequential Gromov boundaries
`Metric.GromovBoundary o₁` and `Metric.GromovBoundary o₂`. -/
def boundaryChangeBasepoint {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o₁ o₂ : X) : Metric.GromovBoundary o₁ ≃ Metric.GromovBoundary o₂ where
  toFun := Quotient.lift
    (fun a ↦ Metric.GromovBoundary.mk a.1 ((isGromovSeq_iff_of_basepoint o₁ o₂ a.1).mp a.2))
    (fun _ _ h ↦ (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr
      ((gromovSeqEquiv_iff_of_basepoint o₁ o₂ _ _).mp h))
  invFun := Quotient.lift
    (fun a ↦ Metric.GromovBoundary.mk a.1 ((isGromovSeq_iff_of_basepoint o₂ o₁ a.1).mp a.2))
    (fun _ _ h ↦ (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr
      ((gromovSeqEquiv_iff_of_basepoint o₂ o₁ _ _).mp h))
  left_inv ξ := by
    induction ξ using Metric.GromovBoundary.ind with
    | h u hu => exact (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr hu
  right_inv ξ := by
    induction ξ using Metric.GromovBoundary.ind with
    | h u hu => exact (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr hu

@[simp]
theorem boundaryChangeBasepoint_mk {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o₁ o₂ : X) (u : ℕ → X) (hu : Metric.IsGromovSeq o₁ u) :
    boundaryChangeBasepoint o₁ o₂ (Metric.GromovBoundary.mk u hu) =
      Metric.GromovBoundary.mk u ((isGromovSeq_iff_of_basepoint o₁ o₂ u).mp hu) :=
  rfl

@[simp]
theorem boundaryChangeBasepoint_self {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) :
    boundaryChangeBasepoint o o ξ = ξ := by
  induction ξ using Metric.GromovBoundary.ind with
  | h u hu => exact (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr hu

@[simp]
theorem boundaryChangeBasepoint_trans {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o₁ o₂ o₃ : X) (ξ : Metric.GromovBoundary o₁) :
    boundaryChangeBasepoint o₂ o₃ (boundaryChangeBasepoint o₁ o₂ ξ) =
      boundaryChangeBasepoint o₁ o₃ ξ := by
  induction ξ using Metric.GromovBoundary.ind with
  | h u hu => rfl

@[simp]
theorem boundaryChangeBasepoint_symm {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o₁ o₂ : X) :
    (boundaryChangeBasepoint o₁ o₂).symm = boundaryChangeBasepoint o₂ o₁ :=
  rfl

end BasepointInvariance

/-! ### Extended Gromov Products and Väisälä's Sandwich Lemma -/

section ExtendedGromovProducts

/-- Lower limit of the extended Gromov product $(x \mid u_n)_o$ in $[0, \infty]$. -/
noncomputable def seqPointLiminf {X : Type*} [PseudoMetricSpace X]
    (o x : X) (u : ℕ → X) : ℝ≥0∞ :=
  ⨆ N : ℕ, ⨅ n ≥ N, ENNReal.ofReal (Metric.gromovProduct o x (u n))

/-- Upper limit of the extended Gromov product $(x \mid u_n)_o$ in $[0, \infty]$. -/
noncomputable def seqPointLimsup {X : Type*} [PseudoMetricSpace X]
    (o x : X) (u : ℕ → X) : ℝ≥0∞ :=
  ⨅ N : ℕ, ⨆ n ≥ N, ENNReal.ofReal (Metric.gromovProduct o x (u n))

/-- Double-index upper limit of $(u_m \mid v_n)_o$ in $[0, \infty]$. -/
noncomputable def seqPairLimsup {X : Type*} [PseudoMetricSpace X]
    (o : X) (u v : ℕ → X) : ℝ≥0∞ :=
  ⨅ N : ℕ, ⨆ m ≥ N, ⨆ n ≥ N, ENNReal.ofReal (Metric.gromovProduct o (u m) (v n))

/-- Infimum-based Gromov product $(x \mid \xi)_o \in [0, \infty]$ between an interior point
$x \in X$ and a boundary point $\xi \in \partial_\infty X$. -/
noncomputable def pointBoundaryGromovProduct {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o x : X) (ξ : Metric.GromovBoundary o) : ℝ≥0∞ :=
  ⨅ (u : ℕ → X) (hu : Metric.IsGromovSeq o u) (_ : Metric.GromovBoundary.mk u hu = ξ),
    seqPointLiminf o x u

/-- Infimum-based Gromov product $(\xi \mid \eta)_o \in [0, \infty]$ between two boundary points
$\xi, \eta \in \partial_\infty X$. -/
noncomputable def infBoundaryGromovProduct {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o : X) (ξ η : Metric.GromovBoundary o) : ℝ≥0∞ :=
  ⨅ (u : ℕ → X) (hu : Metric.IsGromovSeq o u) (_ : Metric.GromovBoundary.mk u hu = ξ)
    (v : ℕ → X) (hv : Metric.IsGromovSeq o v) (_ : Metric.GromovBoundary.mk v hv = η),
    Metric.seqPairLiminf o u v

private lemma iInf_point_tail_le {f : ℕ → ℝ≥0∞} {N n : ℕ} (hn : n ≥ N) :
    (⨅ n' ≥ N, f n') ≤ f n :=
  iInf_le_of_le n (iInf_le _ hn)

private lemma le_iSup_point_tail {f : ℕ → ℝ≥0∞} {N n : ℕ} (hn : n ≥ N) :
    f n ≤ ⨆ n' ≥ N, f n' :=
  le_iSup_of_le n (le_iSup_of_le hn le_rfl)

private lemma iInf_point_tail_le_seqPointLiminf {X : Type*} [PseudoMetricSpace X]
    (o x : X) (u : ℕ → X) (N : ℕ) :
    (⨅ n ≥ N, ENNReal.ofReal (Metric.gromovProduct o x (u n))) ≤ seqPointLiminf o x u :=
  le_iSup (fun N' ↦ ⨅ n ≥ N', ENNReal.ofReal (Metric.gromovProduct o x (u n))) N

private lemma le_seqPointLiminf_of_exists {X : Type*} [PseudoMetricSpace X]
    {o x : X} {u : ℕ → X} {r : ℝ≥0∞}
    (h : ∃ N : ℕ, ∀ n ≥ N, r ≤ ENNReal.ofReal (Metric.gromovProduct o x (u n))) :
    r ≤ seqPointLiminf o x u :=
  let ⟨N, hN⟩ := h
  le_iSup_of_le N (le_iInf fun n ↦ le_iInf fun hn ↦ hN n hn)

private lemma exists_nat_of_lt_seqPointLiminf {X : Type*} [PseudoMetricSpace X]
    {o x : X} {u : ℕ → X} {r : ℝ≥0∞} (hr : r < seqPointLiminf o x u) :
    ∃ N : ℕ, ∀ n ≥ N, r < ENNReal.ofReal (Metric.gromovProduct o x (u n)) :=
  let ⟨N, hN⟩ := lt_iSup_iff.mp hr
  ⟨N, fun _ hn ↦ lt_of_lt_of_le hN (iInf_point_tail_le hn)⟩

private lemma exists_ge_of_lt_seqPointLimsup {X : Type*} [PseudoMetricSpace X]
    {o x : X} {u : ℕ → X} {r : ℝ≥0∞} (hr : r < seqPointLimsup o x u) (N : ℕ) :
    ∃ n ≥ N, r < ENNReal.ofReal (Metric.gromovProduct o x (u n)) := by
  have hN := lt_of_lt_of_le hr (iInf_le _ N)
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hN
  obtain ⟨hnN, hlt⟩ := lt_iSup_iff.mp hn
  exact ⟨n, hnN, hlt⟩

private lemma exists_ge_of_lt_seqPairLimsup {X : Type*} [PseudoMetricSpace X]
    {o : X} {u v : ℕ → X} {r : ℝ≥0∞} (hr : r < seqPairLimsup o u v) (N : ℕ) :
    ∃ m ≥ N, ∃ n ≥ N, r < ENNReal.ofReal (Metric.gromovProduct o (u m) (v n)) := by
  have hN := lt_of_lt_of_le hr (iInf_le _ N)
  obtain ⟨m, hm⟩ := lt_iSup_iff.mp hN
  obtain ⟨hmN, hm'⟩ := lt_iSup_iff.mp hm
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hm'
  obtain ⟨hnN, hlt⟩ := lt_iSup_iff.mp hn
  exact ⟨m, hmN, n, hnN, hlt⟩

private lemma seqPointLiminf_le_seqPointLimsup {X : Type*} [PseudoMetricSpace X]
    (o x : X) (u : ℕ → X) : seqPointLiminf o x u ≤ seqPointLimsup o x u :=
  iSup_le fun N₁ ↦ le_iInf fun N₂ ↦
    (iInf_point_tail_le (f := fun n ↦ ENNReal.ofReal (Metric.gromovProduct o x (u n)))
      (N := N₁) (le_max_left N₁ N₂)).trans
      (le_iSup_point_tail (f := fun n ↦ ENNReal.ofReal (Metric.gromovProduct o x (u n)))
        (N := N₂) (le_max_right N₁ N₂))

private lemma seqPairLiminf_le_seqPairLimsup {X : Type*} [PseudoMetricSpace X]
    (o : X) (u v : ℕ → X) : Metric.seqPairLiminf o u v ≤ seqPairLimsup o u v := by
  refine iSup_le fun N₁ ↦ le_iInf fun N₂ ↦ ?_
  let K := max N₁ N₂
  have h1 : (⨅ m ≥ N₁, ⨅ n ≥ N₁, ENNReal.ofReal (Metric.gromovProduct o (u m) (v n))) ≤
      ENNReal.ofReal (Metric.gromovProduct o (u K) (v K)) :=
    (iInf_le_of_le K (iInf_le _ (le_max_left N₁ N₂))).trans
      (iInf_le_of_le K (iInf_le _ (le_max_left N₁ N₂)))
  have h2 : ENNReal.ofReal (Metric.gromovProduct o (u K) (v K)) ≤
      ⨆ m ≥ N₂, ⨆ n ≥ N₂, ENNReal.ofReal (Metric.gromovProduct o (u m) (v n)) :=
    le_iSup_of_le K (le_iSup_of_le (le_max_right N₁ N₂)
      (le_iSup_of_le K (le_iSup_of_le (le_max_right N₁ N₂) le_rfl)))
  exact h1.trans h2

private lemma seqPointLimsup_le_seqPointLiminf_add {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ) {o : X} (x : X)
    {u u' : ℕ → X} (hu : Metric.GromovSeqEquiv o u u') :
    seqPointLimsup o x u ≤ seqPointLiminf o x u' + ENNReal.ofReal δ :=
  le_of_forall_lt_imp_le_of_dense fun s hs ↦ by
    obtain ⟨m₀, _, hlt₀⟩ := exists_ge_of_lt_seqPointLimsup hs 0
    have hs_ne : s ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt₀ le_top)
    obtain ⟨N, hN⟩ := hu s.toReal
    refine tsub_le_iff_right.mp (le_seqPointLiminf_of_exists ⟨N, fun n' hn' ↦
      tsub_le_iff_right.mpr ?_⟩)
    obtain ⟨m, hmN, hltm⟩ := exists_ge_of_lt_seqPointLimsup hs N
    have hrm : s.toReal < Metric.gromovProduct o x (u m) := by
      by_contra hle
      exact hltm.not_ge (ENNReal.ofReal_toReal hs_ne ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
    have hhyp := hδ.le_gromovProduct_add o x (u m) (u' n')
    have hmin : s.toReal ≤ min (Metric.gromovProduct o x (u m))
        (Metric.gromovProduct o (u m) (u' n')) :=
      le_min hrm.le (hN m hmN n' hn')
    rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg o x (u' n')) hδ.nonneg,
      ← ENNReal.ofReal_toReal hs_ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma seqPairLimsup_le_seqPairLiminf_add {X : Type*} [PseudoMetricSpace X]
    {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ) {o : X}
    {u u' v v' : ℕ → X} (hu : Metric.GromovSeqEquiv o u u')
    (hv : Metric.GromovSeqEquiv o v v') :
    seqPairLimsup o u v ≤ Metric.seqPairLiminf o u' v' + ENNReal.ofReal (2 * δ) :=
  le_of_forall_lt_imp_le_of_dense fun s hs ↦ by
    obtain ⟨m₀, _, n₀, _, hlt₀⟩ := exists_ge_of_lt_seqPairLimsup hs 0
    have hs_ne : s ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt₀ le_top)
    obtain ⟨N₁, hN₁⟩ := hu s.toReal
    obtain ⟨N₂, hN₂⟩ := hv s.toReal
    refine tsub_le_iff_right.mp (Metric.le_seqPairLiminf_of_exists ⟨max N₁ N₂, fun m' hm' n' hn' ↦
      tsub_le_iff_right.mpr ?_⟩)
    obtain ⟨m, hmN, n, hnN, hltmn⟩ := exists_ge_of_lt_seqPairLimsup hs (max N₁ N₂)
    have hrmn : s.toReal < Metric.gromovProduct o (u m) (v n) := by
      by_contra hle
      exact hltmn.not_ge (ENNReal.ofReal_toReal hs_ne ▸ ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
    have hu' : s.toReal ≤ Metric.gromovProduct o (u' m') (u m) := by
      rw [Metric.gromovProduct_comm]
      exact hN₁ m ((le_max_left _ _).trans hmN) m' ((le_max_left _ _).trans hm')
    have hv' : s.toReal ≤ Metric.gromovProduct o (v n) (v' n') :=
      hN₂ n ((le_max_right _ _).trans hnN) n' ((le_max_right _ _).trans hn')
    have h1 := hδ.le_gromovProduct_add o (u' m') (u m) (v n)
    have h2 := hδ.le_gromovProduct_add o (u' m') (v n) (v' n')
    have hmin1 : s.toReal ≤ min (Metric.gromovProduct o (u' m') (u m))
        (Metric.gromovProduct o (u m) (v n)) := le_min hu' hrmn.le
    have hmin2 : s.toReal - δ ≤ min (Metric.gromovProduct o (u' m') (v n))
        (Metric.gromovProduct o (v n) (v' n')) :=
      le_min (by linarith) (by linarith [hδ.nonneg])
    rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg o (u' m') (v' n'))
        (by linarith [hδ.nonneg]), ← ENNReal.ofReal_toReal hs_ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Väisälä's sandwich lemma (`\label{allu_jose_004_002}`, Väisälä Lemma 5.11): for any
$\delta$-hyperbolic space $X$ and sequences $(u_n) \in \xi$, $(v_n) \in \eta$, the sequence
upper and lower limits of Gromov products are sandwiched within $2\delta$ (for two boundary
points) and $\delta$ (for an interior point and a boundary point) of the infimum-based
extended Gromov products. -/
theorem vaisala_gromovProduct_sandwich {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ)
    (o x : X) {u v : ℕ → X} (hu : Metric.IsGromovSeq o u) (hv : Metric.IsGromovSeq o v)
    {ξ η : Metric.GromovBoundary o}
    (hξ : Metric.GromovBoundary.mk u hu = ξ) (hη : Metric.GromovBoundary.mk v hv = η) :
    (infBoundaryGromovProduct o ξ η ≤ Metric.seqPairLiminf o u v ∧
      Metric.seqPairLiminf o u v ≤ seqPairLimsup o u v ∧
      seqPairLimsup o u v ≤ infBoundaryGromovProduct o ξ η + ENNReal.ofReal (2 * δ)) ∧
    (pointBoundaryGromovProduct o x ξ ≤ seqPointLiminf o x u ∧
      seqPointLiminf o x u ≤ seqPointLimsup o x u ∧
      seqPointLimsup o x u ≤ pointBoundaryGromovProduct o x ξ + ENNReal.ofReal δ) := by
  refine ⟨⟨?_, seqPairLiminf_le_seqPairLimsup o u v, ?_⟩,
    ⟨?_, seqPointLiminf_le_seqPointLimsup o x u, ?_⟩⟩
  · exact iInf_le_of_le u <| (iInf_le _ hu).trans <| (iInf_le _ hξ).trans <|
      iInf_le_of_le v <| (iInf_le _ hv).trans (iInf_le _ hη)
  · refine tsub_le_iff_right.mp (le_iInf fun u' ↦ le_iInf fun hu' ↦ le_iInf fun hξ' ↦
      le_iInf fun v' ↦ le_iInf fun hv' ↦ le_iInf fun hη' ↦ tsub_le_iff_right.mpr ?_)
    exact seqPairLimsup_le_seqPairLiminf_add hδ
      ((Metric.GromovBoundary.mk_eq_mk_iff hu hu').mp (hξ.trans hξ'.symm))
      ((Metric.GromovBoundary.mk_eq_mk_iff hv hv').mp (hη.trans hη'.symm))
  · exact iInf_le_of_le u <| (iInf_le _ hu).trans (iInf_le _ hξ)
  · refine tsub_le_iff_right.mp (le_iInf fun u' ↦ le_iInf fun hu' ↦ le_iInf fun hξ' ↦
      tsub_le_iff_right.mpr ?_)
    exact seqPointLimsup_le_seqPointLiminf_add hδ x
      ((Metric.GromovBoundary.mk_eq_mk_iff hu hu').mp (hξ.trans hξ'.symm))

end ExtendedGromovProducts

/-! ### Busemann Functions -/

section BusemannFunction

private lemma seqPointLiminf_le_dist {X : Type*} [PseudoMetricSpace X]
    (o x : X) (u : ℕ → X) : seqPointLiminf o x u ≤ ENNReal.ofReal (dist o x) :=
  iSup_le fun N ↦ (iInf_point_tail_le (N := N) le_rfl).trans
    (ENNReal.ofReal_le_ofReal (Metric.gromovProduct_le_dist_left o x (u N)))

private lemma pointBoundaryGromovProduct_le_dist {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o x : X) (ξ : Metric.GromovBoundary o) :
    pointBoundaryGromovProduct o x ξ ≤ ENNReal.ofReal (dist o x) := by
  obtain ⟨u, hu, hξ⟩ := ξ.exists_rep
  exact (iInf_le_of_le u <| (iInf_le _ hu).trans (iInf_le _ hξ)).trans
    (seqPointLiminf_le_dist o x u)

private lemma pointBoundaryGromovProduct_ne_top {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o x : X) (ξ : Metric.GromovBoundary o) :
    pointBoundaryGromovProduct o x ξ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (pointBoundaryGromovProduct_le_dist o x ξ)

/-- Canonical Busemann function $b_{\xi, o}(x) = (\xi \mid o)_x - (\xi \mid x)_o$ based at
$\xi \in \partial_\infty X$ and $o \in X$. -/
noncomputable def busemannFn {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) (x : X) : ℝ :=
  (pointBoundaryGromovProduct x o (boundaryChangeBasepoint o x ξ)).toReal -
    (pointBoundaryGromovProduct o x ξ).toReal

/-- The Busemann function $b_{\xi, o}$ vanishes at the basepoint $o$. -/
theorem busemannFn_apply_base {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ξ : Metric.GromovBoundary o) :
    busemannFn o ξ o = 0 := by
  simp only [busemannFn, boundaryChangeBasepoint_self, sub_self]

private lemma abs_toReal_pointBoundaryGromovProduct_sub_le {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ)
    (o x : X) {u : ℕ → X} (hu : Metric.IsGromovSeq o u)
    {ξ : Metric.GromovBoundary o} (hξ : Metric.GromovBoundary.mk u hu = ξ) :
    ∃ N : ℕ, ∀ n ≥ N,
      |(pointBoundaryGromovProduct o x ξ).toReal - Metric.gromovProduct o x (u n)| ≤ δ := by
  obtain ⟨N, hN⟩ := hu (dist o x + 2 * δ + 1)
  refine ⟨N, fun n hn ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have hle : ENNReal.ofReal (Metric.gromovProduct o x (u n) - δ) ≤
        pointBoundaryGromovProduct o x ξ := by
      refine le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hξ' ↦ ?_
      have huv : Metric.GromovSeqEquiv o u v :=
        (Metric.GromovBoundary.mk_eq_mk_iff hu hv).mp (hξ.trans hξ'.symm)
      obtain ⟨M, hM⟩ := huv (dist o x + 2 * δ + 1)
      refine le_seqPointLiminf_of_exists ⟨M, fun k hk ↦ ENNReal.ofReal_le_ofReal ?_⟩
      let m := max N M
      have h1 := hδ.le_gromovProduct_add o (u n) (u m) (v k)
      have h2 := hN n hn m (le_max_left N M)
      have h3 := hM m (le_max_right N M) k hk
      have h4 := hδ.le_gromovProduct_add o x (u n) (v k)
      have h5 := Metric.gromovProduct_le_dist_left o x (u n)
      rcases le_total (Metric.gromovProduct o (u n) (u m))
          (Metric.gromovProduct o (u m) (v k)) with hm1 | hm1 <;>
        rcases le_total (Metric.gromovProduct o x (u n))
          (Metric.gromovProduct o (u n) (v k)) with hm2 | hm2
      · rw [min_eq_left hm1] at h1; rw [min_eq_left hm2] at h4; linarith [hδ.nonneg]
      · rw [min_eq_left hm1] at h1; rw [min_eq_right hm2] at h4; linarith [hδ.nonneg]
      · rw [min_eq_right hm1] at h1; rw [min_eq_left hm2] at h4; linarith [hδ.nonneg]
      · rw [min_eq_right hm1] at h1; rw [min_eq_right hm2] at h4; linarith [hδ.nonneg]
    have htoR := ENNReal.toReal_mono (pointBoundaryGromovProduct_ne_top o x ξ) hle
    by_cases hsub : 0 ≤ Metric.gromovProduct o x (u n) - δ
    · rw [ENNReal.toReal_ofReal hsub] at htoR; linarith
    · push Not at hsub
      have : 0 ≤ (pointBoundaryGromovProduct o x ξ).toReal := ENNReal.toReal_nonneg
      linarith
  · have hup_seq : seqPointLimsup o x u ≤ ENNReal.ofReal (Metric.gromovProduct o x (u n) + δ) := by
      refine (iInf_le _ N).trans (iSup_le fun m ↦ iSup_le fun hm ↦ ENNReal.ofReal_le_ofReal ?_)
      have h1 := hδ.le_gromovProduct_add o x (u m) (u n)
      have h2 := hN m hm n hn
      have h3 := Metric.gromovProduct_le_dist_left o x (u m)
      rcases le_total (Metric.gromovProduct o x (u m))
          (Metric.gromovProduct o (u m) (u n)) with hmin | hmin
      · rw [min_eq_left hmin] at h1; linarith [hδ.nonneg]
      · rw [min_eq_right hmin] at h1; linarith [hδ.nonneg]
    have hsand := (vaisala_gromovProduct_sandwich hδ o x hu hu hξ hξ).2
    have hle : pointBoundaryGromovProduct o x ξ ≤
        ENNReal.ofReal (Metric.gromovProduct o x (u n) + δ) :=
      hsand.1.trans (hsand.2.1.trans hup_seq)
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal
      (add_nonneg (Metric.gromovProduct_nonneg o x (u n)) hδ.nonneg)] at htoR
    linarith

/-- Approximation of the Busemann function along any representing Gromov sequence
(`\eqref{allu_jose_004_003a}`, Buyalo–Schroeder Lemma 3.1.1). -/
theorem abs_busemannFn_sub_dist_sub_le {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ)
    (o x : X) {u : ℕ → X} (hu : Metric.IsGromovSeq o u)
    {ξ : Metric.GromovBoundary o} (hξ : Metric.GromovBoundary.mk u hu = ξ) :
    ∃ N : ℕ, ∀ n ≥ N,
      |busemannFn o ξ x - (dist x (u n) - dist o (u n))| ≤ 2 * δ := by
  have hu' : Metric.IsGromovSeq x u := (isGromovSeq_iff_of_basepoint o x u).mp hu
  have hξ' : Metric.GromovBoundary.mk u hu' = boundaryChangeBasepoint o x ξ := by
    rw [← hξ, boundaryChangeBasepoint_mk]
  obtain ⟨N₁, hN₁⟩ := abs_toReal_pointBoundaryGromovProduct_sub_le hδ o x hu hξ
  obtain ⟨N₂, hN₂⟩ := abs_toReal_pointBoundaryGromovProduct_sub_le hδ x o hu' hξ'
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := abs_le.mp (hN₁ n ((le_max_left _ _).trans hn))
  have h2 := abs_le.mp (hN₂ n ((le_max_right _ _).trans hn))
  have hdiff : dist x (u n) - dist o (u n) =
      Metric.gromovProduct x o (u n) - Metric.gromovProduct o x (u n) := by
    rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_comm x o]
    ring
  rw [busemannFn, hdiff, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Coarse $1$-Lipschitz estimate for the Busemann function (`\eqref{allu_jose_004_003}`,
Buyalo–Schroeder Proposition 3.1.5(1)). -/
theorem abs_busemannFn_sub_le_add_ten_delta {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ)
    (o : X) (ξ : Metric.GromovBoundary o) (x x' : X) :
    |busemannFn o ξ x - busemannFn o ξ x'| ≤ dist x x' + 10 * δ := by
  obtain ⟨u, hu, hξ⟩ := ξ.exists_rep
  obtain ⟨N₁, hN₁⟩ := abs_busemannFn_sub_dist_sub_le hδ o x hu hξ
  obtain ⟨N₂, hN₂⟩ := abs_busemannFn_sub_dist_sub_le hδ o x' hu hξ
  let n := max N₁ N₂
  have h1 := abs_le.mp (hN₁ n (le_max_left _ _))
  have h2 := abs_le.mp (hN₂ n (le_max_right _ _))
  have htri1 : dist x (u n) - dist x' (u n) ≤ dist x x' := by linarith [dist_triangle x x' (u n)]
  have htri2 : dist x' (u n) - dist x (u n) ≤ dist x x' := by
    rw [dist_comm x x']; linarith [dist_triangle x' x (u n)]
  rw [abs_le]
  exact ⟨by linarith [hδ.nonneg], by linarith [hδ.nonneg]⟩

/-- Basepoint-change cocycle bound for Busemann functions (`\eqref{allu_jose_004_004}`,
Buyalo–Schroeder Lemma 3.1.2). -/
theorem abs_busemannFn_changeBasepoint_le {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic X δ)
    (o o' : X) (ξ : Metric.GromovBoundary o) (x : X) :
    |busemannFn o ξ x - busemannFn o' (boundaryChangeBasepoint o o' ξ) x - busemannFn o ξ o'| ≤
      6 * δ := by
  obtain ⟨u, hu, hξ⟩ := ξ.exists_rep
  have hu' : Metric.IsGromovSeq o' u := (isGromovSeq_iff_of_basepoint o o' u).mp hu
  have hξ' : Metric.GromovBoundary.mk u hu' = boundaryChangeBasepoint o o' ξ := by
    rw [← hξ, boundaryChangeBasepoint_mk]
  obtain ⟨N₁, hN₁⟩ := abs_busemannFn_sub_dist_sub_le hδ o x hu hξ
  obtain ⟨N₂, hN₂⟩ := abs_busemannFn_sub_dist_sub_le hδ o' x hu' hξ'
  obtain ⟨N₃, hN₃⟩ := abs_busemannFn_sub_dist_sub_le hδ o o' hu hξ
  let n := max N₁ (max N₂ N₃)
  have h1 := abs_le.mp (hN₁ n (le_max_left _ _))
  have h2 := abs_le.mp (hN₂ n ((le_max_left _ _).trans (le_max_right _ _)))
  have h3 := abs_le.mp (hN₃ n ((le_max_right _ _).trans (le_max_right _ _)))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end BusemannFunction

/-! ### Rough Starlikeness, Rough Isometries, and Lemma 3.1 -/

section RoughStarlikenessAndRoughIsometry

/-- A bi-infinite geodesic line $\gamma : \mathbb{R} \to X$ joins $\zeta \in \partial_\infty X$
at $-\infty$ to $\xi \in \partial_\infty X$ at $+\infty$. -/
def IsGeodesicLineJoining {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (γ : ℝ → X) (ζ ξ : Metric.GromovBoundary o) : Prop :=
  Metric.IsGeodesicLine γ ∧
    (∃ hu : Metric.IsGromovSeq o (fun n : ℕ ↦ γ (-(n : ℝ))),
      Metric.GromovBoundary.mk _ hu = ζ) ∧
    (∃ hv : Metric.IsGromovSeq o (fun n : ℕ ↦ γ (n : ℝ)),
      Metric.GromovBoundary.mk _ hv = ξ)

/-- A Gromov hyperbolic space $X$ is $K$-roughly starlike with respect to
$\xi \in \partial_\infty X$ if $K \ge 0$ and every $x \in X$ lies within distance $K$ of some
geodesic line joining some $\zeta \in \partial_\infty X$ to $\xi$. -/
def IsRoughlyStarlike {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (K : ℝ) (ξ : Metric.GromovBoundary o) : Prop :=
  0 ≤ K ∧ ∀ x : X, ∃ (ζ : Metric.GromovBoundary o) (γ : ℝ → X),
    IsGeodesicLineJoining o γ ζ ξ ∧ ∃ t₀ : ℝ, dist x (γ t₀) ≤ K

/-- Extracts the rough-isometry property from a `(1, C)`-quasi-isometry. -/
theorem isRoughIsometry_of_isQuasiIsometry {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometry 1 C f) :
    Metric.IsRoughIsometry f C := by
  rw [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff] at hf
  rw [Metric.isRoughIsometry_iff]
  refine ⟨hf.1.2.1, fun x₁ x₂ ↦ abs_le.mpr ?_⟩
  obtain ⟨hlo, hhi⟩ := hf.1.2.2 x₁ x₂
  rw [inv_one, one_mul] at hlo
  rw [one_mul] at hhi
  exact ⟨by linarith, by linarith⟩

private lemma abs_gromovProduct_map_sub_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : Y → X} {lam : ℝ} (hf : Metric.IsRoughIsometry f lam)
    (o y₁ y₂ : Y) :
    |Metric.gromovProduct (f o) (f y₁) (f y₂) - Metric.gromovProduct o y₁ y₂| ≤
      (3 / 2) * lam := by
  obtain ⟨_, hdist⟩ := Metric.isRoughIsometry_iff.mp hf
  have h1 := abs_le.mp (hdist o y₁)
  have h2 := abs_le.mp (hdist o y₂)
  have h3 := abs_le.mp (hdist y₁ y₂)
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- A rough isometry maps Gromov sequences to Gromov sequences. -/
theorem IsGromovSeq.map_roughIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : Y → X} {lam : ℝ} (hf : Metric.IsRoughIsometry f lam) {o : Y} {u : ℕ → Y}
    (hu : Metric.IsGromovSeq o u) :
    Metric.IsGromovSeq (f o) (f ∘ u) := fun M ↦ by
  obtain ⟨N, hN⟩ := hu (M + (3 / 2) * lam)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h := (abs_le.mp (abs_gromovProduct_map_sub_le hf o (u m) (u n))).1
  dsimp [Function.comp]
  linarith [hN m hm n hn]

/-- A rough isometry preserves Gromov equivalence of sequences. -/
theorem GromovSeqEquiv.map_roughIsometry {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : Y → X} {lam : ℝ} (hf : Metric.IsRoughIsometry f lam) {o : Y} {u v : ℕ → Y}
    (huv : Metric.GromovSeqEquiv o u v) :
    Metric.GromovSeqEquiv (f o) (f ∘ u) (f ∘ v) := fun M ↦ by
  obtain ⟨N, hN⟩ := huv (M + (3 / 2) * lam)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h := (abs_le.mp (abs_gromovProduct_map_sub_le hf o (u m) (v n))).1
  dsimp [Function.comp]
  linarith [hN m hm n hn]

/-- Boundary map $\partial_\infty Y \to \partial_\infty X$ induced by a rough isometry
$f : Y \to X$. -/
def mapGromovBoundary {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {f : Y → X} {lam : ℝ} (hf : Metric.IsRoughIsometry f lam) (o : Y)
    (ω : Metric.GromovBoundary o) : Metric.GromovBoundary (f o) :=
  Quotient.lift
    (fun a ↦ Metric.GromovBoundary.mk (f ∘ a.1) (IsGromovSeq.map_roughIsometry hf a.2))
    (fun _ _ h ↦ (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr
      (GromovSeqEquiv.map_roughIsometry hf h))
    ω

@[simp]
theorem mapGromovBoundary_mk {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {f : Y → X} {lam : ℝ} (hf : Metric.IsRoughIsometry f lam) (o : Y)
    (u : ℕ → Y) (hu : Metric.IsGromovSeq o u) :
    mapGromovBoundary hf o (Metric.GromovBoundary.mk u hu) =
      Metric.GromovBoundary.mk (f ∘ u) (IsGromovSeq.map_roughIsometry hf hu) :=
  rfl

private lemma pointBoundaryGromovProduct_le_add_half {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (o x z : X) (ω : Metric.GromovBoundary o) :
    pointBoundaryGromovProduct o x ω ≤
      pointBoundaryGromovProduct o z ω + ENNReal.ofReal ((dist o x - dist o z + dist x z) / 2) := by
  have hnonneg : 0 ≤ (dist o x - dist o z + dist x z) / 2 := by
    have := dist_triangle o x z; linarith
  refine tsub_le_iff_right.mp (le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun hω ↦
    tsub_le_iff_right.mpr ?_)
  refine (iInf_le_of_le u <| (iInf_le _ hu).trans (iInf_le _ hω)).trans ?_
  refine iSup_le fun N ↦ le_trans (tsub_le_iff_right.mp (le_iInf fun n ↦ le_iInf fun hn ↦
    tsub_le_iff_right.mpr ?_)) (add_le_add (iInf_point_tail_le_seqPointLiminf _ _ _ N) le_rfl)
  refine (iInf_point_tail_le (N := N) hn).trans ?_
  rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg o z (u n)) hnonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : dist z (u n) ≤ dist x z + dist x (u n) := by
    rw [dist_comm x z]; exact dist_triangle z x (u n)
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq]
  linarith

private lemma pointBoundaryGromovProduct_basepoint_sub_le {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] (b a o : X) (ω : Metric.GromovBoundary o) :
    pointBoundaryGromovProduct b o (boundaryChangeBasepoint o b ω) ≤
      pointBoundaryGromovProduct a o (boundaryChangeBasepoint o a ω) +
        ENNReal.ofReal ((dist o b - dist o a + dist a b) / 2) := by
  have hnonneg : 0 ≤ (dist o b - dist o a + dist a b) / 2 := by
    have := dist_triangle o b a; rw [dist_comm b a] at this; linarith
  refine tsub_le_iff_right.mp (le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun hωa ↦
    tsub_le_iff_right.mpr ?_)
  have huo : Metric.IsGromovSeq o u := (isGromovSeq_iff_of_basepoint a o u).mp hu
  have hub : Metric.IsGromovSeq b u := (isGromovSeq_iff_of_basepoint o b u).mp huo
  have hωb : Metric.GromovBoundary.mk u hub = boundaryChangeBasepoint o b ω := by
    have h1 : Metric.GromovBoundary.mk u huo = ω := by
      calc Metric.GromovBoundary.mk u huo
          = boundaryChangeBasepoint a o (Metric.GromovBoundary.mk u hu) := rfl
        _ = boundaryChangeBasepoint a o (boundaryChangeBasepoint o a ω) := by rw [hωa]
        _ = ω := by rw [boundaryChangeBasepoint_trans, boundaryChangeBasepoint_self]
    rw [← h1, boundaryChangeBasepoint_mk]
  refine (iInf_le_of_le u <| (iInf_le _ hub).trans (iInf_le _ hωb)).trans ?_
  refine iSup_le fun N ↦ le_trans (tsub_le_iff_right.mp (le_iInf fun n ↦ le_iInf fun hn ↦
    tsub_le_iff_right.mpr ?_)) (add_le_add (iInf_point_tail_le_seqPointLiminf _ _ _ N) le_rfl)
  refine (iInf_point_tail_le (N := N) hn).trans ?_
  rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg a o (u n)) hnonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : dist b (u n) ≤ dist a (u n) + dist a b := by
    rw [dist_comm a b, add_comm]; exact dist_triangle b a (u n)
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_comm b o, dist_comm a o]
  linarith

/-- One-sided $1$-Lipschitz inequality for the Busemann function (`\label{allu_jose_004_009b}`,
Lemma 3.1(a)). -/
theorem busemannFn_sub_le_dist {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ω : Metric.GromovBoundary o) (x z : X) :
    busemannFn o ω x - dist x z ≤ busemannFn o ω z ∧
      busemannFn o ω z ≤ busemannFn o ω x + dist x z := by
  have hstep : ∀ a b : X, busemannFn o ω b ≤ busemannFn o ω a + dist a b := by
    intro a b
    have hnonneg1 : 0 ≤ (dist o b - dist o a + dist a b) / 2 := by
      have := dist_triangle o b a; rw [dist_comm b a] at this; linarith
    have hnonneg2 : 0 ≤ (dist o a - dist o b + dist a b) / 2 := by
      have := dist_triangle o a b; linarith
    have h1 := pointBoundaryGromovProduct_basepoint_sub_le b a o ω
    have h2 := pointBoundaryGromovProduct_le_add_half o a b ω
    have h1R := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr
        ⟨pointBoundaryGromovProduct_ne_top a o _, ENNReal.ofReal_ne_top⟩) h1
    have h2R := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨pointBoundaryGromovProduct_ne_top o b ω, ENNReal.ofReal_ne_top⟩) h2
    rw [ENNReal.toReal_add (pointBoundaryGromovProduct_ne_top a o _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hnonneg1] at h1R
    rw [ENNReal.toReal_add (pointBoundaryGromovProduct_ne_top o b ω) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hnonneg2] at h2R
    simp only [busemannFn]
    linarith
  exact ⟨by linarith [hstep z x, dist_comm z x], hstep x z⟩

/-- Exact $1$-Lipschitz bound $|b_{\omega, o}(x) - b_{\omega, o}(z)| \le d(x, z)$ for the
Busemann function (`\label{allu_jose_004_009b}`, Lemma 3.1(a)). -/
theorem abs_busemannFn_sub_le_dist {X : Type*} [PseudoMetricSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ω : Metric.GromovBoundary o) (x z : X) :
    |busemannFn o ω x - busemannFn o ω z| ≤ dist x z := by
  obtain ⟨h1, h2⟩ := busemannFn_sub_le_dist o ω x z
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_toReal_pointBoundaryGromovProduct_map_sub_le {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {lam : ℝ} {f : Y → X} (hf : Metric.IsQuasiIsometry 1 lam f)
    (o x : Y) (ω : Metric.GromovBoundary o) :
    |(pointBoundaryGromovProduct (f o) (f x)
        (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω)).toReal -
      (pointBoundaryGromovProduct o x ω).toReal| ≤ (5 / 2) * lam := by
  classical
  have hrough := isRoughIsometry_of_isQuasiIsometry hf
  have hlam : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp hrough).1
  have hhalf : 0 ≤ (5 / 2) * lam := by linarith
  have h1 : pointBoundaryGromovProduct (f o) (f x) (mapGromovBoundary hrough o ω) ≤
      pointBoundaryGromovProduct o x ω + ENNReal.ofReal ((5 / 2) * lam) := by
    refine tsub_le_iff_right.mp (le_iInf fun u ↦ le_iInf fun hu ↦ le_iInf fun hω ↦
      tsub_le_iff_right.mpr ?_)
    have hω' : Metric.GromovBoundary.mk (f ∘ u) (IsGromovSeq.map_roughIsometry hrough hu) =
        mapGromovBoundary hrough o ω := by rw [← hω, mapGromovBoundary_mk]
    refine (iInf_le_of_le (f ∘ u) <|
      (iInf_le _ (IsGromovSeq.map_roughIsometry hrough hu)).trans (iInf_le _ hω')).trans ?_
    refine iSup_le fun N ↦ le_trans (tsub_le_iff_right.mp (le_iInf fun n ↦ le_iInf fun hn ↦
      tsub_le_iff_right.mpr ?_)) (add_le_add (iInf_point_tail_le_seqPointLiminf _ _ _ N) le_rfl)
    refine (iInf_point_tail_le (N := N) hn).trans ?_
    rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg o x (u n)) hhalf]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgp := (abs_le.mp (abs_gromovProduct_map_sub_le hrough o x (u n))).2
    dsimp [Function.comp]
    linarith
  have h2 : pointBoundaryGromovProduct o x ω ≤
      pointBoundaryGromovProduct (f o) (f x) (mapGromovBoundary hrough o ω) +
        ENNReal.ofReal ((5 / 2) * lam) := by
    obtain ⟨u₀, hu₀, hω₀⟩ := ω.exists_rep
    refine tsub_le_iff_right.mp (le_iInf fun v ↦ le_iInf fun hv ↦ le_iInf fun hvω ↦
      tsub_le_iff_right.mpr ?_)
    let w : ℕ → Y := fun n ↦ Classical.choose (hf.exists_dist_le (v n))
    have hw_dist : ∀ n : ℕ, dist (f (w n)) (v n) ≤ lam :=
      fun n ↦ Classical.choose_spec (hf.exists_dist_le (v n))
    have hvw_eq : Metric.GromovSeqEquiv (f o) (f ∘ w) v := fun M ↦ by
      obtain ⟨N, hN⟩ := hv (M + lam)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hlip := Metric.gromovProduct_sub_le_dist (f o) (v m) (f (w m)) (v n)
      rw [dist_comm (v m) (f (w m))] at hlip
      dsimp [Function.comp]
      linarith [hN m hm n hn, hw_dist m]
    have hwu_eq : Metric.GromovSeqEquiv o w u₀ := fun M ↦ by
      have h1' : Metric.GromovSeqEquiv (f o) v (f ∘ u₀) :=
        (Metric.GromovBoundary.mk_eq_mk_iff hv (IsGromovSeq.map_roughIsometry hrough hu₀)).mp
          (hvω.trans (hω₀ ▸ (mapGromovBoundary_mk hrough o u₀ hu₀).symm))
      obtain ⟨N, hN⟩ := (hvw_eq.trans h1') (M + (3 / 2) * lam)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hgp := (abs_le.mp (abs_gromovProduct_map_sub_le hrough o (w m) (u₀ n))).2
      dsimp [Function.comp] at hN
      linarith [hN m hm n hn]
    have hw : Metric.IsGromovSeq o w := hwu_eq.isGromovSeq_left
    have hwω : Metric.GromovBoundary.mk w hw = ω :=
      ((Metric.GromovBoundary.mk_eq_mk_iff hw hu₀).mpr hwu_eq).trans hω₀
    refine (iInf_le_of_le w <| (iInf_le _ hw).trans (iInf_le _ hwω)).trans ?_
    refine iSup_le fun N ↦ le_trans (tsub_le_iff_right.mp (le_iInf fun n ↦ le_iInf fun hn ↦
      tsub_le_iff_right.mpr ?_)) (add_le_add (iInf_point_tail_le_seqPointLiminf _ _ _ N) le_rfl)
    refine (iInf_point_tail_le (N := N) hn).trans ?_
    rw [← ENNReal.ofReal_add (Metric.gromovProduct_nonneg (f o) (f x) (v n)) hhalf]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgp := (abs_le.mp (abs_gromovProduct_map_sub_le hrough o x (w n))).1
    have hlip := Metric.gromovProduct_sub_le_dist (f o) (f (w n)) (v n) (f x)
    rw [Metric.gromovProduct_comm (f o) (f (w n)) (f x),
      Metric.gromovProduct_comm (f o) (v n) (f x)] at hlip
    linarith [hw_dist n]
  have hfin1 := pointBoundaryGromovProduct_ne_top (f o) (f x) (mapGromovBoundary hrough o ω)
  have hfin2 := pointBoundaryGromovProduct_ne_top o x ω
  have h1R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin2, ENNReal.ofReal_ne_top⟩) h1
  have h2R := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, ENNReal.ofReal_ne_top⟩) h2
  rw [ENNReal.toReal_add hfin2 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hhalf] at h1R
  rw [ENNReal.toReal_add hfin1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hhalf] at h2R
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Distortion bound $|b_{\omega, o}(x) - b_{\omega', f(o)}(f(x))| \le 5\lambda$ for Busemann
functions under a $(1, \lambda)$-quasi-isometry (`\label{allu_jose_004_009c}`, Lemma 3.1(b)). -/
theorem abs_busemannFn_sub_map_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {lam : ℝ} {f : Y → X} (hf : Metric.IsQuasiIsometry 1 lam f)
    (o x : Y) (ω : Metric.GromovBoundary o) :
    |busemannFn o ω x -
      busemannFn (f o) (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω) (f x)| ≤
      5 * lam := by
  have hrough := isRoughIsometry_of_isQuasiIsometry hf
  have hcomm : boundaryChangeBasepoint (f o) (f x) (mapGromovBoundary hrough o ω) =
      mapGromovBoundary hrough x (boundaryChangeBasepoint o x ω) := by
    induction ω using Metric.GromovBoundary.ind with
    | h u hu => rfl
  have h1 := abs_le.mp (abs_toReal_pointBoundaryGromovProduct_map_sub_le hf o x ω)
  have h2 := abs_le.mp
    (abs_toReal_pointBoundaryGromovProduct_map_sub_le hf x o (boundaryChangeBasepoint o x ω))
  rw [busemannFn, busemannFn, hcomm, abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ### Rough-Similarity Boundary Maps and Transfer of Rough Starlikeness -/

private lemma abs_gromovProduct_roughSimilarity_sub_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : Y → X} {κ τ : ℝ} (hf : Metric.IsRoughSimilarity f κ τ)
    (o y₁ y₂ : Y) :
    |Metric.gromovProduct (f o) (f y₁) (f y₂) - κ * Metric.gromovProduct o y₁ y₂| ≤
      (3 / 2) * τ := by
  obtain ⟨_, _, hdist⟩ := Metric.isRoughSimilarity_iff.mp hf
  have h1 := abs_le.mp (hdist o y₁)
  have h2 := abs_le.mp (hdist o y₂)
  have h3 := abs_le.mp (hdist y₁ y₂)
  rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- A $(\kappa, \tau)$-rough similarity maps Gromov sequences to Gromov sequences. -/
theorem IsGromovSeq.map_roughSimilarity {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : Y → X} {κ τ : ℝ} (hf : Metric.IsRoughSimilarity f κ τ) {o : Y} {u : ℕ → Y}
    (hu : Metric.IsGromovSeq o u) :
    Metric.IsGromovSeq (f o) (f ∘ u) := fun M ↦ by
  obtain ⟨N, hN⟩ := hu ((M + (3 / 2) * τ) / κ)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h := (abs_le.mp (abs_gromovProduct_roughSimilarity_sub_le hf o (u m) (u n))).1
  have hmul : M + (3 / 2) * τ ≤ κ * Metric.gromovProduct o (u m) (u n) :=
    (div_le_iff₀' hf.lam_pos).mp (hN m hm n hn)
  dsimp [Function.comp]
  linarith

/-- A $(\kappa, \tau)$-rough similarity preserves Gromov equivalence of sequences. -/
theorem GromovSeqEquiv.map_roughSimilarity {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {f : Y → X} {κ τ : ℝ} (hf : Metric.IsRoughSimilarity f κ τ)
    {o : Y} {u v : ℕ → Y} (huv : Metric.GromovSeqEquiv o u v) :
    Metric.GromovSeqEquiv (f o) (f ∘ u) (f ∘ v) := fun M ↦ by
  obtain ⟨N, hN⟩ := huv ((M + (3 / 2) * τ) / κ)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have h := (abs_le.mp (abs_gromovProduct_roughSimilarity_sub_le hf o (u m) (v n))).1
  have hmul : M + (3 / 2) * τ ≤ κ * Metric.gromovProduct o (u m) (v n) :=
    (div_le_iff₀' hf.lam_pos).mp (hN m hm n hn)
  dsimp [Function.comp]
  linarith

/-- Boundary map $\partial_\infty Y \to \partial_\infty X$ induced by a $(\kappa, \tau)$-rough
similarity $f : Y \to X$. -/
def mapGromovBoundaryRoughSimilarity {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {f : Y → X} {κ τ : ℝ} (hf : Metric.IsRoughSimilarity f κ τ) (o : Y)
    (ω : Metric.GromovBoundary o) : Metric.GromovBoundary (f o) :=
  Quotient.lift
    (fun a ↦ Metric.GromovBoundary.mk (f ∘ a.1) (IsGromovSeq.map_roughSimilarity hf a.2))
    (fun _ _ h ↦ (Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr
      (GromovSeqEquiv.map_roughSimilarity hf h))
    ω

@[simp]
theorem mapGromovBoundaryRoughSimilarity_mk {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {f : Y → X} {κ τ : ℝ} (hf : Metric.IsRoughSimilarity f κ τ) (o : Y)
    (u : ℕ → Y) (hu : Metric.IsGromovSeq o u) :
    mapGromovBoundaryRoughSimilarity hf o (Metric.GromovBoundary.mk u hu) =
      Metric.GromovBoundary.mk (f ∘ u) (IsGromovSeq.map_roughSimilarity hf hu) :=
  rfl

private lemma abs_projIcc_zero_one_sub_le (a b : ℝ) :
    |(projIcc (0 : ℝ) 1 zero_le_one a : ℝ) - (projIcc (0 : ℝ) 1 zero_le_one b : ℝ)| ≤ |a - b| := by
  simp only [coe_projIcc]
  rw [max_comm 0 (min 1 a), max_comm 0 (min 1 b), min_comm 1 a, min_comm 1 b]
  refine (abs_max_sub_max_le_abs (min a 1) (min b 1) 0).trans ?_
  cases le_total a 1 <;> cases le_total b 1 <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    rw [abs_le] <;> constructor <;>
    linarith [abs_nonneg (a - b), le_abs_self (a - b), neg_le_abs (a - b)]

private lemma gromovSeqEquiv_of_infinitely_close {X : Type*} [PseudoMetricSpace X]
    {δ C : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X) {o : X} {u w : ℕ → X}
    (hu : Metric.IsGromovSeq o u) (hw : Metric.IsGromovSeq o w)
    (hclose : ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ N, dist (u n) (w m) ≤ C) :
    Metric.GromovSeqEquiv o u w := fun M ↦ by
  obtain ⟨n_0, _, m_0, _, hC0⟩ := hclose 0
  have hC_nn : 0 ≤ C := dist_nonneg.trans hC0
  obtain ⟨N₁, hN₁⟩ := hu (M + C + 2 * δ)
  obtain ⟨N₂, hN₂⟩ := hw (M + C + 2 * δ)
  let N := max N₁ N₂
  obtain ⟨n₀, hn₀, m₀, hm₀, hdist₀⟩ := hclose N
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have hu_step : M + C + 2 * δ ≤ Metric.gromovProduct o (u n) (u n₀) :=
    hN₁ n ((le_max_left _ _).trans hn) n₀ ((le_max_left _ _).trans hn₀)
  have hw_step : M + C + 2 * δ ≤ Metric.gromovProduct o (w m₀) (w m) :=
    hN₂ m₀ ((le_max_right _ _).trans hm₀) m ((le_max_right _ _).trans hm)
  have hlip : Metric.gromovProduct o (u n) (u n₀) - Metric.gromovProduct o (u n) (w m₀) ≤
      dist (u n₀) (w m₀) := by
    have h := Metric.gromovProduct_sub_le_dist o (u n₀) (w m₀) (u n)
    simpa only [Metric.gromovProduct_comm o _ (u n)] using h
  have hmid : M + 2 * δ ≤
      min (Metric.gromovProduct o (u n) (w m₀)) (Metric.gromovProduct o (w m₀) (w m)) :=
    le_min (by linarith) (by linarith)
  linarith [hδ.le_gromovProduct o (u n) (w m₀) (w m), hδ.nonneg]

private lemma gromovBoundary_mk_congr {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {o : X} {u₁ u₂ : ℕ → X}
    (hu₁ : Metric.IsGromovSeq o u₁) (hu₂ : Metric.IsGromovSeq o u₂) (heq : u₁ = u₂) :
    Metric.GromovBoundary.mk u₁ hu₁ = Metric.GromovBoundary.mk u₂ hu₂ := by
  subst heq; rfl

private lemma isGeodesicLineJoining_of_limits {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    {o : X} {γ : ℝ → X} (hγ : Metric.IsGeodesicLine γ) {ζ ξ : Metric.GromovBoundary o}
    (hneg : hγ.isQuasiGeodesicLine.negLimit o = ζ)
    (hpos : hγ.isQuasiGeodesicLine.posLimit o = ξ) :
    IsGeodesicLineJoining o γ ζ ξ := by
  let hq := hγ.isQuasiGeodesicLine
  have hneg_eq : (fun n : ℕ ↦ γ (0 - (n : ℝ))) = fun n : ℕ ↦ γ (-(n : ℝ)) := by ext n; simp
  have hpos_eq : (fun n : ℕ ↦ γ (0 + (n : ℝ))) = fun n : ℕ ↦ γ (n : ℝ) := by ext n; simp
  have hu : Metric.IsGromovSeq o (fun n : ℕ ↦ γ (-(n : ℝ))) :=
    hneg_eq ▸ (hq.isQuasiGeodesicRay_neg 0).isGromovSeq o
  have hv : Metric.IsGromovSeq o (fun n : ℕ ↦ γ (n : ℝ)) :=
    hpos_eq ▸ (hq.isQuasiGeodesicRay_pos 0).isGromovSeq o
  exact ⟨hγ,
    ⟨hu, (gromovBoundary_mk_congr hu ((hq.isQuasiGeodesicRay_neg 0).isGromovSeq o)
      hneg_eq.symm).trans hneg⟩,
    ⟨hv, (gromovBoundary_mk_congr hv ((hq.isQuasiGeodesicRay_pos 0).isGromovSeq o)
      hpos_eq.symm).trans hpos⟩⟩

private lemma ray_limit_eq_posLimit_or_negLimit_of_track {X : Type*} [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    {δ C B : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X)
    {o : X} {q : ℝ → X} (hq : Metric.IsQuasiGeodesicLine 1 C q)
    {ρ : ℝ → X} (hρ : Metric.IsGeodesicRay ρ)
    (htrack : ∀ t ≥ 0, ∃ r : ℝ, dist (ρ t) (q r) ≤ B) :
    hρ.isQuasiGeodesicRay.limit o = hq.posLimit o ∨
      hρ.isQuasiGeodesicRay.limit o = hq.negLimit o := by
  have hC : 0 ≤ C := hq.nonneg
  have hB : 0 ≤ B := by obtain ⟨_, hd⟩ := htrack 0 le_rfl; exact dist_nonneg.trans hd
  let K := B + C + 1
  by_contra! hne
  obtain ⟨hnot_pos, hnot_neg⟩ := hne
  have hnot1 : ¬ ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ N, dist (ρ (n : ℝ)) (q (0 + (m : ℝ))) ≤ K := fun h ↦
    hnot_pos ((Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr
      (gromovSeqEquiv_of_infinitely_close hδ (hρ.isQuasiGeodesicRay.isGromovSeq o)
        ((hq.isQuasiGeodesicRay_pos 0).isGromovSeq o) h))
  have hnot2 : ¬ ∀ N : ℕ, ∃ n ≥ N, ∃ m ≥ N, dist (ρ (n : ℝ)) (q (0 - (m : ℝ))) ≤ K := fun h ↦
    hnot_neg ((Metric.GromovBoundary.mk_eq_mk_iff _ _).mpr
      (gromovSeqEquiv_of_infinitely_close hδ (hρ.isQuasiGeodesicRay.isGromovSeq o)
        ((hq.isQuasiGeodesicRay_neg 0).isGromovSeq o) h))
  push Not at hnot1 hnot2
  obtain ⟨N₁, hN₁⟩ := hnot1
  obtain ⟨N₂, hN₂⟩ := hnot2
  let N := max N₁ N₂
  obtain ⟨n, hn⟩ := exists_nat_ge
    (max (N : ℝ) ((N : ℝ) + 1 + C + dist (ρ 0) (q 0) + B))
  have hn_N : N ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn)
  have hn_big : (N : ℝ) + 1 + C + dist (ρ 0) (q 0) + B ≤ (n : ℝ) := (le_max_right _ _).trans hn
  obtain ⟨r, hr⟩ := htrack (n : ℝ) (Nat.cast_nonneg n)
  have hd0n : dist (ρ 0) (ρ (n : ℝ)) = (n : ℝ) := by
    rw [hρ 0 le_rfl (n : ℝ) (Nat.cast_nonneg n), zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]
  have hqr0 : dist (q 0) (q r) ≤ |r| + C := by
    simpa only [one_mul, zero_sub, abs_neg] using hq.dist_le 0 r
  have hr_abs : (N : ℝ) + 1 ≤ |r| := by
    have htri1 := dist_triangle (ρ 0) (q 0) (ρ (n : ℝ))
    have htri2 := dist_triangle (q 0) (q r) (ρ (n : ℝ))
    rw [dist_comm (q r) (ρ (n : ℝ))] at htri2
    linarith
  rcases le_or_gt 0 r with hr_nn | hr_neg
  · rw [abs_of_nonneg hr_nn] at hr_abs
    let m : ℕ := ⌊r⌋₊
    have hm_N : N ≤ m := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hrm_diff : |r - (m : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hr_nn))]
      linarith [Nat.lt_floor_add_one r]
    have hq_step : dist (q r) (q (0 + (m : ℝ))) ≤ 1 + C := by
      simpa only [zero_add, one_mul] using (hq.dist_le r (m : ℝ)).trans (by linarith)
    have htot : dist (ρ (n : ℝ)) (q (0 + (m : ℝ))) ≤ K := by
      dsimp [K]; linarith [dist_triangle (ρ (n : ℝ)) (q r) (q (0 + (m : ℝ)))]
    exact absurd htot (not_le.mpr (hN₁ n ((le_max_left _ _).trans hn_N) m
      ((le_max_left _ _).trans hm_N)))
  · have hr_pos : 0 ≤ -r := neg_nonneg.mpr hr_neg.le
    rw [abs_of_neg hr_neg] at hr_abs
    let m : ℕ := ⌊-r⌋₊
    have hm_N : N ≤ m := Nat.le_floor (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hrm_diff : |r - (0 - (m : ℝ))| ≤ 1 := by
      rw [zero_sub, show r - -(m : ℝ) = -((-r) - (m : ℝ)) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hr_pos))]
      linarith [Nat.lt_floor_add_one (-r)]
    have hq_step : dist (q r) (q (0 - (m : ℝ))) ≤ 1 + C :=
      (hq.dist_le r (0 - (m : ℝ))).trans (by rw [one_mul]; linarith)
    have htot : dist (ρ (n : ℝ)) (q (0 - (m : ℝ))) ≤ K := by
      dsimp [K]; linarith [dist_triangle (ρ (n : ℝ)) (q r) (q (0 - (m : ℝ)))]
    exact absurd htot (not_le.mpr (hN₂ n ((le_max_right _ _).trans hn_N) m
      ((le_max_right _ _).trans hm_N)))

/-- In any proper geodesic Gromov hyperbolic space $X$, any two distinct Gromov boundary points
$\zeta \ne \xi$ are joined by a genuine bi-infinite geodesic line $\gamma : \mathbb{R} \to X$ with
$\gamma(-\infty) = \zeta$ and $\gamma(+\infty) = \xi$. -/
theorem exists_geodesicLineJoining_of_ne {X : Type*} [MetricSpace X] [ProperSpace X]
    [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    {o : X} {ζ ξ : Metric.GromovBoundary o} (hζξ : ζ ≠ ξ) :
    ∃ γ : ℝ → X, IsGeodesicLineJoining o γ ζ ξ := by
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨q, hq, hq_pos, hq_neg⟩ := hδ.exists_quasiGeodesicLine_between hζξ.symm
  obtain ⟨H, hH, hmorse⟩ := hδ.morse_stability_continuous le_rfl
    (by linarith [hδ.nonneg] : (0 : ℝ) ≤ 20 * δ)
  let R : ℕ → ℝ := fun k ↦ (k : ℝ) + 20 * δ + H + 1
  have hR_pos (k : ℕ) : 0 < R k := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k, hδ.nonneg]
  choose σ hσ using fun k : ℕ ↦
    TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (q (-R k)) (q (R k))
  have h0_mem (k : ℕ) : (0 : ℝ) ∈ Icc (-R k) (R k) := ⟨by linarith [hR_pos k], (hR_pos k).le⟩
  have hq_seg (k : ℕ) : Metric.IsQuasiGeodesic 1 (20 * δ) q (-R k) (R k) :=
    hq.isQuasiGeodesic (by linarith [hR_pos k])
  choose u hu_mem hu_dist using fun k : ℕ ↦
    (hmorse (-R k) (R k) q (σ k) (hq_seg k) (hσ k)).2 0 (h0_mem k)
  let L : ℕ → ℝ := fun k ↦ dist (q (-R k)) (q (R k))
  have huL_ge (k : ℕ) : (k : ℝ) + 1 ≤ u k * L k := by
    have hd_src : dist (q (-R k)) (σ k (u k)) = u k * L k := by
      have h := (hσ k).dist_eq 0 (left_mem_Icc.mpr zero_le_one) (u k) (hu_mem k)
      rw [(hσ k).source, zero_sub, abs_neg, abs_of_nonneg (hu_mem k).1] at h
      exact h
    have hq_lo := hq.le_dist (-R k) 0
    rw [inv_one, one_mul, sub_zero, abs_neg, abs_of_pos (hR_pos k)] at hq_lo
    have htri := dist_triangle (q (-R k)) (σ k (u k)) (q 0)
    rw [dist_comm (σ k (u k)) (q 0)] at htri
    dsimp [R, L] at hq_lo hd_src ⊢
    linarith [hu_dist k]
  have h1uL_ge (k : ℕ) : (k : ℝ) + 1 ≤ (1 - u k) * L k := by
    have hd_tgt : dist (σ k (u k)) (q (R k)) = (1 - u k) * L k := by
      have h := (hσ k).dist_eq (u k) (hu_mem k) 1 (right_mem_Icc.mpr zero_le_one)
      rw [(hσ k).target, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu_mem k).2)] at h
      exact h
    have hq_lo := hq.le_dist 0 (R k)
    rw [inv_one, one_mul, zero_sub, abs_neg, abs_of_pos (hR_pos k)] at hq_lo
    have htri := dist_triangle (q 0) (σ k (u k)) (q (R k))
    dsimp [R, L] at hq_lo hd_tgt ⊢
    linarith [hu_dist k]
  have hL_pos (k : ℕ) : 0 < L k := by
    have hsum : 2 * (k : ℝ) + 2 ≤ L k := by linarith [huL_ge k, h1uL_ge k]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let v : ℕ → ℝ → X := fun k t ↦
    σ k (projIcc (0 : ℝ) 1 zero_le_one ((u k * L k + t) / L k))
  have hv0 (k : ℕ) : v k 0 = σ k (u k) := by
    dsimp only [v]
    rw [add_zero, mul_div_cancel_right₀ _ (hL_pos k).ne', projIcc_of_mem zero_le_one (hu_mem k)]
  have hv_lip (k : ℕ) (s t : ℝ) : dist (v k s) (v k t) ≤ |s - t| := by
    dsimp only [v]
    rw [(hσ k).dist_eq _ (projIcc (0 : ℝ) 1 zero_le_one _).2
      _ (projIcc (0 : ℝ) 1 zero_le_one _).2]
    calc |(projIcc (0 : ℝ) 1 zero_le_one ((u k * L k + s) / L k) : ℝ) -
            (projIcc (0 : ℝ) 1 zero_le_one ((u k * L k + t) / L k) : ℝ)| * L k
        ≤ |(u k * L k + s) / L k - (u k * L k + t) / L k| * L k :=
          mul_le_mul_of_nonneg_right (abs_projIcc_zero_one_sub_le _ _) (hL_pos k).le
      _ = |s - t| := by
          rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (hL_pos k),
            div_mul_cancel₀ _ (hL_pos k).ne']
  have hvK (k : ℕ) (t : ℝ) : v k t ∈ Metric.closedBall (q 0) (|t| + H) := by
    rw [Metric.mem_closedBall]
    have htri := dist_triangle (v k t) (v k 0) (q 0)
    have hlip0 := hv_lip k t 0
    rw [sub_zero, hv0 k] at hlip0
    rw [hv0 k, dist_comm (σ k (u k)) (q 0)] at htri
    linarith [hu_dist k]
  have hK : ∀ t : ℝ, ∀ ⦃w : ℕ → X⦄, (∀ n, w n ∈ Metric.closedBall (q 0) (|t| + H)) →
      ∃ y, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (w ∘ ψ) atTop (𝓝 y) := fun t _ hw ↦ by
    obtain ⟨y, -, ψ, hψ, hy⟩ := (isCompact_closedBall (q 0) (|t| + H)).tendsto_subseq hw
    exact ⟨y, ψ, hψ, hy⟩
  have hd : ∀ ⦃w₁ w₂ : ℕ → X⦄ ⦃y z : X⦄, Tendsto w₁ atTop (𝓝 y) → Tendsto w₂ atTop (𝓝 z) →
      edist y z ≤ liminf (fun n ↦ edist (w₁ n) (w₂ n)) atTop := fun _ _ _ _ hy hz ↦
    le_of_eq (hy.edist hz).liminf_eq.symm
  have hvω (s t : ℝ) : limsup (fun k ↦ edist (v k s) (v k t)) atTop ≤ edist s t := by
    rw [← limsup_const (f := (atTop : Filter ℕ)) (edist s t)]
    refine limsup_le_limsup <| Eventually.of_forall fun k ↦ ?_
    rw [edist_dist, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hv_lip k s t)
  have hω (t : ℝ) : Tendsto (edist t) (𝓝 t) (𝓝 0) := by
    simpa only [edist_self, id_eq] using ((continuous_const (y := t)).edist continuous_id).tendsto t
  obtain ⟨ψ, hψ, γ, hconv, -⟩ :=
    TauCeti.tendsto_subseq_of_limsup_edist_le hd hvK hK hvω hω
  have hmem_Icc_ev (t : ℝ) : ∀ᶠ j : ℕ in atTop,
      (u (ψ j) * L (ψ j) + t) / L (ψ j) ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [eventually_ge_atTop ⌈|t|⌉₊] with j hj
    have ht_le : |t| ≤ (ψ j : ℝ) :=
      (Nat.le_ceil |t|).trans (Nat.cast_le.mpr (hj.trans (hψ.id_le j)))
    have ht_bounds := abs_le.mp ht_le
    have h1 := huL_ge (ψ j)
    have h2 := h1uL_ge (ψ j)
    have hL_eq : u (ψ j) * L (ψ j) + (1 - u (ψ j)) * L (ψ j) = L (ψ j) := by ring
    exact ⟨div_nonneg (by linarith) (hL_pos (ψ j)).le,
      (div_le_one (hL_pos (ψ j))).mpr (by linarith)⟩
  have hγ : Metric.IsGeodesicLine γ := fun s t ↦ by
    have hev : (fun j : ℕ ↦ dist (v (ψ j) s) (v (ψ j) t)) =ᶠ[atTop] fun _ ↦ |s - t| := by
      filter_upwards [hmem_Icc_ev s, hmem_Icc_ev t] with j hsI htI
      dsimp only [v]
      rw [projIcc_of_mem zero_le_one hsI, projIcc_of_mem zero_le_one htI,
        (hσ (ψ j)).dist_eq _ hsI _ htI]
      change |((u (ψ j) * L (ψ j) + s) / L (ψ j)) - ((u (ψ j) * L (ψ j) + t) / L (ψ j))| *
          L (ψ j) = |s - t|
      rw [← sub_div, add_sub_add_left_eq_sub, abs_div, abs_of_pos (hL_pos (ψ j)),
        div_mul_cancel₀ _ (hL_pos (ψ j)).ne']
    exact tendsto_nhds_unique (((hconv s).dist (hconv t)))
      (tendsto_const_nhds.congr' hev.symm)
  have htrack (t : ℝ) : ∃ r : ℝ, dist (γ t) (q r) ≤ H + 1 := by
    have hdist_ev : ∀ᶠ j : ℕ in atTop, dist (γ t) (v (ψ j) t) < 1 := by
      have htend : Tendsto (fun j ↦ dist (γ t) (v (ψ j) t)) atTop (𝓝 0) := by
        simpa only [dist_self] using (tendsto_const_nhds (x := γ t)).dist (hconv t)
      exact (tendsto_order.mp htend).2 1 zero_lt_one
    obtain ⟨j, hj_mem, hj_close⟩ := (hmem_Icc_ev t |>.and hdist_ev).exists
    have hv_eq : v (ψ j) t = σ (ψ j) ((u (ψ j) * L (ψ j) + t) / L (ψ j)) := by
      dsimp only [v]; rw [projIcc_of_mem zero_le_one hj_mem]
    obtain ⟨r, _, hdr⟩ := (hmorse (-R (ψ j)) (R (ψ j)) q (σ (ψ j)) (hq_seg (ψ j)) (hσ (ψ j))).1
      ((u (ψ j) * L (ψ j) + t) / L (ψ j)) hj_mem
    exact ⟨r, by rw [← hv_eq] at hdr; linarith [dist_triangle (γ t) (v (ψ j) t) (q r)]⟩
  let hq_γ := hγ.isQuasiGeodesicLine
  have hpos_eq : (hγ.isGeodesicRay_pos 0).isQuasiGeodesicRay.limit o = hq_γ.posLimit o := rfl
  have hneg_eq : (hγ.isGeodesicRay_neg 0).isQuasiGeodesicRay.limit o = hq_γ.negLimit o := rfl
  have hpos_or : hq_γ.posLimit o = ξ ∨ hq_γ.posLimit o = ζ := by
    have h := ray_limit_eq_posLimit_or_negLimit_of_track (o := o) hδ hq (hγ.isGeodesicRay_pos 0)
      (fun t _ ↦ htrack (0 + t))
    rwa [hpos_eq, hq_pos, hq_neg] at h
  have hneg_or : hq_γ.negLimit o = ξ ∨ hq_γ.negLimit o = ζ := by
    have h := ray_limit_eq_posLimit_or_negLimit_of_track (o := o) hδ hq (hγ.isGeodesicRay_neg 0)
      (fun t _ ↦ htrack (0 - t))
    rwa [hneg_eq, hq_pos, hq_neg] at h
  have hne_γ : hq_γ.posLimit o ≠ hq_γ.negLimit o := hq_γ.posLimit_ne_negLimit o
  rcases hpos_or with hpos_ξ | hpos_ζ <;> rcases hneg_or with hneg_ξ | hneg_ζ
  · exact False.elim (hne_γ (hpos_ξ.trans hneg_ξ.symm))
  · exact ⟨γ, isGeodesicLineJoining_of_limits hγ hneg_ζ hpos_ξ⟩
  · refine ⟨fun t ↦ γ (-t), isGeodesicLineJoining_of_limits hγ.reverse ?_ ?_⟩
    · have hfun : (fun n : ℕ ↦ γ (-(0 - (n : ℝ)))) = fun n : ℕ ↦ γ (0 + (n : ℝ)) := by
        ext n; simp
      exact (gromovBoundary_mk_congr _ _ hfun).trans hpos_ζ
    · have hfun : (fun n : ℕ ↦ γ (-(0 + (n : ℝ)))) = fun n : ℕ ↦ γ (0 - (n : ℝ)) := by
        ext n; simp
      exact (gromovBoundary_mk_congr _ _ hfun).trans hneg_ξ
  · exact False.elim (hne_γ (hpos_ζ.trans hneg_ζ.symm))

/-- Rough isometries transfer rough starlikeness (`\label{allu_jose_004_024a}`, Section 4,
lines 716–718 of `arXiv:2510.11114v1`): if $\phi : Y \to X$ is a $(1, \lambda)$-quasi-isometry into
a proper geodesic Gromov hyperbolic space $X$ and $Y$ is $K$-roughly starlike with respect to
$\omega \in \partial_\infty Y$, then $X$ is $K'$-roughly starlike with respect to
$\phi(\omega) \in \partial_\infty X$ for an explicit constant $K'$ depending only on $X$,
$\lambda$, and $K$. -/
theorem IsRoughlyStarlike.of_roughIsometry {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [PseudoMetricSpace Y] [Metric.IsGromovHyperbolic Y]
    {lam K : ℝ} {φ : Y → X} (hφ : Metric.IsQuasiIsometry 1 lam φ)
    {o : Y} {ω : Metric.GromovBoundary o} (hY : IsRoughlyStarlike o K ω) :
    ∃ K' : ℝ, IsRoughlyStarlike (φ o) K'
      (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω) := by
  have hrough := isRoughIsometry_of_isQuasiIsometry hφ
  obtain ⟨hlam, hdist⟩ := Metric.isRoughIsometry_iff.mp hrough
  obtain ⟨δ, hδ⟩ := Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X)
  obtain ⟨μ, hμ, hmorse_line⟩ := hδ.morse_stability_line (lam := 1) (c := lam) le_rfl hlam
  let ω' := mapGromovBoundary hrough o ω
  refine ⟨K + 2 * lam + μ, ⟨by linarith [hY.1], fun x ↦ ?_⟩⟩
  obtain ⟨y, hyx⟩ := hφ.exists_dist_le x
  obtain ⟨ζ, η, ⟨hη, ⟨hu, hζ⟩, ⟨hv, hω⟩⟩, t₀, ht₀⟩ := hY.2 y
  let ζ' := mapGromovBoundary hrough o ζ
  let q : ℝ → X := φ ∘ η
  have hq : Metric.IsQuasiGeodesicLine 1 lam q := by
    refine ⟨le_rfl, hlam, fun s t ↦ ?_⟩
    have hd := abs_le.mp (hdist (η s) (η t))
    rw [hη s t] at hd
    rw [inv_one, one_mul]
    dsimp [q]
    exact ⟨by linarith, by linarith⟩
  have hq_pos : hq.posLimit (φ o) = ω' := by
    have heq_seq : (fun n : ℕ ↦ q (0 + (n : ℝ))) = (φ ∘ fun n : ℕ ↦ η (n : ℝ)) := by
      ext n; simp [q]
    have hω' : ω' = Metric.GromovBoundary.mk (φ ∘ fun n : ℕ ↦ η (n : ℝ))
        (IsGromovSeq.map_roughIsometry hrough hv) := by
      dsimp [ω']; rw [← hω, mapGromovBoundary_mk]
    rw [hω']
    exact gromovBoundary_mk_congr _ _ heq_seq
  have hq_neg : hq.negLimit (φ o) = ζ' := by
    have heq_seq : (fun n : ℕ ↦ q (0 - (n : ℝ))) = (φ ∘ fun n : ℕ ↦ η (-(n : ℝ))) := by
      ext n; simp [q]
    have hζ' : ζ' = Metric.GromovBoundary.mk (φ ∘ fun n : ℕ ↦ η (-(n : ℝ)))
        (IsGromovSeq.map_roughIsometry hrough hu) := by
      dsimp [ζ']; rw [← hζ, mapGromovBoundary_mk]
    rw [hζ']
    exact gromovBoundary_mk_congr _ _ heq_seq
  have hζ'ω' : ζ' ≠ ω' := by
    rw [← hq_neg, ← hq_pos]
    exact (hq.posLimit_ne_negLimit (φ o)).symm
  obtain ⟨γ, hγ_join⟩ := exists_geodesicLineJoining_of_ne hζ'ω'
  obtain ⟨hγ, ⟨hu_γ, hζ_γ⟩, ⟨hv_γ, hω_γ⟩⟩ := hγ_join
  have hq_γ : Metric.IsQuasiGeodesicLine 1 lam γ := hγ.isQuasiGeodesicLine.mono le_rfl hlam
  have hq_γ_pos : hq_γ.posLimit (φ o) = ω' := by
    have heq_seq : (fun n : ℕ ↦ γ (0 + (n : ℝ))) = fun n : ℕ ↦ γ (n : ℝ) := by ext n; simp
    exact (gromovBoundary_mk_congr _ _ heq_seq).trans hω_γ
  have hq_γ_neg : hq_γ.negLimit (φ o) = ζ' := by
    have heq_seq : (fun n : ℕ ↦ γ (0 - (n : ℝ))) = fun n : ℕ ↦ γ (-(n : ℝ)) := by ext n; simp
    exact (gromovBoundary_mk_congr _ _ heq_seq).trans hζ_γ
  obtain ⟨s₀, hs₀⟩ :=
    (hmorse_line (φ o) q γ hq hq_γ (hq_pos.trans hq_γ_pos.symm) (hq_neg.trans hq_γ_neg.symm)).1 t₀
  refine ⟨ζ', γ, ⟨hγ, ⟨hu_γ, hζ_γ⟩, ⟨hv_γ, hω_γ⟩⟩, s₀, ?_⟩
  have hdist_yη : dist (φ y) (q t₀) ≤ K + lam := by
    have hd := (abs_le.mp (hdist y (η t₀))).2
    dsimp [q]; linarith
  have htri1 := dist_triangle x (φ y) (γ s₀)
  have htri2 := dist_triangle (φ y) (q t₀) (γ s₀)
  rw [dist_comm x (φ y)] at htri1
  linarith

end RoughStarlikenessAndRoughIsometry

end Papers.arxiv_2510_11114
