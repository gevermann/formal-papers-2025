module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Gheorghe, Adrian Petrușel,
   "Strict fixed point problem, stability results and retraction displacement condition for
   Picard operators", arXiv:2503.00207, https://arxiv.org/abs/2503.00207. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00207.Defs

/-!
# Multivalued Ćirić–Reich–Rus and Combined Hardy–Rogers Contractions (Section 3)

This module formalizes Section 3 (`main.tex` lines 373–496) of Cristina Gheorghe and Adrian
Petrușel, *"Strict fixed point problem, stability results and retraction displacement condition for
Picard operators"* (`arXiv:2503.00207`): Theorem 3.1, Theorem 3.2, the
counterexample $T(x) = \{2x\}$ on $\mathbb{R}$ when $\alpha < 1$ without $\alpha + 2\beta < 1$,
Remark 3.3 (combined Hardy–Rogers contractions), and the witness $T(x) = \overline{B}(0, |x|/5)$.

## Main declarations
- `Papers.arxiv_2503_00207.crr_fixedPoints_eq_strictFixedPoints_eq_singleton`,
  `Papers.arxiv_2503_00207.exists_mem_dist_le_one_div_mul_infDist`,
  `Papers.arxiv_2503_00207.crr_dist_strictFixedPt_le_of_mem`,
  `Papers.arxiv_2503_00207.crr_dist_strictFixedPt_le_infDist`,
  `Papers.arxiv_2503_00207.crr_dist_strictFixedPt_le_retraction_displacement`,
  `Papers.arxiv_2503_00207.crr_hasStrongRetractionDisplacement`
- `Papers.arxiv_2503_00207.crr_hausdorffDist_singleton_le`,
  `Papers.arxiv_2503_00207.crr_hausdorffDist_setImage_le`,
  `Papers.arxiv_2503_00207.crr_hausdorffDist_iterate_le_pow`,
  `Papers.arxiv_2503_00207.crr_tendsto_iterate_hausdorffDist`,
  `Papers.arxiv_2503_00207.crr_tendsto_iterate_hausdorffEDist`,
  `Papers.arxiv_2503_00207.crr_isMultivaluedPicard`,
  `Papers.arxiv_2503_00207.crr_isPsiMultivaluedPicard`
- `Papers.arxiv_2503_00207.crr_isReichZaslavskiWellPosed`,
  `Papers.arxiv_2503_00207.crr_isMultivaluedWellPosed`,
  `Papers.arxiv_2503_00207.crr_hasStrictDataDependence`,
  `Papers.arxiv_2503_00207.crr_isUlamHyersStable`,
  `Papers.arxiv_2503_00207.crr_dist_strictFixedPt_le_ulamHyers_sub_beta`,
  `Papers.arxiv_2503_00207.crr_ostrowski_step_le`,
  `Papers.arxiv_2503_00207.crr_hasOstrowskiStability`,
  `Papers.arxiv_2503_00207.crr_isMultivaluedStrongQuasiContraction`
- `Papers.arxiv_2503_00207.crrExpandingMap`, `Papers.arxiv_2503_00207.crrClosedBallMap`,
  `Papers.arxiv_2503_00207.crr_counterexample_ostrowski_and_quasiContraction_of_alpha_lt_one`,
  `Papers.arxiv_2503_00207.crrClosedBallMap_intendedDomain_witness`
- `Papers.arxiv_2503_00207.hardyRogers_fixedPoints_eq_strictFixedPoints_eq_singleton`,
  `Papers.arxiv_2503_00207.hardyRogers_dist_strictFixedPt_le_retraction_displacement`,
  `Papers.arxiv_2503_00207.hardyRogers_isReichZaslavskiWellPosed`,
  `Papers.arxiv_2503_00207.hardyRogers_hasStrictDataDependence`,
  `Papers.arxiv_2503_00207.hardyRogers_isUlamHyersStable`,
  `Papers.arxiv_2503_00207.hardyRogers_isMultivaluedPicard`,
  `Papers.arxiv_2503_00207.hardyRogers_hasOstrowskiStability`,
  `Papers.arxiv_2503_00207.hardyRogers_isMultivaluedStrongQuasiContraction`
-/
public section

namespace Papers.arxiv_2503_00207
open Bornology Filter Function Metric Set
open scoped ENNReal NNReal Topology
section SharedHelpers
variable {X : Type*} [PseudoMetricSpace X]
private lemma infDist_strictFixedPt_eq_zero {T : X → Set X} {x_star : X} (hx_star : x_star ∈
    Function.strictMultivaluedFixedPoints T) : Metric.infDist x_star (T x_star) = 0 := by
  rw [Function.mem_strictMultivaluedFixedPoints.mp hx_star, Metric.infDist_singleton, dist_self]
private lemma dist_le_infDist_add_hausdorffDist_singleton {T : X → Set X} {y x x_star : X} (hne :
    (T x).Nonempty) (hfin : Metric.hausdorffEDist (T x) {x_star} ≠ ⊤) : dist y x_star ≤
    Metric.infDist y (T x) + Metric.hausdorffDist (T x) {x_star} := by
  have hle : dist y x_star - Metric.hausdorffDist (T x) {x_star} ≤ Metric.infDist y (T x) := by
    rw [Metric.le_infDist hne]; intro z hz
    linarith [dist_triangle y z x_star, dist_le_hausdorffDist_singleton_right hz hfin]
  linarith
private lemma infDist_strictFixedPt_le_hausdorffDist {T : X → Set X} {x x_star : X} (hfin :
    Metric.hausdorffEDist (T x_star) (T x) ≠ ⊤) (hx_star : x_star ∈
    Function.strictMultivaluedFixedPoints T) : Metric.infDist x_star (T x) ≤ Metric.hausdorffDist
    (T x) {x_star} := by
  rw [Metric.hausdorffDist_comm]; exact infDist_le_hausdorffDist_of_mem (mem_singleton x_star)
    ((Function.mem_strictMultivaluedFixedPoints.mp hx_star) ▸ hfin)
private lemma hausdorffEDist_setImage_singleton_ne_top_and_dist_le {T : X → Set X} (hT :
    IsNonemptyValued T) {x_star : X} {k : ℝ} (hk0 : 0 ≤ k) (hfinT : ∀ u : X, Metric.hausdorffEDist
    (T u) {x_star} ≠ ⊤) (hstep : ∀ u : X, Metric.hausdorffDist (T u) {x_star} ≤ k * dist u x_star)
    {Y : Set X} (hY : Y.Nonempty) (hfinY : Metric.hausdorffEDist Y {x_star} ≠ ⊤) :
    Metric.hausdorffEDist (multivaluedSetImage T Y) {x_star} ≠ ⊤ ∧ Metric.hausdorffDist
    (multivaluedSetImage T Y) {x_star} ≤ k * Metric.hausdorffDist Y {x_star} := by
  have hbound : ∀ v ∈ multivaluedSetImage T Y, dist v x_star ≤ k * Metric.hausdorffDist Y {x_star}
    := fun v hv ↦ by
    rcases mem_multivaluedSetImage_iff.mp hv with ⟨u, huY, hvTu⟩
    exact (dist_le_hausdorffDist_singleton_right hvTu (hfinT u)).trans ((hstep u).trans
      (mul_le_mul_of_nonneg_left (dist_le_hausdorffDist_singleton_right huY hfinY) hk0))
  have hne : (multivaluedSetImage T Y).Nonempty := hT.nonempty_multivaluedSetImage hY
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hausdorffEDist_singleton_right_le_of_forall_dist_le hne hbound),
    hausdorffDist_singleton_right_le_of_forall_dist_le hne (mul_nonneg hk0
    Metric.hausdorffDist_nonneg) hbound⟩
private lemma hausdorffEDist_iterate_ne_top_and_dist_le_pow {T : X → Set X} (hT : IsNonemptyValued
    T) {x_star : X} {k : ℝ} (hk0 : 0 ≤ k) (hfinT : ∀ u : X, Metric.hausdorffEDist (T u) {x_star} ≠
    ⊤) (hstep : ∀ u : X, Metric.hausdorffDist (T u) {x_star} ≤ k * dist u x_star) (n : ℕ) (x : X)
    : Metric.hausdorffEDist (multivaluedIterate T n x) {x_star} ≠ ⊤ ∧ Metric.hausdorffDist
    (multivaluedIterate T n x) {x_star} ≤ k ^ n * dist x x_star := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [multivaluedIterate_succ]
    have himg := hausdorffEDist_setImage_singleton_ne_top_and_dist_le hT hk0 hfinT hstep
      (hT.nonempty_multivaluedIterate m x) ih.1
    refine ⟨himg.1, himg.2.trans ?_⟩
    rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 hk0
private lemma tendsto_iterate_hausdorffEDist_of_step {T : X → Set X} (hT : IsNonemptyValued T)
    {x_star : X} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hfinT : ∀ u : X, Metric.hausdorffEDist (T u)
    {x_star} ≠ ⊤) (hstep : ∀ u : X, Metric.hausdorffDist (T u) {x_star} ≤ k * dist u x_star) (x :
    X) : Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
    Filter.atTop (nhds 0) := by
  have hiter := fun n ↦ hausdorffEDist_iterate_ne_top_and_dist_le_pow hT hk0 hfinT hstep n x
  rw [Metric.tendsto_hausdorffEDist_zero_iff_tendsto_hausdorffDist_zero
    (Filter.Eventually.of_forall fun n ↦ (hiter n).1)]
  have hpow : Filter.Tendsto (fun n ↦ k ^ n * dist x x_star) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const (dist x
      x_star)
  exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ (hiter n).2) hpow
private lemma dist_le_pow_add_sum_range_of_step {v : ℕ → X} {x_star : X} {C k : ℝ} (hk0 : 0 ≤ k)
    {δ : ℕ → ℝ} (hstep : ∀ n : ℕ, dist (v (n + 1)) x_star ≤ C * δ n + k * dist (v n) x_star) (n :
    ℕ) : dist (v n) x_star ≤ k ^ n * dist (v 0) x_star + C * ∑ j ∈ Finset.range n, k ^ (n - 1 - j)
    * δ j := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hsum : ∑ j ∈ Finset.range (m + 1), k ^ (m - j) * δ j = k * (∑ j ∈ Finset.range m, k ^ (m
      - 1 - j) * δ j) + δ m := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      refine congrArg (· + δ m) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hjm : j < m := Finset.mem_range.mp hj
      rw [show m - j = (m - 1 - j) + 1 by omega, pow_succ', mul_assoc]
    have h1 := hstep m; have h2 := mul_le_mul_of_nonneg_left ih hk0
    simp only [Nat.add_sub_cancel]; rw [hsum, pow_succ']; linarith
private lemma tendsto_of_ostrowski_step {T : X → Set X} {v : ℕ → X} {x_star : X} {C k : ℝ} (hk0 :
    0 ≤ k) (hk1 : k < 1) (hstep : ∀ n : ℕ, dist (v (n + 1)) x_star ≤ C * Metric.infDist (v (n +
    1)) (T (v n)) + k * dist (v n) x_star) (hδ : Filter.Tendsto (fun n ↦ Metric.infDist (v (n +
    1)) (T (v n))) Filter.atTop (nhds 0)) : Filter.Tendsto v Filter.atTop (nhds x_star) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hpow : Filter.Tendsto (fun n ↦ k ^ n * dist (v 0) x_star) Filter.atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const (dist (v
      0) x_star)
  have hsum : Filter.Tendsto (fun n ↦ C * ∑ j ∈ Finset.range n, k ^ (n - 1 - j) * Metric.infDist
    (v (j + 1)) (T (v j))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (Metric.tendsto_sum_range_pow_sub_mul_zero
      hk0 hk1 hδ)
  have hrhs : Filter.Tendsto (fun n ↦ k ^ n * dist (v 0) x_star + C * ∑ j ∈ Finset.range n,
      k ^ (n - 1 - j) * Metric.infDist (v (j + 1)) (T (v j))) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hpow.add hsum
  exact squeeze_zero (fun _ ↦ dist_nonneg) (dist_le_pow_add_sum_range_of_step hk0 hstep) hrhs
private lemma hasStrictDataDependence_of_retraction {T : X → Set X} {C : ℝ} (hC : 0 < C) (hbound :
    ∀ x_star ∈ Function.strictMultivaluedFixedPoints T, ∀ u : X, dist u x_star ≤ C *
    Metric.infDist u (T u)) : HasStrictDataDependence T := by
  rw [hasStrictDataDependence_iff]; refine ⟨C, hC, fun F _ hFsfix η hη hTF x_star hx_star ↦ ?_⟩
  rcases hFsfix with ⟨u_star, hu_star⟩
  have hFu : F u_star = {u_star} := Function.mem_strictMultivaluedFixedPoints.mp hu_star
  have hfin : Metric.hausdorffEDist (F u_star) (T u_star) ≠ ⊤ := by
    rw [Metric.hausdorffEDist_comm]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hTF u_star)
  have hinf : Metric.infDist u_star (T u_star) ≤ Metric.hausdorffDist (T u_star) (F u_star) := by
    rw [Metric.hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem (by rw [hFu]; exact mem_singleton u_star) hfin
  have hH : Metric.hausdorffDist (T u_star) (F u_star) ≤ η := by
    rw [Metric.hausdorffDist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hTF u_star)).trans (by rw
      [ENNReal.toReal_ofReal hη.le])
  exact ⟨u_star, hu_star, dist_comm x_star u_star ▸ (hbound x_star hx_star u_star).trans
    (mul_le_mul_of_nonneg_left (hinf.trans hH) hC.le)⟩
private lemma isUlamHyersStable_of_retraction {T : X → Set X} {x_star : X} (hx_star : x_star ∈
    Function.strictMultivaluedFixedPoints T) {C : ℝ} (hC : 0 < C) (hbound : ∀ y : X, dist y x_star
    ≤ C * Metric.infDist y (T y)) : IsUlamHyersStable T := by
  rw [isUlamHyersStable_iff]; exact ⟨C, hC, fun _ _ y hy ↦ ⟨x_star, hx_star, (hbound y).trans
    (mul_le_mul_of_nonneg_left hy hC.le)⟩⟩
private lemma crr_k_bounds {α β γ : ℝ} {T : X → Set X} (h : IsMultivaluedCiricReichRusContraction
    α β γ T) (hαβ : α + 2 * β < 1) : 0 < 1 - β ∧ 0 ≤ (α + β) / (1 - β) ∧ (α + β) / (1 - β) < 1 :=
    by
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨hα, hβ, -⟩
  have h1β : 0 < 1 - β := by linarith
  exact ⟨h1β, div_nonneg (add_nonneg hα hβ) h1β.le, (div_lt_one h1β).mpr (by linarith)⟩
private lemma hr_k_bounds {α β γ : ℝ} {T : X → Set X} (h : IsMultivaluedHardyRogersContraction α β
    γ T) (hαβγ : α + 2 * β + 2 * γ < 1) : 0 < 1 - β - γ ∧ 0 ≤ (α + β + γ) / (1 - β - γ) ∧ (α + β +
    γ) / (1 - β - γ) < 1 := by
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨hα, hβ, hγ, -⟩
  have hden : 0 < 1 - β - γ := by linarith
  exact ⟨hden, div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩
end SharedHelpers
/-! ### Theorem 3.1: Fixed-Point Uniqueness, Retraction-Displacement, and Picard Convergence -/
section Theorem3_1
variable {X : Type*}
/-- **Theorem 3.1(i)** (`\label{th55r2}`, `main.tex` lines 382, 388–399): For $T : X \to P(X)$
with $\mathrm{SFix}(T) \ne \emptyset$ and $\alpha < 1$, there exists $x^* \in X$ with
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$. -/
theorem crr_fixedPoints_eq_strictFixedPoints_eq_singleton [MetricSpace X] {α β γ : ℝ} {T : X → Set
    X} (hT : IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedCiricReichRusContraction α β γ T) : ∃ x_star : X, Function.multivaluedFixedPoints
    T = {x_star} ∧ Function.strictMultivaluedFixedPoints T = {x_star} := by
  rcases hsfix with ⟨x_star, hx_star⟩
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨hα, -, -, hα1, hH⟩
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hfix : Function.multivaluedFixedPoints T = {x_star} := by
    refine Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr
      (Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T hx_star))
    have hbound := hH x x_star
    rw [hTx_star, Metric.infDist_zero_of_mem (Function.mem_multivaluedFixedPoints.mp hx),
      Metric.infDist_singleton, dist_self, mul_zero, mul_zero, add_zero, add_zero,
      hausdorffEDist_singleton_right_of_nonempty (hT.nonempty x) x_star] at hbound
    have hed : edist x x_star ≤ ENNReal.ofReal (α * dist x x_star) := (le_iSup₂ (f := fun a (_ : a
      ∈ T x) ↦ edist a x_star) x (Function.mem_multivaluedFixedPoints.mp hx)).trans hbound
    rw [edist_dist] at hed
    have hd := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hα dist_nonneg)).mp hed
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := x_star)])
  exact ⟨x_star, hfix, Subset.antisymm
    ((Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T).trans_eq hfix)
    (singleton_subset_iff.mpr hx_star)⟩
private lemma crr_fix_and_sfix_eq_singleton [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) {x_star : X} (hx_star
    : x_star ∈ Function.strictMultivaluedFixedPoints T) : Function.multivaluedFixedPoints T =
    {x_star} ∧ Function.strictMultivaluedFixedPoints T = {x_star} := by
  rcases crr_fixedPoints_eq_strictFixedPoints_eq_singleton hT ⟨x_star, hx_star⟩ h with ⟨z, hfix,
    hsfix⟩
  exact (mem_singleton_iff.mp (hsfix ▸ hx_star)) ▸ ⟨hfix, hsfix⟩
/-- Selection relation (`\label{ec41}`, `main.tex` line 402): for $T : X \to P_{cl}(X)$, $x \in X$,
and $\xi \in (0, 1)$, $\exists y \in T(x)$ with $d(x, y) \le \xi^{-1} D(x, T(x))$. -/
theorem exists_mem_dist_le_one_div_mul_infDist [MetricSpace X] {T : X → Set X} (hT :
    Metric.IsNonemptyClosedValued T) (x : X) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (0 : ℝ) 1) : ∃ y_tilde ∈ T
    x, dist x y_tilde ≤ (1 / ξ) * Metric.infDist x (T x) := by
  rcases hξ with ⟨hξ0, hξ1⟩; have hne : (T x).Nonempty := hT.nonempty x
  by_cases h0 : Metric.infDist x (T x) = 0
  · exact ⟨x, ((hT.isClosed x).mem_iff_infDist_zero hne).mpr h0, by simp [h0]⟩
  · have hpos : 0 < Metric.infDist x (T x) := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm h0)
    rcases (Metric.infDist_lt_iff hne).mp (lt_mul_of_one_lt_left hpos (one_lt_one_div hξ0 hξ1))
      with ⟨y_tilde, hy_tilde, hdist⟩
    exact ⟨y_tilde, hy_tilde, hdist.le⟩
/-- Intermediate bound (`\label{ec42}`, `main.tex` lines 406–415): for $x^* \in \mathrm{SFix}(T)$
and $\widetilde{y} \in T(x)$, $d(x, x^*) \le \frac{1 + \beta}{1 - \alpha} d(x, \widetilde{y})$. -/
theorem crr_dist_strictFixedPt_le_of_mem [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (h :
    IsMultivaluedCiricReichRusContraction α β γ T) {x_star : X} (hx_star : x_star ∈
    Function.strictMultivaluedFixedPoints T) (x : X) {y_tilde : X} (hy_tilde : y_tilde ∈ T x) :
    dist x x_star ≤ ((1 + β) / (1 - α)) * dist x y_tilde := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hy_star : dist y_tilde x_star ≤ Metric.hausdorffDist (T x) (T x_star) := by
    rw [hTx_star]; exact dist_le_hausdorffDist_singleton_right hy_tilde (hTx_star ▸
      h.hausdorffEDist_ne_top x x_star)
  have hH := h.hausdorffDist_le x x_star
  rw [infDist_strictFixedPt_eq_zero hx_star, mul_zero, add_zero] at hH
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, hβ, -, hα1, -⟩
  have hinf : Metric.infDist x (T x) ≤ dist x y_tilde := Metric.infDist_le_dist_of_mem hy_tilde
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hα1)]
  nlinarith [dist_triangle x y_tilde x_star, mul_le_mul_of_nonneg_left hinf hβ]
/-- Point-to-set retraction-displacement bound: for $T : X \to P(X)$, $x^* \in
\mathrm{SFix}(T)$, and $x \in X$, $d(x, x^*) \le \frac{1 + \beta}{1 - \alpha} D(x, T(x))$. -/
theorem crr_dist_strictFixedPt_le_infDist [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) {x_star : X} (hx_star
    : x_star ∈ Function.strictMultivaluedFixedPoints T) (x : X) : dist x x_star ≤ ((1 + β) / (1 -
    α)) * Metric.infDist x (T x) := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have htri : dist x x_star ≤ Metric.infDist x (T x) + Metric.hausdorffDist (T x) (T x_star) := by
    rw [hTx_star]; exact dist_le_infDist_add_hausdorffDist_singleton (hT.nonempty x) (hTx_star ▸
      h.hausdorffEDist_ne_top x x_star)
  have hH := h.hausdorffDist_le x x_star
  rw [infDist_strictFixedPt_eq_zero hx_star, mul_zero, add_zero] at hH
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, -, -, hα1, -⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hα1)]; linarith
/-- **Theorem 3.1(ii)** (`\label{th55r2}`, `main.tex` lines 383, 400–417): For $T : X \to P_{cl}(X)$
with $\alpha < 1$, $x^* \in \mathrm{SFix}(T)$, and $\xi \in (0, 1)$,
$d(x, x^*) \le \frac{1 + \beta}{(1 - \alpha)\xi} D(x, T(x))$. -/
theorem crr_dist_strictFixedPt_le_retraction_displacement [MetricSpace X] {α β γ : ℝ} {T : X → Set
    X} (hT : Metric.IsNonemptyClosedValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) {ξ : ℝ} (hξ : ξ ∈
    Set.Ioo (0 : ℝ) 1) (x : X) : dist x x_star ≤ ((1 + β) / ((1 - α) * ξ)) * Metric.infDist x (T
    x) := by
  rcases exists_mem_dist_le_one_div_mul_infDist hT x hξ with ⟨y_tilde, hy_tilde, hy_dist⟩
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, hβ, -, hα1, -⟩
  have hcoeff : 0 ≤ (1 + β) / (1 - α) := div_nonneg (by linarith) (sub_pos.mpr hα1).le
  calc dist x x_star ≤ ((1 + β) / (1 - α)) * dist x y_tilde :=
        crr_dist_strictFixedPt_le_of_mem h hx_star x hy_tilde
    _ ≤ ((1 + β) / (1 - α)) * ((1 / ξ) * Metric.infDist x (T x)) :=
        mul_le_mul_of_nonneg_left hy_dist hcoeff
    _ = ((1 + β) / ((1 - α) * ξ)) * Metric.infDist x (T x) := by
        rw [← mul_assoc, div_mul_div_comm, mul_one]
/-- Under $\alpha < 1$, $T : X \to P_{cl}(X)$ satisfies `HasStrongRetractionDisplacement`. -/
theorem crr_hasStrongRetractionDisplacement [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    Metric.IsNonemptyClosedValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (h : IsMultivaluedCiricReichRusContraction α β γ T) : HasStrongRetractionDisplacement T := by
  rcases hsfix with ⟨x_star, hx_star⟩
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, hβ, -, hα1, -⟩
  have hξ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hC : 0 ≤ (1 + β) / ((1 - α) * (1 / 2)) := div_nonneg (by linarith) (mul_pos (sub_pos.mpr
    hα1) hξ.1).le
  rw [hasStrongRetractionDisplacement_iff]
  exact ⟨fun t ↦ ((1 + β) / ((1 - α) * (1 / 2))) * t, isComparisonPsi_mul_const hC, x_star,
    (crr_fix_and_sfix_eq_singleton (isNonemptyValued_of_isNonemptyClosedValued hT) h hx_star).2,
    crr_dist_strictFixedPt_le_retraction_displacement hT h hx_star hξ⟩
/-- Theorem 3.1(iii) step (`main.tex` lines 419–425): under $\alpha + 2 \beta < 1$ and
$x^* \in \mathrm{SFix}(T)$, $H(T(x), \{x^*\}) \le \frac{\alpha + \beta}{1 - \beta} d(x, x^*)$. -/
theorem crr_hausdorffDist_singleton_le [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (h :
    IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1) {x_star : X} (hx_star :
    x_star ∈ Function.strictMultivaluedFixedPoints T) (x : X) : Metric.hausdorffDist (T x)
    {x_star} ≤ ((α + β) / (1 - β)) * dist x x_star := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hH := h.hausdorffDist_le x x_star
  rw [infDist_strictFixedPt_eq_zero hx_star, mul_zero, add_zero, hTx_star] at hH
  have htri : Metric.infDist x (T x) ≤ dist x x_star + Metric.infDist x_star (T x) := by
    simpa only [add_comm] using Metric.infDist_le_infDist_add_dist (x := x) (y := x_star) (s := T x)
  have hinf_le := infDist_strictFixedPt_le_hausdorffDist (h.hausdorffEDist_ne_top x_star x) hx_star
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨hα, hβ, -⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - β)]
  nlinarith [mul_le_mul_of_nonneg_left htri hβ, mul_le_mul_of_nonneg_left hinf_le hβ]
/-- Under $\alpha + 2 \beta < 1$, for nonempty $Y \subseteq X$ with $H_e(Y, \{x^*\}) \ne \top$,
$H(T(Y), \{x^*\}) \le \frac{\alpha + \beta}{1 - \beta} H(Y, \{x^*\})$. -/
theorem crr_hausdorffDist_setImage_le [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) {Y : Set X} (hY :
    Y.Nonempty) (hfinY : Metric.hausdorffEDist Y {x_star} ≠ ⊤) : Metric.hausdorffDist
    (multivaluedSetImage T Y) {x_star} ≤ ((α + β) / (1 - β)) * Metric.hausdorffDist Y {x_star} :=
  (hausdorffEDist_setImage_singleton_ne_top_and_dist_le hT (crr_k_bounds h hαβ).2.1
    (fun u ↦ (Function.mem_strictMultivaluedFixedPoints.mp hx_star) ▸
      h.hausdorffEDist_ne_top u x_star) (crr_hausdorffDist_singleton_le h hαβ hx_star) hY hfinY).2
/-- In Theorem 3.1(iii) (`main.tex` line 426), under $\alpha + 2 \beta < 1$, $H(T^n(x), \{x^*\})
\le \left(\frac{\alpha + \beta}{1 - \beta}\right)^n d(x, x^*)$. -/
theorem crr_hausdorffDist_iterate_le_pow [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) (n : ℕ) (x : X) :
    Metric.hausdorffDist (multivaluedIterate T n x) {x_star} ≤ ((α + β) / (1 - β)) ^ n * dist x
    x_star :=
  (hausdorffEDist_iterate_ne_top_and_dist_le_pow hT (crr_k_bounds h hαβ).2.1
    (fun u ↦ (Function.mem_strictMultivaluedFixedPoints.mp hx_star) ▸
      h.hausdorffEDist_ne_top u x_star) (crr_hausdorffDist_singleton_le h hαβ hx_star) n x).2
/-- **Theorem 3.1(iii)** (real Pompeiu–Hausdorff convergence, `main.tex` lines 384, 418–428):
Under $\alpha + 2 \beta < 1$, $H(T^n(x), \{x^*\}) \to 0$ as $n \to \infty$ for all $x \in X$. -/
theorem crr_tendsto_iterate_hausdorffDist [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) (x : X) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffDist (multivaluedIterate T n x) {x_star}) Filter.atTop
    (nhds 0) := by
  rcases crr_k_bounds h hαβ with ⟨-, hk0, hk1⟩
  have hpow : Filter.Tendsto (fun n ↦ ((α + β) / (1 - β)) ^ n * dist x x_star) Filter.atTop (nhds
    0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const (dist x
      x_star)
  exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦
    crr_hausdorffDist_iterate_le_pow hT h hαβ hx_star n x) hpow
/-- **Theorem 3.1(iii)** (extended Pompeiu–Hausdorff convergence, `main.tex` lines 384, 418–428):
Under $\alpha + 2 \beta < 1$, $H_e(T^n(x), \{x^*\}) \to 0$ as $n \to \infty$. -/
theorem crr_tendsto_iterate_hausdorffEDist [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) (x : X) :
    Filter.Tendsto (fun n ↦ Metric.hausdorffEDist (multivaluedIterate T n x) {x_star})
    Filter.atTop (nhds 0) :=
  tendsto_iterate_hausdorffEDist_of_step hT (crr_k_bounds h hαβ).2.1 (crr_k_bounds h hαβ).2.2
    (fun u ↦ (Function.mem_strictMultivaluedFixedPoints.mp hx_star) ▸
      h.hausdorffEDist_ne_top u x_star) (crr_hausdorffDist_singleton_le h hαβ hx_star) x
/-- By Theorem 3.1(i) and (iii), under $\alpha + 2 \beta < 1$, $T$ is a Picard operator. -/
theorem crr_isMultivaluedPicard [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT : IsNonemptyValued
    T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1) : IsMultivaluedPicard T
    := by
  rcases hsfix with ⟨x_star, hx_star⟩; rw [isMultivaluedPicard_iff]
  exact ⟨hT, x_star, (crr_fix_and_sfix_eq_singleton hT h hx_star).2,
    (crr_fix_and_sfix_eq_singleton hT h hx_star).1, crr_tendsto_iterate_hausdorffEDist hT h hαβ
    hx_star⟩
/-- By Theorem 3.1(i)–(iii), under $\alpha + 2 \beta < 1$, $T : X \to P_{cl}(X)$ is a
$\Psi$-multivalued Picard operator with $\Psi(t) = \frac{1 + \beta}{(1 - \alpha)\xi} t$. -/
theorem crr_isPsiMultivaluedPicard [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    Metric.IsNonemptyClosedValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (h : IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1) {ξ : ℝ} (hξ : ξ ∈
    Set.Ioo (0 : ℝ) 1) : IsPsiMultivaluedPicard (fun t ↦ ((1 + β) / ((1 - α) * ξ)) * t) T := by
  rcases hsfix with ⟨x_star, hx_star⟩
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, hβ, -, hα1, -⟩
  have hne : IsNonemptyValued T := isNonemptyValued_of_isNonemptyClosedValued hT
  have hC : 0 ≤ (1 + β) / ((1 - α) * ξ) := div_nonneg (by linarith) (mul_pos (sub_pos.mpr hα1)
    hξ.1).le
  rw [isPsiMultivaluedPicard_iff]; exact ⟨isComparisonPsi_mul_const hC, hne, x_star,
    (crr_fix_and_sfix_eq_singleton hne h hx_star).2, (crr_fix_and_sfix_eq_singleton hne h
    hx_star).1, crr_tendsto_iterate_hausdorffEDist hne h hαβ hx_star,
    crr_dist_strictFixedPt_le_retraction_displacement hT h hx_star hξ⟩
end Theorem3_1
/-! ### Theorem 3.2: Well-Posedness, Data Dependence, Ulam–Hyers, Ostrowski, Quasi-Contraction -/
section Theorem3_2
variable {X : Type*}
/-- **Theorem 3.2(i)** (`main.tex` lines 434, 443–444): Reich–Zaslavski well-posedness. -/
theorem crr_isReichZaslavskiWellPosed [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    Metric.IsNonemptyClosedValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (h : IsMultivaluedCiricReichRusContraction α β γ T) : IsReichZaslavskiWellPosed T :=
  (crr_hasStrongRetractionDisplacement hT hsfix h).isReichZaslavskiWellPosed
/-- Under $\alpha < 1$, $T : X \to P_{cl}(X)$ is Pompeiu–Hausdorff endpoint well-posed. -/
theorem crr_isMultivaluedWellPosed [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    Metric.IsNonemptyClosedValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty)
    (h : IsMultivaluedCiricReichRusContraction α β γ T) : Metric.IsMultivaluedWellPosed T :=
  (crr_isReichZaslavskiWellPosed hT hsfix h).isMultivaluedWellPosed
/-- **Theorem 3.2(ii)** (`main.tex` lines 435, 445–454): Strict data dependence. -/
theorem crr_hasStrictDataDependence [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    Metric.IsNonemptyClosedValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) :
    HasStrictDataDependence T := by
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, hβ, -, hα1, -⟩
  have hξ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact hasStrictDataDependence_of_retraction (div_pos (by linarith) (mul_pos (sub_pos.mpr hα1)
    hξ.1)) (fun _ hx_star u ↦ crr_dist_strictFixedPt_le_retraction_displacement hT h hx_star hξ u)
/-- **Theorem 3.2(iii)** (`main.tex` lines 436, 455–463): Under $\alpha < 1$, the strict fixed
point problem for $T$ is Ulam–Hyers stable with $c = (1 + \beta) / (1 - \alpha) > 0$. -/
theorem crr_isUlamHyersStable [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedCiricReichRusContraction α β γ T) : IsUlamHyersStable T := by
  rcases hsfix with ⟨x_star, hx_star⟩
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, hβ, -, hα1, -⟩
  exact isUlamHyersStable_of_retraction hx_star (div_pos (by linarith) (sub_pos.mpr hα1))
    (crr_dist_strictFixedPt_le_infDist hT h hx_star)
/-- Quantitative Ulam–Hyers bound (`main.tex` lines 456–463) under $\alpha + \beta < 1$:
for $D(y^*, T(y^*)) \le \varepsilon$, $d(y^*, x^*) \le ((1+\beta)/(1-\alpha-\beta))\varepsilon$. -/
theorem crr_dist_strictFixedPt_le_ulamHyers_sub_beta [PseudoMetricSpace X] {α β γ : ℝ} {T : X →
    Set X} (hT : IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α
    + β < 1) {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) {ε : ℝ}
    {y_star : X} (hy : Metric.infDist y_star (T y_star) ≤ ε) : dist y_star x_star ≤ ((1 + β) / (1
    - α - β)) * ε := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have htri : dist y_star x_star ≤ Metric.infDist y_star (T y_star) + Metric.hausdorffDist (T
    y_star) (T x_star) := by
    rw [hTx_star]; exact dist_le_infDist_add_hausdorffDist_singleton (hT.nonempty y_star)
      (hTx_star ▸ h.hausdorffEDist_ne_top y_star x_star)
  have hH := h.hausdorffDist_le y_star x_star
  rw [infDist_strictFixedPt_eq_zero hx_star, mul_zero, add_zero] at hH
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨-, hβ, -⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - α - β)]
  nlinarith [dist_nonneg (x := y_star) (y := x_star), mul_le_mul_of_nonneg_left hy hβ]
/-- One-step Ostrowski bound (`main.tex` lines 465–472) under $\alpha + 2 \beta < 1$:
bounds $d(v_{n+1}, x^*)$ in terms of $D(v_{n+1}, T(v_n))$ and $d(v_n, x^*)$. -/
theorem crr_ostrowski_step_le [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (h : IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) (v : ℕ → X) (n : ℕ)
    : dist (v (n + 1)) x_star ≤ ((1 + β) / (1 - β)) * Metric.infDist (v (n + 1)) (T (v n)) + ((α +
    β) / (1 - β)) * dist (v n) x_star := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have htri := dist_le_infDist_add_hausdorffDist_singleton (y := v (n + 1)) (hT.nonempty (v n))
    (hTx_star ▸ h.hausdorffEDist_ne_top (v n) x_star)
  have hH := crr_hausdorffDist_singleton_le h hαβ hx_star (v n)
  rcases isMultivaluedCiricReichRusContraction_iff.mp h with ⟨hα, hβ, -⟩
  have hcoeff : 1 ≤ (1 + β) / (1 - β) := (one_le_div (by linarith)).mpr (by linarith)
  have hinf_le := le_mul_of_one_le_left (Metric.infDist_nonneg (x := v (n + 1)) (s := T (v n)))
    hcoeff
  linarith
/-- **Theorem 3.2(iv)** (`main.tex` lines 437, 464–479): Ostrowski stability property. -/
theorem crr_hasOstrowskiStability [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1) : HasOstrowskiStability T
    := by
  rcases hsfix with ⟨x_star, hx_star⟩; rcases crr_k_bounds h hαβ with ⟨-, hk0, hk1⟩
  rw [hasOstrowskiStability_iff]
  exact ⟨x_star, (crr_fix_and_sfix_eq_singleton hT h hx_star).2, fun v hδ ↦
    tendsto_of_ostrowski_step hk0 hk1 (crr_ostrowski_step_le hT h hαβ hx_star v) hδ⟩
/-- **Theorem 3.2(v)** (`main.tex` lines 438, 480–488): Strong quasi-contraction property. -/
theorem crr_isMultivaluedStrongQuasiContraction [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X}
    (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedCiricReichRusContraction α β γ T) (hαβ : α + 2 * β < 1) :
    IsMultivaluedStrongQuasiContraction T := by
  rcases crr_k_bounds h hαβ with ⟨-, hk0, hk1⟩; rw [isMultivaluedStrongQuasiContraction_iff]
  exact ⟨hsfix, (((α + β) / (1 - β)) + 1) / 2, ⟨by linarith, by linarith⟩, fun x_star hx_star x ↦
    ((infDist_strictFixedPt_le_hausdorffDist (h.hausdorffEDist_ne_top x_star x) hx_star).trans
    (crr_hausdorffDist_singleton_le h hαβ hx_star x)).trans (mul_le_mul_of_nonneg_right (by
    linarith) dist_nonneg)⟩
end Theorem3_2
/-! ### Counterexample to Theorem 3.2(iv)–(v) under $\alpha < 1$ without $\alpha + 2\beta < 1$ -/
section Counterexample
/-- Expanding singleton operator $T(x) = \{2x\}$ on $\mathbb{R}$ ($\alpha = 0 < 1$,
$\beta = \gamma = 2$, $\mathrm{SFix}(T) = \{0\}$), violating Theorem 3.2(iv)–(v). -/
def crrExpandingMap (x : ℝ) : Set ℝ := {2 * x}
lemma crrExpandingMap_def : crrExpandingMap = fun x : ℝ ↦ ({2 * x} : Set ℝ) := by rfl
@[simp] lemma crrExpandingMap_apply (x : ℝ) : crrExpandingMap x = {2 * x} := by rfl
private lemma strictMultivaluedFixedPoints_crrExpandingMap : Function.strictMultivaluedFixedPoints
    crrExpandingMap = {0} := by
  ext x; rw [Function.mem_strictMultivaluedFixedPoints, crrExpandingMap_apply,
    singleton_eq_singleton_iff, mem_singleton_iff]
  constructor <;> intro h <;> linarith
/-- Complete counterexample showing that Theorem 3.2(iv) and Theorem 3.2(v) fail under $\alpha <
1$ alone without the additional assumption $\alpha + 2 \beta < 1$. -/
theorem crr_counterexample_ostrowski_and_quasiContraction_of_alpha_lt_one :
    Metric.IsNonemptyClosedValued crrExpandingMap ∧ Function.strictMultivaluedFixedPoints
    crrExpandingMap = {0} ∧ IsMultivaluedCiricReichRusContraction 0 2 2 crrExpandingMap ∧ ¬
    HasOstrowskiStability crrExpandingMap ∧ ¬ IsMultivaluedStrongQuasiContraction crrExpandingMap
    := by
  refine ⟨Metric.isNonemptyClosedValued_singleton (fun x : ℝ ↦ 2 * x),
    strictMultivaluedFixedPoints_crrExpandingMap, ?_, ?_, ?_⟩
  · rw [isMultivaluedCiricReichRusContraction_iff]
    refine ⟨le_refl 0, by norm_num, by norm_num, zero_lt_one, fun x y ↦ ?_⟩
    simp only [crrExpandingMap_apply, Metric.hausdorffEDist_singleton, Metric.infDist_singleton,
      edist_dist, zero_mul, zero_add]
    refine ENNReal.ofReal_le_ofReal ?_; simp only [Real.dist_eq]
    have hx : |x - 2 * x| = |x| := by rw [show x - 2 * x = -x by ring, abs_neg]
    have hy : |y - 2 * y| = |y| := by rw [show y - 2 * y = -y by ring, abs_neg]
    have htri : |2 * x - 2 * y| ≤ |2 * x| + |2 * y| := by
      simpa only [show 2 * x - 2 * y = 2 * x + -(2 * y) by ring, abs_neg] using abs_add_le (2 * x)
        (-(2 * y))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri; linarith
  · rw [hasOstrowskiStability_iff]; rintro ⟨x_star, hsfix, hv⟩
    rw [strictMultivaluedFixedPoints_crrExpandingMap, singleton_eq_singleton_iff] at hsfix
    subst hsfix; let v : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
    have hstep0 : ∀ n : ℕ, Metric.infDist (v (n + 1)) (crrExpandingMap (v n)) = 0 := fun n ↦ by
      simp only [v, crrExpandingMap_apply, Metric.infDist_singleton, pow_succ', dist_self]
    have htend0 : Filter.Tendsto (fun n ↦ Metric.infDist (v (n + 1)) (crrExpandingMap (v n)))
      Filter.atTop (nhds 0) := by simpa only [hstep0] using tendsto_const_nhds
    rcases (Metric.tendsto_atTop.mp (hv v htend0)) 1 zero_lt_one with ⟨n, hn⟩
    have hn0 : dist (v n) 0 < 1 := hn n (le_refl n)
    have hge1 : (1 : ℝ) ≤ v n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)] at hn0; linarith
  · rw [isMultivaluedStrongQuasiContraction_iff]; rintro ⟨-, l, ⟨_, hl1⟩, hbound⟩
    have h0 : (0 : ℝ) ∈ Function.strictMultivaluedFixedPoints crrExpandingMap :=
      strictMultivaluedFixedPoints_crrExpandingMap ▸ mem_singleton 0
    have h1 := hbound 0 h0 1
    simp only [crrExpandingMap_apply, Metric.infDist_singleton, Real.dist_eq] at h1
    norm_num at h1; linarith
end Counterexample
/-! ### Remark 3.3: Combined Hardy–Rogers / Ćirić–Reich–Rus Type Contractions -/
section Remark3_3
variable {X : Type*}
private lemma hardyRogers_hausdorffDist_strictFixedPt_le [PseudoMetricSpace X] {α β γ : ℝ} {T : X
    → Set X} (h : IsMultivaluedHardyRogersContraction α β γ T) {x_star : X} (hx_star : x_star ∈
    Function.strictMultivaluedFixedPoints T) (x : X) : Metric.hausdorffDist (T x) {x_star} ≤ (α +
    γ) * dist x x_star + β * Metric.infDist x (T x) + γ * Metric.infDist x_star (T x) := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hH := h.hausdorffDist_le x x_star
  rw [infDist_strictFixedPt_eq_zero hx_star, add_zero, hTx_star, Metric.infDist_singleton] at hH
  linarith
/-- **Remark 3.3 (Fixed-point uniqueness)** (`main.tex` lines 491–496): Under
$\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$ under $\alpha + 2 \gamma < 1$. -/
theorem hardyRogers_fixedPoints_eq_strictFixedPoints_eq_singleton [MetricSpace X] {α β γ : ℝ} {T :
    X → Set X} (hT : IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints
    T).Nonempty) (h : IsMultivaluedHardyRogersContraction α β γ T) : ∃ x_star : X,
    Function.multivaluedFixedPoints T = {x_star} ∧ Function.strictMultivaluedFixedPoints T =
    {x_star} := by
  rcases hsfix with ⟨x_star, hx_star⟩
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨-, -, hγ, hα2γ, -⟩
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hfix : Function.multivaluedFixedPoints T = {x_star} := by
    refine Subset.antisymm (fun x hx ↦ mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr
      (Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T hx_star))
    have hxT : x ∈ T x := Function.mem_multivaluedFixedPoints.mp hx
    have hed : edist x x_star ≤ Metric.hausdorffEDist (T x) {x_star} := by
      rw [hausdorffEDist_singleton_right_of_nonempty (hT.nonempty x) x_star]
      exact le_iSup₂ (f := fun a (_ : a ∈ T x) ↦ edist a x_star) x hxT
    have hd : dist x x_star ≤ Metric.hausdorffDist (T x) {x_star} := by
      rw [dist_edist, Metric.hausdorffDist]
      exact ENNReal.toReal_mono (hTx_star ▸ h.hausdorffEDist_ne_top x x_star) hed
    have hH := hardyRogers_hausdorffDist_strictFixedPt_le h hx_star x
    rw [Metric.infDist_zero_of_mem hxT, mul_zero, add_zero] at hH
    have hinf : Metric.infDist x_star (T x) ≤ dist x x_star := dist_comm x_star x ▸
      Metric.infDist_le_dist_of_mem hxT
    exact dist_eq_zero.mp (by
      nlinarith [dist_nonneg (x := x) (y := x_star), mul_le_mul_of_nonneg_left hinf hγ])
  exact ⟨x_star, hfix, Subset.antisymm
    ((Function.strictMultivaluedFixedPoints_subset_multivaluedFixedPoints T).trans_eq hfix)
    (singleton_subset_iff.mpr hx_star)⟩
private lemma hardyRogers_dist_strictFixedPt_le_of_mem [PseudoMetricSpace X] {α β γ : ℝ} {T : X →
    Set X} (h : IsMultivaluedHardyRogersContraction α β γ T) {x_star : X} (hx_star : x_star ∈
    Function.strictMultivaluedFixedPoints T) (x : X) {y_tilde : X} (hy_tilde : y_tilde ∈ T x) :
    dist x x_star ≤ ((1 + β + γ) / (1 - α - 2 * γ)) * dist x y_tilde := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have hy_star : dist y_tilde x_star ≤ Metric.hausdorffDist (T x) {x_star} :=
    dist_le_hausdorffDist_singleton_right hy_tilde (hTx_star ▸ h.hausdorffEDist_ne_top x x_star)
  have hH := hardyRogers_hausdorffDist_strictFixedPt_le h hx_star x
  have hinf1 : Metric.infDist x (T x) ≤ dist x y_tilde := Metric.infDist_le_dist_of_mem hy_tilde
  have hinf2 : Metric.infDist x_star (T x) ≤ dist x x_star + dist x y_tilde :=
    (Metric.infDist_le_dist_of_mem hy_tilde).trans
      (by simpa only [dist_comm x_star x] using dist_triangle x_star x y_tilde)
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨-, hβ, hγ, hα2γ, -⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - α - 2 * γ)]
  nlinarith [dist_triangle x y_tilde x_star, mul_le_mul_of_nonneg_left hinf1 hβ,
    mul_le_mul_of_nonneg_left hinf2 hγ]
private lemma hardyRogers_dist_strictFixedPt_le_infDist [PseudoMetricSpace X] {α β γ : ℝ} {T : X →
    Set X} (hT : IsNonemptyValued T) (h : IsMultivaluedHardyRogersContraction α β γ T) {x_star :
    X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) (x : X) : dist x x_star ≤ ((1
    + β + γ) / (1 - α - 2 * γ)) * Metric.infDist x (T x) := by
  have hTx_star : T x_star = {x_star} := Function.mem_strictMultivaluedFixedPoints.mp hx_star
  have htri : dist x x_star ≤ Metric.infDist x (T x) + Metric.hausdorffDist (T x) {x_star} :=
    dist_le_infDist_add_hausdorffDist_singleton (hT.nonempty x) (hTx_star ▸
    h.hausdorffEDist_ne_top x x_star)
  have hH := hardyRogers_hausdorffDist_strictFixedPt_le h hx_star x
  have hinf2 : Metric.infDist x_star (T x) ≤ dist x x_star + Metric.infDist x (T x) := by
    simpa only [dist_comm x_star x, add_comm] using Metric.infDist_le_infDist_add_dist (x :=
      x_star) (y := x) (s := T x)
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨-, -, hγ, hα2γ, -⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - α - 2 * γ)]
  nlinarith [mul_le_mul_of_nonneg_left hinf2 hγ]
/-- **Remark 3.3 (Retraction-displacement inequality)** (`main.tex` lines 491–496):
$d(x, x^*) \le \frac{1 + \beta + \gamma}{(1 - \alpha - 2 \gamma)\xi} D(x, T(x))$. -/
theorem hardyRogers_dist_strictFixedPt_le_retraction_displacement [MetricSpace X] {α β γ : ℝ} {T :
    X → Set X} (hT : Metric.IsNonemptyClosedValued T) (h : IsMultivaluedHardyRogersContraction α β
    γ T) {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) {ξ : ℝ} (hξ : ξ
    ∈ Set.Ioo (0 : ℝ) 1) (x : X) : dist x x_star ≤ ((1 + β + γ) / ((1 - α - 2 * γ) * ξ)) *
    Metric.infDist x (T x) := by
  rcases exists_mem_dist_le_one_div_mul_infDist hT x hξ with ⟨y_tilde, hy_tilde, hy_dist⟩
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨-, hβ, hγ, hα2γ, -⟩
  have hcoeff : 0 ≤ (1 + β + γ) / (1 - α - 2 * γ) := div_nonneg (by linarith) (by linarith)
  calc dist x x_star ≤ ((1 + β + γ) / (1 - α - 2 * γ)) * dist x y_tilde :=
        hardyRogers_dist_strictFixedPt_le_of_mem h hx_star x hy_tilde
    _ ≤ ((1 + β + γ) / (1 - α - 2 * γ)) * ((1 / ξ) * Metric.infDist x (T x)) :=
        mul_le_mul_of_nonneg_left hy_dist hcoeff
    _ = ((1 + β + γ) / ((1 - α - 2 * γ) * ξ)) * Metric.infDist x (T x) := by
        rw [← mul_assoc, div_mul_div_comm, mul_one]
/-- **Remark 3.3 (Reich–Zaslavski well-posedness)** (`main.tex` lines 491–496). -/
theorem hardyRogers_isReichZaslavskiWellPosed [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedHardyRogersContraction α β γ T) : IsReichZaslavskiWellPosed T := by
  rcases hardyRogers_fixedPoints_eq_strictFixedPoints_eq_singleton hT hsfix h with ⟨x_star, -,
    hsfix_eq⟩
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨-, hβ, hγ, hα2γ, -⟩
  have hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T := hsfix_eq ▸ mem_singleton
    x_star
  have hC : 0 ≤ (1 + β + γ) / (1 - α - 2 * γ) := div_nonneg (by linarith) (by linarith)
  have hsrd : HasStrongRetractionDisplacement T := by
    rw [hasStrongRetractionDisplacement_iff]
    exact ⟨fun t ↦ ((1 + β + γ) / (1 - α - 2 * γ)) * t, isComparisonPsi_mul_const hC, x_star,
      hsfix_eq, hardyRogers_dist_strictFixedPt_le_infDist hT h hx_star⟩
  exact hsrd.isReichZaslavskiWellPosed
/-- **Remark 3.3 (Strict data dependence)** (`main.tex` lines 491–496). -/
theorem hardyRogers_hasStrictDataDependence [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT
    : IsNonemptyValued T) (h : IsMultivaluedHardyRogersContraction α β γ T) :
    HasStrictDataDependence T := by
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨-, hβ, hγ, hα2γ, -⟩
  exact hasStrictDataDependence_of_retraction (div_pos (by linarith) (by linarith)) (fun _ hx_star
    u ↦ hardyRogers_dist_strictFixedPt_le_infDist hT h hx_star u)
/-- **Remark 3.3 (Ulam–Hyers stability)** (`main.tex` lines 491–496). -/
theorem hardyRogers_isUlamHyersStable [PseudoMetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedHardyRogersContraction α β γ T) : IsUlamHyersStable T := by
  rcases hsfix with ⟨x_star, hx_star⟩
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨-, hβ, hγ, hα2γ, -⟩
  exact isUlamHyersStable_of_retraction hx_star (div_pos (by linarith) (by linarith))
    (hardyRogers_dist_strictFixedPt_le_infDist hT h hx_star)
private lemma hardyRogers_hausdorffDist_singleton_le [PseudoMetricSpace X] {α β γ : ℝ} {T : X →
    Set X} (h : IsMultivaluedHardyRogersContraction α β γ T) (hαβγ : α + 2 * β + 2 * γ < 1)
    {x_star : X} (hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T) (x : X) :
    Metric.hausdorffDist (T x) {x_star} ≤ ((α + β + γ) / (1 - β - γ)) * dist x x_star := by
  have hH := hardyRogers_hausdorffDist_strictFixedPt_le h hx_star x
  have htri : Metric.infDist x (T x) ≤ dist x x_star + Metric.infDist x_star (T x) := by
    simpa only [add_comm] using Metric.infDist_le_infDist_add_dist (x := x) (y := x_star) (s := T x)
  have hinf_le := infDist_strictFixedPt_le_hausdorffDist (h.hausdorffEDist_ne_top x_star x) hx_star
  rcases isMultivaluedHardyRogersContraction_iff.mp h with ⟨hα, hβ, hγ, -⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - β - γ)]
  nlinarith [mul_le_mul_of_nonneg_left htri hβ, mul_le_mul_of_nonneg_left hinf_le hβ,
    mul_le_mul_of_nonneg_left hinf_le hγ]
/-- **Remark 3.3 (Multivalued Picard operator)** (`main.tex` lines 491–496). -/
theorem hardyRogers_isMultivaluedPicard [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedHardyRogersContraction α β γ T) (hαβγ : α + 2 * β + 2 * γ < 1) :
    IsMultivaluedPicard T := by
  rcases hardyRogers_fixedPoints_eq_strictFixedPoints_eq_singleton hT hsfix h with ⟨x_star,
    hfix_eq, hsfix_eq⟩
  have hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T := hsfix_eq ▸ mem_singleton
    x_star
  rcases hr_k_bounds h hαβγ with ⟨-, hk0, hk1⟩; rw [isMultivaluedPicard_iff]
  exact ⟨hT, x_star, hsfix_eq, hfix_eq, tendsto_iterate_hausdorffEDist_of_step hT hk0 hk1 (fun u ↦
    (Function.mem_strictMultivaluedFixedPoints.mp hx_star) ▸ h.hausdorffEDist_ne_top u x_star)
    (hardyRogers_hausdorffDist_singleton_le h hαβγ hx_star)⟩
/-- **Remark 3.3 (Ostrowski stability)** (`main.tex` lines 491–496). -/
theorem hardyRogers_hasOstrowskiStability [MetricSpace X] {α β γ : ℝ} {T : X → Set X} (hT :
    IsNonemptyValued T) (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedHardyRogersContraction α β γ T) (hαβγ : α + 2 * β + 2 * γ < 1) :
    HasOstrowskiStability T := by
  rcases hardyRogers_fixedPoints_eq_strictFixedPoints_eq_singleton hT hsfix h with ⟨x_star, -,
    hsfix_eq⟩
  have hx_star : x_star ∈ Function.strictMultivaluedFixedPoints T := hsfix_eq ▸ mem_singleton
    x_star
  rcases hr_k_bounds h hαβγ with ⟨-, hk0, hk1⟩; rw [hasOstrowskiStability_iff]
  refine ⟨x_star, hsfix_eq, fun v hδ ↦ tendsto_of_ostrowski_step (C := 1) hk0 hk1 (fun n ↦ ?_) hδ⟩
  have hfin : Metric.hausdorffEDist (T (v n)) {x_star} ≠ ⊤ :=
    (Function.mem_strictMultivaluedFixedPoints.mp hx_star) ▸ h.hausdorffEDist_ne_top (v n) x_star
  have htri := dist_le_infDist_add_hausdorffDist_singleton (y := v (n + 1)) (hT.nonempty (v n)) hfin
  have hH := hardyRogers_hausdorffDist_singleton_le h hαβγ hx_star (v n); linarith
/-- **Remark 3.3 (Multivalued strong quasi-contraction)** (`main.tex` lines 491–496). -/
theorem hardyRogers_isMultivaluedStrongQuasiContraction [PseudoMetricSpace X] {α β γ : ℝ} {T : X →
    Set X} (hsfix : (Function.strictMultivaluedFixedPoints T).Nonempty) (h :
    IsMultivaluedHardyRogersContraction α β γ T) (hαβγ : α + 2 * β + 2 * γ < 1) :
    IsMultivaluedStrongQuasiContraction T := by
  rcases hr_k_bounds h hαβγ with ⟨-, hk0, hk1⟩; rw [isMultivaluedStrongQuasiContraction_iff]
  exact ⟨hsfix, (((α + β + γ) / (1 - β - γ)) + 1) / 2, ⟨by linarith, by linarith⟩, fun x_star
    hx_star x ↦ ((infDist_strictFixedPt_le_hausdorffDist (h.hausdorffEDist_ne_top x_star x)
    hx_star).trans (hardyRogers_hausdorffDist_singleton_le h hαβγ hx_star x)).trans
    (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩
end Remark3_3
/-! ### Non-Vacuous Intended-Domain Witness on $\mathbb{R}$ -/
section IntendedDomainWitness
/-- The genuine multivalued mapping $T(x) = \overline{B}(0, |x|/5)$ on $\mathbb{R}$, taking
non-singleton closed-ball values for $x \ne 0$, with $\mathrm{SFix}(T) = \{0\}$. -/
noncomputable def crrClosedBallMap (x : ℝ) : Set ℝ := Metric.closedBall 0 (|x| / 5)
lemma crrClosedBallMap_def : crrClosedBallMap = fun x : ℝ ↦ Metric.closedBall 0 (|x| / 5) := by
    rfl
@[simp] lemma crrClosedBallMap_apply (x : ℝ) :
    crrClosedBallMap x = Metric.closedBall 0 (|x| / 5) := by rfl
private lemma exists_mem_closedBall_zero_dist_le_abs_sub {a b u : ℝ} (hb : 0 ≤ b) (hu : u ∈
    Metric.closedBall (0 : ℝ) a) : ∃ v ∈ Metric.closedBall (0 : ℝ) b, dist u v ≤ |a - b| := by
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hu; refine ⟨max (-b) (min b u), ?_, ?_⟩
  · rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · rw [Real.dist_eq, abs_le]
    rcases le_total b u with hbu | hub
    · rw [min_eq_left hbu, max_eq_right (by linarith)]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [le_abs_self (a - b)]⟩
    · rw [min_eq_right hub]
      rcases le_total (-b) u with hnbu | hunb
      · rw [max_eq_right hnbu]
        exact ⟨by linarith [abs_nonneg (a - b)], by linarith [abs_nonneg (a - b)]⟩
      · rw [max_eq_left hunb]
        exact ⟨by linarith [le_abs_self (a - b)], by linarith [abs_nonneg (a - b)]⟩
private lemma hausdorffEDist_crrClosedBallMap_le (x y : ℝ) : Metric.hausdorffEDist
    (crrClosedBallMap x) (crrClosedBallMap y) ≤ ENNReal.ofReal ((1 / 5) * dist x y) := by
  have hcb : Metric.IsClosedBoundedValued crrClosedBallMap := fun z ↦
    Metric.isClosedBounded_closedBall (by positivity)
  rw [← ENNReal.ofReal_toReal (hcb.hausdorffEDist_ne_top x y)]; refine ENNReal.ofReal_le_ofReal ?_
  change Metric.hausdorffDist (crrClosedBallMap x) (crrClosedBallMap y) ≤ (1 / 5) * dist x y
  simp only [crrClosedBallMap_apply]; have hrad : |(|x| / 5 - |y| / 5)| ≤ (1 / 5) * dist x y := by
    rw [Real.dist_eq, show |x| / 5 - |y| / 5 = (|x| - |y|) / 5 by ring, abs_div, abs_of_pos (by
      norm_num : (0 : ℝ) < 5), one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub x y) (by norm_num)
  refine Metric.hausdorffDist_le_of_mem_dist (by positivity) (fun u hu ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨v, hv, huv⟩ := exists_mem_closedBall_zero_dist_le_abs_sub (b := |y| / 5)
      (by positivity) hu
    exact ⟨v, hv, huv.trans hrad⟩
  · obtain ⟨u, hu, hvu⟩ := exists_mem_closedBall_zero_dist_le_abs_sub (b := |x| / 5)
      (by positivity) hv
    rw [abs_sub_comm] at hvu; exact ⟨u, hu, hvu.trans hrad⟩
/-- Intended-domain witness verifying that $T(x) = \overline{B}(0, |x|/5)$ on $\mathbb{R}$ jointly
satisfies all hypotheses of Theorem 3.1, Theorem 3.2, and Remark 3.3 with nontrivial $T(1)$. -/
theorem crrClosedBallMap_intendedDomain_witness : Metric.IsNonemptyClosedValued crrClosedBallMap ∧
    (0 : ℝ) ∈ Function.strictMultivaluedFixedPoints crrClosedBallMap ∧ (crrClosedBallMap
    1).Nontrivial ∧ IsMultivaluedCiricReichRusContraction (1 / 5) (1 / 5) (1 / 5) crrClosedBallMap
    ∧ ((1 / 5 : ℝ) + 2 * (1 / 5) < 1) ∧ IsMultivaluedHardyRogersContraction (1 / 5) (1 / 10) (1 /
    10) crrClosedBallMap := by
  refine ⟨Metric.IsClosedBoundedValued.isNonemptyClosedValued (fun _ ↦
    Metric.isClosedBounded_closedBall (by positivity)), ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [Function.mem_strictMultivaluedFixedPoints, crrClosedBallMap_apply, abs_zero, zero_div,
      Metric.closedBall_zero]
  · refine ⟨0, ?_, 1 / 5, ?_, by norm_num⟩ <;> simp [crrClosedBallMap_apply]
  · rw [isMultivaluedCiricReichRusContraction_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x y ↦
      (hausdorffEDist_crrClosedBallMap_le x y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have := Metric.infDist_nonneg (x := x) (s := crrClosedBallMap x)
    have := Metric.infDist_nonneg (x := y) (s := crrClosedBallMap y); linarith
  · rw [isMultivaluedHardyRogersContraction_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun x y ↦
      (hausdorffEDist_crrClosedBallMap_le x y).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have := Metric.infDist_nonneg (x := x) (s := crrClosedBallMap x)
    have := Metric.infDist_nonneg (x := y) (s := crrClosedBallMap y)
    have := Metric.infDist_nonneg (x := x) (s := crrClosedBallMap y)
    have := Metric.infDist_nonneg (x := y) (s := crrClosedBallMap x); linarith
end IntendedDomainWitness
end Papers.arxiv_2503_00207
