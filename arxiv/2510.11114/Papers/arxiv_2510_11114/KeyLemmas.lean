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

public import Papers.arxiv_2510_11114.ConformalDeformation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Path Integral Discretization and Boundary Distance Estimates

This module formalizes Section 3 (`\label{allu_jose_004_009aa}`, Lemmas 3.2 and 3.3) of
Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov hyperbolic spaces and unbounded
uniformization* (`arXiv:2510.11114v1`):

- **Lemma 3.2 (`pathIntegral_busemannDensity_roughIsometry_discretize`)**: discretization of path
  density integrals along arclength-parametrized curves of length $L \ge 1$ ($N \le L < N + 1$)
  into Riemann-type sums of the pushed-forward density $\rho_\epsilon^X(\phi(a_i))$, both with $N$
  nodes $a_0, \dots, a_{N-1}$ and with $N - 1$ terms plus the endpoint value
  $\rho_\epsilon^X(\phi(\gamma(L)))$.
- **Lemma 3.3 (`not_completeSpace_conformalDeformation_of_ne_boundary`,
  `le_boundaryDistCompletion_busemannDensity`,
  `boundaryDistCompletion_busemannDensity_le_of_isRoughlyStarlike`)**: non-completeness of
  $Y_\epsilon$ when $|\partial_\infty Y| \ge 2$, the universal lower bound
  $\delta_\epsilon(x) \ge (2\epsilon)^{-1} e^{-10\epsilon\delta} \rho_\epsilon(x)$, and the
  upper bound $\delta_\epsilon(x) \le C(K, \delta, \epsilon) \rho_\epsilon(x)$ under $K$-rough
  starlikeness with respect to $\zeta \in \partial_\infty Y \setminus \{\omega\}$.

## Main declarations

- `Papers.arxiv_2510_11114.pathIntegral_busemannDensity_roughIsometry_discretize`: Lemma 3.2.
- `Papers.arxiv_2510_11114.not_completeSpace_conformalDeformation_of_ne_boundary`,
  `Papers.arxiv_2510_11114.le_boundaryDistCompletion_busemannDensity`,
  `Papers.arxiv_2510_11114.boundaryDistCompletion_busemannDensity_le_of_isRoughlyStarlike`:
  Lemma 3.3.

## Source correspondence

Read against the compiled TeX source in `arXiv:2510.11114v1`:

- Lemma 3.2 (`\label{allu_jose_004_009e}`, `\eqref{allu_jose_004_010a}`):
  `pathIntegral_busemannDensity_roughIsometry_discretize`.
- Lemma 3.3 (`\label{allu_jose_004_010}`, `\eqref{allu_jose_004_011}`, `\eqref{allu_jose_004_012}`,
  `\eqref{allu_jose_004_013}`): `not_completeSpace_conformalDeformation_of_ne_boundary`,
  `le_boundaryDistCompletion_busemannDensity`,
  `boundaryDistCompletion_busemannDensity_le_of_isRoughlyStarlike`.

## Formalization Notes

- **Section 3, Lemma 3.3(1), lines 452–457 (`arXiv:2510.11114v1`)**: The source states the lower
  bound $\delta_\epsilon(x) \ge C \rho_\epsilon(x)$ for every proper geodesic $\delta$-hyperbolic
  space $Y$ without assuming that $Y_\epsilon$ is non-complete (equivalently $|\partial_\infty Y|
  \ge 2$ when $Y$ is unbounded; cf. the proof at lines 466–469, which picks $x_0 \in \partial
  Y_\epsilon$). On the proper geodesic $0$-hyperbolic half-line $Y = [0, \infty)$ (`Set.Ici 0`),
  $\partial_\infty Y = \{+\infty\}$ is a singleton, $\rho_\epsilon(x) = e^{\epsilon x} \ge 1$, and
  $Y_\epsilon$ is complete (`completeSpace_conformalDeformation_halfLine`), so $\partial Y_\epsilon
  = \emptyset$ and $\delta_\epsilon(x) = 0$ under `Metric.infDist _ ∅ = 0`, refuting
  $\delta_\epsilon(x) \ge C \rho_\epsilon(x)$
  (`not_le_boundaryDistCompletion_busemannDensity_halfLine` in `ConformalDistEstimates.lean`).
  Including `¬ CompleteSpace (ConformalDeformation ...)` in
  `le_boundaryDistCompletion_busemannDensity` restores validity (and holds automatically whenever
  $|\partial_\infty Y| \ge 2$ by `not_completeSpace_conformalDeformation_of_ne_boundary`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Auxiliary Busemann, Completion, and Integral Estimates -/

section Helpers

lemma busemannDensity_ratio_of_abs_sub_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {o₁ : X} {ω₁ : Metric.GromovBoundary o₁} {o₂ : Y} {ω₂ : Metric.GromovBoundary o₂}
    {ε C : ℝ} (hε : 0 ≤ ε) {x₁ : X} {x₂ : Y}
    (hb : |busemannFn o₁ ω₁ x₁ - busemannFn o₂ ω₂ x₂| ≤ C) :
    Real.exp (-ε * C) * busemannDensity o₂ ω₂ ε x₂ ≤ busemannDensity o₁ ω₁ ε x₁ ∧
      busemannDensity o₁ ω₁ ε x₁ ≤ Real.exp (ε * C) * busemannDensity o₂ ω₂ ε x₂ := by
  have habs := abs_le.mp hb
  simp only [busemannDensity_apply]
  refine ⟨(Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith [habs.1, habs.2])),
    (Real.exp_le_exp.mpr (by nlinarith [habs.1, habs.2])).trans_eq (Real.exp_add _ _)⟩

private lemma boundaryChangeBasepoint_map_comp_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {lam : ℝ} {φ : Y → X} (hf : Metric.IsQuasiIsometry 1 lam φ)
    {ψ : X → Y} (hg : Metric.IsQuasiIsometry 1 lam ψ)
    (hψφ : ∀ y : Y, dist (ψ (φ y)) y ≤ lam) (o : Y) (ω : Metric.GromovBoundary o) :
    boundaryChangeBasepoint (ψ (φ o)) o
      (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg) (φ o)
        (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω)) = ω := by
  induction ω using Metric.GromovBoundary.ind with
  | h u hu =>
    rw [mapGromovBoundary_mk, mapGromovBoundary_mk, boundaryChangeBasepoint_mk,
      Metric.GromovBoundary.mk_eq_mk_iff]
    intro M; obtain ⟨N, hN⟩ := hu (M + lam)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlip := Metric.gromovProduct_sub_le_dist o (u m) (ψ (φ (u m))) (u n)
    rw [dist_comm (u m) (ψ (φ (u m)))] at hlip
    dsimp [Function.comp]; linarith [hN m hm n hn, hψφ (u m)]

lemma abs_busemannFn_quasiInverse_sub_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {δ lam : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ)
    {φ : Y → X} (hf : Metric.IsQuasiIsometry 1 lam φ)
    {ψ : X → Y} (hg : Metric.IsQuasiIsometry 1 lam ψ)
    (hψφ : ∀ y : Y, dist (ψ (φ y)) y ≤ lam) (o z : Y) (ω : Metric.GromovBoundary o) :
    |busemannFn (ψ (φ o))
        (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg) (φ o)
          (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω)) z -
      busemannFn o ω z| ≤ lam + 6 * δ := by
  let ω'' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg) (φ o)
    (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω)
  have hω := boundaryChangeBasepoint_map_comp_eq hf hg hψφ o ω
  have hcoc := abs_le.mp (abs_busemannFn_changeBasepoint_le hδ (ψ (φ o)) o ω'' z)
  rw [hω] at hcoc
  have hbase := abs_le.mp (abs_busemannFn_sub_le_dist (ψ (φ o)) ω'' o (ψ (φ o)))
  rw [busemannFn_apply_base, sub_zero, dist_comm o (ψ (φ o))] at hbase
  rw [abs_le]
  exact ⟨by linarith [hcoc.1, hcoc.2, hbase.1, hbase.2, hψφ o],
    by linarith [hcoc.1, hcoc.2, hbase.1, hbase.2, hψφ o]⟩

private lemma integral_exp_neg_mul {ε : ℝ} (hε : ε ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Real.exp (-ε * t)) = (Real.exp (-ε * a) - Real.exp (-ε * b)) / ε := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ -(1 / ε) * Real.exp (-ε * s)) (Real.exp (-ε * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(1 / ε) * Real.exp (-ε * s))
        (-(1 / ε) * (Real.exp (-ε * t) * (-ε * 1))) t :=
      (((hasDerivAt_id t).const_mul (-ε)).exp).const_mul (-(1 / ε))
    convert h1 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
  ring

private lemma exists_seq_tendsto_completion {α : Type*} [MetricSpace α]
    (z : UniformSpace.Completion α) :
    ∃ u : ℕ → α, Tendsto (fun n ↦ completionEmbed α (u n)) atTop (𝓝 z) := by
  classical
  have hcl : z ∈ closure (Set.range (completionEmbed α)) :=
    UniformSpace.Completion.denseRange_coe z
  have hex : ∀ n : ℕ, ∃ x : α, dist (completionEmbed α x) z < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hcl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, by rwa [dist_comm]⟩
  exact ⟨fun n ↦ Classical.choose (hex n), tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (Classical.choose_spec (hex n)).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩

private lemma far_of_tendsto_metricBoundary {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [TauCeti.IsLengthSpace Y] [Metric.IsGromovHyperbolic Y]
    (o : Y) (ω : Metric.GromovBoundary o) (ε : ℝ)
    {z : UniformSpace.Completion (ConformalDeformation (busemannDensity o ω ε))}
    (hz : z ∈ metricBoundary (ConformalDeformation (busemannDensity o ω ε)))
    {y : ℕ → Y}
    (hy_tend : Tendsto (fun n ↦ completionEmbed (ConformalDeformation (busemannDensity o ω ε))
      (ConformalDeformation.ofX (y n))) atTop (𝓝 z))
    (x : Y) (R : ℝ) : ∃ N : ℕ, ∀ n ≥ N, R ≤ dist x (y n) := by
  classical
  by_contra! hall
  choose φ₀ hφ₀_ge hφ₀_lt using hall
  let φ : ℕ → ℕ := Nat.rec (φ₀ 0) fun k prev ↦ φ₀ (prev + 1)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hφ₀_ge (φ k + 1))
  have hφ_mem : ∀ k : ℕ, y (φ k) ∈ Metric.closedBall x (max R 0) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_comm]
    cases k with
    | zero => exact (hφ₀_lt 0).le.trans (le_max_left _ _)
    | succ k => exact (hφ₀_lt (φ k + 1)).le.trans (le_max_left _ _)
  obtain ⟨yInf, _, θ, hθ_strict, hy_sub⟩ :=
    (isCompact_closedBall x (max R 0)).tendsto_subseq hφ_mem
  have hcomp_tend : Tendsto (fun k ↦ completionEmbed (ConformalDeformation (busemannDensity o ω ε))
      (ConformalDeformation.ofX (y (φ (θ k))))) atTop
      (𝓝 (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
        (ConformalDeformation.ofX yInf))) :=
    (isometry_completionEmbed _).continuous.tendsto _ |>.comp
      ((ConformalDeformation.homeomorphOfIsLengthSpace
        (isConformalWeight_busemannDensity o ω ε)).continuous.tendsto _ |>.comp hy_sub)
  exact hz ⟨ConformalDeformation.ofX yInf, tendsto_nhds_unique hcomp_tend
    (hy_tend.comp (hφ_strict.comp hθ_strict).tendsto_atTop)⟩

lemma exists_metricBoundary_limit_of_coarse {X Y : Type*}
    [MetricSpace X] [TauCeti.IsLengthSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsLengthSpace Y] [Metric.IsGromovHyperbolic Y]
    {o₁ : X} {ω₁ : Metric.GromovBoundary o₁} {o₂ : Y} {ω₂ : Metric.GromovBoundary o₂}
    {ε C : ℝ} (R₀ : ℝ) (hC : 0 < C) (f : Y → X) (x₂ : Y)
    (hfar : ∀ y : ℕ → Y, (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, R ≤ dist x₂ (y n)) →
      ∀ R' : ℝ, ∃ N' : ℕ, ∀ n ≥ N', R' ≤ dist (f x₂) (f (y n)))
    (hdist : ∀ a b : Y, R₀ ≤ dist a b →
      conformalDist (busemannDensity o₁ ω₁ ε) (f a) (f b) ≤
        C * conformalDist (busemannDensity o₂ ω₂ ε) a b)
    (z : UniformSpace.Completion (ConformalDeformation (busemannDensity o₂ ω₂ ε)))
    (hz : z ∈ (Set.range (completionEmbed (ConformalDeformation (busemannDensity o₂ ω₂ ε))))ᶜ) :
    ∃ w ∈ (Set.range (completionEmbed (ConformalDeformation (busemannDensity o₁ ω₁ ε))))ᶜ,
      dist (completionEmbed (ConformalDeformation (busemannDensity o₁ ω₁ ε))
        (ConformalDeformation.ofX (f x₂))) w ≤
        C * dist (completionEmbed (ConformalDeformation (busemannDensity o₂ ω₂ ε))
          (ConformalDeformation.ofX x₂)) z := by
  obtain ⟨u, hu_tend⟩ := exists_seq_tendsto_completion z
  let yn : ℕ → Y := fun n ↦ ConformalDeformation.toX (u n)
  have hyn_far : ∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, R ≤ dist x₂ (yn n) :=
    far_of_tendsto_metricBoundary o₂ ω₂ ε hz hu_tend x₂
  have hfyn_far := hfar yn hyn_far
  have hcauchyX : CauchySeq (fun n ↦ completionEmbed
      (ConformalDeformation (busemannDensity o₁ ω₁ ε))
      (ConformalDeformation.ofX (f (yn n)))) := by
    rw [Metric.cauchySeq_iff]; intro η hη
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hu_tend.cauchySeq
      (η / (2 * C)) (div_pos hη (by linarith))
    refine ⟨N₁, fun m hm n hn ↦ ?_⟩
    obtain ⟨N₂, hN₂⟩ := hyn_far (dist x₂ (yn m) + dist x₂ (yn n) + max R₀ 0 + 1)
    let k := max N₁ N₂
    have hfar_k := hN₂ k (le_max_right _ _)
    have hkm : R₀ ≤ dist (yn m) (yn k) := by
      have htr := dist_triangle x₂ (yn m) (yn k)
      linarith [le_max_left R₀ 0, dist_nonneg (x := x₂) (y := yn n)]
    have hkn : R₀ ≤ dist (yn n) (yn k) := by
      have htr := dist_triangle x₂ (yn n) (yn k)
      linarith [le_max_left R₀ 0, dist_nonneg (x := x₂) (y := yn m)]
    have hd1 := hdist (yn m) (yn k) hkm
    have hd2 := hdist (yn n) (yn k) hkn
    have hYm := hN₁ m hm k (le_max_left _ _)
    have hYn := hN₁ n hn k (le_max_left _ _)
    rw [completionEmbed_dist, ConformalDeformation.dist_busemann_eq] at hYm hYn
    rw [completionEmbed_dist, ConformalDeformation.dist_busemann_eq,
      ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX]
    have htriX := dist_triangle
      (ConformalDeformation.ofX (ρ := busemannDensity o₁ ω₁ ε) (f (yn m)))
      (ConformalDeformation.ofX (ρ := busemannDensity o₁ ω₁ ε) (f (yn k)))
      (ConformalDeformation.ofX (ρ := busemannDensity o₁ ω₁ ε) (f (yn n)))
    rw [dist_comm (ConformalDeformation.ofX (ρ := busemannDensity o₁ ω₁ ε) (f (yn k)))] at htriX
    change conformalDist _ (f (yn m)) (f (yn n)) ≤
      conformalDist _ (f (yn m)) (f (yn k)) + conformalDist _ (f (yn n)) (f (yn k)) at htriX
    have hmul1 : C * conformalDist (busemannDensity o₂ ω₂ ε) (yn m) (yn k) < η / 2 :=
      (mul_lt_mul_of_pos_left hYm hC).trans_eq (by field_simp)
    have hmul2 : C * conformalDist (busemannDensity o₂ ω₂ ε) (yn n) (yn k) < η / 2 :=
      (mul_lt_mul_of_pos_left hYn hC).trans_eq (by field_simp)
    linarith
  obtain ⟨w, hw_tend⟩ := cauchySeq_tendsto_of_complete hcauchyX
  have hw_notMem : w ∈ (Set.range (completionEmbed
      (ConformalDeformation (busemannDensity o₁ ω₁ ε))))ᶜ := by
    rintro ⟨p, hp⟩
    have hp_eq : p = ConformalDeformation.ofX (ConformalDeformation.toX p) := rfl
    rw [hp_eq] at hp
    have htend_pX : Tendsto (fun n ↦ ConformalDeformation.ofX
        (ρ := busemannDensity o₁ ω₁ ε) (f (yn n)))
        atTop (𝓝 (ConformalDeformation.ofX (ConformalDeformation.toX p))) := by
      rw [tendsto_iff_dist_tendsto_zero] at hw_tend ⊢
      simpa only [← hp, completionEmbed_dist] using hw_tend
    have htend_X : Tendsto (fun n ↦ f (yn n)) atTop (𝓝 (ConformalDeformation.toX p)) := by
      have hc := (ConformalDeformation.homeomorphOfIsLengthSpace
        (isConformalWeight_busemannDensity o₁ ω₁ ε)).symm.continuous.tendsto p
      exact hc.comp htend_pX
    obtain ⟨N_far, hN_far⟩ := hfyn_far (dist (f x₂) (ConformalDeformation.toX p) + 1)
    obtain ⟨N_close, hN_close⟩ :=
      Metric.tendsto_atTop.mp (tendsto_iff_dist_tendsto_zero.mp htend_X) 1 zero_lt_one
    let n := max N_far N_close
    have hcl : dist (f (yn n)) (ConformalDeformation.toX p) < 1 := by
      simpa [Real.dist_eq] using hN_close n (le_max_right _ _)
    have htr := dist_triangle (f x₂) (ConformalDeformation.toX p) (f (yn n))
    rw [dist_comm (ConformalDeformation.toX p)] at htr
    linarith [hN_far n (le_max_left _ _)]
  obtain ⟨N_y, hN_y⟩ := hyn_far R₀
  have ht1 : Tendsto (fun n ↦ dist (completionEmbed
        (ConformalDeformation (busemannDensity o₁ ω₁ ε)) (ConformalDeformation.ofX (f x₂)))
      (completionEmbed (ConformalDeformation (busemannDensity o₁ ω₁ ε))
        (ConformalDeformation.ofX (f (yn n)))))
      atTop (𝓝 (dist (completionEmbed (ConformalDeformation (busemannDensity o₁ ω₁ ε))
        (ConformalDeformation.ofX (f x₂))) w)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp hw_tend
  have ht2 : Tendsto (fun n ↦ C * dist (completionEmbed
        (ConformalDeformation (busemannDensity o₂ ω₂ ε)) (ConformalDeformation.ofX x₂))
      (completionEmbed (ConformalDeformation (busemannDensity o₂ ω₂ ε)) (u n)))
      atTop (𝓝 (C * dist (completionEmbed (ConformalDeformation (busemannDensity o₂ ω₂ ε))
        (ConformalDeformation.ofX x₂)) z)) :=
    (continuous_const.mul (continuous_const.dist continuous_id)).continuousAt.tendsto.comp hu_tend
  refine ⟨w, hw_notMem, le_of_tendsto_of_tendsto ht1 ht2
    (eventually_atTop.mpr ⟨N_y, fun n hn ↦ ?_⟩)⟩
  dsimp only
  rw [completionEmbed_dist, completionEmbed_dist, ConformalDeformation.dist_busemann_eq,
    ConformalDeformation.dist_busemann_eq, ConformalDeformation.toX_ofX,
    ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX]
  exact hdist x₂ (yn n) (hN_y n hn)

private lemma conformalDist_le_pathIntegral_of_isArclengthParam {X : Type*} [MetricSpace X]
    {ρ : X → ℝ} (hρ_nn : ∀ x : X, 0 ≤ ρ x)
    {η : ℝ → X} {L : ℝ} {x y : X} (hη : IsArclengthParam η L) (h0 : η 0 = x) (hL : η L = y) :
    conformalDist ρ x y ≤ pathIntegral ρ η 0 L := by
  let φ : ℝ → ℝ := fun t ↦ L * t
  have hφ_cont : ContinuousOn φ (Icc 0 1) := (continuous_const.mul continuous_id).continuousOn
  have hφ_mono : MonotoneOn φ (Icc 0 1) := fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hη.nonneg
  have him : φ '' Icc 0 1 = Icc 0 L := by
    refine Subset.antisymm (fun _ ⟨t, ht, h⟩ ↦ h ▸
      ⟨mul_nonneg hη.nonneg ht.1, mul_le_of_le_one_right hη.nonneg ht.2⟩) ?_
    simpa [φ] using intermediate_value_Icc zero_le_one hφ_cont
  have hrectL := hη.isRectifiableOn (left_mem_Icc.mpr hη.nonneg)
    (right_mem_Icc.mpr hη.nonneg) hη.nonneg
  have hjoin : TauCeti.IsCurveJoining (η ∘ φ) x y :=
    ⟨hη.continuousOn.comp hφ_cont (mapsTo_iff_image_subset.mpr him.subset),
      by simp [φ, h0], by simp [φ, hL]⟩
  have hrect : IsRectifiableOn (η ∘ φ) 0 1 := by
    rw [isRectifiableOn_iff, eVariationOn.comp_eq_of_monotoneOn η φ hφ_mono, him]
    exact isRectifiableOn_iff.mp hrectL
  rw [← pathIntegral_comp_monotoneOn ρ η zero_le_one hφ_mono hφ_cont him hη.continuousOn hrectL]
  exact conformalDist_le_pathIntegral hjoin hrect fun z _ ↦ hρ_nn z

lemma conformalDist_le_range_sum {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    {ρ : X → ℝ} (hρ : IsConformalWeight ρ) (b : ℕ → X) (N : ℕ) :
    conformalDist ρ (b 0) (b N) ≤ ∑ i ∈ Finset.range N, conformalDist ρ (b i) (b (i + 1)) := by
  let _ := ConformalDeformation.metricSpace hρ
  induction N with
  | zero => simp [conformalDist_def, conformalEDist_self]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have htri := dist_triangle (ConformalDeformation.ofX (ρ := ρ) (b 0))
      (ConformalDeformation.ofX (ρ := ρ) (b k))
      (ConformalDeformation.ofX (ρ := ρ) (b (k + 1)))
    change conformalDist ρ (b 0) (b (k + 1)) ≤
      conformalDist ρ (b 0) (b k) + conformalDist ρ (b k) (b (k + 1)) at htri
    linarith

lemma conformalDist_le_of_isGeodesicSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ω : Metric.GromovBoundary o) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    conformalDist (busemannDensity o ω ε) x y ≤
      Real.exp (ε * dist x y) * dist x y * busemannDensity o ω ε x := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  have hrect : IsRectifiableOn γ 0 1 := by
    rw [isRectifiableOn_iff, hγ.eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
  have hlen : curveLength γ 0 1 = dist x y := by
    rw [curveLength_def, hγ.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hbound : ∀ z ∈ γ '' Icc 0 1,
      busemannDensity o ω ε z ≤ Real.exp (ε * dist x y) * busemannDensity o ω ε x := by
    rintro _ ⟨t, ht, rfl⟩
    have hdist : dist (γ t) x ≤ dist x y := by
      rw [dist_comm, hγ.dist_source_apply ht]; exact mul_le_of_le_one_left dist_nonneg ht.2
    exact (busemannDensity_ratio_le_exp_dist o ω hε (γ t) x).2.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (busemannDensity_pos o ω ε x).le)
  calc conformalDist (busemannDensity o ω ε) x y ≤ pathIntegral (busemannDensity o ω ε) γ 0 1 :=
        conformalDist_le_pathIntegral hγ.isCurveJoining hrect fun z _ ↦
          (busemannDensity_pos o ω ε z).le
    _ ≤ (Real.exp (ε * dist x y) * busemannDensity o ω ε x) * curveLength γ 0 1 :=
        pathIntegral_le_const_mul zero_le_one hγ.continuousOn hrect
          (busemannDensity_continuous o ω ε).continuousOn hbound
    _ = Real.exp (ε * dist x y) * dist x y * busemannDensity o ω ε x := by rw [hlen]; ring

lemma conformalDist_le_of_isGeodesicSpace_right {X : Type*} [MetricSpace X]
    [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    (o : X) (ω : Metric.GromovBoundary o) {ε : ℝ} (hε : 0 ≤ ε) (x y : X) :
    conformalDist (busemannDensity o ω ε) x y ≤
      Real.exp (ε * dist x y) * dist x y * busemannDensity o ω ε y := by
  rw [conformalDist_def, conformalEDist_comm, ← conformalDist_def, dist_comm x y]
  exact conformalDist_le_of_isGeodesicSpace o ω hε y x

lemma le_conformalDist_of_arclength_bound {X : Type*} [MetricSpace X]
    [TauCeti.IsLengthSpace X]
    {ρ : X → ℝ} {B : ℝ} (hB : 0 ≤ B) {x y : X}
    (harc_bound : ∀ β : ℝ → X, TauCeti.IsCurveJoining β x y → IsRectifiableOn β 0 1 →
      let Lβ := curveLength β 0 1
      let β_arc := arclengthParamOf β 0 1
      IsArclengthParam β_arc Lβ → β_arc 0 = x → β_arc Lβ = y → dist x y ≤ Lβ →
      B ≤ pathIntegral ρ β_arc 0 Lβ) :
    B ≤ conformalDist ρ x y := by
  rw [conformalDist_def]
  have hed : ENNReal.ofReal B ≤ conformalEDist ρ x y := by
    refine le_iInf fun β ↦ le_iInf fun hβ ↦ le_iInf fun hrect ↦ ENNReal.ofReal_le_ofReal ?_
    obtain ⟨harc, harc0, harcL, _⟩ :=
      isArclengthParam_arclengthParamOf zero_le_one hβ.continuousOn hrect
    have hdL : dist x y ≤ curveLength β 0 1 := by
      simpa only [hβ.source, hβ.target] using dist_le_curveLength zero_le_one hrect
    have hpi_eq : pathIntegral ρ (arclengthParamOf β 0 1) 0 (curveLength β 0 1) =
        pathIntegral ρ β 0 1 := by
      rw [pathIntegral_eq_integral_of_isArclengthParam ρ harc le_rfl harc.nonneg le_rfl,
        pathIntegral_def]
    rw [← hpi_eq]
    exact harc_bound β hβ hrect harc (harc0.trans hβ.source) (harcL.trans hβ.target) hdL
  have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ x y).ne hed
  rwa [ENNReal.toReal_ofReal hB] at htoR

lemma le_conformalDist_of_subsegment_integral {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] [Metric.IsGromovHyperbolic Y]
    (o : Y) (ω : Metric.GromovBoundary o) {ε R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    {x y : Y} (hRxy : R ≤ dist x y)
    {g : ℝ → ℝ} (hg_int : IntervalIntegrable g volume 0 R)
    (hB_le : B ≤ ∫ u in (0 : ℝ)..R, g u)
    (hg_lb : ∀ u ∈ Icc (0 : ℝ) R, ∀ z : Y, dist z x ≤ u → g u ≤ busemannDensity o ω ε z) :
    B ≤ conformalDist (busemannDensity o ω ε) x y := by
  refine le_conformalDist_of_arclength_bound hB fun β _ _ harc harc0 _ hdL ↦ ?_
  let Lβ := curveLength β 0 1
  let β_arc := arclengthParamOf β 0 1
  have hrL : R ≤ Lβ := hRxy.trans hdL
  have hcont1 : ContinuousOn (busemannDensity o ω ε ∘ β_arc) (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact (busemannDensity_continuous o ω ε).comp_continuousOn
      (harc.continuousOn.mono (Icc_subset_Icc le_rfl hrL))
  have hcont2 : ContinuousOn (busemannDensity o ω ε ∘ β_arc) (uIcc R Lβ) := by
    rw [uIcc_of_le hrL]
    exact (busemannDensity_continuous o ω ε).comp_continuousOn
      (harc.continuousOn.mono (Icc_subset_Icc hR le_rfl))
  have hadd : (∫ u in (0 : ℝ)..R, busemannDensity o ω ε (β_arc u)) +
      (∫ u in R..Lβ, busemannDensity o ω ε (β_arc u)) =
      ∫ u in (0 : ℝ)..Lβ, busemannDensity o ω ε (β_arc u) :=
    intervalIntegral.integral_add_adjacent_intervals
      hcont1.intervalIntegrable hcont2.intervalIntegrable
  have htail_nn : 0 ≤ ∫ u in R..Lβ, busemannDensity o ω ε (β_arc u) :=
    intervalIntegral.integral_nonneg hrL fun u _ ↦ (busemannDensity_pos o ω ε _).le
  have hmono := intervalIntegral.integral_mono_on hR hg_int hcont1.intervalIntegrable
    fun u hu ↦ by
      have huL : u ∈ Icc (0 : ℝ) Lβ := ⟨hu.1, hu.2.trans hrL⟩
      have hdist_u : dist (β_arc u) x ≤ u := by
        rw [← harc0]; have hlip := harc.dist_le huL (left_mem_Icc.mpr (hR.trans hrL))
        rwa [sub_zero, abs_of_nonneg hu.1] at hlip
      exact hg_lb u hu (β_arc u) hdist_u
  simp only [Function.comp_apply] at hmono
  rw [pathIntegral_eq_integral_of_isArclengthParam _ harc le_rfl harc.nonneg le_rfl]
  linarith

lemma conformalDist_le_of_density_le {X : Type*} [MetricSpace X] [TauCeti.IsLengthSpace X]
    {ρ₁ ρ₂ : X → ℝ} (hρ₁ : IsConformalWeight ρ₁) (hρ₂ : IsConformalWeight ρ₂)
    {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x : X, ρ₁ x ≤ C * ρ₂ x) (x y : X) :
    conformalDist ρ₁ x y ≤ C * conformalDist ρ₂ x y := by
  have hρ₁_w := isConformalWeight_iff.mp hρ₁
  have hρ₂_w := isConformalWeight_iff.mp hρ₂
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · rw [zero_mul, conformalDist_def]
    have hed0 : conformalEDist ρ₁ x y ≤ 0 := by
      obtain ⟨γ, hγ, hvar⟩ := TauCeti.IsLengthSpace.exists_eVariationOn_lt_ofReal
        (x := x) (y := y) (r := dist x y + 1) (by linarith [dist_nonneg (x := x) (y := y)])
      have hrect : IsRectifiableOn γ 0 1 := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar.le
      refine (conformalEDist_le_ofReal_pathIntegral ρ₁ hγ hrect).trans ?_
      have hpi0 : pathIntegral ρ₁ γ 0 1 ≤ 0 :=
        (pathIntegral_le_const_mul zero_le_one hγ.continuousOn hrect hρ₁_w.1.continuousOn
          fun z _ ↦ by simpa using hle z).trans_eq (zero_mul _)
      exact ENNReal.ofReal_zero ▸ ENNReal.ofReal_le_ofReal hpi0
    simpa using ENNReal.toReal_mono ENNReal.zero_ne_top hed0
  · rw [← div_le_iff₀' hC_pos, conformalDist_def ρ₂]
    have hle_ed : ENNReal.ofReal (conformalDist ρ₁ x y / C) ≤ conformalEDist ρ₂ x y := by
      refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hrect ↦ ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀' hC_pos]
      have hmono := pathIntegral_mono_on zero_le_one hγ.continuousOn hrect hρ₁_w.1.continuousOn
        (continuous_const.mul hρ₂_w.1).continuousOn fun z _ ↦ hle z
      have hmul : pathIntegral (fun z ↦ C * ρ₂ z) γ 0 1 = C * pathIntegral ρ₂ γ 0 1 := by
        simp only [pathIntegral_def, intervalIntegral.integral_const_mul]
      exact (conformalDist_le_pathIntegral (ρ := ρ₁) hγ hrect fun z _ ↦ (hρ₁_w.2.1 z).le).trans
        (hmul ▸ hmono)
    have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ₂ x y).ne hle_ed
    rwa [ENNReal.toReal_ofReal (div_nonneg (conformalDist_nonneg _ _ _) hC_pos.le)] at htoR

end Helpers

/-! ### Lemma 3.2: Discretization of Path Integrals under Rough Isometries -/

section Lemma32

/-- **Lemma 3.2**: discretization of the path integral
$\int_\gamma \rho_\epsilon^Y \, ds$ along an arclength-parametrized curve $\gamma : [0, L] \to Y$
($N \le L < N + 1$, $N \ge 1$, $q = L / N$) into sums of $\rho_\epsilon^X(\phi(a_i))$ at the
discretization nodes $a_i = \gamma(iq)$, both with $N$ terms ($0 \le i \le N - 1$) and with
$N - 1$ terms plus the endpoint value $\rho_\epsilon^X(\phi(\gamma(L)))$. -/
theorem pathIntegral_busemannDensity_roughIsometry_discretize {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic X] [Metric.IsGromovHyperbolic Y]
    {lam δ ε : ℝ} {φ : Y → X} (hφ : Metric.IsQuasiIsometry 1 lam φ)
    (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 ≤ ε)
    (o : Y) (ω : Metric.GromovBoundary o)
    {γ : ℝ → Y} {L : ℝ} (hγ : IsArclengthParam γ L) (hL1 : 1 ≤ L)
    {N : ℕ} (hN1 : 1 ≤ N) (hNL : (N : ℝ) ≤ L) (hLN : L < (N : ℝ) + 1) :
    let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω
    let q : ℝ := L / (N : ℝ)
    let C₀ : ℝ := Real.exp (10 * ε * δ + ε)
    let C₁ : ℝ := 2 * C₀ ^ 2 * Real.exp (5 * ε * lam)
    let C₂ : ℝ := C₁ * Real.exp (ε * (2 + lam))
    (C₁⁻¹ * ∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q))) ≤
        pathIntegral (busemannDensity o ω ε) γ 0 L ∧
      pathIntegral (busemannDensity o ω ε) γ 0 L ≤
        C₁ * ∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) ∧
    (C₂⁻¹ * ((∑ i ∈ Finset.range (N - 1), busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) +
          busemannDensity (φ o) ω' ε (φ (γ L))) ≤
        pathIntegral (busemannDensity o ω ε) γ 0 L ∧
      pathIntegral (busemannDensity o ω ε) γ 0 L ≤
        C₂ * ((∑ i ∈ Finset.range (N - 1), busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) +
          busemannDensity (φ o) ω' ε (φ (γ L)))) := by
  intro ω' q C₀ C₁ C₂
  have hrough := isRoughIsometry_of_isQuasiIsometry hφ
  have hlam : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp hrough).1
  have hC₀2 : 0 < C₀ ^ 2 := pow_pos (Real.exp_pos _) 2
  have hdisc := pathIntegral_harnack_discretize (isHarnackDensity_busemannDensity hδ o ω hε)
    (busemannDensity_continuous o ω ε) hγ hL1 hN1 hNL hLN
  have hpt_cmp : ∀ z : Y,
      Real.exp (-5 * ε * lam) * busemannDensity (φ o) ω' ε (φ z) ≤ busemannDensity o ω ε z ∧
        busemannDensity o ω ε z ≤ Real.exp (5 * ε * lam) * busemannDensity (φ o) ω' ε (φ z) := by
    intro z
    have hb := busemannDensity_ratio_of_abs_sub_le (C := 5 * lam) hε
      (abs_busemannFn_sub_map_le hφ o z ω)
    exact ⟨(by ring_nf : Real.exp (-5 * ε * lam) = Real.exp (-ε * (5 * lam))) ▸ hb.1,
      (by ring_nf : Real.exp (5 * ε * lam) = Real.exp (ε * (5 * lam))) ▸ hb.2⟩
  have hsum_lo : Real.exp (-5 * ε * lam) *
      ∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q))) ≤
      ∑ i ∈ Finset.range N, busemannDensity o ω ε (γ ((i : ℝ) * q)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hpt_cmp _).1
  have hsum_hi : (∑ i ∈ Finset.range N, busemannDensity o ω ε (γ ((i : ℝ) * q))) ≤
      Real.exp (5 * ε * lam) *
        ∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ (hpt_cmp _).2
  have hC₁_inv : C₁⁻¹ = (2 * C₀ ^ 2)⁻¹ * Real.exp (-5 * ε * lam) := by
    dsimp [C₁]; rw [mul_inv, show -5 * ε * lam = -(5 * ε * lam) by ring, Real.exp_neg, mul_comm]
  have hfirst_lo : C₁⁻¹ * ∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q))) ≤
      pathIntegral (busemannDensity o ω ε) γ 0 L := by
    rw [hC₁_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr (by positivity))).trans hdisc.1
  have hfirst_hi : pathIntegral (busemannDensity o ω ε) γ 0 L ≤
      C₁ * ∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q))) := by
    refine hdisc.2.trans ((mul_le_mul_of_nonneg_left hsum_hi (by positivity)).trans_eq ?_)
    dsimp [C₁]; ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN1)
  have hq_nn : 0 ≤ q := div_nonneg (by linarith) hN_pos.le
  have hq_le : q ≤ 2 := by
    rw [div_le_iff₀ hN_pos]; have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith
  have hlast_dist : dist (φ (γ (((N - 1 : ℕ) : ℝ) * q))) (φ (γ L)) ≤ 2 + lam := by
    have hN_sub : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN1
    have hmem1 : ((N - 1 : ℕ) : ℝ) * q ∈ Icc (0 : ℝ) L :=
      ⟨mul_nonneg (Nat.cast_nonneg _) hq_nn,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N 1)) hq_nn).trans_eq
          (mul_div_cancel₀ L hN_pos.ne')⟩
    have hdiff : L - ((N - 1 : ℕ) : ℝ) * q = q := by
      have hNq : (N : ℝ) * q = L := mul_div_cancel₀ L hN_pos.ne'; rw [← hNq, ← hN_sub]; ring
    have hdistY : dist (γ (((N - 1 : ℕ) : ℝ) * q)) (γ L) ≤ 2 := by
      have hlip := hγ.dist_le hmem1 (right_mem_Icc.mpr (by linarith))
      rw [abs_of_nonpos (sub_nonpos.mpr (by linarith)), neg_sub, hdiff] at hlip; linarith
    have hdistX := (Metric.isRoughIsometry_iff.mp hrough).2 (γ (((N - 1 : ℕ) : ℝ) * q)) (γ L)
    linarith [(abs_le.mp hdistX).2]
  have hlast_cmp :
      Real.exp (-ε * (2 + lam)) * busemannDensity (φ o) ω' ε (φ (γ L)) ≤
        busemannDensity (φ o) ω' ε (φ (γ (((N - 1 : ℕ) : ℝ) * q))) ∧
      busemannDensity (φ o) ω' ε (φ (γ (((N - 1 : ℕ) : ℝ) * q))) ≤
        Real.exp (ε * (2 + lam)) * busemannDensity (φ o) ω' ε (φ (γ L)) := by
    obtain ⟨hlo, hhi⟩ := busemannDensity_ratio_le_exp_dist (φ o) ω' hε
      (φ (γ (((N - 1 : ℕ) : ℝ) * q))) (φ (γ L))
    have hpos := (busemannDensity_pos (φ o) ω' ε (φ (γ L))).le
    exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hpos).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hpos)⟩
  have hsplit : (∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) =
      (∑ i ∈ Finset.range (N - 1), busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) +
        busemannDensity (φ o) ω' ε (φ (γ (((N - 1 : ℕ) : ℝ) * q))) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN1, Finset.sum_range_succ]
  have hexp_ge_one : 1 ≤ Real.exp (ε * (2 + lam)) := Real.one_le_exp (by positivity)
  have hexp_inv_le_one : Real.exp (-ε * (2 + lam)) ≤ 1 := by
    rw [show -ε * (2 + lam) = -(ε * (2 + lam)) by ring, Real.exp_neg]
    exact inv_le_one_of_one_le₀ hexp_ge_one
  have hS_lo : Real.exp (-ε * (2 + lam)) *
      ((∑ i ∈ Finset.range (N - 1), busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) +
        busemannDensity (φ o) ω' ε (φ (γ L))) ≤
      ∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q))) := by
    rw [hsplit, mul_add]
    exact add_le_add (mul_le_of_le_one_left
      (Finset.sum_nonneg fun i _ ↦ (busemannDensity_pos _ _ _ _).le) hexp_inv_le_one) hlast_cmp.1
  have hS_hi : (∑ i ∈ Finset.range N, busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) ≤
      Real.exp (ε * (2 + lam)) *
        ((∑ i ∈ Finset.range (N - 1), busemannDensity (φ o) ω' ε (φ (γ ((i : ℝ) * q)))) +
          busemannDensity (φ o) ω' ε (φ (γ L))) := by
    rw [hsplit, mul_add]
    exact add_le_add (le_mul_of_one_le_left
      (Finset.sum_nonneg fun i _ ↦ (busemannDensity_pos _ _ _ _).le) hexp_ge_one) hlast_cmp.2
  have hC₂_inv : C₂⁻¹ = C₁⁻¹ * Real.exp (-ε * (2 + lam)) := by
    dsimp [C₂]; rw [mul_inv, show -ε * (2 + lam) = -(ε * (2 + lam)) by ring, Real.exp_neg, mul_comm]
  refine ⟨⟨hfirst_lo, hfirst_hi⟩, ⟨?_, ?_⟩⟩
  · rw [hC₂_inv, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hS_lo (inv_nonneg.mpr (by positivity))).trans hfirst_lo
  · refine hfirst_hi.trans ((mul_le_mul_of_nonneg_left hS_hi (by positivity)).trans_eq ?_)
    dsimp [C₂]; ring

end Lemma32

/-! ### Lemma 3.3: Boundary Distance Estimates in $Y_\epsilon$ -/

section Lemma33

private lemma geodesicLine_busemann_ge_of_step {Y : Type*} [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic Y] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ)
    (o : Y) (ω : Metric.GromovBoundary o) {η : ℝ → Y} (hη : Metric.IsGeodesicLine η)
    (s₀ : ℝ) (hstep : 1 ≤ busemannFn o ω (η (s₀ + (6 * δ + 1))) - busemannFn o ω (η s₀)) :
    ∀ t : ℝ, 0 ≤ t →
      t - (16 * δ + 2) ≤ busemannFn o ω (η (s₀ + t)) - busemannFn o ω (η s₀) := by
  have hδ0 := hδ.nonneg
  let t₀ : ℝ := 6 * δ + 1
  intro t ht
  by_cases htt₀ : t ≤ t₀
  · have hlip := abs_le.mp (abs_busemannFn_sub_le_dist o ω (η (s₀ + t)) (η s₀))
    rw [hη (s₀ + t) s₀, show s₀ + t - s₀ = t by ring, abs_of_nonneg ht] at hlip
    linarith
  · push Not at htt₀
    obtain ⟨z, hz, hω⟩ := ω.exists_rep
    obtain ⟨N₁, hN₁⟩ := abs_busemannFn_sub_dist_sub_le hδ o (η (s₀ + t)) hz hω
    obtain ⟨N₂, hN₂⟩ := abs_busemannFn_sub_dist_sub_le hδ o (η (s₀ + t₀)) hz hω
    obtain ⟨N₃, hN₃⟩ := abs_busemannFn_sub_dist_sub_le hδ o (η s₀) hz hω
    let n := max N₁ (max N₂ N₃)
    have h1 := abs_le.mp (hN₁ n (le_max_left _ _))
    have h2 := abs_le.mp (hN₂ n ((le_max_left _ _).trans (le_max_right _ _)))
    have h3 := abs_le.mp (hN₃ n ((le_max_right _ _).trans (le_max_right _ _)))
    have hfp := hδ.four_point (η (s₀ - t)) (η (s₀ + t₀)) (η (s₀ + t)) (z n)
    rw [hη (s₀ - t) (s₀ + t), hη (s₀ - t) (s₀ + t₀), hη (s₀ + t₀) (s₀ + t)] at hfp
    have ha1 : |s₀ - t - (s₀ + t)| = 2 * t := by
      rw [show s₀ - t - (s₀ + t) = -(2 * t) by ring, abs_neg, abs_of_nonneg (by linarith)]
    have ha2 : |s₀ - t - (s₀ + t₀)| = t + t₀ := by
      rw [show s₀ - t - (s₀ + t₀) = -(t + t₀) by ring, abs_neg, abs_of_nonneg (by linarith)]
    have ha3 : |s₀ + t₀ - (s₀ + t)| = t - t₀ := by
      rw [show s₀ + t₀ - (s₀ + t) = -(t - t₀) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [ha1, ha2, ha3] at hfp
    have htri : dist (η (s₀ - t)) (z n) ≤ t + dist (η s₀) (z n) := by
      have htr := dist_triangle (η (s₀ - t)) (η s₀) (z n)
      rw [hη (s₀ - t) s₀, show s₀ - t - s₀ = -t by ring, abs_neg, abs_of_nonneg ht] at htr
      linarith
    have hmax : 2 * t + dist (η (s₀ + t₀)) (z n) ≤
        max ((t + t₀) + dist (η (s₀ + t)) (z n)) (dist (η (s₀ - t)) (z n) + (t - t₀)) + 2 * δ :=
      hfp
    dsimp [t₀] at h1 h2 h3 hstep hmax
    rcases le_max_iff.mp (by linarith :
        2 * t + dist (η (s₀ + (6 * δ + 1))) (z n) - 2 * δ ≤
          max ((t + (6 * δ + 1)) + dist (η (s₀ + t)) (z n))
            (dist (η (s₀ - t)) (z n) + (t - (6 * δ + 1)))) with hbr1 | hbr2
    · linarith
    · exfalso; linarith

private lemma four_point_geodesicLine_busemann_branch {Y : Type*} [PseudoMetricSpace Y]
    [Metric.IsGromovHyperbolic Y] {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ)
    (o : Y) (ω : Metric.GromovBoundary o) {η : ℝ → Y} (hη : Metric.IsGeodesicLine η)
    (s₀ : ℝ) :
    (∀ t : ℝ, 0 ≤ t → t - (16 * δ + 2) ≤ busemannFn o ω (η (s₀ + t)) - busemannFn o ω (η s₀)) ∨
    (∀ t : ℝ, 0 ≤ t → t - (16 * δ + 2) ≤ busemannFn o ω (η (s₀ - t)) - busemannFn o ω (η s₀)) := by
  have hδ0 := hδ.nonneg
  let t₀ : ℝ := 6 * δ + 1
  obtain ⟨z, hz, hω⟩ := ω.exists_rep
  obtain ⟨N₁, hN₁⟩ := abs_busemannFn_sub_dist_sub_le hδ o (η (s₀ + t₀)) hz hω
  obtain ⟨N₂, hN₂⟩ := abs_busemannFn_sub_dist_sub_le hδ o (η (s₀ - t₀)) hz hω
  obtain ⟨N₃, hN₃⟩ := abs_busemannFn_sub_dist_sub_le hδ o (η s₀) hz hω
  let n := max N₁ (max N₂ N₃)
  have h1 := abs_le.mp (hN₁ n (le_max_left _ _))
  have h2 := abs_le.mp (hN₂ n ((le_max_left _ _).trans (le_max_right _ _)))
  have h3 := abs_le.mp (hN₃ n ((le_max_right _ _).trans (le_max_right _ _)))
  have hfp := hδ.four_point (η (s₀ - t₀)) (η s₀) (η (s₀ + t₀)) (z n)
  rw [hη (s₀ - t₀) (s₀ + t₀), hη (s₀ - t₀) s₀, hη s₀ (s₀ + t₀)] at hfp
  have ha1 : |s₀ - t₀ - (s₀ + t₀)| = 2 * t₀ := by
    rw [show s₀ - t₀ - (s₀ + t₀) = -(2 * t₀) by ring, abs_neg, abs_of_nonneg (by linarith)]
  have ha2 : |s₀ - t₀ - s₀| = t₀ := by
    rw [show s₀ - t₀ - s₀ = -t₀ by ring, abs_neg, abs_of_nonneg (by linarith)]
  have ha3 : |s₀ - (s₀ + t₀)| = t₀ := by
    rw [show s₀ - (s₀ + t₀) = -t₀ by ring, abs_neg, abs_of_nonneg (by linarith)]
  rw [ha1, ha2, ha3] at hfp
  dsimp [t₀] at h1 h2 h3 hfp
  rcases le_max_iff.mp (by linarith :
      2 * (6 * δ + 1) + dist (η s₀) (z n) - 2 * δ ≤
        max ((6 * δ + 1) + dist (η (s₀ + (6 * δ + 1))) (z n))
          (dist (η (s₀ - (6 * δ + 1))) (z n) + (6 * δ + 1))) with hbr1 | hbr2
  · exact Or.inl (geodesicLine_busemann_ge_of_step hδ o ω hη s₀ (by linarith))
  · let η' : ℝ → Y := fun s ↦ η (2 * s₀ - s)
    have hη' : Metric.IsGeodesicLine η' := fun s t ↦ by
      dsimp [η']; rw [hη, ← abs_neg]; congr 1; ring
    have hstep' : 1 ≤ busemannFn o ω (η' (s₀ + (6 * δ + 1))) - busemannFn o ω (η' s₀) := by
      dsimp [η']
      rw [show 2 * s₀ - (s₀ + (6 * δ + 1)) = s₀ - (6 * δ + 1) by ring,
        show 2 * s₀ - s₀ = s₀ by ring]
      linarith
    refine Or.inr fun t ht ↦ ?_
    have hres := geodesicLine_busemann_ge_of_step hδ o ω hη' s₀ hstep' t ht
    dsimp [η'] at hres
    rwa [show 2 * s₀ - (s₀ + t) = s₀ - t by ring, show 2 * s₀ - s₀ = s₀ by ring] at hres

private lemma exists_boundary_point_of_ray_decay {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] [Metric.IsGromovHyperbolic Y]
    (o : Y) (ω : Metric.GromovBoundary o) {ε M₀ : ℝ} (hε : 0 < ε) (hM₀ : 0 ≤ M₀)
    {r : ℝ → Y} (hr : Metric.IsGeodesicRay r)
    (hdecay : ∀ t : ℝ, 0 ≤ t → busemannDensity o ω ε (r t) ≤ M₀ * Real.exp (-ε * t)) :
    ∃ zInf ∈ (Set.range (completionEmbed (ConformalDeformation (busemannDensity o ω ε))))ᶜ,
      dist (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
        (ConformalDeformation.ofX (r 0))) zInf ≤ M₀ / ε := by
  have hr_cont : ContinuousOn r (Ici 0) :=
    Metric.continuousOn_iff.mpr fun x hx δ hδ ↦ ⟨δ, hδ, fun y hy hxy ↦ by
      rw [dist_comm, hr x hx y hy]; simpa [Real.dist_eq, abs_sub_comm] using hxy⟩
  have hseg_bound : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      conformalDist (busemannDensity o ω ε) (r s) (r t) ≤ (M₀ / ε) * Real.exp (-ε * s) := by
    intro s t hs hst
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · rw [conformalDist_def, conformalEDist_self, ENNReal.toReal_zero]
      exact mul_nonneg (div_nonneg hM₀ hε.le) (Real.exp_pos _).le
    · let σ : ℝ → Y := fun u ↦ r (s + u * (t - s))
      have hσ_geo : TauCeti.IsGeodesicSegment σ (r s) (r t) := hr.isGeodesicSegment hs hst
      have hσ_rect : IsRectifiableOn σ 0 1 := by
        rw [isRectifiableOn_iff, hσ_geo.eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
      have hts_pos : 0 < t - s := sub_pos.mpr hst_lt
      let φ : ℝ → ℝ := fun u ↦ (u - s) / (t - s)
      have hφ_cont : ContinuousOn φ (Icc s t) :=
        ((continuous_id.sub continuous_const).div_const _).continuousOn
      have hφ_mono : MonotoneOn φ (Icc s t) := fun a _ b _ hab ↦
        div_le_div_of_nonneg_right (sub_le_sub_right hab s) hts_pos.le
      have him : φ '' Icc s t = Icc 0 1 := by
        refine Subset.antisymm (fun _ ⟨u, hu, h⟩ ↦ h ▸
          ⟨div_nonneg (sub_nonneg.mpr hu.1) hts_pos.le,
            (div_le_one hts_pos).mpr (sub_le_sub_right hu.2 s)⟩) ?_
        have hiv := intermediate_value_Icc hst hφ_cont
        have hφs : φ s = 0 := by simp [φ]
        have hφt : φ t = 1 := div_self hts_pos.ne'
        rwa [hφs, hφt] at hiv
      have hcomp_eq : EqOn (σ ∘ φ) r (Icc s t) := fun u _ ↦ by
        dsimp [σ, φ]; rw [div_mul_cancel₀ _ hts_pos.ne', add_sub_cancel]
      have hpi_eq := pathIntegral_comp_monotoneOn (busemannDensity o ω ε) σ hst
        hφ_mono hφ_cont him hσ_geo.continuousOn hσ_rect
      have hcont_r : ContinuousOn (busemannDensity o ω ε ∘ r) (uIcc s t) := by
        rw [uIcc_of_le hst]
        exact (busemannDensity_continuous o ω ε).comp_continuousOn
          (hr_cont.mono fun _ h ↦ hs.trans h.1)
      have hint_exp : IntervalIntegrable (fun u : ℝ ↦ M₀ * Real.exp (-ε * u)) volume s t :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          M₀).intervalIntegrable s t
      have hmono := intervalIntegral.integral_mono_on hst hcont_r.intervalIntegrable
        hint_exp fun u hu ↦ hdecay u (hs.trans hu.1)
      rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hε.ne'] at hmono
      have hdiv_le : (Real.exp (-ε * s) - Real.exp (-ε * t)) / ε ≤ Real.exp (-ε * s) / ε :=
        div_le_div_of_nonneg_right (by linarith [(Real.exp_pos (-ε * t)).le]) hε.le
      have hd_st : dist (r s) (r t) = t - s := by
        rw [hr s hs t (hs.trans hst), abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
      have hσ_arc : IsArclengthParam (fun u ↦ σ (u / (t - s))) (t - s) := by
        have h := IsArclengthParam.isGeodesicSegment_arclength hσ_geo
        rwa [hd_st] at h
      let ψ : ℝ → ℝ := fun u ↦ u / (t - s)
      have hψ_cont : ContinuousOn ψ (Icc 0 (t - s)) :=
        (continuous_id.div_const _).continuousOn
      have hψ_mono : MonotoneOn ψ (Icc 0 (t - s)) := fun a _ b _ hab ↦
        div_le_div_of_nonneg_right hab hts_pos.le
      have him_ψ : ψ '' Icc 0 (t - s) = Icc 0 1 := by
        refine Subset.antisymm (fun _ ⟨u, hu, h⟩ ↦ h ▸
          ⟨div_nonneg hu.1 hts_pos.le, (div_le_one hts_pos).mpr hu.2⟩) ?_
        have hiv := intermediate_value_Icc (sub_nonneg.mpr hst) hψ_cont
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        have hψ1 : ψ (t - s) = 1 := div_self hts_pos.ne'
        rwa [hψ0, hψ1] at hiv
      have hpi_r : pathIntegral (busemannDensity o ω ε) σ 0 1 =
          ∫ u in s..t, busemannDensity o ω ε (r u) := by
        rw [← pathIntegral_comp_monotoneOn _ σ (sub_nonneg.mpr hst) hψ_mono hψ_cont him_ψ
              hσ_geo.continuousOn hσ_rect]
        change pathIntegral (busemannDensity o ω ε) (fun u ↦ σ (u / (t - s))) 0 (t - s) = _
        rw [pathIntegral_eq_integral_of_isArclengthParam _ hσ_arc le_rfl
              (sub_nonneg.mpr hst) le_rfl]
        have hcongr : EqOn (fun u ↦ busemannDensity o ω ε (σ (u / (t - s))))
            (fun u ↦ busemannDensity o ω ε (r (s + u))) (uIcc 0 (t - s)) := by
          intro u _
          dsimp [σ]
          rw [div_mul_cancel₀ _ hts_pos.ne']
        rw [intervalIntegral.integral_congr hcongr,
          intervalIntegral.integral_comp_add_left (fun u ↦ busemannDensity o ω ε (r u)) s,
          add_zero, add_sub_cancel]
      have hint_le : pathIntegral (busemannDensity o ω ε) σ 0 1 ≤ (M₀ / ε) * Real.exp (-ε * s) := by
        rw [hpi_r]
        calc (∫ u in s..t, busemannDensity o ω ε (r u))
            ≤ M₀ * ((Real.exp (-ε * s) - Real.exp (-ε * t)) / ε) := hmono
          _ ≤ M₀ * (Real.exp (-ε * s) / ε) := mul_le_mul_of_nonneg_left hdiv_le hM₀
          _ = (M₀ / ε) * Real.exp (-ε * s) := by ring
      exact (conformalDist_le_pathIntegral hσ_geo.isCurveJoining hσ_rect
        fun z _ ↦ (busemannDensity_pos o ω ε z).le).trans hint_le
  let seq : ℕ → UniformSpace.Completion (ConformalDeformation (busemannDensity o ω ε)) :=
    fun n ↦ completionEmbed (ConformalDeformation (busemannDensity o ω ε))
      (ConformalDeformation.ofX (r (n : ℝ)))
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log ((M₀ + 1) / (ε * η)) / ε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    dsimp [seq]
    rw [completionEmbed_dist, ConformalDeformation.dist_busemann_eq,
      ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX]
    have hsb := hseg_bound (m : ℝ) (n : ℝ) (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn)
    have hlog : Real.log ((M₀ + 1) / (ε * η)) < ε * (m : ℝ) := by
      have h1 := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hm))
      linarith [mul_comm (m : ℝ) ε]
    have hexp_lt : Real.exp (-ε * (m : ℝ)) < (ε * η) / (M₀ + 1) := by
      rw [show -ε * (m : ℝ) = -(ε * (m : ℝ)) by ring, Real.exp_neg]
      have hpos1 : 0 < (M₀ + 1) / (ε * η) := div_pos (by linarith) (mul_pos hε hη)
      have hexp1 : (M₀ + 1) / (ε * η) < Real.exp (ε * (m : ℝ)) := by
        simpa [Real.exp_log hpos1] using Real.exp_lt_exp.mpr hlog
      calc (Real.exp (ε * (m : ℝ)))⁻¹ < ((M₀ + 1) / (ε * η))⁻¹ := inv_strictAnti₀ hpos1 hexp1
        _ = (ε * η) / (M₀ + 1) := inv_div _ _
    have hmul_lt : (M₀ / ε) * Real.exp (-ε * (m : ℝ)) < η := by
      have h1 : (M₀ / ε) * Real.exp (-ε * (m : ℝ)) ≤ ((M₀ + 1) / ε) * Real.exp (-ε * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hε.le)
          (Real.exp_pos _).le
      have h2 : ((M₀ + 1) / ε) * ((ε * η) / (M₀ + 1)) = η := by
        have hM1 : M₀ + 1 ≠ 0 := by linarith
        have hε0 : ε ≠ 0 := hε.ne'
        field_simp
      exact lt_of_le_of_lt h1
        ((mul_lt_mul_of_pos_left hexp_lt (div_pos (by linarith) hε)).trans_eq h2)
    linarith
  obtain ⟨zInf, hz_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨zInf, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hp_eq : p = ConformalDeformation.ofX (ConformalDeformation.toX p) := rfl
    rw [hp_eq] at hp
    have htend_X : Tendsto (fun n : ℕ ↦ ConformalDeformation.ofX
        (ρ := busemannDensity o ω ε) (r (n : ℝ)))
        atTop (𝓝 (ConformalDeformation.ofX (ConformalDeformation.toX p))) := by
      rw [tendsto_iff_dist_tendsto_zero] at hz_tend ⊢
      dsimp [seq] at hz_tend
      simpa only [← hp, completionEmbed_dist] using hz_tend
    have htend_Y : Tendsto (fun n : ℕ ↦ r (n : ℝ)) atTop (𝓝 (ConformalDeformation.toX p)) := by
      have hc := (ConformalDeformation.homeomorphOfIsLengthSpace
        (isConformalWeight_busemannDensity o ω ε)).symm.continuous.tendsto p
      exact hc.comp htend_X
    have hdist_tend : Tendsto (fun n : ℕ ↦ dist (r 0) (r (n : ℝ))) atTop
        (𝓝 (dist (r 0) (ConformalDeformation.toX p))) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp htend_Y
    have hdist_eq : (fun n : ℕ ↦ dist (r 0) (r (n : ℝ))) = fun n : ℕ ↦ (n : ℝ) := by
      ext n; rw [hr 0 le_rfl (n : ℝ) (Nat.cast_nonneg n), zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)]
    rw [hdist_eq] at hdist_tend
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ hdist_tend
  · have hdist_tend : Tendsto (fun n : ℕ ↦
        dist (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
          (ConformalDeformation.ofX (r 0))) (seq n))
        atTop (𝓝 (dist (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
          (ConformalDeformation.ofX (r 0))) zInf)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hz_tend
    refine le_of_tendsto hdist_tend (Eventually.of_forall fun n ↦ ?_)
    dsimp [seq]
    rw [completionEmbed_dist, ConformalDeformation.dist_busemann_eq,
      ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX]
    refine (hseg_bound 0 (n : ℝ) le_rfl (Nat.cast_nonneg n)).trans ?_
    simp

private lemma exists_gromovProduct_bound_of_ne {Y : Type*} [PseudoMetricSpace Y]
    {δ : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ)
    (o : Y) {u v : ℕ → Y} (hu : Metric.IsGromovSeq o u) (hv : Metric.IsGromovSeq o v)
    (hne : ¬ Metric.GromovSeqEquiv o v u) :
    ∃ M₁ : ℝ, ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ n ≥ N₀, Metric.gromovProduct o (v m) (u n) ≤ M₁ := by
  have hδ0 := hδ.nonneg
  rw [Metric.gromovSeqEquiv_iff] at hne
  push Not at hne
  obtain ⟨M₀, hM₀⟩ := hne
  obtain ⟨Nv, hNv⟩ := hv (M₀ + 2 * δ + 1)
  obtain ⟨Nu, hNu⟩ := hu (M₀ + 2 * δ + 1)
  refine ⟨M₀ + 2 * δ, max Nv Nu, fun m hm n hn ↦ ?_⟩
  obtain ⟨m', hm', n', hn', hlt⟩ := hM₀ (max Nv Nu)
  have h1 := hδ.le_gromovProduct_add o (v m') (v m) (u n')
  have h2 := hδ.le_gromovProduct_add o (v m) (u n) (u n')
  have hvm : M₀ + 2 * δ + 1 ≤ Metric.gromovProduct o (v m') (v m) :=
    hNv m' ((le_max_left _ _).trans hm') m ((le_max_left _ _).trans hm)
  have hun : M₀ + 2 * δ + 1 ≤ Metric.gromovProduct o (u n) (u n') :=
    hNu n ((le_max_right _ _).trans hn) n' ((le_max_right _ _).trans hn')
  have hmid : Metric.gromovProduct o (v m) (u n') ≤ M₀ + δ := by
    rcases le_total (Metric.gromovProduct o (v m') (v m))
        (Metric.gromovProduct o (v m) (u n')) with hm1 | hm1
    · rw [min_eq_left hm1] at h1; linarith
    · rw [min_eq_right hm1] at h1; linarith
  rcases le_total (Metric.gromovProduct o (v m) (u n))
      (Metric.gromovProduct o (u n) (u n')) with hm2 | hm2
  · rw [min_eq_left hm2] at h2; linarith
  · rw [min_eq_right hm2] at h2; linarith

private lemma geodesicSegment_arclength_dist_eq {Y : Type*} [MetricSpace Y]
    {x y : Y} {γ : ℝ → Y} (hγ : TauCeti.IsGeodesicSegment γ x y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (dist x y)) :
    dist (γ (s / dist x y)) x = s ∧ dist (γ (s / dist x y)) y = dist x y - s := by
  have hL_nn : 0 ≤ dist x y := dist_nonneg
  let η : ℝ → Y := fun u ↦ γ (u / dist x y)
  have hη : IsArclengthParam η (dist x y) := IsArclengthParam.isGeodesicSegment_arclength hγ
  have hη0 : η 0 = x := by simp [η, hγ.source]
  have hηL : η (dist x y) = y := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · dsimp [η]; rw [← hL0, div_zero, hγ.source]; exact eq_of_dist_eq_zero hL0.symm
    · dsimp [η]; rw [div_self hL_pos.ne', hγ.target]
  have h1 : dist (η s) x = s := by
    have hlip : dist (η s) x ≤ s := by
      have h := hη.dist_le hs (left_mem_Icc.mpr hL_nn)
      rwa [hη0, sub_zero, abs_of_nonneg hs.1] at h
    have hge : s ≤ dist (η s) x := by
      have htr := dist_triangle (η 0) (η s) (η (dist x y))
      have hlip2 := hη.dist_le hs (right_mem_Icc.mpr hL_nn)
      rw [hηL, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at hlip2
      rw [hη0, hηL, dist_comm x (η s)] at htr
      linarith
    exact le_antisymm hlip hge
  refine ⟨h1, ?_⟩
  have hlip : dist (η s) y ≤ dist x y - s := by
    have h := hη.dist_le hs (right_mem_Icc.mpr hL_nn)
    rwa [hηL, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at h
  have hge : dist x y - s ≤ dist (η s) y := by
    have htr := dist_triangle (η 0) (η s) (η (dist x y))
    rw [hη0, hηL, dist_comm x (η s), h1] at htr
    linarith
  exact le_antisymm hlip hge

private lemma conformalDist_le_of_gromovProduct_ge {Y : Type*} [MetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ ε M : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 < ε) (hM : 0 ≤ M)
    (o : Y) (ω : Metric.GromovBoundary o) {u : ℕ → Y} (hu : Metric.IsGromovSeq o u)
    (hω : Metric.GromovBoundary.mk u hu = ω)
    {x y : Y} (hbu : ∀ j : ℕ, Metric.gromovProduct o x (u j) ≤ M)
    (hgp : 2 * (M + 2 * δ + 1) ≤ Metric.gromovProduct o x y) :
    conformalDist (busemannDensity o ω ε) x y ≤
      2 * (Real.exp (ε * (2 * M + 4 * δ)) / ε) *
        Real.exp (-ε * Metric.gromovProduct o x y) := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  let L := dist x y
  have hL_nn : 0 ≤ L := dist_nonneg
  let η : ℝ → Y := fun s ↦ γ (s / L)
  have hη : IsArclengthParam η L := IsArclengthParam.isGeodesicSegment_arclength hγ
  have hη0 : η 0 = x := by simp [η, hγ.source]
  have hηL : η L = y := by
    rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
    · dsimp [η]; rw [← hL0, div_zero, hγ.source]; exact eq_of_dist_eq_zero hL0.symm
    · dsimp [η]; rw [div_self hL_pos.ne', hγ.target]
  let t := Metric.gromovProduct o x y
  have hpt_buse : ∀ s ∈ Icc (0 : ℝ) L,
      dist o (η s) - (2 * M + 4 * δ) ≤ busemannFn o ω (η s) := by
    have hδ0 := hδ.nonneg
    intro s hs
    obtain ⟨hd1, hd2⟩ := geodesicSegment_arclength_dist_eq hγ hs
    have hgp_xk : t ≤ Metric.gromovProduct o (η s) x := by
      have htr := dist_triangle o (η s) y
      dsimp [t]
      rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, hd1]
      linarith
    obtain ⟨N_b, hN_b⟩ := abs_busemannFn_sub_dist_sub_le hδ o (η s) hu hω
    have hjb := abs_le.mp (hN_b N_b le_rfl)
    have hhyp := hδ.le_gromovProduct_add o x (η s) (u N_b)
    have hgp_u : Metric.gromovProduct o (η s) (u N_b) ≤ M + δ := by
      have hsym : Metric.gromovProduct o x (η s) = Metric.gromovProduct o (η s) x := by
        rw [Metric.gromovProduct_eq, Metric.gromovProduct_eq, dist_comm x (η s)]; ring
      rcases le_total (Metric.gromovProduct o x (η s))
          (Metric.gromovProduct o (η s) (u N_b)) with hm | hm
      · rw [min_eq_left hm, hsym] at hhyp; linarith [hbu N_b]
      · rw [min_eq_right hm] at hhyp; linarith [hbu N_b]
    rw [Metric.gromovProduct_eq] at hgp_u
    linarith [hjb.1]
  let s_star : ℝ := min L (dist o x - t)
  have hs_star : s_star ∈ Icc (0 : ℝ) L :=
    ⟨le_min hL_nn (sub_nonneg.mpr (Metric.gromovProduct_le_dist_left o x y)), min_le_left _ _⟩
  have hint1 : pathIntegral (busemannDensity o ω ε) η 0 s_star ≤
      (Real.exp (ε * (2 * M + 4 * δ)) / ε) * Real.exp (-ε * t) := by
    rw [pathIntegral_eq_integral_of_isArclengthParam _ hη le_rfl hs_star.1 hs_star.2]
    have hcont1 : ContinuousOn (busemannDensity o ω ε ∘ η) (uIcc 0 s_star) := by
      rw [uIcc_of_le hs_star.1]
      exact (busemannDensity_continuous o ω ε).comp_continuousOn
        (hη.continuousOn.mono (Icc_subset_Icc le_rfl hs_star.2))
    have hint_exp : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (ε * (2 * M + 4 * δ)) * Real.exp (-ε * (dist o x - s)))
        volume 0 s_star :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).const_mul (Real.exp (ε * (2 * M + 4 * δ)))).intervalIntegrable 0 s_star
    have hmono := intervalIntegral.integral_mono_on hs_star.1 hcont1.intervalIntegrable
      hint_exp fun s hs ↦ by
        have htr := dist_triangle o (η s) x
        have hd := (geodesicSegment_arclength_dist_eq hγ ⟨hs.1, hs.2.trans hs_star.2⟩).1
        have hb := hpt_buse s ⟨hs.1, hs.2.trans hs_star.2⟩
        simp only [Function.comp_apply]
        calc Real.exp (-ε * busemannFn o ω (η s))
            ≤ Real.exp (-ε * (dist o x - s - (2 * M + 4 * δ))) := Real.exp_le_exp.mpr (by nlinarith)
          _ = Real.exp (ε * (2 * M + 4 * δ)) * Real.exp (-ε * (dist o x - s)) := by
              rw [← Real.exp_add]; ring_nf
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s ↦ Real.exp (-ε * s)) (dist o x),
      integral_exp_neg_mul hε.ne'] at hmono
    have hsub_ge : t ≤ dist o x - s_star := by
      have := min_le_right L (dist o x - t); dsimp [s_star]; linarith
    have hexp_le := Real.exp_le_exp.mpr (show -ε * (dist o x - s_star) ≤ -ε * t by nlinarith)
    have hdiv_le : (Real.exp (-ε * (dist o x - s_star)) - Real.exp (-ε * (dist o x - 0))) / ε ≤
        Real.exp (-ε * t) / ε :=
      div_le_div_of_nonneg_right (by linarith [(Real.exp_pos (-ε * (dist o x - 0))).le]) hε.le
    calc (∫ s in 0..s_star, busemannDensity o ω ε (η s))
        ≤ Real.exp (ε * (2 * M + 4 * δ)) *
            ((Real.exp (-ε * (dist o x - s_star)) - Real.exp (-ε * (dist o x - 0))) / ε) := hmono
      _ ≤ Real.exp (ε * (2 * M + 4 * δ)) * (Real.exp (-ε * t) / ε) :=
          mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
      _ = (Real.exp (ε * (2 * M + 4 * δ)) / ε) * Real.exp (-ε * t) := by ring
  have hint2 : pathIntegral (busemannDensity o ω ε) η s_star L ≤
      (Real.exp (ε * (2 * M + 4 * δ)) / ε) * Real.exp (-ε * t) := by
    rw [pathIntegral_eq_integral_of_isArclengthParam _ hη hs_star.1 hs_star.2 le_rfl]
    have hcont2 : ContinuousOn (busemannDensity o ω ε ∘ η) (uIcc s_star L) := by
      rw [uIcc_of_le hs_star.2]
      exact (busemannDensity_continuous o ω ε).comp_continuousOn
        (hη.continuousOn.mono (Icc_subset_Icc hs_star.1 le_rfl))
    have hint_exp2 : IntervalIntegrable
        (fun s : ℝ ↦ Real.exp (ε * (2 * M + 4 * δ)) * Real.exp (-ε * ((dist o y - L) + s)))
        volume s_star L :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.add
        continuous_id))).const_mul (Real.exp (ε * (2 * M + 4 * δ)))).intervalIntegrable s_star L
    have hmono := intervalIntegral.integral_mono_on hs_star.2 hcont2.intervalIntegrable
      hint_exp2 fun s hs ↦ by
        have htr := dist_triangle o (η s) y
        have hd := (geodesicSegment_arclength_dist_eq hγ ⟨hs_star.1.trans hs.1, hs.2⟩).2
        have hb := hpt_buse s ⟨hs_star.1.trans hs.1, hs.2⟩
        simp only [Function.comp_apply]
        calc Real.exp (-ε * busemannFn o ω (η s))
            ≤ Real.exp (-ε * ((dist o y - L) + s - (2 * M + 4 * δ))) :=
              Real.exp_le_exp.mpr (by nlinarith)
          _ = Real.exp (ε * (2 * M + 4 * δ)) * Real.exp (-ε * ((dist o y - L) + s)) := by
              rw [← Real.exp_add]; ring_nf
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_left (fun s ↦ Real.exp (-ε * s)) (dist o y - L),
      integral_exp_neg_mul hε.ne'] at hmono
    have hsub_ge2 : t ≤ (dist o y - L) + s_star := by
      have hgp_def : dist o x + dist o y - L = 2 * t := by
        dsimp [t, L]; rw [Metric.gromovProduct_eq]; ring
      dsimp [s_star]
      rcases min_cases L (dist o x - t) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; linarith [Metric.gromovProduct_le_dist_right o x y]
      · rw [heq]; linarith
    have hexp_le := Real.exp_le_exp.mpr (show -ε * ((dist o y - L) + s_star) ≤ -ε * t by nlinarith)
    have hdiv_le2 : (Real.exp (-ε * ((dist o y - L) + s_star)) -
        Real.exp (-ε * ((dist o y - L) + L))) / ε ≤ Real.exp (-ε * t) / ε :=
      div_le_div_of_nonneg_right (by linarith [(Real.exp_pos (-ε * ((dist o y - L) + L))).le]) hε.le
    calc (∫ s in s_star..L, busemannDensity o ω ε (η s))
        ≤ Real.exp (ε * (2 * M + 4 * δ)) *
            ((Real.exp (-ε * ((dist o y - L) + s_star)) -
              Real.exp (-ε * ((dist o y - L) + L))) / ε) := hmono
      _ ≤ Real.exp (ε * (2 * M + 4 * δ)) * (Real.exp (-ε * t) / ε) :=
          mul_le_mul_of_nonneg_left hdiv_le2 (Real.exp_pos _).le
      _ = (Real.exp (ε * (2 * M + 4 * δ)) / ε) * Real.exp (-ε * t) := by ring
  have hadd := pathIntegral_add (busemannDensity o ω ε) hs_star.1 hs_star.2 hη.continuousOn
    (hη.isRectifiableOn (left_mem_Icc.mpr hL_nn) (right_mem_Icc.mpr hL_nn) hL_nn)
    (busemannDensity_continuous o ω ε).continuousOn
  calc conformalDist (busemannDensity o ω ε) x y ≤ pathIntegral (busemannDensity o ω ε) η 0 L :=
        conformalDist_le_pathIntegral_of_isArclengthParam
          (fun z ↦ (busemannDensity_pos o ω ε z).le) hη hη0 hηL
    _ = pathIntegral (busemannDensity o ω ε) η 0 s_star +
          pathIntegral (busemannDensity o ω ε) η s_star L := hadd.symm
    _ ≤ 2 * (Real.exp (ε * (2 * M + 4 * δ)) / ε) * Real.exp (-ε * t) := by linarith

private lemma exists_subseq_gromovProduct_ge {Y : Type*} [PseudoMetricSpace Y]
    {o : Y} {v : ℕ → Y} (hv : Metric.IsGromovSeq o v) (N₀ : ℕ) (thr : ℕ → ℝ) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ k : ℕ, N₀ ≤ idx k) ∧
      ∀ k : ℕ, thr k ≤ Metric.gromovProduct o (v (idx k)) (v (idx (k + 1))) := by
  classical
  let rawN : ℕ → ℕ := fun k ↦ Classical.choose (hv (thr k))
  have hrawN : ∀ k : ℕ, ∀ m ≥ rawN k, ∀ n ≥ rawN k,
      thr k ≤ Metric.gromovProduct o (v m) (v n) := fun k ↦ Classical.choose_spec (hv (thr k))
  let f : ℕ → ℕ := Nat.rec (max N₀ (rawN 0)) fun k prev ↦ max (prev + 1) (rawN (k + 1))
  have hf_strict : StrictMono f := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (le_max_left _ _)
  have hf_raw : ∀ k : ℕ, rawN k ≤ f k := fun k ↦ by cases k <;> exact le_max_right _ _
  exact ⟨f, hf_strict, fun k ↦ (le_max_left N₀ (rawN 0)).trans (hf_strict.monotone (Nat.zero_le k)),
    fun k ↦ hrawN k (f k) (hf_raw k) (f (k + 1))
      ((hf_raw k).trans (hf_strict.monotone (Nat.le_succ k)))⟩

private lemma not_tendsto_conformalDist_zero_of_tendsto_dist {Y : Type*} [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ ε : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 < ε)
    (o : Y) (ω : Metric.GromovBoundary o) (y_lim : Y) {w : ℕ → Y}
    (hw_far : Tendsto (fun k : ℕ ↦ dist o (w k)) atTop atTop) :
    ¬ Tendsto (fun k : ℕ ↦ conformalDist (busemannDensity o ω ε) (w k) y_lim) atTop (𝓝 0) := by
  intro hdist_zero
  rw [Filter.tendsto_atTop] at hw_far
  obtain ⟨K_far, hK_far⟩ := eventually_atTop.mp (hw_far (dist o y_lim + 1))
  let c₀ : ℝ := Real.exp (-10 * ε * δ - ε) * busemannDensity o ω ε y_lim
  have hc₀_pos : 0 < c₀ := mul_pos (Real.exp_pos _) (busemannDensity_pos o ω ε y_lim)
  obtain ⟨K_close, hK_close⟩ := Metric.tendsto_atTop.mp hdist_zero c₀ hc₀_pos
  let k := max K_far K_close
  have hfar1 : 1 ≤ dist y_lim (w k) := by
    have htr := dist_triangle o y_lim (w k)
    linarith [hK_far k (le_max_left _ _)]
  have hlb : c₀ ≤ conformalDist (busemannDensity o ω ε) (w k) y_lim := by
    rw [conformalDist_def, conformalEDist_comm, ← conformalDist_def]
    refine le_conformalDist_of_subsegment_integral o ω zero_le_one hc₀_pos.le hfar1
      (intervalIntegrable_const (μ := volume) (c := c₀))
      (by simp) fun u hu z hzu ↦ ?_
    obtain ⟨hlo, _⟩ := busemannDensity_ratio_bounds hδ o ω hε.le z y_lim
    have hexp : Real.exp (-10 * ε * δ - ε) ≤ Real.exp (-10 * ε * δ - ε * dist z y_lim) :=
      Real.exp_le_exp.mpr (by nlinarith [hu.2])
    exact (mul_le_mul_of_nonneg_right hexp (busemannDensity_pos o ω ε y_lim).le).trans hlo
  have hlt : conformalDist (busemannDensity o ω ε) (w k) y_lim < c₀ := by
    simpa [Real.dist_eq, abs_of_nonneg (conformalDist_nonneg _ _ _)] using
      hK_close k (le_max_right _ _)
  linarith

/-- **Lemma 3.3 (non-completeness)**: whenever $Y$ is a proper
geodesic Gromov hyperbolic space and there exists a boundary point $\zeta \in \partial_\infty Y$
with $\zeta \neq \omega$, the conformal deformation $Y_\epsilon$ is non-complete for every
$\epsilon > 0$. -/
theorem not_completeSpace_conformalDeformation_of_ne_boundary {Y : Type*} [MetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ ε : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 < ε)
    (o : Y) {ω ζ : Metric.GromovBoundary o} (hζω : ζ ≠ ω) :
    ¬ CompleteSpace (ConformalDeformation (busemannDensity o ω ε)) := by
  obtain ⟨u, hu, hω⟩ := ω.exists_rep
  obtain ⟨v, hv, hζ⟩ := ζ.exists_rep
  have hnot_eq : ¬ Metric.GromovSeqEquiv o v u := fun heq ↦
    hζω ((Metric.GromovBoundary.mk_eq_mk_iff hv hu).mpr heq |>.symm.trans hζ |>.symm.trans hω)
  obtain ⟨M₁, N₀, hN₀⟩ := exists_gromovProduct_bound_of_ne hδ o hu hv hnot_eq
  let M : ℝ := max M₁ (∑ i ∈ Finset.range N₀, dist o (u i))
  have hM_nn : 0 ≤ M := (Finset.sum_nonneg fun i _ ↦ dist_nonneg).trans (le_max_right M₁ _)
  let thr : ℕ → ℝ := fun k ↦ 2 * ((k : ℝ) + M + 2 * δ + 1)
  obtain ⟨idx, hidx_strict, hidx_ge_N₀, hidx_thr⟩ := exists_subseq_gromovProduct_ge hv N₀ thr
  let C_step : ℝ := 2 * (Real.exp (ε * (2 * M + 4 * δ)) / ε)
  have hstep_dist : ∀ k : ℕ,
      conformalDist (busemannDensity o ω ε) (v (idx k)) (v (idx (k + 1))) ≤
        C_step * Real.exp (-ε * (k : ℝ)) := by
    intro k
    have hbu : ∀ j : ℕ, Metric.gromovProduct o (v (idx k)) (u j) ≤ M := by
      intro j
      by_cases hj : N₀ ≤ j
      · exact (hN₀ (idx k) (hidx_ge_N₀ k) j hj).trans (le_max_left _ _)
      · have hj_mem : j ∈ Finset.range N₀ := Finset.mem_range.mpr (Nat.lt_of_not_ge hj)
        exact (Metric.gromovProduct_le_dist_right o (v (idx k)) (u j)).trans
          ((Finset.single_le_sum (fun i _ ↦ dist_nonneg) hj_mem).trans (le_max_right _ _))
    have hgp := hidx_thr k
    have hgp2 : 2 * (M + 2 * δ + 1) ≤
        Metric.gromovProduct o (v (idx k)) (v (idx (k + 1))) := by
      dsimp [thr] at hgp; linarith
    refine (conformalDist_le_of_gromovProduct_ge hδ hε hM_nn o ω hu hω hbu hgp2).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    dsimp [thr] at hgp
    have hle_gp : (k : ℝ) ≤ Metric.gromovProduct o (v (idx k)) (v (idx (k + 1))) := by
      linarith [hδ.nonneg]
    nlinarith
  let seq : ℕ → ConformalDeformation (busemannDensity o ω ε) :=
    fun k ↦ ConformalDeformation.ofX (v (idx k))
  have hpow_eq : ∀ k : ℕ,
      C_step * Real.exp (-ε * (k : ℝ)) = C_step * (Real.exp (-ε)) ^ k := fun k ↦ by
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hsumm : Summable (fun k : ℕ ↦ C_step * Real.exp (-ε * (k : ℝ))) := by
    simp_rw [hpow_eq]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left C_step
  have hseq_dist : ∀ k : ℕ,
      dist (seq k) (seq (k + 1)) ≤ C_step * Real.exp (-ε * (k : ℝ)) := fun k ↦ by
    change dist (ConformalDeformation.ofX (ρ := busemannDensity o ω ε) (v (idx k)))
      (ConformalDeformation.ofX (ρ := busemannDensity o ω ε) (v (idx (k + 1)))) ≤ _
    rw [ConformalDeformation.dist_busemann_eq, ConformalDeformation.toX_ofX,
      ConformalDeformation.toX_ofX]
    exact hstep_dist k
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_summable_dist (hsumm.of_nonneg_of_le (fun _ ↦ dist_nonneg) hseq_dist)
  intro hcomp
  obtain ⟨p, hp⟩ := CompleteSpace.complete hcauchy
  let y_lim : Y := ConformalDeformation.toX p
  have hp_eq : p = ConformalDeformation.ofX y_lim := rfl
  have hdist_zero : Tendsto (fun k : ℕ ↦ conformalDist (busemannDensity o ω ε)
      (v (idx k)) y_lim) atTop (𝓝 0) := by
    have hp' : Tendsto seq atTop (𝓝 p) := hp
    rw [tendsto_iff_dist_tendsto_zero] at hp'
    simpa only [seq, hp_eq, ConformalDeformation.dist_busemann_eq,
      ConformalDeformation.toX_ofX, Real.dist_eq, sub_zero,
      abs_of_nonneg (conformalDist_nonneg _ _ _)] using hp'
  exact not_tendsto_conformalDist_zero_of_tendsto_dist hδ hε o ω y_lim
    (hv.tendsto_dist_atTop.comp hidx_strict.tendsto_atTop) hdist_zero

/-- **Lemma 3.3 (lower bound)**: for every point $x$ in a proper
geodesic $\delta$-hyperbolic space $Y$ whose conformal deformation $Y_\epsilon$ ($\epsilon > 0$) is
non-complete, the boundary distance satisfies
$\delta_\epsilon(x) \ge \frac{e^{-10\epsilon\delta}}{2\epsilon} \rho_\epsilon(x)$. -/
theorem le_boundaryDistCompletion_busemannDensity {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ ε : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 < ε)
    (o : Y) (ω : Metric.GromovBoundary o)
    (hncomp : ¬ CompleteSpace (ConformalDeformation (busemannDensity o ω ε)))
    (x : Y) :
    (Real.exp (-10 * ε * δ) / (2 * ε)) * busemannDensity o ω ε x ≤
      boundaryDistCompletion (ConformalDeformation.ofX
        (ρ := busemannDensity o ω ε) x) := by
  have hne :
      (Set.range (completionEmbed (ConformalDeformation (busemannDensity o ω ε))))ᶜ.Nonempty :=
    (metricBoundary_nonempty_iff (ConformalDeformation (busemannDensity o ω ε))).mpr hncomp
  rw [boundaryDistCompletion_def, Metric.boundaryDist_def]
  refine (Metric.le_infDist hne).mpr fun z hz ↦ ?_
  obtain ⟨u, hu_tend⟩ := exists_seq_tendsto_completion z
  let y : ℕ → Y := fun n ↦ ConformalDeformation.toX (u n)
  let r : ℝ := 1 / ε
  have hr_pos : 0 < r := one_div_pos.mpr hε
  obtain ⟨N, hN⟩ := far_of_tendsto_metricBoundary o ω ε hz hu_tend x r
  have hdist_lim : Tendsto (fun n ↦ dist (completionEmbed
      (ConformalDeformation (busemannDensity o ω ε)) (ConformalDeformation.ofX x))
      (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
        (ConformalDeformation.ofX (y (max n N)))))
      atTop (𝓝 (dist (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
        (ConformalDeformation.ofX x)) z)) :=
    (continuous_const.dist continuous_id).continuousAt.tendsto.comp
      (hu_tend.comp (tendsto_atTop_atTop.mpr fun k ↦ ⟨k, fun n hn ↦ le_max_of_le_left hn⟩))
  refine ge_of_tendsto hdist_lim (Eventually.of_forall fun n ↦ ?_)
  dsimp [y]
  rw [completionEmbed_dist, ConformalDeformation.dist_busemann_eq,
    ConformalDeformation.toX_ofX]
  let g : ℝ → ℝ := fun u ↦ Real.exp (-10 * ε * δ) * busemannDensity o ω ε x * Real.exp (-ε * u)
  have hg_int : IntervalIntegrable g volume 0 r :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
      (Real.exp (-10 * ε * δ) * busemannDensity o ω ε x)).intervalIntegrable 0 r
  refine le_conformalDist_of_subsegment_integral o ω hr_pos.le
    (mul_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))
      (busemannDensity_pos o ω ε x).le)
    (hN (max n N) (le_max_right _ _)) hg_int ?_ ?_
  · dsimp [g]
    rw [intervalIntegral.integral_const_mul, integral_exp_neg_mul hε.ne', mul_zero,
      Real.exp_zero, show -ε * r = -1 by dsimp [r]; field_simp]
    have hexp_half : (1 : ℝ) / 2 ≤ 1 - Real.exp (-1) := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have hpos : 0 ≤ Real.exp (-10 * ε * δ) * busemannDensity o ω ε x :=
      mul_nonneg (Real.exp_pos _).le (busemannDensity_pos o ω ε x).le
    calc (Real.exp (-10 * ε * δ) / (2 * ε)) * busemannDensity o ω ε x
        = (Real.exp (-10 * ε * δ) * busemannDensity o ω ε x) * ((1 / 2) / ε) := by ring
      _ ≤ (Real.exp (-10 * ε * δ) * busemannDensity o ω ε x) * ((1 - Real.exp (-1)) / ε) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp_half hε.le) hpos
  · intro u _ z hzu
    dsimp [g]
    obtain ⟨hlo, _⟩ := busemannDensity_ratio_bounds hδ o ω hε.le z x
    have hexp_le : Real.exp (-10 * ε * δ - ε * u) ≤
        Real.exp (-10 * ε * δ - ε * dist z x) := Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-10 * ε * δ) * busemannDensity o ω ε x * Real.exp (-ε * u)
        = Real.exp (-10 * ε * δ - ε * u) * busemannDensity o ω ε x := by
            rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * ε * δ - ε * dist z x) * busemannDensity o ω ε x :=
            mul_le_mul_of_nonneg_right hexp_le (busemannDensity_pos o ω ε x).le
      _ ≤ busemannDensity o ω ε z := hlo

/-- **Lemma 3.3 (upper bound)**: if $Y$ is a proper geodesic
$\delta$-hyperbolic space that is $K$-roughly starlike with respect to
$\zeta \in \partial_\infty Y \setminus \{\omega\}$, then for every $x \in Y$ and $\epsilon > 0$,
$\delta_\epsilon(x) \le \left(K e^{\epsilon K} + \epsilon^{-1} e^{\epsilon(K + 16\delta + 2)}\right)
\rho_\epsilon(x)$. -/
theorem boundaryDistCompletion_busemannDensity_le_of_isRoughlyStarlike {Y : Type*} [MetricSpace Y]
    [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ K ε : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 < ε)
    (o : Y) {ω ζ : Metric.GromovBoundary o} (hstar : IsRoughlyStarlike o K ζ) (hζω : ζ ≠ ω)
    (x : Y) :
    boundaryDistCompletion (ConformalDeformation.ofX
        (ρ := busemannDensity o ω ε) x) ≤
      (K * Real.exp (ε * K) + Real.exp (ε * (K + 16 * δ + 2)) / ε) *
        busemannDensity o ω ε x := by
  have _hncomp : ¬ CompleteSpace (ConformalDeformation (busemannDensity o ω ε)) :=
    not_completeSpace_conformalDeformation_of_ne_boundary hδ hε o hζω
  obtain ⟨_, hstar_x⟩ := hstar
  obtain ⟨_, η, ⟨hη, _, _⟩, t₀, hxt₀⟩ := hstar_x x
  have hbx : |busemannFn o ω (η t₀) - busemannFn o ω x| ≤ K :=
    (abs_busemannFn_sub_le_dist o ω (η t₀) x).trans (by rwa [dist_comm])
  have hbx_lo : busemannFn o ω x - K ≤ busemannFn o ω (η t₀) := by linarith [(abs_le.mp hbx).1]
  let M₀ : ℝ := Real.exp (ε * (K + 16 * δ + 2)) * busemannDensity o ω ε x
  have hM₀_nn : 0 ≤ M₀ := mul_nonneg (Real.exp_pos _).le (busemannDensity_pos o ω ε x).le
  obtain ⟨r, hr, hr0, hrb⟩ : ∃ r : ℝ → Y, Metric.IsGeodesicRay r ∧ r 0 = η t₀ ∧
      ∀ t : ℝ, 0 ≤ t → t - (16 * δ + 2) ≤ busemannFn o ω (r t) - busemannFn o ω (η t₀) := by
    rcases four_point_geodesicLine_busemann_branch hδ o ω hη t₀ with hpos | hneg
    · exact ⟨fun t ↦ η (t₀ + t), hη.isGeodesicRay_pos t₀, by simp, hpos⟩
    · exact ⟨fun t ↦ η (t₀ - t), fun s _ t _ ↦ by rw [hη, ← abs_neg]; congr 1; ring,
        by simp, hneg⟩
  have hdecay : ∀ t : ℝ, 0 ≤ t → busemannDensity o ω ε (r t) ≤ M₀ * Real.exp (-ε * t) :=
    fun t ht ↦ by
      have hb := hrb t ht
      calc Real.exp (-ε * busemannFn o ω (r t))
          ≤ Real.exp (-ε * (busemannFn o ω x + t - (K + 16 * δ + 2))) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = M₀ * Real.exp (-ε * t) := by
            dsimp [M₀]; rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  obtain ⟨zInf, hz_mem, hz_dist⟩ := exists_boundary_point_of_ray_decay o ω hε hM₀_nn hr hdecay
  rw [hr0] at hz_dist
  have hseg : dist (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
        (ConformalDeformation.ofX x))
      (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
        (ConformalDeformation.ofX (η t₀))) ≤
      K * Real.exp (ε * K) * busemannDensity o ω ε x := by
    rw [completionEmbed_dist, ConformalDeformation.dist_busemann_eq,
      ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX]
    refine (conformalDist_le_of_isGeodesicSpace o ω hε.le x (η t₀)).trans ?_
    have hexp : Real.exp (ε * dist x (η t₀)) ≤ Real.exp (ε * K) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hmul : Real.exp (ε * dist x (η t₀)) * dist x (η t₀) ≤ K * Real.exp (ε * K) :=
      (mul_le_mul hexp hxt₀ dist_nonneg (Real.exp_pos _).le).trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hmul (busemannDensity_pos o ω ε x).le
  have htri := dist_triangle
    (completionEmbed (ConformalDeformation (busemannDensity o ω ε)) (ConformalDeformation.ofX x))
    (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
      (ConformalDeformation.ofX (η t₀)))
    zInf
  have hinf := (Metric.infDist_le_dist_of_mem hz_mem).trans htri
  rw [boundaryDistCompletion_def, Metric.boundaryDist_def]
  calc Metric.infDist (completionEmbed (ConformalDeformation (busemannDensity o ω ε))
        (ConformalDeformation.ofX x))
        (Set.range (completionEmbed (ConformalDeformation (busemannDensity o ω ε))))ᶜ
      ≤ K * Real.exp (ε * K) * busemannDensity o ω ε x + M₀ / ε := by linarith
    _ = (K * Real.exp (ε * K) + Real.exp (ε * (K + 16 * δ + 2)) / ε) *
          busemannDensity o ω ε x := by dsimp [M₀]; ring

end Lemma33

end Papers.arxiv_2510_11114
