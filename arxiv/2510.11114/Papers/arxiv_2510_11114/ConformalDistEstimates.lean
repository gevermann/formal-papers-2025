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

public import Papers.arxiv_2510_11114.KeyLemmas

/-!
# Quasi-Invariance of Boundary and Conformal Distances

This module formalizes Section 3 (`\label{allu_jose_004_009aa}`, Lemmas 3.4, 3.5, and 3.6) of
Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov hyperbolic spaces and unbounded
uniformization* (`arXiv:2510.11114v1`):

- **Lemma 3.4 (`boundaryDistCompletion_busemannDensity_roughIsometry`)**: two-sided
  multiplicative comparability $\delta_\epsilon(y) \asymp \delta_\epsilon(\phi(y))$ under a
  $(1, \lambda)$-quasi-isometry $\phi : Y \to X$ with quasi-inverse $\psi : X \to Y$.
- **Lemma 3.5 (`geodesicSegment_conformal_estimates`)**: two-sided comparability of
  $l_\epsilon(\gamma)$, $d_\epsilon(x, y)$, and $\rho_\epsilon(x) d_Y(x, y)$, together with
  uniformity of $\gamma$ in $Y_\epsilon$ when $d_Y(x, y) \le 4 + \lambda$.
- **Lemma 3.6 (`conformalDist_busemannDensity_roughIsometry`)**: two-sided multiplicative
  comparability $d_\epsilon(x, y) \asymp d_\epsilon(\phi(x), \phi(y))$ whenever
  $d_Y(x, y) \ge 2 + \lambda$.

## Main declarations

- `boundaryDistCompletion_busemannDensity_roughIsometry`: Lemma 3.4, unconditional
  quasi-invariance $\delta_\epsilon(y) \asymp
  \delta_\epsilon(\phi(y))$.
- `Papers.arxiv_2510_11114.geodesicSegment_conformal_estimates`: Lemma 3.5.
- `Papers.arxiv_2510_11114.conformalDist_busemannDensity_roughIsometry`: Lemma 3.6.
- `Papers.arxiv_2510_11114.completeSpace_conformalDeformation_halfLine`,
  `Papers.arxiv_2510_11114.not_le_boundaryDistCompletion_busemannDensity_halfLine`,
  `Papers.arxiv_2510_11114.not_isUniformCurveInSpace_conformalDeformation_halfLine`: erratum
  counterexamples on the proper geodesic $0$-hyperbolic half-line $[0, \infty)$ showing that
  Lemma 3.3(1) and Lemma 3.5(b) require `¬ CompleteSpace`.

## Source correspondence

Read against the compiled TeX source in `arXiv:2510.11114v1`:

- Lemma 3.4 (`\label{allu_jose_004_014}`, `\eqref{allu_jose_004_015a}`):
  `boundaryDistCompletion_busemannDensity_roughIsometry`.
- Lemma 3.5 (`\label{allu_jose_004_015}`, `\eqref{allu_jose_004_016}`, `\eqref{allu_jose_004_017}`,
  `\eqref{allu_jose_004_018}`): `geodesicSegment_conformal_estimates`.
- Lemma 3.6 (`\label{allu_jose_004_019}`, `\eqref{allu_jose_004_020}`, `\eqref{allu_jose_004_021}`,
  `\eqref{allu_jose_004_022}`, `\eqref{allu_jose_004_023}`):
  `conformalDist_busemannDensity_roughIsometry`.

## Formalization Notes

- **Section 3, Lemma 3.3(1) and Lemma 3.5(b), lines 452–457 and 566–572 (`arXiv:2510.11114v1`)**:
  Lemma 3.5(b) asserts that every geodesic segment $\gamma$ in $Y$ with $d_Y(x, y) \le 4 + \lambda$
  is an $A_0$-uniform curve in $Y_\epsilon$, invoking Lemma 3.3(1) ($\delta_\epsilon \ge C
  \rho_\epsilon$). Both statements omit the hypothesis that $Y_\epsilon$ is non-complete
  ($\partial Y_\epsilon \ne \emptyset$): on the proper geodesic $0$-hyperbolic half-line
  $Y = [0, \infty)$ (`Set.Ici 0`) with $\omega = +\infty$, $\rho_\epsilon(x) = e^{\epsilon x} \ge 1$
  makes $Y_\epsilon$ complete (`completeSpace_conformalDeformation_halfLine`), so
  $\partial Y_\epsilon = \emptyset$, $\delta_\epsilon \equiv 0$, Lemma 3.3(1) fails at every point
  (`not_le_boundaryDistCompletion_busemannDensity_halfLine`), and the unit geodesic segment from $0$
  to $1$ fails the double-cone condition for every $A \in \mathbb{R}$
  (`not_isUniformCurveInSpace_conformalDeformation_halfLine`). By contrast, Lemma 3.4 holds
  unconditionally (`boundaryDistCompletion_busemannDensity_roughIsometry`) because completeness of
  $Y_\epsilon$ transfers across rough isometries (`0 ≤ C * 0`).
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

/-! ### Shared Coarse Contraction Helper for Conformal Distance -/

section CoarseContraction

private lemma conformalDist_map_le_of_one_le_dist {X Y : Type*}
    [MetricSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [TauCeti.IsLengthSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ lam ε : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 ≤ ε)
    {φ : Y → X} (hf : Metric.IsQuasiIsometry 1 lam φ)
    (o : Y) (ω : Metric.GromovBoundary o)
    {a b : Y} (hab : 1 ≤ dist a b) :
    let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω
    let C₀ : ℝ := Real.exp (10 * ε * δ + ε)
    let C_fwd : ℝ := (2 + lam) * Real.exp (ε * (2 + lam)) *
      (2 * C₀ ^ 2 * Real.exp (5 * ε * lam))
    conformalDist (busemannDensity (φ o) ω' ε) (φ a) (φ b) ≤
      C_fwd * conformalDist (busemannDensity o ω ε) a b := by
  intro ω' C₀ C_fwd
  let ρY := busemannDensity o ω ε
  let ρX := busemannDensity (φ o) ω' ε
  have hrough := isRoughIsometry_of_isQuasiIsometry hf
  have hlam : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp hrough).1
  let C₁ : ℝ := 2 * C₀ ^ 2 * Real.exp (5 * ε * lam)
  have hC_fwd_pos : 0 < C_fwd := by positivity
  rw [← div_le_iff₀' hC_fwd_pos, conformalDist_def (busemannDensity o ω ε)]
  have hle_ed : ENNReal.ofReal (conformalDist ρX (φ a) (φ b) / C_fwd) ≤
      conformalEDist ρY a b := by
    refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hrect ↦ ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀' hC_fwd_pos]
    let L := curveLength γ 0 1
    let γ_arc := arclengthParamOf γ 0 1
    obtain ⟨harc, harc0, harcL, _⟩ :=
      isArclengthParam_arclengthParamOf zero_le_one hγ.continuousOn hrect
    have hL1 : 1 ≤ L := hab.trans
      (by simpa only [hγ.source, hγ.target] using dist_le_curveLength zero_le_one hrect)
    let N : ℕ := ⌊L⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hL1)
    have hNL : (N : ℝ) ≤ L := Nat.floor_le (by linarith)
    have hLN : L < (N : ℝ) + 1 := Nat.lt_floor_add_one L
    let q : ℝ := L / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN1)
    have hq_nn : 0 ≤ q := div_nonneg (by linarith) hN_pos.le
    have hq_le : q ≤ 2 := by
      rw [div_le_iff₀ hN_pos]; have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith
    let pts : ℕ → Y := fun i ↦ γ_arc ((i : ℝ) * q)
    have hpts0 : φ (pts 0) = φ a := by
      dsimp [pts, γ_arc]; rw [Nat.cast_zero, zero_mul, harc0, hγ.source]
    have hptsN : φ (pts N) = φ b := by
      dsimp [pts, q, γ_arc, L]; rw [mul_div_cancel₀ _ hN_pos.ne', harcL, hγ.target]
    have hstep_X : ∀ i ∈ Finset.range N,
        conformalDist ρX (φ (pts i)) (φ (pts (i + 1))) ≤
          (2 + lam) * Real.exp (ε * (2 + lam)) * ρX (φ (pts i)) := by
      intro i hi
      have hi_lt := Finset.mem_range.mp hi
      have hmem1 : (i : ℝ) * q ∈ Icc (0 : ℝ) L :=
        ⟨mul_nonneg (Nat.cast_nonneg i) hq_nn,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_lt.le) hq_nn).trans_eq
            (mul_div_cancel₀ L hN_pos.ne')⟩
      have hmem2 : ((i + 1 : ℕ) : ℝ) * q ∈ Icc (0 : ℝ) L :=
        ⟨mul_nonneg (Nat.cast_nonneg (i + 1)) hq_nn,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi_lt) hq_nn).trans_eq
            (mul_div_cancel₀ L hN_pos.ne')⟩
      have hdistY : dist (pts i) (pts (i + 1)) ≤ 2 := by
        have hlip := harc.dist_le hmem1 hmem2
        have hdiff : ((i + 1 : ℕ) : ℝ) * q - (i : ℝ) * q = q := by push_cast; ring
        rw [abs_of_nonpos (by push_cast; nlinarith), neg_sub, hdiff] at hlip; linarith
      have hdistX : dist (φ (pts i)) (φ (pts (i + 1))) ≤ 2 + lam := by
        have hri := (Metric.isRoughIsometry_iff.mp hrough).2 (pts i) (pts (i + 1))
        linarith [(abs_le.mp hri).2]
      refine (conformalDist_le_of_isGeodesicSpace (φ o) ω' hε
        (φ (pts i)) (φ (pts (i + 1)))).trans ?_
      have hexp : Real.exp (ε * dist (φ (pts i)) (φ (pts (i + 1)))) ≤ Real.exp (ε * (2 + lam)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul : Real.exp (ε * dist (φ (pts i)) (φ (pts (i + 1)))) *
          dist (φ (pts i)) (φ (pts (i + 1))) ≤ (2 + lam) * Real.exp (ε * (2 + lam)) :=
        (mul_le_mul hexp hdistX dist_nonneg (Real.exp_pos _).le).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right hmul (busemannDensity_pos (φ o) ω' ε (φ (pts i))).le
    have hdisc := (pathIntegral_busemannDensity_roughIsometry_discretize hf hδ hε o ω harc hL1
      hN1 hNL hLN).1
    have hsum_bound : ∑ i ∈ Finset.range N, ρX (φ (pts i)) ≤ C₁ * pathIntegral ρY γ_arc 0 L := by
      have h1 := mul_le_mul_of_nonneg_left hdisc.1 (by positivity : 0 ≤ C₁)
      have hC₁_pos : 0 < C₁ := by positivity
      rwa [← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul] at h1
    have hpi_eq : pathIntegral ρY γ_arc 0 L = pathIntegral ρY γ 0 1 := by
      rw [pathIntegral_eq_integral_of_isArclengthParam ρY harc le_rfl harc.nonneg le_rfl,
        pathIntegral_def]
    calc conformalDist ρX (φ a) (φ b)
        = conformalDist ρX (φ (pts 0)) (φ (pts N)) := by rw [hpts0, hptsN]
      _ ≤ ∑ i ∈ Finset.range N, conformalDist ρX (φ (pts i)) (φ (pts (i + 1))) :=
          conformalDist_le_range_sum (isConformalWeight_busemannDensity (φ o) ω' ε)
            (fun i ↦ φ (pts i)) N
      _ ≤ ∑ i ∈ Finset.range N,
            (2 + lam) * Real.exp (ε * (2 + lam)) * ρX (φ (pts i)) :=
          Finset.sum_le_sum hstep_X
      _ = (2 + lam) * Real.exp (ε * (2 + lam)) * ∑ i ∈ Finset.range N, ρX (φ (pts i)) := by
          rw [Finset.mul_sum]
      _ ≤ (2 + lam) * Real.exp (ε * (2 + lam)) * (C₁ * pathIntegral ρY γ 0 1) := by
          rw [← hpi_eq]; exact mul_le_mul_of_nonneg_left hsum_bound (by positivity)
      _ = C_fwd * pathIntegral ρY γ 0 1 := by dsimp [C_fwd, C₁]; ring
  have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρY a b).ne hle_ed
  rwa [ENNReal.toReal_ofReal (div_nonneg (conformalDist_nonneg _ _ _) hC_fwd_pos.le)] at htoR

end CoarseContraction

/-! ### Lemma 3.4: Quasi-Invariance of Boundary Distance under Rough Isometries -/

section Lemma34

private lemma boundaryDistCompletion_map_le_of_isQuasiIsometry {X Y : Type*}
    [MetricSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ lam ε : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hε : 0 < ε)
    {φ : Y → X} (hf : Metric.IsQuasiIsometry 1 lam φ)
    (o : Y) (ω : Metric.GromovBoundary o)
    (hncompY : ¬ CompleteSpace (ConformalDeformation (busemannDensity o ω ε)))
    (y : Y) :
    let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω
    ¬ CompleteSpace (ConformalDeformation (busemannDensity (φ o) ω' ε)) ∧
      boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity (φ o) ω' ε) (φ y)) ≤
        (2 + lam) * Real.exp (ε * (2 + lam)) *
          (2 * Real.exp (10 * ε * δ + ε) ^ 2 * Real.exp (5 * ε * lam)) *
          boundaryDistCompletion (ConformalDeformation.ofX (ρ := busemannDensity o ω ε) y) := by
  intro ω'
  have hrough := isRoughIsometry_of_isQuasiIsometry hf
  have hlam : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp hrough).1
  let C₀ : ℝ := Real.exp (10 * ε * δ + ε)
  let C_fwd : ℝ := (2 + lam) * Real.exp (ε * (2 + lam)) *
    (2 * C₀ ^ 2 * Real.exp (5 * ε * lam))
  have hC_fwd_pos : 0 < C_fwd := by positivity
  have hneY :
      (Set.range (completionEmbed (ConformalDeformation (busemannDensity o ω ε))))ᶜ.Nonempty :=
    (metricBoundary_nonempty_iff (ConformalDeformation (busemannDensity o ω ε))).mpr hncompY
  have hfar : ∀ yn : ℕ → Y, (∀ R : ℝ, ∃ N : ℕ, ∀ n ≥ N, R ≤ dist y (yn n)) →
      ∀ R' : ℝ, ∃ N' : ℕ, ∀ n ≥ N', R' ≤ dist (φ y) (φ (yn n)) := by
    intro yn hyn R'
    obtain ⟨N, hN⟩ := hyn (R' + lam)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hri := (Metric.isRoughIsometry_iff.mp hrough).2 y (yn n)
    linarith [(abs_le.mp hri).1, hN n hn]
  have hex_pt := exists_metricBoundary_limit_of_coarse 1 hC_fwd_pos φ y hfar
    (fun a b hab ↦ conformalDist_map_le_of_one_le_dist hδ hε.le hf o ω hab)
  rcases hneY with ⟨z₀, hz₀⟩
  obtain ⟨w₀, hw₀, _⟩ := hex_pt z₀ hz₀
  refine ⟨(metricBoundary_nonempty_iff
    (ConformalDeformation (busemannDensity (φ o) ω' ε))).mp ⟨w₀, hw₀⟩, ?_⟩
  rw [boundaryDistCompletion_def, Metric.boundaryDist_def, ← div_le_iff₀' hC_fwd_pos]
  refine (Metric.le_infDist
    ((metricBoundary_nonempty_iff (ConformalDeformation (busemannDensity o ω ε))).mpr hncompY)).mpr
    fun z hz ↦ ?_
  rw [div_le_iff₀' hC_fwd_pos]
  obtain ⟨w, hw, hle⟩ := hex_pt z hz
  exact (Metric.infDist_le_dist_of_mem hw).trans hle

/-- For any complete metric space $X$, the metric boundary $\partial X$ in its completion is empty
and the boundary distance $\delta_X(x)$ vanishes identically. -/
theorem boundaryDistCompletion_eq_zero_of_completeSpace {X : Type*} [MetricSpace X]
    [CompleteSpace X] (x : X) : boundaryDistCompletion x = 0 := by
  have hempty : (Set.range (completionEmbed X))ᶜ = ∅ :=
    Set.not_nonempty_iff_eq_empty.mp fun hne ↦
      ((metricBoundary_nonempty_iff X).mp hne) ‹CompleteSpace X›
  rw [boundaryDistCompletion_def, Metric.boundaryDist_def, hempty, Metric.infDist_empty]

/-- **Lemma 3.4**: for proper geodesic $\delta$-hyperbolic spaces
$X$ and $Y$, a $(1, \lambda)$-quasi-isometry $\phi : Y \to X$ with quasi-inverse $\psi : X \to Y$,
and $\epsilon > 0$, the boundary distance in the metric completion satisfies
$\delta_\epsilon(y) \asymp \delta_\epsilon(\phi(y))$ unconditionally with explicit constants
depending on $\delta, \lambda, \epsilon$. -/
theorem boundaryDistCompletion_busemannDensity_roughIsometry {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ lam ε : ℝ} (hδX : Metric.IsDeltaHyperbolic X δ) (hδY : Metric.IsDeltaHyperbolic Y δ)
    (hε : 0 < ε)
    {φ : Y → X} (hf : Metric.IsQuasiIsometry 1 lam φ)
    {ψ : X → Y} (hg : Metric.IsQuasiIsometry 1 lam ψ)
    (hψφ : ∀ y : Y, dist (ψ (φ y)) y ≤ lam)
    (o : Y) (ω : Metric.GromovBoundary o)
    (y : Y) :
    let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω
    let C₀ : ℝ := Real.exp (10 * ε * δ + ε)
    let C_fwd : ℝ := (2 + lam) * Real.exp (ε * (2 + lam)) *
      (2 * C₀ ^ 2 * Real.exp (5 * ε * lam))
    let C_bwd : ℝ := (1 + lam * Real.exp (ε * lam) * 2 * ε * Real.exp (10 * ε * δ)) *
      Real.exp (ε * (lam + 6 * δ)) * C_fwd
    let C : ℝ := max C_fwd C_bwd
    C⁻¹ * boundaryDistCompletion (ConformalDeformation.ofX
        (ρ := busemannDensity o ω ε) y) ≤
      boundaryDistCompletion (ConformalDeformation.ofX
        (ρ := busemannDensity (φ o) ω' ε) (φ y)) ∧
    boundaryDistCompletion (ConformalDeformation.ofX
        (ρ := busemannDensity (φ o) ω' ε) (φ y)) ≤
      C * boundaryDistCompletion (ConformalDeformation.ofX
        (ρ := busemannDensity o ω ε) y) := by
  intro ω' C₀ C_fwd C_bwd C
  let ω'' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg) (φ o) ω'
  have hb_diff : ∀ z : Y, busemannDensity o ω ε z ≤
      Real.exp (ε * (lam + 6 * δ)) * busemannDensity (ψ (φ o)) ω'' ε z := fun z ↦ by
    have habs := abs_busemannFn_quasiInverse_sub_le hδY hf hg hψφ o z ω
    rw [abs_sub_comm] at habs; exact (busemannDensity_ratio_of_abs_sub_le hε.le habs).2
  by_cases hncompY : ¬ CompleteSpace (ConformalDeformation (busemannDensity o ω ε))
  · have hlam : 0 ≤ lam :=
      (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hf)).1
    have hC_fwd_pos : 0 < C_fwd := by positivity
    have hC_pos : 0 < C := lt_of_lt_of_le hC_fwd_pos (le_max_left _ _)
    obtain ⟨hncompX, hfwd⟩ :=
      boundaryDistCompletion_map_le_of_isQuasiIsometry hδY hε hf o ω hncompY y
    obtain ⟨hncompY', hbwd_raw⟩ :=
      boundaryDistCompletion_map_le_of_isQuasiIsometry hδX hε hg (φ o) ω' hncompX (φ y)
    have hbdist_diff :
        boundaryDistCompletion (ConformalDeformation.ofX
            (ρ := busemannDensity o ω ε) (ψ (φ y))) ≤
          Real.exp (ε * (lam + 6 * δ)) *
            boundaryDistCompletion (ConformalDeformation.ofX
              (ρ := busemannDensity (ψ (φ o)) ω'' ε) (ψ (φ y))) := by
      have hex_pt := exists_metricBoundary_limit_of_coarse 0 (Real.exp_pos _) id (ψ (φ y))
        (fun _ h ↦ h)
        (fun a b _ ↦ conformalDist_le_of_density_le (isConformalWeight_busemannDensity o ω ε)
          (isConformalWeight_busemannDensity (ψ (φ o)) ω'' ε) (Real.exp_pos _).le hb_diff a b)
      rw [boundaryDistCompletion_def, Metric.boundaryDist_def, ← div_le_iff₀' (Real.exp_pos _)]
      refine (Metric.le_infDist
        ((metricBoundary_nonempty_iff
          (ConformalDeformation (busemannDensity (ψ (φ o)) ω'' ε))).mpr hncompY')).mpr
        fun z hz ↦ ?_
      rw [div_le_iff₀' (Real.exp_pos _)]
      obtain ⟨w, hw, hle⟩ := hex_pt z hz
      exact (Metric.infDist_le_dist_of_mem hw).trans hle
    have hlip_bd : boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity o ω ε) y) ≤
        boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity o ω ε) (ψ (φ y))) +
          conformalDist (busemannDensity o ω ε) y (ψ (φ y)) := by
      have hlip := abs_le.mp (abs_boundaryDistCompletion_sub_le
        (ConformalDeformation.ofX (ρ := busemannDensity o ω ε) y)
        (ConformalDeformation.ofX (ρ := busemannDensity o ω ε) (ψ (φ y))))
      rw [ConformalDeformation.dist_busemann_eq, ConformalDeformation.toX_ofX,
        ConformalDeformation.toX_ofX] at hlip
      linarith [hlip.2]
    have hshort : conformalDist (busemannDensity o ω ε) y (ψ (φ y)) ≤
        lam * Real.exp (ε * lam) * busemannDensity o ω ε (ψ (φ y)) := by
      refine (conformalDist_le_of_isGeodesicSpace_right o ω hε.le y (ψ (φ y))).trans ?_
      have hdist_le : dist y (ψ (φ y)) ≤ lam := by rw [dist_comm]; exact hψφ y
      have hexp : Real.exp (ε * dist y (ψ (φ y))) ≤ Real.exp (ε * lam) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hmul : Real.exp (ε * dist y (ψ (φ y))) * dist y (ψ (φ y)) ≤ lam * Real.exp (ε * lam) :=
        (mul_le_mul hexp hdist_le dist_nonneg (Real.exp_pos _).le).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right hmul (busemannDensity_pos o ω ε (ψ (φ y))).le
    have hlow33 : busemannDensity o ω ε (ψ (φ y)) ≤ 2 * ε * Real.exp (10 * ε * δ) *
        boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity o ω ε) (ψ (φ y))) := by
      have h33 := le_boundaryDistCompletion_busemannDensity hδY hε o ω hncompY (ψ (φ y))
      have hmul := mul_le_mul_of_nonneg_left h33 (by positivity : 0 ≤ 2 * ε * Real.exp (10 * ε * δ))
      have hcancel : 2 * ε * Real.exp (10 * ε * δ) *
          ((Real.exp (-10 * ε * δ) / (2 * ε)) * busemannDensity o ω ε (ψ (φ y))) =
          busemannDensity o ω ε (ψ (φ y)) := by
        rw [show -10 * ε * δ = -(10 * ε * δ) by ring, Real.exp_neg]
        have hε0 : ε ≠ 0 := hε.ne'
        have hexp0 : Real.exp (10 * ε * δ) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
      linarith
    have hbwd : boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity o ω ε) y) ≤
        C_bwd * boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity (φ o) ω' ε) (φ y)) := by
      have hstep1 : conformalDist (busemannDensity o ω ε) y (ψ (φ y)) ≤
          (lam * Real.exp (ε * lam) * 2 * ε * Real.exp (10 * ε * δ)) *
            boundaryDistCompletion (ConformalDeformation.ofX
              (ρ := busemannDensity o ω ε) (ψ (φ y))) :=
        hshort.trans ((mul_le_mul_of_nonneg_left hlow33 (by positivity)).trans_eq (by ring))
      calc boundaryDistCompletion (ConformalDeformation.ofX (ρ := busemannDensity o ω ε) y)
          ≤ (1 + lam * Real.exp (ε * lam) * 2 * ε * Real.exp (10 * ε * δ)) *
              boundaryDistCompletion (ConformalDeformation.ofX
                (ρ := busemannDensity o ω ε) (ψ (φ y))) := by linarith
        _ ≤ (1 + lam * Real.exp (ε * lam) * 2 * ε * Real.exp (10 * ε * δ)) *
              (Real.exp (ε * (lam + 6 * δ)) *
                boundaryDistCompletion (ConformalDeformation.ofX
                  (ρ := busemannDensity (ψ (φ o)) ω'' ε) (ψ (φ y)))) :=
            mul_le_mul_of_nonneg_left hbdist_diff (by positivity)
        _ ≤ (1 + lam * Real.exp (ε * lam) * 2 * ε * Real.exp (10 * ε * δ)) *
              (Real.exp (ε * (lam + 6 * δ)) *
                (C_fwd * boundaryDistCompletion (ConformalDeformation.ofX
                  (ρ := busemannDensity (φ o) ω' ε) (φ y)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbwd_raw (Real.exp_pos _).le)
              (by positivity)
        _ = C_bwd * boundaryDistCompletion (ConformalDeformation.ofX
              (ρ := busemannDensity (φ o) ω' ε) (φ y)) := by dsimp [C_bwd]; ring
    refine ⟨?_, hfwd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (boundaryDistCompletion_nonneg _))⟩
    have h1 : C⁻¹ * boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity o ω ε) y) ≤
        C⁻¹ * (C * boundaryDistCompletion (ConformalDeformation.ofX
          (ρ := busemannDensity (φ o) ω' ε) (φ y))) :=
      mul_le_mul_of_nonneg_left
        (hbwd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (boundaryDistCompletion_nonneg _)))
        (inv_nonneg.mpr hC_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at h1
  · push Not at hncompY
    have hcompX : CompleteSpace (ConformalDeformation (busemannDensity (φ o) ω' ε)) := by
      by_contra hncompX
      obtain ⟨hncompY', _⟩ :=
        boundaryDistCompletion_map_le_of_isQuasiIsometry hδX hε hg (φ o) ω' hncompX (φ y)
      have hex_pt := exists_metricBoundary_limit_of_coarse 0 (Real.exp_pos _) id (ψ (φ y))
        (fun _ h ↦ h)
        (fun a b _ ↦ conformalDist_le_of_density_le (isConformalWeight_busemannDensity o ω ε)
          (isConformalWeight_busemannDensity (ψ (φ o)) ω'' ε) (Real.exp_pos _).le hb_diff a b)
      obtain ⟨z₀, hz₀⟩ :=
        (metricBoundary_nonempty_iff
          (ConformalDeformation (busemannDensity (ψ (φ o)) ω'' ε))).mpr hncompY'
      obtain ⟨w₀, hw₀, _⟩ := hex_pt z₀ hz₀
      exact ((metricBoundary_nonempty_iff
        (ConformalDeformation (busemannDensity o ω ε))).mp ⟨w₀, hw₀⟩) hncompY
    rw [boundaryDistCompletion_eq_zero_of_completeSpace,
      boundaryDistCompletion_eq_zero_of_completeSpace]
    simp

end Lemma34

/-! ### Lemma 3.5: Conformal Estimates and Uniformity on Short Geodesics -/

section Lemma35

/-- **Lemma 3.5**: for $x, y \in Y$ with $d_Y(x, y) \le 4 + \lambda$
and a geodesic segment $\gamma$ in $Y$ joining $x$ to $y$:
(a) $l_\epsilon(\gamma)$, $d_\epsilon(x, y)$, and $\rho_\epsilon(x) d_Y(x, y)$ are mutually
comparable up to explicit constants depending on $\epsilon, \lambda$;
(b) when $Y_\epsilon$ is non-complete, $\gamma$ is an $A_0$-uniform curve in $Y_\epsilon$ for
an explicit constant $A_0 \ge 1$ depending on $\epsilon, \lambda, \delta$. -/
theorem geodesicSegment_conformal_estimates {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ lam ε : ℝ} (hδ : Metric.IsDeltaHyperbolic Y δ) (hlam : 0 ≤ lam) (hε : 0 < ε)
    (o : Y) (ω : Metric.GromovBoundary o)
    (hncomp : ¬ CompleteSpace (ConformalDeformation (busemannDensity o ω ε)))
    {x y : Y} (hxy : dist x y ≤ 4 + lam)
    {γ : ℝ → Y} (hγ : TauCeti.IsGeodesicSegment γ x y) :
    let ρ := busemannDensity o ω ε
    let C₁ : ℝ := Real.exp (ε * (4 + lam))
    let C₂ : ℝ := Real.exp (2 * ε * (4 + lam))
    let A₀ : ℝ := max 1 (max C₂ ((4 + lam) * C₂ * (2 * ε * Real.exp (10 * ε * δ))))
    (C₁⁻¹ * (ρ x * dist x y) ≤ pathIntegral ρ γ 0 1 ∧
        pathIntegral ρ γ 0 1 ≤ C₁ * (ρ x * dist x y)) ∧
      (C₁⁻¹ * (ρ x * dist x y) ≤ conformalDist ρ x y ∧
        conformalDist ρ x y ≤ C₁ * (ρ x * dist x y)) ∧
      (C₂⁻¹ * conformalDist ρ x y ≤ pathIntegral ρ γ 0 1 ∧
        pathIntegral ρ γ 0 1 ≤ C₂ * conformalDist ρ x y) ∧
      IsUniformCurveInSpace A₀
        (ConformalDeformation.ofX (ρ := ρ) ∘ γ)
        (ConformalDeformation.ofX (ρ := ρ) x)
        (ConformalDeformation.ofX (ρ := ρ) y) := by
  intro ρ C₁ C₂ A₀
  have hrect : IsRectifiableOn γ 0 1 := by
    rw [isRectifiableOn_iff, hγ.eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
  have hlen : curveLength γ 0 1 = dist x y := by
    rw [curveLength_def, hγ.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  have hγ_pt : ∀ z ∈ γ '' Icc 0 1, C₁⁻¹ * ρ x ≤ ρ z ∧ ρ z ≤ C₁ * ρ x := by
    rintro _ ⟨t, ht, rfl⟩
    have hdist : dist (γ t) x ≤ 4 + lam := by
      rw [dist_comm, hγ.dist_source_apply ht]
      exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hxy
    obtain ⟨hlo, hhi⟩ := busemannDensity_ratio_le_exp_dist o ω hε.le (γ t) x
    have hexp_lo : C₁⁻¹ ≤ Real.exp (-ε * dist (γ t) x) := by
      dsimp [C₁]; rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hexp_hi : Real.exp (ε * dist (γ t) x) ≤ C₁ := Real.exp_le_exp.mpr (by nlinarith)
    exact ⟨(mul_le_mul_of_nonneg_right hexp_lo (busemannDensity_pos o ω ε x).le).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hexp_hi (busemannDensity_pos o ω ε x).le)⟩
  have hpi_lo : C₁⁻¹ * (ρ x * dist x y) ≤ pathIntegral ρ γ 0 1 := by
    have h1 := const_mul_le_pathIntegral zero_le_one hγ.continuousOn hrect
      (busemannDensity_continuous o ω ε).continuousOn fun z hz ↦ (hγ_pt z hz).1
    rw [hlen] at h1; linarith [show C₁⁻¹ * (ρ x * dist x y) = (C₁⁻¹ * ρ x) * dist x y by ring]
  have hpi_hi : pathIntegral ρ γ 0 1 ≤ C₁ * (ρ x * dist x y) := by
    have h1 := pathIntegral_le_const_mul zero_le_one hγ.continuousOn hrect
      (busemannDensity_continuous o ω ε).continuousOn fun z hz ↦ (hγ_pt z hz).2
    rw [hlen] at h1; linarith [show C₁ * (ρ x * dist x y) = (C₁ * ρ x) * dist x y by ring]
  have hcd_hi : conformalDist ρ x y ≤ C₁ * (ρ x * dist x y) :=
    (conformalDist_le_pathIntegral hγ.isCurveJoining hrect
      fun z _ ↦ (busemannDensity_pos o ω ε z).le).trans hpi_hi
  have hcd_lo : C₁⁻¹ * (ρ x * dist x y) ≤ conformalDist ρ x y := by
    refine le_conformalDist_of_subsegment_integral o ω dist_nonneg
      (mul_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)
        (mul_nonneg (busemannDensity_pos o ω ε x).le dist_nonneg))
      le_rfl (intervalIntegrable_const (μ := volume) (c := C₁⁻¹ * ρ x))
      (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          linarith [show C₁⁻¹ * (ρ x * dist x y) = dist x y * (C₁⁻¹ * ρ x) by ring])
      fun u hu z hzu ↦ ?_
    have hdist_u : dist z x ≤ 4 + lam := hzu.trans (hu.2.trans hxy)
    obtain ⟨hlo, _⟩ := busemannDensity_ratio_le_exp_dist o ω hε.le z x
    have hexp_lo : C₁⁻¹ ≤ Real.exp (-ε * dist z x) := by
      dsimp [C₁]; rw [← Real.exp_neg]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hexp_lo (busemannDensity_pos o ω ε x).le).trans hlo
  have hC₂_eq : C₂ = C₁ ^ 2 := by dsimp [C₂, C₁]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hC₁_pos : 0 < C₁ := Real.exp_pos _
  have hpi_cd_hi : pathIntegral ρ γ 0 1 ≤ C₂ * conformalDist ρ x y := by
    have hmul := mul_le_mul_of_nonneg_left hcd_lo hC₁_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul] at hmul
    calc pathIntegral ρ γ 0 1 ≤ C₁ * (ρ x * dist x y) := hpi_hi
      _ ≤ C₁ * (C₁ * conformalDist ρ x y) := mul_le_mul_of_nonneg_left hmul hC₁_pos.le
      _ = C₂ * conformalDist ρ x y := by rw [hC₂_eq]; ring
  have hpi_cd_lo : C₂⁻¹ * conformalDist ρ x y ≤ pathIntegral ρ γ 0 1 := by
    have hinv_le : C₂⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
    exact (mul_le_of_le_one_left (conformalDist_nonneg _ _ _) hinv_le).trans
      (conformalDist_le_pathIntegral hγ.isCurveJoining hrect
        fun z _ ↦ (busemannDensity_pos o ω ε z).le)
  have hconf_len := ConformalDeformation.curveLength_eq_pathIntegral
    (isConformalWeight_busemannDensity o ω ε) zero_le_one hγ.continuousOn hrect
  have hunif : IsUniformCurveInSpace A₀
      (ConformalDeformation.ofX (ρ := ρ) ∘ γ)
      (ConformalDeformation.ofX (ρ := ρ) x)
      (ConformalDeformation.ofX (ρ := ρ) y) := by
    refine ⟨le_max_left _ _,
      ⟨(ConformalDeformation.homeomorphOfIsGeodesicSpace
        (isConformalWeight_busemannDensity o ω ε)).continuous.comp_continuousOn hγ.continuousOn,
        congrArg _ hγ.source, congrArg _ hγ.target⟩,
      hconf_len.1, ?_, fun t ht ↦ ?_⟩
    · rw [hconf_len.2, ConformalDeformation.dist_busemann_eq,
        ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX]
      exact hpi_cd_hi.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (conformalDist_nonneg _ _ _))
    · have hlen0t := ConformalDeformation.curveLength_eq_pathIntegral
        (isConformalWeight_busemannDensity o ω ε) ht.1
        (hγ.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)) (hrect.mono le_rfl ht.2)
      have hsub_pi := pathIntegral_add ρ ht.1 ht.2 hγ.continuousOn hrect
        (busemannDensity_continuous o ω ε).continuousOn
      have htail_nn := pathIntegral_nonneg ht.2
        (hγ.continuousOn.mono (Icc_subset_Icc ht.1 le_rfl)) (hrect.mono ht.1 le_rfl)
        fun z _ ↦ (busemannDensity_pos o ω ε z).le
      have hρx_le : ρ x ≤ C₁ * ρ (γ t) := by
        have h1 := (hγ_pt (γ t) (mem_image_of_mem γ ht)).1
        have hmul := mul_le_mul_of_nonneg_left h1 hC₁_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hC₁_pos.ne', one_mul] at hmul
      have hlow33 : ρ (γ t) ≤ 2 * ε * Real.exp (10 * ε * δ) *
          boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρ) (γ t)) := by
        have h33 := le_boundaryDistCompletion_busemannDensity hδ hε o ω hncomp (γ t)
        have hmul := mul_le_mul_of_nonneg_left h33
          (by positivity : 0 ≤ 2 * ε * Real.exp (10 * ε * δ))
        have hcancel : 2 * ε * Real.exp (10 * ε * δ) *
            ((Real.exp (-10 * ε * δ) / (2 * ε)) * ρ (γ t)) = ρ (γ t) := by
          rw [show -10 * ε * δ = -(10 * ε * δ) by ring, Real.exp_neg]
          have hε0 : ε ≠ 0 := hε.ne'
          have hexp0 : Real.exp (10 * ε * δ) ≠ 0 := (Real.exp_pos _).ne'
          field_simp
        linarith
      have hcone0t : curveLength (ConformalDeformation.ofX (ρ := ρ) ∘ γ) 0 t ≤
          A₀ * boundaryDistCompletion ((ConformalDeformation.ofX (ρ := ρ) ∘ γ) t) := by
        dsimp [Function.comp]; rw [hlen0t.2]
        calc pathIntegral ρ γ 0 t
            ≤ pathIntegral ρ γ 0 1 := by linarith
          _ ≤ C₁ * (ρ x * dist x y) := hpi_hi
          _ ≤ C₁ * (ρ x * (4 + lam)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hxy (busemannDensity_pos o ω ε x).le) hC₁_pos.le
          _ ≤ C₁ * ((C₁ * ρ (γ t)) * (4 + lam)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hρx_le (by linarith)) hC₁_pos.le
          _ ≤ C₁ * ((C₁ * (2 * ε * Real.exp (10 * ε * δ) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρ) (γ t)))) * (4 + lam)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlow33 hC₁_pos.le) (by linarith)) hC₁_pos.le
          _ = ((4 + lam) * C₂ * (2 * ε * Real.exp (10 * ε * δ))) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρ) (γ t)) := by
              rw [hC₂_eq]; ring
          _ ≤ A₀ * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρ) (γ t)) :=
              mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
                (boundaryDistCompletion_nonneg _)
      exact (min_le_left _ _).trans hcone0t
  exact ⟨⟨hpi_lo, hpi_hi⟩, ⟨hcd_lo, hcd_hi⟩, ⟨hpi_cd_lo, hpi_cd_hi⟩, hunif⟩

end Lemma35

/-! ### Lemma 3.6: Coarse Quasi-Invariance of Conformal Distance -/

section Lemma36

/-- **Lemma 3.6**: for proper geodesic $\delta$-hyperbolic spaces
$X$ and $Y$, a $(1, \lambda)$-quasi-isometry $\phi : Y \to X$ with quasi-inverse $\psi : X \to Y$,
and points $x, y \in Y$ with $d_Y(x, y) \ge 2 + \lambda$, the conformal distances satisfy
$d_\epsilon(x, y) \asymp d_\epsilon(\phi(x), \phi(y))$ with explicit constants depending on
$\delta, \lambda, \epsilon$. -/
theorem conformalDist_busemannDensity_roughIsometry {X Y : Type*}
    [MetricSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {δ lam ε : ℝ} (hδX : Metric.IsDeltaHyperbolic X δ) (hδY : Metric.IsDeltaHyperbolic Y δ)
    (hε : 0 ≤ ε)
    {φ : Y → X} (hf : Metric.IsQuasiIsometry 1 lam φ)
    {ψ : X → Y} (hg : Metric.IsQuasiIsometry 1 lam ψ)
    (hψφ : ∀ y : Y, dist (ψ (φ y)) y ≤ lam)
    (o : Y) (ω : Metric.GromovBoundary o)
    {x y : Y} (hxy : 2 + lam ≤ dist x y) :
    let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω
    let C₀ : ℝ := Real.exp (10 * ε * δ + ε)
    let C_fwd : ℝ := (2 + lam) * Real.exp (ε * (2 + lam)) *
      (2 * C₀ ^ 2 * Real.exp (5 * ε * lam))
    let C_tail : ℝ := lam * Real.exp (ε * lam) * Real.exp (5 * ε * lam) *
      (2 * C₀ ^ 2 * Real.exp (2 * ε))
    let C_bwd : ℝ := Real.exp (ε * (lam + 6 * δ)) * C_fwd + 2 * C_tail
    let C : ℝ := max C_fwd C_bwd
    C⁻¹ * conformalDist (busemannDensity o ω ε) x y ≤
        conformalDist (busemannDensity (φ o) ω' ε) (φ x) (φ y) ∧
      conformalDist (busemannDensity (φ o) ω' ε) (φ x) (φ y) ≤
        C * conformalDist (busemannDensity o ω ε) x y := by
  intro ω' C₀ C_fwd C_tail C_bwd C
  let ρY := busemannDensity o ω ε
  let ρX := busemannDensity (φ o) ω' ε
  have hrough_f := isRoughIsometry_of_isQuasiIsometry hf
  have hlam : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp hrough_f).1
  have hC_fwd_pos : 0 < C_fwd := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hC_fwd_pos (le_max_left _ _)
  have hfwd : conformalDist ρX (φ x) (φ y) ≤ C_fwd * conformalDist ρY x y :=
    conformalDist_map_le_of_one_le_dist hδY hε hf o ω (by linarith)
  have hφxy : 2 ≤ dist (φ x) (φ y) := by
    have hri := (Metric.isRoughIsometry_iff.mp hrough_f).2 x y
    linarith [(abs_le.mp hri).1]
  let ω'' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg) (φ o) ω'
  let ρY' := busemannDensity (ψ (φ o)) ω'' ε
  have hbwd_raw : conformalDist ρY' (ψ (φ x)) (ψ (φ y)) ≤ C_fwd * conformalDist ρX (φ x) (φ y) :=
    conformalDist_map_le_of_one_le_dist hδX hε hg (φ o) ω' (by linarith)
  have hb_diff : ∀ z : Y, ρY z ≤ Real.exp (ε * (lam + 6 * δ)) * ρY' z := fun z ↦ by
    have habs := abs_busemannFn_quasiInverse_sub_le hδY hf hg hψφ o z ω
    rw [abs_sub_comm] at habs; exact (busemannDensity_ratio_of_abs_sub_le hε habs).2
  have hmid : conformalDist ρY (ψ (φ x)) (ψ (φ y)) ≤
      Real.exp (ε * (lam + 6 * δ)) * C_fwd * conformalDist ρX (φ x) (φ y) := by
    have h1 := conformalDist_le_of_density_le (isConformalWeight_busemannDensity o ω ε)
      (isConformalWeight_busemannDensity (ψ (φ o)) ω'' ε) (Real.exp_pos _).le hb_diff
      (ψ (φ x)) (ψ (φ y))
    exact h1.trans ((mul_le_mul_of_nonneg_left hbwd_raw (Real.exp_pos _).le).trans_eq (by ring))
  have hρX_sum : ρX (φ x) + ρX (φ y) ≤
      (2 * C₀ ^ 2 * Real.exp (2 * ε)) * conformalDist ρX (φ x) (φ y) := by
    let K_X := 2 * C₀ ^ 2 * Real.exp (2 * ε)
    have hK_pos : 0 < K_X := by positivity
    rw [← div_le_iff₀' hK_pos]
    refine le_conformalDist_of_arclength_bound
      (div_nonneg (add_nonneg (busemannDensity_pos _ _ _ _).le
        (busemannDensity_pos _ _ _ _).le) hK_pos.le)
      fun β _ _ harc harc0 harcL hdL ↦ ?_
    let Lβ := curveLength β 0 1
    let β_arc := arclengthParamOf β 0 1
    have hL2 : 2 ≤ Lβ := hφxy.trans hdL
    let M : ℕ := ⌊Lβ⌋₊
    have hM2 : 2 ≤ M := Nat.le_floor hL2
    have hM1 : 1 ≤ M := le_trans (by decide) hM2
    have hML : (M : ℝ) ≤ Lβ := Nat.floor_le (by linarith)
    have hLM : Lβ < (M : ℝ) + 1 := Nat.lt_floor_add_one Lβ
    let qβ : ℝ := Lβ / (M : ℝ)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hM1)
    have hq_nn : 0 ≤ qβ := div_nonneg (by linarith) hM_pos.le
    have hq_le : qβ ≤ 2 := by
      rw [div_le_iff₀ hM_pos]; have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1; linarith
    have hdisc := pathIntegral_harnack_discretize (isHarnackDensity_busemannDensity hδX (φ o) ω' hε)
      (busemannDensity_continuous (φ o) ω' ε) harc (by linarith) hM1 hML hLM
    have h0_mem : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hM1_mem : M - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    have hne_idx : (0 : ℕ) ≠ M - 1 := by omega
    have htwo_terms : ρX (β_arc 0) + ρX (β_arc (((M - 1 : ℕ) : ℝ) * qβ)) ≤
        ∑ i ∈ Finset.range M, ρX (β_arc ((i : ℝ) * qβ)) := by
      have hsub := Finset.add_sum_erase (Finset.range M)
        (fun i ↦ ρX (β_arc ((i : ℝ) * qβ))) h0_mem
      have hmem_er : M - 1 ∈ (Finset.range M).erase 0 :=
        Finset.mem_erase.mpr ⟨hne_idx.symm, hM1_mem⟩
      have hsub2 := Finset.add_sum_erase ((Finset.range M).erase 0)
        (fun i ↦ ρX (β_arc ((i : ℝ) * qβ))) hmem_er
      have hnonneg : 0 ≤ ∑ i ∈ ((Finset.range M).erase 0).erase (M - 1),
          ρX (β_arc ((i : ℝ) * qβ)) :=
        Finset.sum_nonneg fun i _ ↦ (busemannDensity_pos _ _ _ _).le
      simp only [Nat.cast_zero, zero_mul] at hsub; linarith
    have hlast_dist : dist (β_arc (((M - 1 : ℕ) : ℝ) * qβ)) (φ y) ≤ 2 := by
      rw [← harcL]
      have hM_sub : (((M - 1 : ℕ) : ℝ) + 1) = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM1
      have hmem1 : ((M - 1 : ℕ) : ℝ) * qβ ∈ Icc (0 : ℝ) Lβ :=
        ⟨mul_nonneg (Nat.cast_nonneg _) hq_nn,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le M 1)) hq_nn).trans_eq
            (mul_div_cancel₀ Lβ hM_pos.ne')⟩
      have hdiff : Lβ - ((M - 1 : ℕ) : ℝ) * qβ = qβ := by
        have hMq : (M : ℝ) * qβ = Lβ := mul_div_cancel₀ Lβ hM_pos.ne'; rw [← hMq, ← hM_sub]; ring
      have hlip := harc.dist_le hmem1 (right_mem_Icc.mpr (by linarith))
      rw [abs_of_nonpos (sub_nonpos.mpr (by linarith)), neg_sub, hdiff] at hlip; linarith
    have hlast_ρ : Real.exp (-2 * ε) * ρX (φ y) ≤ ρX (β_arc (((M - 1 : ℕ) : ℝ) * qβ)) := by
      obtain ⟨hlo, _⟩ := busemannDensity_ratio_le_exp_dist (φ o) ω' hε
        (β_arc (((M - 1 : ℕ) : ℝ) * qβ)) (φ y)
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (busemannDensity_pos _ _ _ _).le).trans hlo
    have hexp_ge1 : Real.exp (-2 * ε) ≤ 1 := by
      rw [show -2 * ε = -(2 * ε) by ring, Real.exp_neg]
      exact inv_le_one_of_one_le₀ (Real.one_le_exp (by linarith))
    have hsum_ge : Real.exp (-2 * ε) * (ρX (φ x) + ρX (φ y)) ≤
        ∑ i ∈ Finset.range M, ρX (β_arc ((i : ℝ) * qβ)) := by
      rw [mul_add, ← harc0]
      have h0_le : Real.exp (-2 * ε) * ρX (β_arc 0) ≤ ρX (β_arc 0) :=
        mul_le_of_le_one_left (busemannDensity_pos _ _ _ _).le hexp_ge1
      linarith
    rw [div_le_iff₀' hK_pos]
    have hmul := mul_le_mul_of_nonneg_left hdisc.1 (by positivity : 0 ≤ K_X)
    have hK_cancel : K_X * (2 * C₀ ^ 2)⁻¹ = Real.exp (2 * ε) := by
      dsimp [K_X]; rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [← mul_assoc, hK_cancel] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos (2 * ε)).le
    rw [← mul_assoc, ← Real.exp_add, show 2 * ε + -2 * ε = 0 by ring,
      Real.exp_zero, one_mul] at hmul2
    linarith
  have hshort_pt : ∀ z : Y, conformalDist ρY z (ψ (φ z)) ≤
      lam * Real.exp (ε * lam) * Real.exp (5 * ε * lam) * ρX (φ z) := by
    intro z
    have hdist_z : dist z (ψ (φ z)) ≤ lam := by rw [dist_comm]; exact hψφ z
    have hexp1 : Real.exp (ε * dist z (ψ (φ z))) ≤ Real.exp (ε * lam) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexp_z : Real.exp (ε * dist z (ψ (φ z))) * dist z (ψ (φ z)) ≤
        lam * Real.exp (ε * lam) :=
      (mul_le_mul hexp1 hdist_z dist_nonneg (Real.exp_pos _).le).trans_eq (by ring)
    have hρz : ρY z ≤ Real.exp (5 * ε * lam) * ρX (φ z) := by
      have hb := busemannDensity_ratio_of_abs_sub_le (C := 5 * lam) hε
        (abs_busemannFn_sub_map_le hf o z ω)
      exact (by ring_nf : Real.exp (5 * ε * lam) = Real.exp (ε * (5 * lam))) ▸ hb.2
    calc conformalDist ρY z (ψ (φ z))
        ≤ Real.exp (ε * dist z (ψ (φ z))) * dist z (ψ (φ z)) * ρY z :=
          conformalDist_le_of_isGeodesicSpace o ω hε z (ψ (φ z))
      _ ≤ (lam * Real.exp (ε * lam)) * (Real.exp (5 * ε * lam) * ρX (φ z)) :=
          mul_le_mul hexp_z hρz (busemannDensity_pos _ _ _ _).le (by positivity)
      _ = lam * Real.exp (ε * lam) * Real.exp (5 * ε * lam) * ρX (φ z) := by ring
  have hshort_x : conformalDist ρY x (ψ (φ x)) ≤ C_tail * conformalDist ρX (φ x) (φ y) := by
    have hρx_sum : ρX (φ x) ≤ (2 * C₀ ^ 2 * Real.exp (2 * ε)) * conformalDist ρX (φ x) (φ y) := by
      linarith [(busemannDensity_pos (φ o) ω' ε (φ y)).le]
    exact (hshort_pt x).trans
      ((mul_le_mul_of_nonneg_left hρx_sum (by positivity)).trans_eq (by dsimp [C_tail]; ring))
  have hshort_y : conformalDist ρY (ψ (φ y)) y ≤ C_tail * conformalDist ρX (φ x) (φ y) := by
    rw [conformalDist_def, conformalEDist_comm, ← conformalDist_def]
    have hρy_sum : ρX (φ y) ≤ (2 * C₀ ^ 2 * Real.exp (2 * ε)) * conformalDist ρX (φ x) (φ y) := by
      linarith [(busemannDensity_pos (φ o) ω' ε (φ x)).le]
    exact (hshort_pt y).trans
      ((mul_le_mul_of_nonneg_left hρy_sum (by positivity)).trans_eq (by dsimp [C_tail]; ring))
  have htri1 := dist_triangle (ConformalDeformation.ofX (ρ := ρY) x)
    (ConformalDeformation.ofX (ρ := ρY) (ψ (φ x)))
    (ConformalDeformation.ofX (ρ := ρY) y)
  have htri2 := dist_triangle (ConformalDeformation.ofX (ρ := ρY) (ψ (φ x)))
    (ConformalDeformation.ofX (ρ := ρY) (ψ (φ y)))
    (ConformalDeformation.ofX (ρ := ρY) y)
  change conformalDist ρY x y ≤
    conformalDist ρY x (ψ (φ x)) + conformalDist ρY (ψ (φ x)) y at htri1
  change conformalDist ρY (ψ (φ x)) y ≤
    conformalDist ρY (ψ (φ x)) (ψ (φ y)) + conformalDist ρY (ψ (φ y)) y at htri2
  have hbwd : conformalDist ρY x y ≤ C_bwd * conformalDist ρX (φ x) (φ y) := by
    dsimp [C_bwd]; linarith
  refine ⟨?_, hfwd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (conformalDist_nonneg _ _ _))⟩
  have h1 : C⁻¹ * conformalDist ρY x y ≤ C⁻¹ * (C * conformalDist ρX (φ x) (φ y)) :=
    mul_le_mul_of_nonneg_left
      (hbwd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (conformalDist_nonneg _ _ _)))
      (inv_nonneg.mpr hC_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul] at h1

end Lemma36

/-! ### Half-Line $[0, \infty)$ Erratum Counterexamples for Lemmas 3.3(1) and 3.5(b) -/

noncomputable section HalfLineCounterexample

/-- The nonnegative Euclidean half-line $[0, \infty) \subseteq \mathbb{R}$, a proper geodesic
$0$-hyperbolic space whose Gromov boundary is a singleton $\{+\infty\}$. -/
abbrev HalfLine : Type := Set.Ici (0 : ℝ)

/-- Basepoint $0 \in [0, \infty)$. -/
def halfLineZero : HalfLine := ⟨0, le_rfl⟩

/-- Canonical affine geodesic segment joining $x$ to $y$ in $[0, \infty)$. -/
def halfLineSegment (x y : HalfLine) (t : ℝ) : HalfLine :=
  let s : ℝ := projIcc (0 : ℝ) 1 zero_le_one t
  ⟨x.1 + s * (y.1 - x.1), by
    change 0 ≤ x.1 + s * (y.1 - x.1)
    obtain ⟨hs0, hs1⟩ := (projIcc (0 : ℝ) 1 zero_le_one t).2
    exact (add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) x.2) (mul_nonneg hs0 y.2)).trans_eq
      (by dsimp [s]; ring)⟩

/-- `HalfLine` is a geodesic metric space via `halfLineSegment`. -/
theorem isGeodesicSegment_halfLineSegment (x y : HalfLine) :
    TauCeti.IsGeodesicSegment (halfLineSegment x y) x y where
  source := by
    ext
    simp [halfLineSegment]
  target := by
    ext
    simp [halfLineSegment]
  dist_eq s hs t ht := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
    dsimp only [halfLineSegment]
    rw [projIcc_of_mem zero_le_one hs, projIcc_of_mem zero_le_one ht,
      show (x.1 + s * (y.1 - x.1)) - (x.1 + t * (y.1 - x.1)) = (s - t) * (y.1 - x.1) by ring,
      abs_mul, abs_sub_comm x.1 y.1]

instance instIsGeodesicSpaceHalfLine : TauCeti.IsGeodesicSpace HalfLine :=
  ⟨fun x y ↦ ⟨halfLineSegment x y, isGeodesicSegment_halfLineSegment x y⟩⟩

/-- `HalfLine` is Gromov $0$-hyperbolic. -/
theorem isDeltaHyperbolic_halfLine : Metric.IsDeltaHyperbolic HalfLine 0 :=
  Metric.isDeltaHyperbolic_real_zero.subtype (Set.Ici (0 : ℝ))

/-- Natural-number ray sequence $n \mapsto n$ in $[0, \infty)$. -/
def halfLineNatSeq (n : ℕ) : HalfLine := ⟨(n : ℝ), Nat.cast_nonneg n⟩

/-- `halfLineNatSeq` is a Gromov sequence in $[0, \infty)$ based at $0$. -/
lemma isGromovSeq_halfLineNatSeq :
    Metric.IsGromovSeq halfLineZero halfLineNatSeq := fun M ↦ by
  obtain ⟨N, hN⟩ := exists_nat_ge M
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmR : M ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
  have hnR : M ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
  rw [Metric.gromovProduct_eq]
  have hd1 : dist halfLineZero (halfLineNatSeq m) = (m : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [halfLineZero, halfLineNatSeq]
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
  have hd2 : dist halfLineZero (halfLineNatSeq n) = (n : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [halfLineZero, halfLineNatSeq]
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  have hd3 : dist (halfLineNatSeq m) (halfLineNatSeq n) = |(m : ℝ) - (n : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]; rfl
  rw [hd1, hd2, hd3]
  rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmn)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hnm)]; linarith

/-- The unique Gromov boundary point $+\infty \in \partial_\infty [0, \infty)$. -/
def halfLineInfty : Metric.GromovBoundary halfLineZero :=
  Metric.GromovBoundary.mk halfLineNatSeq isGromovSeq_halfLineNatSeq

/-- Exact Busemann function $b_{+\infty, 0}(x) = -x$ on $[0, \infty)$. -/
theorem busemannFn_halfLineInfty (x : HalfLine) :
    busemannFn halfLineZero halfLineInfty x = -x.1 := by
  obtain ⟨N, hN⟩ := abs_busemannFn_sub_dist_sub_le isDeltaHyperbolic_halfLine halfLineZero x
    isGromovSeq_halfLineNatSeq rfl
  let n : ℕ := max N (⌈x.1⌉₊ + 1)
  have hn_ge : N ≤ n := le_max_left _ _
  have hx_le : x.1 ≤ (n : ℝ) :=
    (Nat.le_ceil x.1).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans (le_max_right _ _)))
  have h1 := hN n hn_ge
  rw [mul_zero] at h1
  have hd1 : dist x (halfLineNatSeq n) = (n : ℝ) - x.1 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [halfLineNatSeq]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx_le)]
  have hd2 : dist halfLineZero (halfLineNatSeq n) = (n : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [halfLineZero, halfLineNatSeq]
    rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [hd1, hd2, abs_nonpos_iff, sub_eq_zero] at h1
  change busemannFn halfLineZero halfLineInfty x = (n : ℝ) - x.1 - (n : ℝ) at h1
  linarith

/-- Exact Busemann conformal density $\rho_\epsilon(x) = e^{\epsilon x}$ on $[0, \infty)$. -/
theorem busemannDensity_halfLineInfty (ε : ℝ) (x : HalfLine) :
    busemannDensity halfLineZero halfLineInfty ε x = Real.exp (ε * x.1) := by
  rw [busemannDensity_apply, busemannFn_halfLineInfty]; ring_nf

private lemma dist_le_conformalDist_halfLine {ε : ℝ} (hε : 0 ≤ ε) (x y : HalfLine) :
    dist x y ≤ conformalDist (busemannDensity halfLineZero halfLineInfty ε) x y := by
  let ρ := busemannDensity halfLineZero halfLineInfty ε
  have hρ_ge1 : ∀ z : HalfLine, 1 ≤ ρ z := fun z ↦ by
    change 1 ≤ busemannDensity halfLineZero halfLineInfty ε z
    rw [busemannDensity_halfLineInfty]
    exact Real.one_le_exp (mul_nonneg hε z.2)
  have hed : ENNReal.ofReal (dist x y) ≤ conformalEDist ρ x y := by
    refine le_iInf fun γ ↦ le_iInf fun hγ ↦ le_iInf fun hrect ↦ ENNReal.ofReal_le_ofReal ?_
    have hlen : dist x y ≤ curveLength γ 0 1 := by
      rw [← hγ.source, ← hγ.target]
      exact dist_le_curveLength zero_le_one hrect
    have hpi := const_mul_le_pathIntegral (m := 1) zero_le_one hγ.continuousOn hrect
      (busemannDensity_continuous halfLineZero halfLineInfty ε).continuousOn
      (fun z _ ↦ hρ_ge1 z)
    linarith
  have htoR := ENNReal.toReal_mono (conformalEDist_lt_top ρ x y).ne hed
  rwa [ENNReal.toReal_ofReal dist_nonneg, ← conformalDist_def] at htoR

/-- For every $\epsilon \ge 0$, the Busemann conformal deformation of $[0, \infty)$ with respect to
$+\infty$ is a complete metric space (`\label{allu_jose_004_010}` erratum witness). -/
theorem completeSpace_conformalDeformation_halfLine {ε : ℝ} (hε : 0 ≤ ε) :
    CompleteSpace (ConformalDeformation (busemannDensity halfLineZero halfLineInfty ε)) := by
  let ρ := busemannDensity halfLineZero halfLineInfty ε
  have _ : CompleteSpace HalfLine := isClosed_Ici.isComplete.completeSpace_coe
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_base : CauchySeq (fun n ↦ (u n).toX) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro r hr
    obtain ⟨N, hN⟩ := hu r hr
    exact ⟨N, fun m hm n hn ↦ (dist_le_conformalDist_halfLine hε _ _).trans_lt (hN m hm n hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu_base
  refine ⟨ConformalDeformation.ofX x, ?_⟩
  have hcont : Continuous (ConformalDeformation.ofX : HalfLine → ConformalDeformation ρ) :=
    (ConformalDeformation.homeomorphOfIsLengthSpace
      (isConformalWeight_busemannDensity halfLineZero halfLineInfty ε)).continuous
  simpa only [Function.comp_def, ConformalDeformation.ofX_toX] using
    (hcont.tendsto x).comp hx

/-- On $[0, \infty)$ with $\epsilon \ge 0$, the metric boundary distance in the completion of
$Y_\epsilon$ vanishes identically. -/
theorem boundaryDistCompletion_conformalDeformation_halfLine_eq_zero {ε : ℝ} (hε : 0 ≤ ε)
    (x : HalfLine) :
    boundaryDistCompletion
      (ConformalDeformation.ofX (ρ := busemannDensity halfLineZero halfLineInfty ε) x) = 0 := by
  have := completeSpace_conformalDeformation_halfLine hε
  exact boundaryDistCompletion_eq_zero_of_completeSpace _

/-- **Erratum counterexample for Lemma 3.3(1)** (Section 3, lines 452–457 of `arXiv:2510.11114v1`):
on the proper geodesic $0$-hyperbolic space $Y = [0, \infty)$ (`HalfLine`) with $\epsilon > 0$,
there is no positive constant $c > 0$ (in particular not $(2\epsilon)^{-1} e^{-10\epsilon\delta}$
at $\delta = 0$) satisfying $c \, \rho_\epsilon(x) \le \delta_\epsilon(x)$, because $Y_\epsilon$ is
complete and $\delta_\epsilon(x) = 0$. -/
theorem not_le_boundaryDistCompletion_busemannDensity_halfLine {ε : ℝ} (hε : 0 < ε)
    (x : HalfLine) :
    ¬ ((Real.exp (-10 * ε * 0) / (2 * ε)) *
          busemannDensity halfLineZero halfLineInfty ε x ≤
        boundaryDistCompletion
          (ConformalDeformation.ofX
            (ρ := busemannDensity halfLineZero halfLineInfty ε) x)) := by
  rw [boundaryDistCompletion_conformalDeformation_halfLine_eq_zero hε.le]
  have hpos : 0 < (Real.exp (-10 * ε * 0) / (2 * ε)) *
      busemannDensity halfLineZero halfLineInfty ε x :=
    mul_pos (div_pos (Real.exp_pos _) (by positivity))
      (busemannDensity_pos halfLineZero halfLineInfty ε x)
  exact not_le.mpr hpos

/-- **Erratum counterexample for Lemma 3.5(b)** (Section 3, lines 566–572 of `arXiv:2510.11114v1`):
on the proper geodesic $0$-hyperbolic space $Y = [0, \infty)$ (`HalfLine`), the geodesic segment
joining $x = 0$ and $y = 1$ satisfies $d_Y(x, y) = 1 \le 4 + \lambda$ for every $\lambda \ge 0$,
yet for every $\epsilon > 0$ and every $A \in \mathbb{R}$, its pushforward to $Y_\epsilon$ is not
an $A$-uniform curve in $Y_\epsilon$. -/
theorem not_isUniformCurveInSpace_conformalDeformation_halfLine {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    let ρ := busemannDensity halfLineZero halfLineInfty ε
    let x : HalfLine := halfLineZero
    let y : HalfLine := ⟨1, zero_le_one⟩
    ¬ IsUniformCurveInSpace A
        (ConformalDeformation.ofX (ρ := ρ) ∘ halfLineSegment x y)
        (ConformalDeformation.ofX (ρ := ρ) x)
        (ConformalDeformation.ofX (ρ := ρ) y) := by
  intro ρ x y hunif
  obtain ⟨hA, _, hrect, _, hcone⟩ := hunif
  have ht_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcone_mid := hcone (1 / 2) ht_mem
  rw [Function.comp_apply, boundaryDistCompletion_conformalDeformation_halfLine_eq_zero hε.le,
    mul_zero] at hcone_mid
  let m : HalfLine := halfLineSegment x y (1 / 2)
  have hm_val : m.1 = 1 / 2 := by
    dsimp [m, halfLineSegment, x, y, halfLineZero]
    rw [projIcc_of_mem zero_le_one ht_mem]
    ring
  have hlen1 : (1 / 2 : ℝ) ≤ curveLength (ConformalDeformation.ofX (ρ := ρ) ∘ halfLineSegment x y)
      0 (1 / 2) := by
    have hd : dist (ConformalDeformation.ofX (ρ := ρ) x) (ConformalDeformation.ofX (ρ := ρ) m) ≤
        curveLength (ConformalDeformation.ofX (ρ := ρ) ∘ halfLineSegment x y) 0 (1 / 2) := by
      have hsrc : (ConformalDeformation.ofX (ρ := ρ) ∘ halfLineSegment x y) 0 =
          ConformalDeformation.ofX (ρ := ρ) x :=
        congrArg _ (isGeodesicSegment_halfLineSegment x y).source
      rw [← hsrc]
      exact dist_le_curveLength (by norm_num) (hrect.mono le_rfl (by norm_num))
    have hd_lo : (1 / 2 : ℝ) ≤ dist x m := by
      change (1 / 2 : ℝ) ≤ |x.1 - m.1|
      rw [hm_val]; dsimp [x, halfLineZero]; norm_num
    exact (hd_lo.trans (dist_le_conformalDist_halfLine hε.le x m)).trans hd
  have hlen2 : (1 / 2 : ℝ) ≤ curveLength (ConformalDeformation.ofX (ρ := ρ) ∘ halfLineSegment x y)
      (1 / 2) 1 := by
    have hd : dist (ConformalDeformation.ofX (ρ := ρ) m) (ConformalDeformation.ofX (ρ := ρ) y) ≤
        curveLength (ConformalDeformation.ofX (ρ := ρ) ∘ halfLineSegment x y) (1 / 2) 1 := by
      have htgt : (ConformalDeformation.ofX (ρ := ρ) ∘ halfLineSegment x y) 1 =
          ConformalDeformation.ofX (ρ := ρ) y :=
        congrArg _ (isGeodesicSegment_halfLineSegment x y).target
      rw [← htgt]
      exact dist_le_curveLength (by norm_num) (hrect.mono (by norm_num) le_rfl)
    have hd_lo : (1 / 2 : ℝ) ≤ dist m y := by
      change (1 / 2 : ℝ) ≤ |m.1 - y.1|
      rw [hm_val]; dsimp [y]; norm_num
    exact (hd_lo.trans (dist_le_conformalDist_halfLine hε.le m y)).trans hd
  linarith [le_min hlen1 hlen2]

end HalfLineCounterexample

end Papers.arxiv_2510_11114
