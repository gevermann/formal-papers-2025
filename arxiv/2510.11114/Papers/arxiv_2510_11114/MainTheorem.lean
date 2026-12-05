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

public import PaperLib.Topology.MetricSpace.GromovBoundary.VisualMetric
public import Papers.arxiv_2510_11114.PiecewiseGeodesic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Uniformization Invariance Theorem Under Rough Isometries

This module formalizes Section 4 (`\label{allu_jose_004_024a}`, Theorem 4.1
`\label{allu_jose_004_024}`) of Vasudevarao Allu and Alan P Jose, *Rough isometry between Gromov
hyperbolic spaces and unbounded uniformization* (`arXiv:2510.11114v1`):

- **Main theorem (`roughIsometry_preserves_isUniformMetricSpace`, Theorem 4.1)**: if
  $\phi : Y \to X$ is a $\lambda$-rough isometry between proper geodesic Gromov hyperbolic spaces
  $(X, d_X)$ and $(Y, d_Y)$, $\omega \in \partial_\infty Y$ with $\omega' = \phi(\omega)$, $X$ is
  $K$-roughly starlike with respect to $\omega'$, and $(X_\epsilon, d_\epsilon)$ ($\epsilon > 0$) is
  an $A$-uniform metric space, then $(Y_\epsilon, d_\epsilon)$ is an $A'$-uniform metric space for
  an explicit constant $A'$ depending only on $A, \epsilon, \lambda, \delta, K$.
- **Non-vacuity witness (`isUniformMetricSpace_conformalDeformation_real_one`)**: explicit
  instantiation on $\mathbb{R}$ at $\epsilon = 1$ verifying joint satisfiability of all hypotheses
  of Theorem 4.1 on a non-complete conformal deformation.

## Main declarations

- `roughIsometry_preserves_isUniformMetricSpace`: Theorem 4.1, preservation of Busemann
  conformal uniformity under rough
  isometries.
- `Papers.arxiv_2510_11114.roughIsometry_isRoughlyStarlike_iff`,
  `Papers.arxiv_2510_11114.roughIsometry_isUniformMetricSpace_iff`: bidirectional equivalence of
  rough starlikeness and simultaneous Busemann conformal uniformity
  (Abstract, line 58 of `arXiv:2510.11114v1`).
- `Papers.arxiv_2510_11114.isRoughlyStarlike_real_posInfReal`,
  `Papers.arxiv_2510_11114.isUniformMetricSpace_conformalDeformation_real_one`: concrete
  intended-domain non-vacuity witness on $\mathbb{R}$ with $\epsilon = 1$.

## Source correspondence

Read against the compiled TeX source in `arXiv:2510.11114v1`:

- Section 4 (`\label{allu_jose_004_024a}`, lines 716–718) and Abstract (line 58):
  `roughIsometry_isRoughlyStarlike_iff`, `roughIsometry_isUniformMetricSpace_iff`.
- Theorem 4.1 (`\label{allu_jose_004_024}`, `\eqref{allu_jose_004_025}`):
  `roughIsometry_preserves_isUniformMetricSpace`.

## Formalization Notes

- **Section 4, line 756 (`arXiv:2510.11114v1`)**: For $q = L / N$ with $N = \lfloor L \rfloor$, the
  step bound is $q \le 2$ (rather than $q \le 1$), so the endpoint geodesic distances satisfy
  $d_Y(x, \phi^{-1}(b_1)) \le 2 + 2\lambda$ and $d_Y(y, \phi^{-1}(b_{N-1})) \le 2 + 2\lambda$
  (printed as $1 + 2\lambda$). Using the uniform short-geodesic bound with threshold $2 + 2\lambda$
  validates all steps $0 \le i \le N - 1$ for every $\lambda \ge 0$.
-/

@[expose] public section

namespace Papers.arxiv_2510_11114

open Filter MeasureTheory Set Topology
open scoped ENNReal

private lemma integral_sum_adjacent {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (m : ℕ) (w : ℕ → ℝ) (hw_mono : Monotone w)
    (hw_mem : ∀ j ≤ m, w j ∈ Icc a b) :
    (∑ j ∈ Finset.range m, ∫ t in (w j)..(w (j + 1)), f t) = ∫ t in (w 0)..(w m), f t := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (fun j hj ↦ hw_mem j (Nat.le_succ_of_le hj))]
    have h0k := hw_mono (Nat.zero_le k); have hkk1 := hw_mono (Nat.le_succ k)
    have hab := (hw_mem 0 (Nat.zero_le _)).1.trans (h0k.trans (hw_mem k (Nat.le_succ k)).2)
    refine intervalIntegral.integral_add_adjacent_intervals (hf.mono_set ?_) (hf.mono_set ?_)
    · rw [uIcc_of_le h0k, uIcc_of_le hab]
      exact Icc_subset_Icc (hw_mem 0 (Nat.zero_le _)).1 (hw_mem k (Nat.le_succ k)).2
    · rw [uIcc_of_le hkk1, uIcc_of_le hab]
      exact Icc_subset_Icc (hw_mem k (Nat.le_succ k)).1 (hw_mem (k + 1) le_rfl).2

private lemma continuousOn_curveLength_from {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hcont : ContinuousOn γ (Icc a b)) (hrect : IsRectifiableOn γ a b) :
    ContinuousOn (fun t : ℝ ↦ curveLength γ a t) (Icc a b) := by
  have hbv : BoundedVariationOn γ (Icc a b) := isRectifiableOn_iff.mp hrect
  intro x hx; have hleft : Tendsto (fun y : ℝ ↦ curveLength γ a y) (𝓝[Icc a b ∩ Iio x] x)
      (𝓝 (curveLength γ a x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_left ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht; have hdiff := (tendsto_const_nhds (x := curveLength γ a x)).sub
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [inter_eq_right.mpr (Icc_subset_Icc hy.1.1 hx.2)])))
    simp only [Function.comp_apply, ENNReal.toReal_zero, sub_zero] at hdiff; refine hdiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hadd := curveLength_add hy.1.1 hy.2.le (hrect.mono le_rfl hx.2)
    rw [curveLength_def γ y x] at hadd; linarith
  have hright : Tendsto (fun y : ℝ ↦ curveLength γ a y) (𝓝[Icc a b ∩ Ioi x] x)
      (𝓝 (curveLength γ a x)) := by
    have ht := hbv.tendsto_eVariationOn_Icc_right ((hcont x hx).mono inter_subset_left) hx
    rw [edist_self] at ht; have hsum := (tendsto_const_nhds (x := curveLength γ a x)).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.1.2)])))
    simp only [Function.comp_apply, ENNReal.toReal_zero, add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact curveLength_add hx.1 hy.2.le (hrect.mono le_rfl hy.1.2)
  have hunion : Icc a b = (Icc a b ∩ Iio x) ∪ ({x} ∪ (Icc a b ∩ Ioi x)) := by
    ext y; simp only [mem_Icc, mem_union, mem_inter_iff, mem_Iio, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨hya, hyb⟩ ↦ by
      rcases lt_trichotomy y x with h | rfl | h
      exacts [Or.inl ⟨⟨hya, hyb⟩, h⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨⟨hya, hyb⟩, h⟩)],
      fun h ↦ by rcases h with ⟨hy, _⟩ | rfl | ⟨hy, _⟩; exacts [hy, hx, hy]⟩
  rw [ContinuousWithinAt, hunion, nhdsWithin_union, nhdsWithin_union, tendsto_sup, tendsto_sup]
  exact ⟨hleft, by rw [nhdsWithin_singleton]; exact tendsto_pure_nhds _ x, hright⟩

/-! ### Main Theorem (`Theorem 4.1`) -/

section MainTheorem

/-- **Theorem 4.1**: let $\phi : Y \to X$ be a $\lambda$-rough
isometry between proper geodesic Gromov hyperbolic spaces $(X, d_X)$ and $(Y, d_Y)$, let
$\omega \in \partial_\infty Y$, and let $\omega' = \phi(\omega) \in \partial_\infty X$. If $X$ is
roughly starlike with respect to $\omega'$ and $\epsilon > 0$ is such that
$(X_\epsilon, d_\epsilon)$ is a uniform metric space, then $(Y_\epsilon, d_\epsilon)$ is also a
uniform metric space. -/
theorem roughIsometry_preserves_isUniformMetricSpace {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {lam K ε : ℝ} {φ : Y → X} (hφ : Metric.IsQuasiIsometry 1 lam φ)
    (o : Y) (ω : Metric.GromovBoundary o)
    (hstarX : IsRoughlyStarlike (φ o) K
      (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω))
    (hε : 0 < ε)
    {A : ℝ}
    (hunifX : IsUniformMetricSpace
      (ConformalDeformation
        (busemannDensity (φ o) (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω) ε))
      A) :
    ∃ A' : ℝ, IsUniformMetricSpace (ConformalDeformation (busemannDensity o ω ε)) A' := by
  classical
  obtain ⟨⟨δX, hδX_raw⟩⟩ := ‹Metric.IsGromovHyperbolic X›
  obtain ⟨⟨δY, hδY_raw⟩⟩ := ‹Metric.IsGromovHyperbolic Y›
  let δ : ℝ := max δX δY
  have hδX : Metric.IsDeltaHyperbolic X δ := hδX_raw.mono (le_max_left _ _)
  have hδY : Metric.IsDeltaHyperbolic Y δ := hδY_raw.mono (le_max_right _ _)
  let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω
  let ρY := busemannDensity o ω ε
  let ρX := busemannDensity (φ o) ω' ε
  obtain ⟨hlocX, hncompX, hA1, hunifX_curve⟩ := hunifX
  have hlocY : LocallyCompactSpace (ConformalDeformation ρY) :=
    ConformalDeformation.instLocallyCompactSpaceBusemann o ω ε
  have hncompY : ¬ CompleteSpace (ConformalDeformation ρY) :=
    not_completeSpace_conformalDeformation_of_quasiIsometry hδX hε hφ o ω hncompX
  obtain ⟨ψ, hg_raw, hφψ_raw_raw, hψφ_raw⟩ := hφ.exists_quasiInverse
  have hlam0 : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hφ)).1
  let lam' : ℝ := 3 * lam
  have hlam : 0 ≤ lam' := by dsimp [lam']; linarith
  have hf : Metric.IsQuasiIsometry 1 lam' φ := hφ.mono le_rfl (by dsimp [lam']; linarith)
  have hg : Metric.IsQuasiIsometry 1 lam' ψ := by
    dsimp [lam']; convert hg_raw using 2; ring
  have hφψ : ∀ x : X, dist (φ (ψ x)) x ≤ lam' := fun x ↦ by
    have h1 := hφψ_raw_raw x; dsimp [lam']; linarith
  have hψφ : ∀ y : Y, dist (ψ (φ y)) y ≤ lam' := fun y ↦ by
    have h1 := hψφ_raw y; dsimp [lam']; linarith
  let ω'' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg) (φ o) ω'
  -- Explicit uniformity constants from Lemmas 3.2, 3.3, 3.4, 3.5, 3.6
  let C₀ : ℝ := Real.exp (10 * ε * δ + ε)
  let C_disc : ℝ := 2 * C₀ ^ 2 * Real.exp (5 * ε * lam')
  let C_fwd36 : ℝ := (2 + lam') * Real.exp (ε * (2 + lam')) * C_disc
  let C_tail36 : ℝ := lam' * Real.exp (ε * lam') * Real.exp (5 * ε * lam') *
    (2 * C₀ ^ 2 * Real.exp (2 * ε))
  let C_bwd36 : ℝ := Real.exp (ε * (lam' + 6 * δ)) * C_fwd36 + 2 * C_tail36
  let C₃₆ : ℝ := max C_fwd36 C_bwd36
  let C_bwd34 : ℝ := (1 + lam' * Real.exp (ε * lam') * 2 * ε * Real.exp (10 * ε * δ)) *
    Real.exp (ε * (lam' + 6 * δ)) * C_fwd36
  let C₃₄ : ℝ := max C_fwd36 C_bwd34
  let M_step : ℝ := 2 + 2 * lam'
  let C_seg : ℝ := M_step * Real.exp (ε * M_step)
  let C_seg2 : ℝ := M_step * Real.exp (2 * ε * M_step)
  let C_end : ℝ := Real.exp (ε * lam')
  let C_qi : ℝ := Real.exp (ε * (lam' + 6 * δ))
  let C_low33 : ℝ := 2 * ε * Real.exp (10 * ε * δ)
  let C₂_35 : ℝ := Real.exp (2 * ε * (4 + lam'))
  let A_short : ℝ := max 1 (max C₂_35 ((4 + lam') * C₂_35 * C_low33))
  let A_qc : ℝ := C_seg * max 1 C_end * (C_qi * (C_disc * (A * C₃₆)))
  let A_dc_end : ℝ := C_seg2 * C_low33
  let C_bd_ratio : ℝ := C₃₄ * (1 + C_seg * C_low33) +
    lam' * Real.exp (ε * lam') * Real.exp (6 * ε * lam') * Real.exp (ε * M_step) * C_low33
  let A_dc_mid : ℝ :=
    C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * (C₀ ^ 3 * (A * C_bd_ratio))) +
      C_seg2 * C_low33
  let A' : ℝ := max A_short (max A_qc (max A_dc_end A_dc_mid)) + K
  have hK : 0 ≤ K := hstarX.1
  have hA_short_ge1 : 1 ≤ A_short := le_max_left _ _
  have hA'_ge1 : 1 ≤ A' := by
    have h1 : A_short ≤ max A_short (max A_qc (max A_dc_end A_dc_mid)) := le_max_left _ _
    dsimp [A']; linarith
  refine ⟨A', hlocY, hncompY, hA'_ge1, fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x₀ : Y, ConformalDeformation.ofX x₀ = x := ⟨x.toX, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y₀ : Y, ConformalDeformation.ofX y₀ = y := ⟨y.toX, rfl⟩
  by_cases hxy_short : dist x y ≤ 4 + lam'
  · -- Case 1: d_Y(x, y) ≤ 4 + lam' (Lemma 3.5)
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
    obtain ⟨_, _, _, hunif_γ⟩ :=
      geodesicSegment_conformal_estimates hδY hlam hε o ω hncompY hxy_short hγ
    have hA_le : A_short ≤ A' := by
      have h1 : A_short ≤ max A_short (max A_qc (max A_dc_end A_dc_mid)) := le_max_left _ _
      dsimp [A']; linarith
    exact ⟨ConformalDeformation.ofX (ρ := ρY) ∘ γ, hunif_γ.mono hA_le⟩
  · -- Case 2: 4 + lam' < d_Y(x, y)
    push Not at hxy_short
    have hxy_ge2 : 2 + lam' ≤ dist x y := by linarith
    have hφxy_ge4 : 4 ≤ dist (φ x) (φ y) := by
      have hri := (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hf)).2 x y
      linarith [(abs_le.mp hri).1]
    obtain ⟨γ_raw, hγ_raw⟩ := hunifX_curve (ConformalDeformation.ofX (φ x))
      (ConformalDeformation.ofX (φ y))
    obtain ⟨_, hγ_raw_join, hγ_raw_rectX, hγ_raw_lenX, hγ_raw_coneX⟩ := hγ_raw
    let γ₀ : ℝ → X := ConformalDeformation.toX (ρ := ρX) ∘ γ_raw
    have hγ₀_cont : ContinuousOn γ₀ (Icc 0 1) :=
      (ConformalDeformation.homeomorphOfIsGeodesicSpace
        (isConformalWeight_busemannDensity (φ o) ω' ε)).symm.continuous.comp_continuousOn
        hγ_raw_join.continuousOn
    have hγ₀_join : TauCeti.IsCurveJoining γ₀ (φ x) (φ y) :=
      ⟨hγ₀_cont, congrArg ConformalDeformation.toX hγ_raw_join.source,
        congrArg ConformalDeformation.toX hγ_raw_join.target⟩
    have hγ₀_rect : IsRectifiableOn γ₀ 0 1 :=
      isRectifiableOn_of_conformalDeformation (isConformalWeight_busemannDensity (φ o) ω' ε)
        hγ₀_cont hγ_raw_rectX
    let L : ℝ := curveLength γ₀ 0 1
    let γ : ℝ → X := arclengthParamOf γ₀ 0 1
    obtain ⟨harc, harc0, harcL, _⟩ :=
      isArclengthParam_arclengthParamOf zero_le_one hγ₀_join.continuousOn hγ₀_rect
    rw [hγ₀_join.source] at harc0
    rw [hγ₀_join.target] at harcL
    have hL_ge4 : 4 ≤ L := hφxy_ge4.trans
      (by simpa only [hγ₀_join.source, hγ₀_join.target] using
        dist_le_curveLength zero_le_one hγ₀_rect)
    let N : ℕ := ⌊L⌋₊
    have hN4 : 4 ≤ N := Nat.le_floor hL_ge4
    have hN1 : 1 ≤ N := le_trans (by decide) hN4
    have hNL : (N : ℝ) ≤ L := Nat.floor_le (by linarith)
    have hLN : L < (N : ℝ) + 1 := Nat.lt_floor_add_one L
    let q : ℝ := L / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN1)
    have hq_ge1 : 1 ≤ q := (one_le_div hN_pos).mpr hNL
    have hq_le2 : q ≤ 2 := by
      rw [div_le_iff₀ hN_pos]; have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith
    let b : ℕ → X := fun i ↦ γ ((i : ℝ) * q)
    have hb0 : b 0 = φ x := by dsimp [b]; rw [Nat.cast_zero, zero_mul]; exact harc0
    have hbN : b N = φ y := by
      dsimp [b, q]; rw [mul_div_cancel₀ L hN_pos.ne']; exact harcL
    have hb_step : ∀ k < N, dist (b k) (b (k + 1)) ≤ 2 := by
      intro k hk
      have hmem1 : (k : ℝ) * q ∈ Icc (0 : ℝ) L :=
        ⟨mul_nonneg (Nat.cast_nonneg k) (by linarith),
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.le) (by linarith)).trans_eq
            (mul_div_cancel₀ L hN_pos.ne')⟩
      have hmem2 : ((k + 1 : ℕ) : ℝ) * q ∈ Icc (0 : ℝ) L :=
        ⟨mul_nonneg (Nat.cast_nonneg (k + 1)) (by linarith),
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by linarith)).trans_eq
            (mul_div_cancel₀ L hN_pos.ne')⟩
      have hlip := harc.dist_le hmem1 hmem2
      have hdiff : ((k + 1 : ℕ) : ℝ) * q - (k : ℝ) * q = q := by push_cast; ring
      rw [abs_of_nonpos (by push_cast; nlinarith), neg_sub, hdiff] at hlip; linarith
    have hψb_step : ∀ k < N, dist (ψ (b k)) (ψ (b (k + 1))) ≤ 2 + lam' := fun k hk ↦ by
      have hri := (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hg)).2
        (b k) (b (k + 1))
      linarith [(abs_le.mp hri).2, hb_step k hk]
    -- Nodes p_0 = x, p_i = ψ(b_i) (1 ≤ i ≤ N-1), p_N = y
    let p : ℕ → Y := fun i ↦ if i = 0 then x else if i = N then y else ψ (b i)
    have hp0 : p 0 = x := rfl
    have hpN : p N = y := by
      dsimp [p]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    have hp_mid : ∀ i, 0 < i → i < N → p i = ψ (b i) := fun i hi0 hiN ↦ by
      dsimp [p]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hp_dist : ∀ i < N, dist (p i) (p (i + 1)) ≤ M_step := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        rw [hp0, hp_mid 1 zero_lt_one (by omega)]
        have h1 : dist x (ψ (b 0)) ≤ lam' := by rw [hb0, dist_comm]; exact hψφ x
        have htri := dist_triangle x (ψ (b 0)) (ψ (b 1))
        have h2 := hψb_step 0 hi
        dsimp [M_step]; linarith
      · by_cases hiN : i + 1 = N
        · rw [hp_mid i (by omega) hi, hiN, hpN]
          have h1 : dist (ψ (b N)) y ≤ lam' := by rw [hbN]; exact hψφ y
          have htri := dist_triangle (ψ (b i)) (ψ (b N)) y
          have h2 : dist (ψ (b i)) (ψ (b N)) ≤ 2 + lam' := by rw [← hiN]; exact hψb_step i hi
          dsimp [M_step]; linarith
        · rw [hp_mid i (by omega) hi, hp_mid (i + 1) (by omega) (by omega)]
          have h2 := hψb_step i hi
          dsimp [M_step]; linarith
    have hp_ρ : ∀ i < N, ρY (p i) ≤ max 1 C_end * ρY (ψ (b i)) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; rw [hp0]
        have hdist : dist x (ψ (b 0)) ≤ lam' := by rw [hb0, dist_comm]; exact hψφ x
        obtain ⟨_, hhi⟩ := busemannDensity_ratio_le_exp_dist o ω hε.le x (ψ (b 0))
        have hexp : Real.exp (ε * dist x (ψ (b 0))) ≤ C_end :=
          Real.exp_le_exp.mpr (by nlinarith)
        calc ρY x ≤ Real.exp (ε * dist x (ψ (b 0))) * ρY (ψ (b 0)) := hhi
          _ ≤ C_end * ρY (ψ (b 0)) :=
              mul_le_mul_of_nonneg_right hexp (busemannDensity_pos _ _ _ _).le
          _ ≤ max 1 C_end * ρY (ψ (b 0)) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (busemannDensity_pos _ _ _ _).le
      · rw [hp_mid i (by omega) hi]
        exact le_mul_of_one_le_left (busemannDensity_pos _ _ _ _).le (le_max_left _ _)
    let β : ℕ → ℝ → Y := fun i ↦
      Classical.choose (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (p i) (p (i + 1)))
    have hseg : ∀ i < N, TauCeti.IsGeodesicSegment (β i) (p i) (p (i + 1)) := fun i _ ↦
      Classical.choose_spec (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (p i) (p (i + 1)))
    let β_curve : ℝ → ConformalDeformation ρY :=
      ConformalDeformation.ofX (ρ := ρY) ∘ piecewiseGeodesic N β
    have hβ_contY : ContinuousOn (piecewiseGeodesic N β) (Icc 0 1) :=
      piecewiseGeodesic_continuousOn hN1 hseg
    obtain ⟨hβ_rectY, hβ_pi_tot⟩ :=
      piecewiseGeodesic_total_props hN1 hseg (busemannDensity_continuous o ω ε)
    have hβ_len_tot := ConformalDeformation.curveLength_eq_pathIntegral
      (isConformalWeight_busemannDensity o ω ε) zero_le_one hβ_contY hβ_rectY
    have hβ_join : TauCeti.IsCurveJoining β_curve (ConformalDeformation.ofX x)
        (ConformalDeformation.ofX y) :=
      ⟨(ConformalDeformation.homeomorphOfIsGeodesicSpace
          (isConformalWeight_busemannDensity o ω ε)).continuous.comp_continuousOn hβ_contY,
        by simp [β_curve, piecewiseGeodesic_zero hN1 hseg, hp0],
        by simp [β_curve, piecewiseGeodesic_one hN1 hseg, hpN]⟩
    -- Path integral of γ₀ in X_ε equals curveLength γ_raw 0 1
    have hγ₀_lenX := ConformalDeformation.curveLength_eq_pathIntegral
      (isConformalWeight_busemannDensity (φ o) ω' ε) zero_le_one hγ₀_join.continuousOn hγ₀_rect
    have hγ_pi_eq : pathIntegral ρX γ 0 L = curveLength γ_raw 0 1 := by
      have h1 : pathIntegral ρX γ 0 L = pathIntegral ρX γ₀ 0 1 := by
        rw [pathIntegral_eq_integral_of_isArclengthParam ρX harc le_rfl harc.nonneg le_rfl,
          pathIntegral_def]
      have h2 : ConformalDeformation.ofX (ρ := ρX) ∘ γ₀ = γ_raw := rfl
      rw [h1, ← hγ₀_lenX.2, h2]
    -- Lemma 3.2 + Lemma 3.6 bound for quasiconvexity
    have hdisc32 := (pathIntegral_busemannDensity_roughIsometry_discretize hg hδX hε.le
      (φ o) ω' harc (by linarith) hN1 hNL hLN).1
    have hsum_ψb :
        ∑ i ∈ Finset.range N, ρY (ψ (b i)) ≤ C_qi * (C_disc * pathIntegral ρX γ 0 L) := by
      have h1 : ∑ i ∈ Finset.range N, ρY (ψ (b i)) ≤
          C_qi * ∑ i ∈ Finset.range N, busemannDensity (ψ (φ o)) ω'' ε (ψ (b i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs := abs_busemannFn_quasiInverse_sub_le hδY hf hg hψφ o (ψ (b i)) ω
        rw [abs_sub_comm] at habs
        exact (busemannDensity_ratio_of_abs_sub_le hε.le habs).2
      have h2 : ∑ i ∈ Finset.range N, busemannDensity (ψ (φ o)) ω'' ε (ψ (b i)) ≤
          C_disc * pathIntegral ρX γ 0 L := by
        have hm := mul_le_mul_of_nonneg_left hdisc32.1 (by positivity : 0 ≤ C_disc)
        have hC_pos : 0 < C_disc := by positivity
        rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hm
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h36 := (conformalDist_busemannDensity_roughIsometry hδX hδY hε.le hf hg hψφ o ω hxy_ge2).2
    have hseg_bound : ∀ i < N, pathIntegral ρY (β i) 0 1 ≤ C_seg * ρY (p i) := fun i hi ↦
      (short_geodesicSegment_pathIntegral_bounds o ω hε.le (by dsimp [M_step]; linarith)
        (hp_dist i hi) (hseg i hi)).1
    have hqc_bound : curveLength β_curve 0 1 ≤
        A' * dist (ConformalDeformation.ofX (ρ := ρY) x)
          (ConformalDeformation.ofX (ρ := ρY) y) := by
      rw [hβ_len_tot.2, hβ_pi_tot, ConformalDeformation.dist_busemann_eq,
        ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX]
      have hsum1 : ∑ i ∈ Finset.range N, pathIntegral ρY (β i) 0 1 ≤
          C_seg * max 1 C_end * ∑ i ∈ Finset.range N, ρY (ψ (b i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt := Finset.mem_range.mp hi
        exact (hseg_bound i hi_lt).trans ((mul_le_mul_of_nonneg_left (hp_ρ i hi_lt)
          (by positivity)).trans_eq (by ring))
      have hlen_X : curveLength γ_raw 0 1 ≤ A * conformalDist ρX (φ x) (φ y) := by
        simpa only [ConformalDeformation.dist_busemann_eq, ConformalDeformation.toX_ofX] using
          hγ_raw_lenX
      have hA_qc_le : A_qc ≤ A' := by
        have h1 : A_qc ≤ max A_short (max A_qc (max A_dc_end A_dc_mid)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        dsimp [A']; linarith
      calc ∑ i ∈ Finset.range N, pathIntegral ρY (β i) 0 1
          ≤ C_seg * max 1 C_end * ∑ i ∈ Finset.range N, ρY (ψ (b i)) := hsum1
        _ ≤ C_seg * max 1 C_end * (C_qi * (C_disc * (A * (C₃₆ * conformalDist ρY x y)))) := by
            refine mul_le_mul_of_nonneg_left (hsum_ψb.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))) (by positivity)
            rw [hγ_pi_eq]
            exact hlen_X.trans (mul_le_mul_of_nonneg_left h36 (zero_le_one.trans hA1))
        _ = A_qc * conformalDist ρY x y := by dsimp [A_qc]; ring
        _ ≤ A' * conformalDist ρY x y :=
            mul_le_mul_of_nonneg_right hA_qc_le (conformalDist_nonneg _ _ _)
    refine ⟨β_curve, hA'_ge1, hβ_join, hβ_len_tot.1, hqc_bound, fun t ht ↦ ?_⟩
    -- Double cone condition at t ∈ [0, 1]
    obtain ⟨i, hi, hz_mem, hsub_0t, hsub_t1⟩ := piecewiseGeodesic_subsegment_bounds hN1 hseg
      (busemannDensity_continuous o ω ε) (fun z ↦ (busemannDensity_pos _ _ _ z).le) ht
    let z : Y := piecewiseGeodesic N β t
    obtain ⟨_, hseg_z⟩ := short_geodesicSegment_pathIntegral_bounds o ω hε.le
      (by dsimp [M_step]; linarith) (hp_dist i hi) (hseg i hi)
    obtain ⟨hρ_pi_z, hβi_z⟩ := hseg_z z hz_mem
    have hlow33 : ρY z ≤ C_low33 *
        boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
      have h33 := le_boundaryDistCompletion_busemannDensity hδY hε o ω hncompY z
      have hmul := mul_le_mul_of_nonneg_left h33 (by positivity : 0 ≤ C_low33)
      have hcancel : C_low33 * ((Real.exp (-10 * ε * δ) / (2 * ε)) * ρY z) = ρY z := by
        dsimp [C_low33]; rw [show -10 * ε * δ = -(10 * ε * δ) by ring, Real.exp_neg]
        have hε0 : ε ≠ 0 := hε.ne'
        have hexp0 : Real.exp (10 * ε * δ) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
      linarith
    have hβi_bd : pathIntegral ρY (β i) 0 1 ≤
        (C_seg2 * C_low33) * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) :=
      hβi_z.trans ((mul_le_mul_of_nonneg_left hlow33 (by positivity)).trans_eq (by ring))
    have hlen0t := ConformalDeformation.curveLength_eq_pathIntegral
      (isConformalWeight_busemannDensity o ω ε) ht.1
      (hβ_contY.mono (Icc_subset_Icc le_rfl ht.2)) (hβ_rectY.mono le_rfl ht.2)
    have hlent1 := ConformalDeformation.curveLength_eq_pathIntegral
      (isConformalWeight_busemannDensity o ω ε) ht.2
      (hβ_contY.mono (Icc_subset_Icc ht.1 le_rfl)) (hβ_rectY.mono ht.1 le_rfl)
    by_cases hi0 : i = 0
    · -- Subcase i = 0 (z ∈ β_0)
      subst hi0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hsub_0t
      have hA_le : A_dc_end ≤ A' := by
        have h1 : A_dc_end ≤ max A_short (max A_qc (max A_dc_end A_dc_mid)) :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        dsimp [A']; linarith
      refine (min_le_left _ _).trans ?_
      change curveLength β_curve 0 t ≤ A' * boundaryDistCompletion (ConformalDeformation.ofX z)
      rw [hlen0t.2]
      exact (hsub_0t.trans hβi_bd).trans
        (mul_le_mul_of_nonneg_right hA_le (boundaryDistCompletion_nonneg _))
    · by_cases hiN : i = N - 1
      · -- Subcase i = N - 1 (z ∈ β_{N-1})
        have hico : Finset.Ico (i + 1) N = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hico, Finset.sum_empty, add_zero] at hsub_t1
        have hA_le : A_dc_end ≤ A' := by
          have h1 : A_dc_end ≤ max A_short (max A_qc (max A_dc_end A_dc_mid)) :=
            (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          dsimp [A']; linarith
        refine (min_le_right _ _).trans ?_
        change curveLength β_curve t 1 ≤ A' * boundaryDistCompletion (ConformalDeformation.ofX z)
        rw [hlent1.2]
        exact (hsub_t1.trans hβi_bd).trans
          (mul_le_mul_of_nonneg_right hA_le (boundaryDistCompletion_nonneg _))
      · -- Subcase 1 ≤ i ≤ N - 2 (z ∈ β_i)
        have hi_gt0 : 0 < i := Nat.pos_of_ne_zero hi0
        have hi_lt_pred : i + 1 < N := by omega
        have hpi_eq : p i = ψ (b i) := hp_mid i hi_gt0 hi
        -- Relate boundary distance δ_ε(b_i) in X_ε to δ_ε(z) in Y_ε
        have hbd_bi_z : boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρX) (b i)) ≤
            C_bd_ratio * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
          have h34 := (boundaryDistCompletion_busemannDensity_roughIsometry hδX hδY hε hf hg hψφ
            o ω (ψ (b i))).2
          have hlip_bdX := abs_le.mp (abs_boundaryDistCompletion_sub_le
            (ConformalDeformation.ofX (ρ := ρX) (b i))
            (ConformalDeformation.ofX (ρ := ρX) (φ (ψ (b i)))))
          rw [ConformalDeformation.dist_busemann_eq, ConformalDeformation.toX_ofX,
            ConformalDeformation.toX_ofX] at hlip_bdX
          have hshortX : conformalDist ρX (b i) (φ (ψ (b i))) ≤
              lam' * Real.exp (ε * lam') * ρX (b i) := by
            refine (conformalDist_le_of_isGeodesicSpace (φ o) ω' hε.le (b i) (φ (ψ (b i)))).trans ?_
            have hd_le : dist (b i) (φ (ψ (b i))) ≤ lam' := by
              rw [dist_comm]; exact hφψ (b i)
            have hexp : Real.exp (ε * dist (b i) (φ (ψ (b i)))) ≤ Real.exp (ε * lam') :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd_le hε.le)
            have hmul : Real.exp (ε * dist (b i) (φ (ψ (b i)))) * dist (b i) (φ (ψ (b i))) ≤
                lam' * Real.exp (ε * lam') :=
              (mul_le_mul hexp hd_le dist_nonneg (Real.exp_pos _).le).trans_eq (by ring)
            exact mul_le_mul_of_nonneg_right hmul (busemannDensity_pos _ _ _ _).le
          have hρ_bi_z : ρX (b i) ≤
              Real.exp (6 * ε * lam') * (Real.exp (ε * M_step) * ρY z) := by
            have habs_f := abs_busemannFn_sub_map_le hf o (ψ (b i)) ω
            have h1_low := (busemannDensity_ratio_of_abs_sub_le (C := 5 * lam') hε.le habs_f).1
            have h1 : ρX (φ (ψ (b i))) ≤ Real.exp (ε * (5 * lam')) * ρY (ψ (b i)) := by
              have hmul := mul_le_mul_of_nonneg_left h1_low (Real.exp_pos (ε * (5 * lam'))).le
              rw [← mul_assoc, ← Real.exp_add, show ε * (5 * lam') + -ε * (5 * lam') = 0 by ring,
                Real.exp_zero, one_mul] at hmul
              exact hmul
            rw [hpi_eq] at hρ_pi_z
            have h2 := h1.trans (mul_le_mul_of_nonneg_left hρ_pi_z (Real.exp_pos _).le)
            have hdist_bi : dist (b i) (φ (ψ (b i))) ≤ lam' := by
              rw [dist_comm]; exact hφψ (b i)
            obtain ⟨_, h3⟩ := busemannDensity_ratio_le_exp_dist (φ o) ω' hε.le (b i) (φ (ψ (b i)))
            have h4 : ρX (b i) ≤ Real.exp (ε * lam') * ρX (φ (ψ (b i))) :=
              h3.trans (mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist_bi hε.le))
                (busemannDensity_pos _ _ _ _).le)
            have hexp6 : Real.exp (ε * lam') * Real.exp (ε * (5 * lam')) =
                Real.exp (6 * ε * lam') := by rw [← Real.exp_add]; congr 1; ring
            calc ρX (b i) ≤ Real.exp (ε * lam') * ρX (φ (ψ (b i))) := h4
              _ ≤ Real.exp (ε * lam') * (Real.exp (ε * (5 * lam')) *
                    (Real.exp (ε * M_step) * ρY z)) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = Real.exp (6 * ε * lam') * (Real.exp (ε * M_step) * ρY z) := by
                  rw [← mul_assoc, hexp6]
          have hlip_bdY := abs_le.mp (abs_boundaryDistCompletion_sub_le
            (ConformalDeformation.ofX (ρ := ρY) (ψ (b i)))
            (ConformalDeformation.ofX (ρ := ρY) z))
          rw [ConformalDeformation.dist_busemann_eq, ConformalDeformation.toX_ofX,
            ConformalDeformation.toX_ofX] at hlip_bdY
          have hdist_ψbz : conformalDist ρY (ψ (b i)) z ≤
              M_step * Real.exp (ε * M_step) * ρY z := by
            obtain ⟨t_z, ht_z, htz_eq⟩ := hz_mem
            have hdz : dist (ψ (b i)) z ≤ M_step := by
              have htz_z : β i t_z = z := htz_eq
              rw [← htz_z, ← hpi_eq, (hseg i hi).dist_source_apply ht_z]
              exact (mul_le_of_le_one_left dist_nonneg ht_z.2).trans (hp_dist i hi)
            refine (conformalDist_le_of_isGeodesicSpace_right o ω hε.le (ψ (b i)) z).trans ?_
            have hexp : Real.exp (ε * dist (ψ (b i)) z) ≤ Real.exp (ε * M_step) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdz hε.le)
            have hmul : Real.exp (ε * dist (ψ (b i)) z) * dist (ψ (b i)) z ≤
                M_step * Real.exp (ε * M_step) :=
              (mul_le_mul hexp hdz dist_nonneg (Real.exp_pos _).le).trans_eq (by ring)
            exact mul_le_mul_of_nonneg_right hmul (busemannDensity_pos _ _ _ _).le
          have hbd_ψb_z : boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) (ψ (b i))) ≤
              (1 + C_seg * C_low33) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
            have h1 : conformalDist ρY (ψ (b i)) z ≤
                (C_seg * C_low33) *
                  boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) :=
              hdist_ψbz.trans ((mul_le_mul_of_nonneg_left hlow33 (by positivity)).trans_eq
                (by dsimp [C_seg]; ring))
            have h2 := hlip_bdY.2
            have hadd_eq :
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) +
                  (C_seg * C_low33) *
                    boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) =
                (1 + C_seg * C_low33) *
                  boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by ring
            exact (sub_le_iff_le_add'.mp (h2.trans h1)).trans_eq hadd_eq
          have h34_ge1 : 1 ≤ C₃₄ := by
            have h_cfwd : 1 ≤ C_fwd36 := by
              dsimp [C_fwd36, C_disc, C₀]
              have h1 : 1 ≤ 2 + lam' := by linarith [hlam]
              have h2 : 1 ≤ Real.exp (ε * (2 + lam')) :=
                Real.one_le_exp (mul_nonneg hε.le (by linarith [hlam]))
              have hδ_nn : 0 ≤ δ := hδX.1
              have ha : 1 ≤ Real.exp (10 * ε * δ + ε) ^ 2 :=
                one_le_pow₀ (Real.one_le_exp (by positivity))
              have hb : 1 ≤ Real.exp (5 * ε * lam') := Real.one_le_exp (by positivity)
              have h3 : 1 ≤ 2 * Real.exp (10 * ε * δ + ε) ^ 2 * Real.exp (5 * ε * lam') := by
                have h2a : 1 ≤ 2 * Real.exp (10 * ε * δ + ε) ^ 2 :=
                  one_le_mul_of_one_le_of_one_le one_le_two ha
                exact one_le_mul_of_one_le_of_one_le h2a hb
              exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
            exact h_cfwd.trans (le_max_left _ _)
          have h1_term : boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρX) (φ (ψ (b i)))) ≤
              C₃₄ * ((1 + C_seg * C_low33) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z)) :=
            h34.trans (mul_le_mul_of_nonneg_left hbd_ψb_z (zero_le_one.trans h34_ge1))
          have h2_term : conformalDist ρX (b i) (φ (ψ (b i))) ≤
              (lam' * Real.exp (ε * lam') * Real.exp (6 * ε * lam') *
                Real.exp (ε * M_step) * C_low33) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
            calc conformalDist ρX (b i) (φ (ψ (b i)))
                ≤ lam' * Real.exp (ε * lam') * ρX (b i) := hshortX
              _ ≤ lam' * Real.exp (ε * lam') *
                    (Real.exp (6 * ε * lam') * (Real.exp (ε * M_step) * ρY z)) :=
                  mul_le_mul_of_nonneg_left hρ_bi_z (by positivity)
              _ ≤ lam' * Real.exp (ε * lam') *
                    (Real.exp (6 * ε * lam') * (Real.exp (ε * M_step) *
                      (C_low33 * boundaryDistCompletion (ConformalDeformation.ofX z)))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hlow33 (by positivity)) (by positivity))
                    (by positivity)
              _ = (lam' * Real.exp (ε * lam') * Real.exp (6 * ε * lam') *
                    Real.exp (ε * M_step) * C_low33) *
                    boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by ring
          have hsum_eq :
              C₃₄ * ((1 + C_seg * C_low33) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z)) +
              (lam' * Real.exp (ε * lam') * Real.exp (6 * ε * lam') *
                Real.exp (ε * M_step) * C_low33) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) =
              C_bd_ratio * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
            dsimp [C_bd_ratio]; ring
          have hbdX_le : boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρX) (b i)) ≤
              boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρX) (φ (ψ (b i)))) +
                conformalDist ρX (b i) (φ (ψ (b i))) :=
            (sub_le_iff_le_add.mp hlip_bdX.2).trans_eq (add_comm _ _)
          exact (hbdX_le.trans (add_le_add h1_term h2_term)).trans_eq hsum_eq
        -- Extract parameter u_i ∈ [0, 1] on γ_raw corresponding to s_i = i * q on γ
        let s_i : ℝ := (i : ℝ) * q
        have hs_i_nn : 0 ≤ s_i := mul_nonneg (Nat.cast_nonneg i) (zero_le_one.trans hq_ge1)
        have hs_i_le : s_i ≤ L :=
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (by linarith)).trans_eq
            (mul_div_cancel₀ L hN_pos.ne')
        have hiv_L := intermediate_value_Icc zero_le_one
          (continuousOn_curveLength_from hγ₀_join.continuousOn hγ₀_rect)
        rw [curveLength_self] at hiv_L
        obtain ⟨u_i, hu_i_mem, hu_i_len⟩ := hiv_L ⟨hs_i_nn, hs_i_le⟩
        have hγ₀_ui : γ₀ u_i = b i := by
          dsimp [b, γ]
          exact (arclengthParamOf_eq_of_curveLength_eq zero_le_one hγ₀_join.continuousOn hγ₀_rect
            hu_i_mem hu_i_len).symm
        have hγ_raw_ui : γ_raw u_i = ConformalDeformation.ofX (ρ := ρX) (b i) := by
          rw [← hγ₀_ui]; rfl
        have hlenX_0u : curveLength γ_raw 0 u_i = pathIntegral ρX γ 0 s_i := by
          have h1 := ConformalDeformation.curveLength_eq_pathIntegral
            (isConformalWeight_busemannDensity (φ o) ω' ε) hu_i_mem.1
            (hγ₀_join.continuousOn.mono (Icc_subset_Icc le_rfl hu_i_mem.2))
            (hγ₀_rect.mono le_rfl hu_i_mem.2)
          have h2 : ConformalDeformation.ofX (ρ := ρX) ∘ γ₀ = γ_raw := rfl
          have hu_i_len' : curveLength γ₀ 0 u_i = s_i := hu_i_len
          rw [← h2, h1.2, pathIntegral_prefix_eq_arclengthParamOf ρX hu_i_mem.1 hu_i_mem.2
            hγ₀_join.continuousOn hγ₀_rect, hu_i_len']
        have hlenX_u1 : curveLength γ_raw u_i 1 = pathIntegral ρX γ s_i L := by
          have h1 := ConformalDeformation.curveLength_eq_pathIntegral
            (isConformalWeight_busemannDensity (φ o) ω' ε) hu_i_mem.2
            (hγ₀_join.continuousOn.mono (Icc_subset_Icc hu_i_mem.1 le_rfl))
            (hγ₀_rect.mono hu_i_mem.1 le_rfl)
          have h2 : ConformalDeformation.ofX (ρ := ρX) ∘ γ₀ = γ_raw := rfl
          have hadd_X := pathIntegral_add ρX hu_i_mem.1 hu_i_mem.2 hγ₀_join.continuousOn hγ₀_rect
            (busemannDensity_continuous (φ o) ω' ε).continuousOn
          have hadd_arc := pathIntegral_add ρX hs_i_nn hs_i_le harc.continuousOn
            (harc.isRectifiableOn (left_mem_Icc.mpr harc.nonneg) (right_mem_Icc.mpr harc.nonneg)
              harc.nonneg)
            (busemannDensity_continuous (φ o) ω' ε).continuousOn
          have htot_eq : pathIntegral ρX γ₀ 0 1 = pathIntegral ρX γ 0 L := by
            have hlen_eq : curveLength (ConformalDeformation.ofX (ρ := ρX) ∘ γ₀) 0 1 =
                curveLength γ_raw 0 1 := by rw [h2]
            have hpi_raw := hγ₀_lenX.2
            rw [hlen_eq, ← hγ_pi_eq] at hpi_raw
            exact hpi_raw.symm
          have hpre_eq : pathIntegral ρX γ₀ 0 u_i = pathIntegral ρX γ 0 s_i := by
            rw [← hlenX_0u, ← h2]
            exact (ConformalDeformation.curveLength_eq_pathIntegral
              (isConformalWeight_busemannDensity (φ o) ω' ε) hu_i_mem.1
              (hγ₀_join.continuousOn.mono (Icc_subset_Icc le_rfl hu_i_mem.2))
              (hγ₀_rect.mono le_rfl hu_i_mem.2)).2.symm
          rw [← h2, h1.2]; linarith
        have hcone_bi : min (pathIntegral ρX γ 0 s_i) (pathIntegral ρX γ s_i L) ≤
            A * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρX) (b i)) := by
          have hc := hγ_raw_coneX u_i hu_i_mem
          rwa [hlenX_0u, hlenX_u1, hγ_raw_ui] at hc
        have hA_mid_le : A_dc_mid ≤ A' := by
          have h1 : A_dc_mid ≤ max A_short (max A_qc (max A_dc_end A_dc_mid)) :=
            (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          dsimp [A']; linarith
        rcases min_le_iff.mp hcone_bi with hleft | hright
        · -- Left double-cone branch: l_ε(γ|_{[0, s_i]}) ≤ A * δ_ε(b_i)
          have hsum_left_X : ∑ j ∈ Finset.range i, ρX (b j) ≤ C₀ ^ 3 * pathIntegral ρX γ 0 s_i := by
            simpa only [zero_add, b, s_i] using arclength_segment_harnack_sum_le
              (isHarnackDensity_busemannDensity hδX (φ o) ω' hε.le)
              (busemannDensity_continuous (φ o) ω' ε) harc le_rfl hq_ge1 hq_le2 i
              (by simpa [s_i] using hs_i_le)
          have hsum_left_Y : ∑ j ∈ Finset.range i, pathIntegral ρY (β j) 0 1 ≤
              (C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * (C₀ ^ 3 * (A * C_bd_ratio)))) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
            have h1 : ∑ j ∈ Finset.range i, pathIntegral ρY (β j) 0 1 ≤
                C_seg * max 1 C_end * Real.exp (6 * ε * lam') * ∑ j ∈ Finset.range i, ρX (b j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < N := (Finset.mem_range.mp hj).trans hi
              have habs_j := abs_busemannFn_sub_map_le hf o (ψ (b j)) ω
              have hρ_j1 := (busemannDensity_ratio_of_abs_sub_le (C := 5 * lam') hε.le habs_j).2
              obtain ⟨_, hρ_j2⟩ :=
                busemannDensity_ratio_le_exp_dist (φ o) ω' hε.le (φ (ψ (b j))) (b j)
              have hρ_j2' : ρX (φ (ψ (b j))) ≤ Real.exp (ε * lam') * ρX (b j) :=
                hρ_j2.trans (mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφψ (b j)) hε.le))
                  (busemannDensity_pos _ _ _ _).le)
              have hexp6 : Real.exp (ε * (5 * lam')) * Real.exp (ε * lam') =
                  Real.exp (6 * ε * lam') := by rw [← Real.exp_add]; congr 1; ring
              have hρ_j : ρY (ψ (b j)) ≤ Real.exp (6 * ε * lam') * ρX (b j) := by
                calc ρY (ψ (b j)) ≤ Real.exp (ε * (5 * lam')) * ρX (φ (ψ (b j))) := hρ_j1
                  _ ≤ Real.exp (ε * (5 * lam')) * (Real.exp (ε * lam') * ρX (b j)) :=
                      mul_le_mul_of_nonneg_left hρ_j2' (Real.exp_pos _).le
                  _ = Real.exp (6 * ε * lam') * ρX (b j) := by rw [← mul_assoc, hexp6]
              have hstep_j : pathIntegral ρY (β j) 0 1 ≤
                  C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * ρX (b j)) :=
                (hseg_bound j hj_lt).trans ((mul_le_mul_of_nonneg_left ((hp_ρ j hj_lt).trans
                  (mul_le_mul_of_nonneg_left hρ_j (by positivity))) (by positivity)).trans_eq
                  (by ring))
              exact hstep_j.trans_eq (by ring)
            calc ∑ j ∈ Finset.range i, pathIntegral ρY (β j) 0 1
                ≤ C_seg * max 1 C_end * Real.exp (6 * ε * lam') *
                    ∑ j ∈ Finset.range i, ρX (b j) := h1
              _ ≤ C_seg * max 1 C_end * Real.exp (6 * ε * lam') *
                    (C₀ ^ 3 * (A * (C_bd_ratio *
                      boundaryDistCompletion (ConformalDeformation.ofX z)))) :=
                  mul_le_mul_of_nonneg_left (hsum_left_X.trans (mul_le_mul_of_nonneg_left
                    (hleft.trans (mul_le_mul_of_nonneg_left hbd_bi_z (zero_le_one.trans hA1)))
                    (by positivity))) (by positivity)
              _ = (C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * (C₀ ^ 3 * (A * C_bd_ratio)))) *
                    boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by ring
          refine (min_le_left _ _).trans ?_
          change curveLength β_curve 0 t ≤ A' * boundaryDistCompletion (ConformalDeformation.ofX z)
          rw [hlen0t.2]
          have htot_left : pathIntegral ρY (piecewiseGeodesic N β) 0 t ≤
              A_dc_mid * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
            have hadd_eq :
                (C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * (C₀ ^ 3 * (A * C_bd_ratio)))) *
                  boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) +
                (C_seg2 * C_low33) *
                  boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) =
                A_dc_mid * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
              dsimp [A_dc_mid]; ring
            exact (hsub_0t.trans (add_le_add hsum_left_Y hβi_bd)).trans_eq hadd_eq
          exact htot_left.trans
            (mul_le_mul_of_nonneg_right hA_mid_le (boundaryDistCompletion_nonneg _))
        · -- Right double-cone branch: l_ε(γ|_{[s_i, L]}) ≤ A * δ_ε(b_i)
          let s_i1 : ℝ := ((i + 1 : ℕ) : ℝ) * q
          have hs_i_i1 : s_i ≤ s_i1 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) (zero_le_one.trans hq_ge1)
          have hs_i1_eq : s_i1 + ((N - 1 - i : ℕ) : ℝ) * q = L := by
            have hsum_nat : (i + 1) + (N - 1 - i) = N := by omega
            have hsum_real : ((i + 1 : ℕ) : ℝ) + ((N - 1 - i : ℕ) : ℝ) = (N : ℝ) := by
              exact_mod_cast hsum_nat
            dsimp [s_i1, q]
            calc ((i + 1 : ℕ) : ℝ) * (L / (N : ℝ)) + ((N - 1 - i : ℕ) : ℝ) * (L / (N : ℝ))
                = (((i + 1 : ℕ) : ℝ) + ((N - 1 - i : ℕ) : ℝ)) * (L / (N : ℝ)) := by ring
              _ = (N : ℝ) * (L / (N : ℝ)) := by rw [hsum_real]
              _ = L := mul_div_cancel₀ L hN_pos.ne'
          have hpi_tail : pathIntegral ρX γ s_i1 L ≤ pathIntegral ρX γ s_i L := by
            have hq_nn : 0 ≤ q := zero_le_one.trans hq_ge1
            have htail_nn : 0 ≤ ((N - 1 - i : ℕ) : ℝ) * q :=
              mul_nonneg (Nat.cast_nonneg _) hq_nn
            have hs_i1_le : s_i1 ≤ L := by rw [← hs_i1_eq]; exact le_add_of_nonneg_right htail_nn
            have h1 := pathIntegral_add ρX hs_i_i1 hs_i1_le
              (harc.continuousOn.mono (Icc_subset_Icc hs_i_nn le_rfl))
              (harc.isRectifiableOn ⟨hs_i_nn, hs_i_le⟩ (right_mem_Icc.mpr harc.nonneg)
                (hs_i_i1.trans hs_i1_le))
              (busemannDensity_continuous (φ o) ω' ε).continuousOn
            have hnn := pathIntegral_nonneg hs_i_i1
              (harc.continuousOn.mono (Icc_subset_Icc hs_i_nn hs_i1_le))
              (harc.isRectifiableOn ⟨hs_i_nn, hs_i_le⟩ ⟨hs_i_nn.trans hs_i_i1, hs_i1_le⟩ hs_i_i1)
              fun w _ ↦ (busemannDensity_pos (φ o) ω' ε w).le
            exact (le_add_of_nonneg_left hnn).trans_eq h1
          have hsum_right_X : ∑ j ∈ Finset.Ico (i + 1) N, ρX (b j) ≤
              C₀ ^ 3 * pathIntegral ρX γ s_i1 L := by
            have hdisc_r := arclength_segment_harnack_sum_le
              (isHarnackDensity_busemannDensity hδX (φ o) ω' hε.le)
              (busemannDensity_continuous (φ o) ω' ε) harc
              (by dsimp [s_i1]; positivity) hq_ge1 hq_le2 (N - 1 - i) hs_i1_eq.le
            rw [hs_i1_eq] at hdisc_r
            have hidx : ∑ j ∈ Finset.Ico (i + 1) N, ρX (b j) =
                ∑ k ∈ Finset.range (N - 1 - i), ρX (γ (s_i1 + (k : ℝ) * q)) := by
              rw [Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr (by congr 1; omega) fun k _ ↦ ?_
              dsimp [b, s_i1]; congr 2; push_cast; ring
            rwa [hidx]
          have hsum_right_Y : ∑ j ∈ Finset.Ico (i + 1) N, pathIntegral ρY (β j) 0 1 ≤
              (C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * (C₀ ^ 3 * (A * C_bd_ratio)))) *
                boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
            have h1 : ∑ j ∈ Finset.Ico (i + 1) N, pathIntegral ρY (β j) 0 1 ≤
                C_seg * max 1 C_end * Real.exp (6 * ε * lam') *
                  ∑ j ∈ Finset.Ico (i + 1) N, ρX (b j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < N := (Finset.mem_Ico.mp hj).2
              have habs_j := abs_busemannFn_sub_map_le hf o (ψ (b j)) ω
              have hρ_j1 := (busemannDensity_ratio_of_abs_sub_le (C := 5 * lam') hε.le habs_j).2
              obtain ⟨_, hρ_j2⟩ :=
                busemannDensity_ratio_le_exp_dist (φ o) ω' hε.le (φ (ψ (b j))) (b j)
              have hρ_j2' : ρX (φ (ψ (b j))) ≤ Real.exp (ε * lam') * ρX (b j) :=
                hρ_j2.trans (mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hφψ (b j)) hε.le))
                  (busemannDensity_pos _ _ _ _).le)
              have hexp6 : Real.exp (ε * (5 * lam')) * Real.exp (ε * lam') =
                  Real.exp (6 * ε * lam') := by rw [← Real.exp_add]; congr 1; ring
              have hρ_j : ρY (ψ (b j)) ≤ Real.exp (6 * ε * lam') * ρX (b j) := by
                calc ρY (ψ (b j)) ≤ Real.exp (ε * (5 * lam')) * ρX (φ (ψ (b j))) := hρ_j1
                  _ ≤ Real.exp (ε * (5 * lam')) * (Real.exp (ε * lam') * ρX (b j)) :=
                      mul_le_mul_of_nonneg_left hρ_j2' (Real.exp_pos _).le
                  _ = Real.exp (6 * ε * lam') * ρX (b j) := by rw [← mul_assoc, hexp6]
              have hstep_j : pathIntegral ρY (β j) 0 1 ≤
                  C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * ρX (b j)) :=
                (hseg_bound j hj_lt).trans ((mul_le_mul_of_nonneg_left ((hp_ρ j hj_lt).trans
                  (mul_le_mul_of_nonneg_left hρ_j (by positivity))) (by positivity)).trans_eq
                  (by ring))
              exact hstep_j.trans_eq (by ring)
            calc ∑ j ∈ Finset.Ico (i + 1) N, pathIntegral ρY (β j) 0 1
                ≤ C_seg * max 1 C_end * Real.exp (6 * ε * lam') *
                    ∑ j ∈ Finset.Ico (i + 1) N, ρX (b j) := h1
              _ ≤ C_seg * max 1 C_end * Real.exp (6 * ε * lam') *
                    (C₀ ^ 3 * (A * (C_bd_ratio *
                      boundaryDistCompletion (ConformalDeformation.ofX z)))) :=
                  mul_le_mul_of_nonneg_left (hsum_right_X.trans (mul_le_mul_of_nonneg_left
                    (hpi_tail.trans (hright.trans (mul_le_mul_of_nonneg_left hbd_bi_z
                      (zero_le_one.trans hA1))))
                    (by positivity))) (by positivity)
              _ = (C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * (C₀ ^ 3 * (A * C_bd_ratio)))) *
                    boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by ring
          refine (min_le_right _ _).trans ?_
          change curveLength β_curve t 1 ≤ A' * boundaryDistCompletion (ConformalDeformation.ofX z)
          rw [hlent1.2]
          have htot_right : pathIntegral ρY (piecewiseGeodesic N β) t 1 ≤
              A_dc_mid * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
            have hadd_eq :
                (C_seg2 * C_low33) *
                  boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) +
                (C_seg * max 1 C_end * (Real.exp (6 * ε * lam') * (C₀ ^ 3 * (A * C_bd_ratio)))) *
                  boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) =
                A_dc_mid * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρY) z) := by
              dsimp [A_dc_mid]; ring
            exact (hsub_t1.trans (add_le_add hβi_bd hsum_right_Y)).trans_eq hadd_eq
          exact htot_right.trans
            (mul_le_mul_of_nonneg_right hA_mid_le (boundaryDistCompletion_nonneg _))

/-- Rough starlikeness is independent of the basepoint $o \in X$ with the same constant $K$. -/
theorem IsRoughlyStarlike.changeBasepoint {X : Type*} [PseudoMetricSpace X]
    [Metric.IsGromovHyperbolic X] {o₁ o₂ : X} {K : ℝ} {ξ : Metric.GromovBoundary o₁}
    (h : IsRoughlyStarlike o₁ K ξ) :
    IsRoughlyStarlike o₂ K (boundaryChangeBasepoint o₁ o₂ ξ) := by
  refine ⟨h.1, fun x ↦ ?_⟩
  obtain ⟨ζ, γ, ⟨hγ, ⟨hu, hζ⟩, ⟨hv, hξ⟩⟩, t₀, ht₀⟩ := h.2 x
  have hu' : Metric.IsGromovSeq o₂ (fun n : ℕ ↦ γ (-(n : ℝ))) :=
    (isGromovSeq_iff_of_basepoint o₁ o₂ _).mp hu
  have hv' : Metric.IsGromovSeq o₂ (fun n : ℕ ↦ γ (n : ℝ)) :=
    (isGromovSeq_iff_of_basepoint o₁ o₂ _).mp hv
  exact ⟨boundaryChangeBasepoint o₁ o₂ ζ, γ,
    ⟨hγ, ⟨hu', by rw [← hζ, boundaryChangeBasepoint_mk]⟩,
      ⟨hv', by rw [← hξ, boundaryChangeBasepoint_mk]⟩⟩,
    t₀, ht₀⟩

private lemma boundaryChangeBasepoint_quasiInverse_eq {X Y : Type*} [PseudoMetricSpace X]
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

/-- Bidirectional invariance of rough starlikeness under rough isometries
(`\label{allu_jose_004_024a}`, Section 4, lines 716–718 of `arXiv:2510.11114v1`). -/
theorem roughIsometry_isRoughlyStarlike_iff {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {lam : ℝ} {φ : Y → X} (hφ : Metric.IsQuasiIsometry 1 lam φ)
    (o : Y) (ω : Metric.GromovBoundary o) :
    (∃ K : ℝ, IsRoughlyStarlike o K ω) ↔
      ∃ K' : ℝ, IsRoughlyStarlike (φ o) K'
        (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω) := by
  refine ⟨fun ⟨K, hY⟩ ↦ hY.of_roughIsometry hφ, fun ⟨K', hX⟩ ↦ ?_⟩
  obtain ⟨ψ, hg_raw, _, hψφ_raw⟩ := hφ.exists_quasiInverse
  have hlam0 : 0 ≤ lam := (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hφ)).1
  let lam' : ℝ := 3 * lam
  have hf : Metric.IsQuasiIsometry 1 lam' φ := hφ.mono le_rfl (by dsimp [lam']; linarith)
  have hg : Metric.IsQuasiIsometry 1 lam' ψ := by dsimp [lam']; convert hg_raw using 2; ring
  have hψφ : ∀ y : Y, dist (ψ (φ y)) y ≤ lam' := fun y ↦ by
    have h1 := hψφ_raw y; dsimp [lam']; linarith
  have hmap_eq : mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω =
      mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω := by
    induction ω using Metric.GromovBoundary.ind with | h u hu => rfl
  rw [← hmap_eq] at hX
  obtain ⟨K'', hY''⟩ := hX.of_roughIsometry hg
  exact ⟨K'', boundaryChangeBasepoint_quasiInverse_eq hf hg hψφ o ω ▸
    hY''.changeBasepoint (o₂ := o)⟩

private lemma isUniformMetricSpace_busemannDensity_of_abs_busemannFn_sub_le {Y : Type*}
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {ε B A : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (o₁ : Y) (ω₁ : Metric.GromovBoundary o₁) (o₂ : Y) (ω₂ : Metric.GromovBoundary o₂)
    (hb : ∀ z : Y, |busemannFn o₁ ω₁ z - busemannFn o₂ ω₂ z| ≤ B)
    (hunif : IsUniformMetricSpace (ConformalDeformation (busemannDensity o₁ ω₁ ε)) A) :
    IsUniformMetricSpace (ConformalDeformation (busemannDensity o₂ ω₂ ε))
      (Real.exp (2 * ε * B) * A) := by
  let ρ₁ := busemannDensity o₁ ω₁ ε
  let ρ₂ := busemannDensity o₂ ω₂ ε
  let C : ℝ := Real.exp (ε * B)
  have hC1 : 1 ≤ C := Real.one_le_exp (mul_nonneg hε.le hB)
  have hC_pos : 0 < C := Real.exp_pos _
  have hC_sq : C ^ 2 = Real.exp (2 * ε * B) := by
    dsimp [C]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hρ_le12 : ∀ z : Y, ρ₁ z ≤ C * ρ₂ z := fun z ↦
    (busemannDensity_ratio_of_abs_sub_le hε.le (hb z)).2
  have hρ_le21 : ∀ z : Y, ρ₂ z ≤ C * ρ₁ z := fun z ↦
    (busemannDensity_ratio_of_abs_sub_le hε.le (by rw [abs_sub_comm]; exact hb z)).2
  have hd_le12 : ∀ a b : Y, conformalDist ρ₁ a b ≤ C * conformalDist ρ₂ a b :=
    conformalDist_le_of_density_le (isConformalWeight_busemannDensity o₁ ω₁ ε)
      (isConformalWeight_busemannDensity o₂ ω₂ ε) hC_pos.le hρ_le12
  have hd_le21 : ∀ a b : Y, conformalDist ρ₂ a b ≤ C * conformalDist ρ₁ a b :=
    conformalDist_le_of_density_le (isConformalWeight_busemannDensity o₂ ω₂ ε)
      (isConformalWeight_busemannDensity o₁ ω₁ ε) hC_pos.le hρ_le21
  obtain ⟨_, hncomp₁, hA1, hcurves⟩ := hunif
  have hex_bd := fun y : Y ↦ exists_metricBoundary_limit_of_coarse (o₁ := o₂) (ω₁ := ω₂)
    (o₂ := o₁) (ω₂ := ω₁) (ε := ε) 0 hC_pos id y (fun _ h ↦ h) (fun a b _ ↦ hd_le21 a b)
  have hncomp₂ : ¬ CompleteSpace (ConformalDeformation ρ₂) := by
    obtain ⟨z₀, hz₀⟩ := (metricBoundary_nonempty_iff (ConformalDeformation ρ₁)).mpr hncomp₁
    obtain ⟨w₀, hw₀, _⟩ := hex_bd o₁ z₀ hz₀
    exact (metricBoundary_nonempty_iff (ConformalDeformation ρ₂)).mp ⟨w₀, hw₀⟩
  have hbd_le : ∀ z : Y,
      boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρ₁) z) ≤
        C * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρ₂) z) := fun z ↦ by
    rw [boundaryDistCompletion_def, Metric.boundaryDist_def, ← div_le_iff₀' hC_pos]
    refine (Metric.le_infDist
      ((metricBoundary_nonempty_iff (ConformalDeformation ρ₂)).mpr hncomp₂)).mpr fun w hw ↦ ?_
    rw [div_le_iff₀' hC_pos]
    have hex_inv := exists_metricBoundary_limit_of_coarse (o₁ := o₁) (ω₁ := ω₁)
      (o₂ := o₂) (ω₂ := ω₂) (ε := ε) 0 hC_pos id z (fun _ h ↦ h) (fun a b _ ↦ hd_le12 a b)
    obtain ⟨u, hu, hle⟩ := hex_inv w hw
    exact (Metric.infDist_le_dist_of_mem hu).trans hle
  let f : ConformalDeformation ρ₁ → ConformalDeformation ρ₂ :=
    fun u ↦ ConformalDeformation.ofX (ConformalDeformation.toX u)
  have hf_cont : Continuous f :=
    (ConformalDeformation.homeomorphOfIsLengthSpace
      (isConformalWeight_busemannDensity o₂ ω₂ ε)).continuous.comp
      (ConformalDeformation.homeomorphOfIsLengthSpace
        (isConformalWeight_busemannDensity o₁ ω₁ ε)).symm.continuous
  have hf_var : ∀ (γ : ℝ → ConformalDeformation ρ₁) (s : Set ℝ),
      eVariationOn (f ∘ γ) s ≤ ENNReal.ofReal C * eVariationOn γ s := fun γ s ↦ by
    dsimp only [eVariationOn]; rw [ENNReal.mul_iSup]; refine iSup_le fun p ↦ le_iSup_of_le p ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hC_pos.le]
    exact ENNReal.ofReal_le_ofReal (hd_le21 _ _)
  have hf_len : ∀ {γ : ℝ → ConformalDeformation ρ₁} {a b : ℝ}, IsRectifiableOn γ a b →
      IsRectifiableOn (f ∘ γ) a b ∧ curveLength (f ∘ γ) a b ≤ C * curveLength γ a b := by
    intro γ a b hrect
    have hvar := hf_var γ (Icc a b)
    have hrect' : IsRectifiableOn (f ∘ γ) a b :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrect) hvar
    refine ⟨hrect', ?_⟩
    have htoR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrect) hvar
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at htoR
    exact htoR
  refine ⟨ConformalDeformation.instLocallyCompactSpaceBusemann o₂ ω₂ ε, hncomp₂, ?_, fun x y ↦ ?_⟩
  · rw [← hC_sq]
    nlinarith [sq_nonneg (C - 1)]
  · obtain ⟨γ, _, hγ_join, hγ_rect, hγ_len, hγ_cone⟩ :=
      hcurves (ConformalDeformation.ofX x.toX) (ConformalDeformation.ofX y.toX)
    obtain ⟨hrect', hlen'⟩ := hf_len hγ_rect
    refine ⟨f ∘ γ, by rw [← hC_sq]; nlinarith [sq_nonneg (C - 1)],
      ⟨hf_cont.comp_continuousOn hγ_join.continuousOn,
        by simp [f, hγ_join.source], by simp [f, hγ_join.target]⟩,
      hrect', ?_, fun t ht ↦ ?_⟩
    · have hd1 := hd_le12 x.toX y.toX
      have hlen1 : curveLength γ 0 1 ≤ A * conformalDist ρ₁ x.toX y.toX := hγ_len
      have hlen2 : curveLength (f ∘ γ) 0 1 ≤ C * (A * (C * conformalDist ρ₂ x.toX y.toX)) :=
        hlen'.trans (mul_le_mul_of_nonneg_left
          (hlen1.trans (mul_le_mul_of_nonneg_left hd1 (zero_le_one.trans hA1))) hC_pos.le)
      calc curveLength (f ∘ γ) 0 1
          ≤ (C ^ 2 * A) * conformalDist ρ₂ x.toX y.toX := hlen2.trans_eq (by ring)
        _ = (Real.exp (2 * ε * B) * A) * dist x y := by rw [hC_sq]; rfl
    · have h0t := (hf_len (hγ_rect.mono le_rfl ht.2)).2
      have ht1 := (hf_len (hγ_rect.mono ht.1 le_rfl)).2
      have hmin : min (curveLength (f ∘ γ) 0 t) (curveLength (f ∘ γ) t 1) ≤
          C * min (curveLength γ 0 t) (curveLength γ t 1) := by
        rw [mul_min_of_nonneg _ _ hC_pos.le]
        exact min_le_min h0t ht1
      have hbd_t : boundaryDistCompletion (γ t) ≤ C * boundaryDistCompletion ((f ∘ γ) t) :=
        hbd_le (γ t).toX
      have hcone_t := hγ_cone t ht
      calc min (curveLength (f ∘ γ) 0 t) (curveLength (f ∘ γ) t 1)
          ≤ C * (A * (C * boundaryDistCompletion ((f ∘ γ) t))) :=
            hmin.trans (mul_le_mul_of_nonneg_left
              (hcone_t.trans (mul_le_mul_of_nonneg_left hbd_t (zero_le_one.trans hA1))) hC_pos.le)
        _ = (Real.exp (2 * ε * B) * A) * boundaryDistCompletion ((f ∘ γ) t) := by
            rw [← hC_sq]; ring

/-- **Bidirectional Uniformization Invariance Corollary** (Abstract, line 58, and Section 4,
`\label{allu_jose_004_024a}`–`\label{allu_jose_004_024}` of `arXiv:2510.11114v1`): if
$\phi : Y \to X$ is a $(1, \lambda)$-quasi-isometry between proper geodesic Gromov hyperbolic
spaces, $\omega \in \partial_\infty Y$ with $\omega' = \phi(\omega) \in \partial_\infty X$, $Y$ is
roughly starlike with respect to $\omega$, and $\epsilon > 0$, then $Y_\epsilon$ is a uniform
metric space if and only if $X_\epsilon$ is a uniform metric space. -/
theorem roughIsometry_isUniformMetricSpace_iff {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsGeodesicSpace X] [Metric.IsGromovHyperbolic X]
    [MetricSpace Y] [ProperSpace Y] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {lam K ε : ℝ} {φ : Y → X} (hφ : Metric.IsQuasiIsometry 1 lam φ)
    (o : Y) (ω : Metric.GromovBoundary o)
    (hstarY : IsRoughlyStarlike o K ω) (hε : 0 < ε) :
    (∃ A : ℝ, IsUniformMetricSpace (ConformalDeformation (busemannDensity o ω ε)) A) ↔
      ∃ A' : ℝ, IsUniformMetricSpace
        (ConformalDeformation
          (busemannDensity (φ o)
            (mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω) ε))
        A' := by
  constructor
  · rintro ⟨A, hunifY⟩
    obtain ⟨⟨δY, hδY⟩⟩ := ‹Metric.IsGromovHyperbolic Y›
    obtain ⟨ψ, hg_raw, _, hψφ_raw⟩ := hφ.exists_quasiInverse
    have hlam0 : 0 ≤ lam :=
      (Metric.isRoughIsometry_iff.mp (isRoughIsometry_of_isQuasiIsometry hφ)).1
    let lam' : ℝ := 3 * lam
    have hf : Metric.IsQuasiIsometry 1 lam' φ := hφ.mono le_rfl (by dsimp [lam']; linarith)
    have hg : Metric.IsQuasiIsometry 1 lam' ψ := by dsimp [lam']; convert hg_raw using 2; ring
    have hψφ : ∀ y : Y, dist (ψ (φ y)) y ≤ lam' := fun y ↦ by
      have h1 := hψφ_raw y; dsimp [lam']; linarith
    have hmap_eq : mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hf) o ω =
        mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω := by
      induction ω using Metric.GromovBoundary.ind with | h u hu => rfl
    let ω' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hφ) o ω
    let ω'' := mapGromovBoundary (isRoughIsometry_of_isQuasiIsometry hg) (φ o) ω'
    have hω''_eq : boundaryChangeBasepoint o (ψ (φ o)) ω = ω'' := by
      have h1 := boundaryChangeBasepoint_quasiInverse_eq hf hg hψφ o ω
      rw [hmap_eq] at h1
      calc boundaryChangeBasepoint o (ψ (φ o)) ω
          = boundaryChangeBasepoint o (ψ (φ o)) (boundaryChangeBasepoint (ψ (φ o)) o ω'') := by
              rw [h1]
        _ = ω'' := by rw [boundaryChangeBasepoint_trans, boundaryChangeBasepoint_self]
    have hstarY'' : IsRoughlyStarlike (ψ (φ o)) K ω'' :=
      hω''_eq ▸ hstarY.changeBasepoint (o₂ := ψ (φ o))
    have hb_diff : ∀ z : Y, |busemannFn o ω z - busemannFn (ψ (φ o)) ω'' z| ≤ lam' + 6 * δY := by
      intro z
      have h := abs_busemannFn_quasiInverse_sub_le hδY hf hg hψφ o z ω
      rw [hmap_eq, abs_sub_comm] at h
      exact h
    have hunifY'' := isUniformMetricSpace_busemannDensity_of_abs_busemannFn_sub_le hε
      (by dsimp [lam']; linarith [hδY.nonneg]) o ω (ψ (φ o)) ω'' hb_diff hunifY
    exact roughIsometry_preserves_isUniformMetricSpace hg (φ o) ω' hstarY'' hε hunifY''
  · rintro ⟨A', hunifX⟩
    obtain ⟨K', hstarX⟩ := hstarY.of_roughIsometry hφ
    exact roughIsometry_preserves_isUniformMetricSpace hφ o ω hstarX hε hunifX

end MainTheorem

/-! ### Non-Vacuity Witness on $\mathbb{R}$ -/

section NonVacuityWitness

/-- On $\mathbb{R}$, the Busemann function based at $+\infty$ (`Metric.posInfReal`) and $0$ equals
$b_{+\infty, 0}(x) = -x$. -/
theorem busemannFn_real_posInfReal (x : ℝ) :
    busemannFn (0 : ℝ) Metric.posInfReal x = -x := by
  obtain ⟨N, hN⟩ := abs_busemannFn_sub_dist_sub_le Metric.isDeltaHyperbolic_real_zero (0 : ℝ) x
    Metric.isGromovSeq_nat_real rfl
  let n : ℕ := max N (⌈|x|⌉₊ + 1)
  have hn_ge : N ≤ n := le_max_left _ _
  have hx_le : |x| ≤ (n : ℝ) := by
    have h1 : (⌈|x|⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    exact (Nat.le_ceil |x|).trans h1
  have h1 := hN n hn_ge
  rw [mul_zero] at h1
  have hd1 : dist x (n : ℝ) = (n : ℝ) - x := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [(abs_le.mp hx_le).2])]; ring
  have hd2 : dist (0 : ℝ) (n : ℝ) = (n : ℝ) := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [hd1, hd2, abs_nonpos_iff, sub_eq_zero] at h1
  change busemannFn (0 : ℝ) Metric.posInfReal x = (n : ℝ) - x - (n : ℝ) at h1
  linarith

/-- On $\mathbb{R}$ with $\epsilon = 1$ and $\omega = +\infty$, the Busemann conformal density is
$\rho_1(x) = e^x$. -/
@[grind =]
theorem busemannDensity_real_posInfReal_one (x : ℝ) :
    busemannDensity (0 : ℝ) Metric.posInfReal 1 x = Real.exp x := by
  rw [busemannDensity_apply, busemannFn_real_posInfReal]; ring_nf

/-- On $\mathbb{R}$, $\mathbb{R}$ is $0$-roughly starlike with respect to $+\infty$
(`Metric.posInfReal`). -/
theorem isRoughlyStarlike_real_posInfReal :
    IsRoughlyStarlike (0 : ℝ) 0 Metric.posInfReal := by
  refine ⟨le_rfl, fun x ↦ ⟨Metric.negInfReal, id, ?_, x, by simp⟩⟩
  refine ⟨Metric.isGeodesicLine_id_real, ?_, ?_⟩
  · exact ⟨Metric.isGromovSeq_neg_nat_real, rfl⟩
  · exact ⟨Metric.isGromovSeq_nat_real, rfl⟩

private lemma isGeodesicSegment_affine_real (x y : ℝ) :
    TauCeti.IsGeodesicSegment (fun t : ℝ ↦ x + t * (y - x)) x y := by
  refine ⟨by simp, by simp, fun s _ t _ ↦ ?_⟩
  simp only [Real.dist_eq, abs_sub_comm x y]
  rw [show x + s * (y - x) - (x + t * (y - x)) = (s - t) * (y - x) by ring, abs_mul]

private lemma pathIntegral_affine_real_posInfReal_one (x y : ℝ) :
    pathIntegral (busemannDensity (0 : ℝ) Metric.posInfReal 1)
      (fun t ↦ x + t * (y - x)) 0 1 = |Real.exp y - Real.exp x| := by
  let γ : ℝ → ℝ := fun t ↦ x + t * (y - x)
  have hγ_seg : TauCeti.IsGeodesicSegment γ x y := isGeodesicSegment_affine_real x y
  have hrect : IsRectifiableOn γ 0 1 := by
    rw [isRectifiableOn_iff, hγ_seg.eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
  have hlen_eq : curveLength γ 0 1 = |y - x| := by
    rw [curveLength_def, hγ_seg.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      Real.dist_eq, abs_sub_comm]
  rw [pathIntegral_def, hlen_eq]
  rcases le_or_gt x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy),
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))]
    have hcongr : EqOn (fun u : ℝ ↦ busemannDensity (0 : ℝ) Metric.posInfReal 1
        (arclengthParamOf γ 0 1 u)) (fun u : ℝ ↦ Real.exp (x + u)) (uIcc 0 (y - x)) := by
      rw [uIcc_of_le (sub_nonneg.mpr hxy)]; intro u hu; dsimp only
      rw [busemannDensity_real_posInfReal_one]
      rcases eq_or_lt_of_le (sub_nonneg.mpr hxy) with h0 | hpos
      · have hxy_eq : x = y := sub_eq_zero.mp (by linarith)
        have hu0 : u = 0 := le_antisymm (h0 ▸ hu.2) hu.1
        subst hxy_eq hu0
        rw [arclengthParamOf_eq_of_curveLength_eq zero_le_one hγ_seg.continuousOn hrect
          (left_mem_Icc.mpr zero_le_one) (curveLength_self γ 0)]
        simp [γ]
      · have hlen_u : curveLength γ 0 (u / (y - x)) = u := by
          let φ : ℝ → ℝ := fun s ↦ s * (u / (y - x))
          have hφ_nn : 0 ≤ u / (y - x) := div_nonneg hu.1 hpos.le
          have him : φ '' Icc 0 1 = Icc 0 (u / (y - x)) := by
            refine Subset.antisymm (by
              rintro _ ⟨s, hs, rfl⟩
              exact ⟨mul_nonneg hs.1 hφ_nn, mul_le_of_le_one_left hφ_nn hs.2⟩) ?_
            have hiv := intermediate_value_Icc (f := φ) zero_le_one
              (continuous_id.mul continuous_const).continuousOn
            simpa [φ] using hiv
          have hsub : TauCeti.IsGeodesicSegment (γ ∘ φ) x (γ (u / (y - x))) :=
            ⟨by simp [γ, φ], by simp [γ, φ], fun s₁ _ s₂ _ ↦ by
              simp only [Function.comp_apply, γ, φ, Real.dist_eq]
              rw [show x + s₁ * (u / (y - x)) * (y - x) - (x + s₂ * (u / (y - x)) * (y - x)) =
                    (s₁ - s₂) * u by field_simp [hpos.ne']; ring,
                show x - (x + u / (y - x) * (y - x)) = -u by field_simp [hpos.ne']; ring,
                abs_mul, abs_neg, abs_of_nonneg hu.1]⟩
          rw [← curveLength_comp_monotoneOn γ
              (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_right h hφ_nn) him,
            curveLength_def, hsub.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
          simp only [γ, Real.dist_eq, sub_add_cancel_left, abs_neg]
          rw [div_mul_cancel₀ _ hpos.ne', abs_of_nonneg hu.1]
        have hmem_u : u / (y - x) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg hu.1 hpos.le, (div_le_one hpos).mpr hu.2⟩
        rw [arclengthParamOf_eq_of_curveLength_eq zero_le_one hγ_seg.continuousOn hrect
          hmem_u hlen_u]
        dsimp [γ]; rw [div_mul_cancel₀ _ hpos.ne']
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ u ∈ uIcc 0 (y - x), HasDerivAt (fun s : ℝ ↦ Real.exp (x + s))
        (Real.exp (x + u)) u := fun u _ ↦ by
      simpa using ((hasDerivAt_id u).const_add x).exp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.add continuous_id)).intervalIntegrable
        0 (y - x)),
      add_sub_cancel, add_zero]
  · have hpos : 0 < x - y := sub_pos.mpr hyx
    have habs_yx : |y - x| = x - y := by
      rw [abs_of_neg (sub_neg.mpr hyx)]; ring
    have habs_exp : |Real.exp y - Real.exp x| = Real.exp x - Real.exp y := by
      rw [abs_of_neg (sub_neg.mpr (Real.exp_lt_exp.mpr hyx))]; ring
    rw [habs_yx, habs_exp]
    have hcongr : EqOn (fun u : ℝ ↦ busemannDensity (0 : ℝ) Metric.posInfReal 1
        (arclengthParamOf γ 0 1 u)) (fun u : ℝ ↦ Real.exp (x - u)) (uIcc 0 (x - y)) := by
      rw [uIcc_of_le hpos.le]; intro u hu; dsimp only
      rw [busemannDensity_real_posInfReal_one]
      have hlen_u : curveLength γ 0 (u / (x - y)) = u := by
        let φ : ℝ → ℝ := fun s ↦ s * (u / (x - y))
        have hφ_nn : 0 ≤ u / (x - y) := div_nonneg hu.1 hpos.le
        have him : φ '' Icc 0 1 = Icc 0 (u / (x - y)) := by
          refine Subset.antisymm (by
            rintro _ ⟨s, hs, rfl⟩
            exact ⟨mul_nonneg hs.1 hφ_nn, mul_le_of_le_one_left hφ_nn hs.2⟩) ?_
          have hiv := intermediate_value_Icc (f := φ) zero_le_one
            (continuous_id.mul continuous_const).continuousOn
          simpa [φ] using hiv
        have hyx_eq : y - x = -(x - y) := by ring
        have hsub : TauCeti.IsGeodesicSegment (γ ∘ φ) x (γ (u / (x - y))) :=
          ⟨by simp [γ, φ], by simp [γ, φ], fun s₁ _ s₂ _ ↦ by
            simp only [Function.comp_apply, γ, φ, Real.dist_eq]
            rw [hyx_eq,
              show x + s₁ * (u / (x - y)) * -(x - y) - (x + s₂ * (u / (x - y)) * -(x - y)) =
                    -(s₁ - s₂) * u by field_simp [hpos.ne']; ring,
              show x - (x + u / (x - y) * -(x - y)) = u by field_simp [hpos.ne']; ring,
              abs_mul, abs_neg, abs_of_nonneg hu.1]⟩
        rw [← curveLength_comp_monotoneOn γ
            (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_right h hφ_nn) him,
          curveLength_def, hsub.eVariationOn_eq, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
        simp only [γ, Real.dist_eq]
        rw [hyx_eq, show x - (x + u / (x - y) * -(x - y)) = u by field_simp [hpos.ne']; ring,
          abs_of_nonneg hu.1]
      have hmem_u : u / (x - y) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hu.1 hpos.le, (div_le_one hpos).mpr hu.2⟩
      rw [arclengthParamOf_eq_of_curveLength_eq zero_le_one hγ_seg.continuousOn hrect
        hmem_u hlen_u]
      dsimp [γ]
      have hyx_eq : y - x = -(x - y) := by ring
      rw [hyx_eq, show x + u / (x - y) * -(x - y) = x - u by field_simp [hpos.ne']; ring]
    rw [intervalIntegral.integral_congr hcongr]
    have hderiv : ∀ u ∈ uIcc 0 (x - y), HasDerivAt (fun s : ℝ ↦ -Real.exp (x - s))
        (Real.exp (x - u)) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ x - s) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub x
      convert (hd1.exp).neg using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).intervalIntegrable
        0 (x - y))]
    ring_nf

/-- Explicit conformal path distance on $\mathbb{R}$ for $\rho_1(x) = e^x$:
$d_1(x, y) = |e^y - e^x|$. -/
theorem conformalDist_real_posInfReal_one (x y : ℝ) :
    conformalDist (busemannDensity (0 : ℝ) Metric.posInfReal 1) x y =
      |Real.exp y - Real.exp x| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [conformalDist_def, conformalEDist_comm, ← conformalDist_def, abs_sub_comm]
    exact this y x (le_of_not_ge hxy)
  have hle : conformalDist (busemannDensity (0 : ℝ) Metric.posInfReal 1) x y ≤
      Real.exp y - Real.exp x := by
    let γ : ℝ → ℝ := fun t ↦ x + t * (y - x)
    have hγ_seg : TauCeti.IsGeodesicSegment γ x y := isGeodesicSegment_affine_real x y
    have hrect : IsRectifiableOn γ 0 1 := by
      rw [isRectifiableOn_iff, hγ_seg.eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
    refine (conformalDist_le_pathIntegral hγ_seg.isCurveJoining hrect
      (fun z _ ↦ (busemannDensity_pos _ _ _ z).le)).trans_eq ?_
    rw [pathIntegral_affine_real_posInfReal_one,
      abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))]
  have hge : Real.exp y - Real.exp x ≤
      conformalDist (busemannDensity (0 : ℝ) Metric.posInfReal 1) x y := by
    refine le_conformalDist_of_arclength_bound (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))
      fun β _ _ harc harc0 harcL _ ↦ ?_
    let L := curveLength β 0 1
    let β_arc := arclengthParamOf β 0 1
    rw [pathIntegral_eq_integral_of_isArclengthParam _ harc le_rfl harc.nonneg le_rfl]
    simp_rw [busemannDensity_real_posInfReal_one]
    have hmesh : ∀ m : ℕ, Real.exp y - Real.exp x ≤
        (∫ s in (0 : ℝ)..L, Real.exp (β_arc s)) +
          2 * L * (Real.exp (y + 2 * L) * (L / (2 ^ m : ℝ))) := by
      intro m
      let K : ℕ := 2 ^ m
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      let step : ℝ := L / (K : ℝ)
      have hstep_nn : 0 ≤ step := div_nonneg harc.nonneg hK_pos.le
      have hpt_mem : ∀ k ≤ K, (k : ℝ) * step ∈ Icc (0 : ℝ) L := fun k hk ↦
        ⟨mul_nonneg (Nat.cast_nonneg k) hstep_nn,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hstep_nn).trans_eq
            (mul_div_cancel₀ L hK_pos.ne')⟩
      have htel_exp : Real.exp y - Real.exp x =
          ∑ k ∈ Finset.range K,
            (Real.exp (β_arc (((k + 1 : ℕ) : ℝ) * step)) - Real.exp (β_arc ((k : ℝ) * step))) := by
        rw [Finset.sum_range_sub (fun k ↦ Real.exp (β_arc ((k : ℝ) * step))) K,
          Nat.cast_zero, zero_mul]
        have hKs : (K : ℝ) * step = L := mul_div_cancel₀ L hK_pos.ne'
        have h0 : β_arc 0 = x := harc0
        have hL : β_arc ((K : ℝ) * step) = y := by rw [hKs]; exact harcL
        rw [h0, hL]
      have htel_int : (∫ s in (0 : ℝ)..L, Real.exp (β_arc s)) =
          ∑ k ∈ Finset.range K,
            ∫ s in ((k : ℝ) * step)..(((k + 1 : ℕ) : ℝ) * step), Real.exp (β_arc s) := by
        have hint : IntervalIntegrable (fun s ↦ Real.exp (β_arc s)) volume 0 L :=
          (Real.continuous_exp.comp_continuousOn harc.continuousOn).intervalIntegrable_of_Icc
            harc.nonneg
        rw [integral_sum_adjacent hint K (fun k ↦ (k : ℝ) * step)
          (fun a b hab ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hstep_nn) hpt_mem,
          Nat.cast_zero, zero_mul]
        dsimp [step]; rw [mul_div_cancel₀ L hK_pos.ne']
      rw [htel_exp, htel_int]
      have hsum_bound :
          (∑ k ∈ Finset.range K,
            (Real.exp (β_arc (((k + 1 : ℕ) : ℝ) * step)) - Real.exp (β_arc ((k : ℝ) * step)))) ≤
          ∑ k ∈ Finset.range K,
            ((∫ s in ((k : ℝ) * step)..(((k + 1 : ℕ) : ℝ) * step), Real.exp (β_arc s)) +
              2 * (Real.exp (y + 2 * L) * step ^ 2)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_lt := Finset.mem_range.mp hk
        let a_k := (k : ℝ) * step
        let b_k := ((k + 1 : ℕ) : ℝ) * step
        have hak_mem := hpt_mem k hk_lt.le
        have hbk_mem := hpt_mem (k + 1) hk_lt
        have hab_k : a_k ≤ b_k :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) hstep_nn
        have hdiff_ab : b_k - a_k = step := by dsimp [a_k, b_k]; push_cast; ring
        have hdist_ab : |β_arc b_k - β_arc a_k| ≤ step := by
          rw [← Real.dist_eq, dist_comm]
          have hlip := harc.dist_le hak_mem hbk_mem
          rw [abs_of_nonpos (by linarith), neg_sub, hdiff_ab] at hlip; exact hlip
        have hexp_diff : Real.exp (β_arc b_k) - Real.exp (β_arc a_k) ≤
            Real.exp (β_arc a_k) * step + Real.exp (y + 2 * L) * step ^ 2 := by
          have hsub_le : β_arc b_k - β_arc a_k ≤ step := (le_abs_self _).trans hdist_ab
          have h1 : Real.exp (β_arc b_k) ≤ Real.exp (β_arc a_k) * Real.exp step := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
          have h_exp_quad : Real.exp step ≤ 1 + step + Real.exp step * step ^ 2 := by
            have hftc1 : Real.exp step - 1 = ∫ u in (0 : ℝ)..step, Real.exp u := by
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
                (fun u _ ↦ Real.hasDerivAt_exp u) (Real.continuous_exp.intervalIntegrable 0 step),
                Real.exp_zero]
            have hftc2 : ∫ u in (0 : ℝ)..step, Real.exp u ≤ step * Real.exp step := by
              have hm := intervalIntegral.integral_mono_on (μ := volume) hstep_nn
                (Real.continuous_exp.intervalIntegrable 0 step) intervalIntegrable_const
                (fun u hu ↦ Real.exp_le_exp.mpr hu.2)
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
              exact hm
            have hstep_sq : step ≤ 1 + step ^ 2 := by nlinarith [sq_nonneg (step - 1 / 2)]
            nlinarith [Real.one_le_exp hstep_nn]
          have h_ak_le : β_arc a_k ≤ y + L := by
            have hdist_y : |β_arc a_k - y| ≤ L := by
              rw [← harcL, ← Real.dist_eq]
              exact (harc.dist_le hak_mem (right_mem_Icc.mpr harc.nonneg)).trans
                (by rw [abs_of_nonpos (by linarith [hak_mem.2])]; linarith [hak_mem.1])
            linarith [(abs_le.mp hdist_y).2]
          have h_step_le_L : step ≤ L := by
            dsimp [step]; exact div_le_self harc.nonneg (by norm_cast; exact Nat.one_le_two_pow)
          calc Real.exp (β_arc b_k) - Real.exp (β_arc a_k)
              ≤ Real.exp (β_arc a_k) * (Real.exp step - 1) := by linarith
            _ ≤ Real.exp (β_arc a_k) * (step + Real.exp step * step ^ 2) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = Real.exp (β_arc a_k) * step +
                  (Real.exp (β_arc a_k) * Real.exp step) * step ^ 2 := by ring
            _ ≤ Real.exp (β_arc a_k) * step + Real.exp (y + 2 * L) * step ^ 2 := by
                gcongr
                rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        have hint_sub : Real.exp (β_arc a_k) * step - Real.exp (y + 2 * L) * step ^ 2 ≤
            ∫ s in a_k..b_k, Real.exp (β_arc s) := by
          have hint_k : IntervalIntegrable (fun s ↦ Real.exp (β_arc s)) volume a_k b_k :=
            ((Real.continuous_exp.comp_continuousOn harc.continuousOn).intervalIntegrable_of_Icc
              harc.nonneg).mono_set (by
                rw [uIcc_of_le hab_k, uIcc_of_le harc.nonneg]
                exact Icc_subset_Icc hak_mem.1 hbk_mem.2)
          have hpt_lb : ∀ s ∈ Icc a_k b_k,
              Real.exp (β_arc a_k) - Real.exp (y + 2 * L) * step ≤ Real.exp (β_arc s) := by
            intro s hs
            have hs_mem : s ∈ Icc (0 : ℝ) L := ⟨hak_mem.1.trans hs.1, hs.2.trans hbk_mem.2⟩
            have hdist_sa : |β_arc a_k - β_arc s| ≤ step := by
              rw [← Real.dist_eq]
              have hlip := harc.dist_le hak_mem hs_mem
              rw [abs_of_nonpos (by linarith [hs.1])] at hlip; linarith [hs.2, hdiff_ab]
            have h1 : Real.exp (β_arc a_k) ≤ Real.exp (β_arc s) * Real.exp step := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdist_sa).2])
            have h2 : Real.exp step ≤ 1 + Real.exp step * step := by
              have hftc1 : Real.exp step - 1 = ∫ u in (0 : ℝ)..step, Real.exp u := by
                rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (fun u _ ↦ Real.hasDerivAt_exp u) (Real.continuous_exp.intervalIntegrable 0 step),
                  Real.exp_zero]
              have hftc2 : ∫ u in (0 : ℝ)..step, Real.exp u ≤ step * Real.exp step := by
                have hm := intervalIntegral.integral_mono_on (μ := volume) hstep_nn
                  (Real.continuous_exp.intervalIntegrable 0 step) intervalIntegrable_const
                  (fun u hu ↦ Real.exp_le_exp.mpr hu.2)
                rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
                exact hm
              linarith
            have hs_le_yL : β_arc s + step ≤ y + 2 * L := by
              have hdist_y : |β_arc s - y| ≤ L := by
                rw [← harcL, ← Real.dist_eq]
                exact (harc.dist_le hs_mem (right_mem_Icc.mpr harc.nonneg)).trans
                  (by rw [abs_of_nonpos (by linarith [hs_mem.2])]; linarith [hs_mem.1])
              have h_step_le_L : step ≤ L := by
                dsimp [step]; exact div_le_self harc.nonneg (by norm_cast; exact Nat.one_le_two_pow)
              linarith [(abs_le.mp hdist_y).2]
            have hnonpos := mul_nonpos_of_nonpos_of_nonneg
              (sub_nonpos.mpr (Real.exp_le_exp.mpr hs_le_yL)) hstep_nn
            calc Real.exp (β_arc a_k) - Real.exp (y + 2 * L) * step
                ≤ Real.exp (β_arc s) * (1 + Real.exp step * step) - Real.exp (y + 2 * L) * step :=
                  sub_le_sub_right (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)) _
              _ = Real.exp (β_arc s) +
                    ((Real.exp (β_arc s + step) - Real.exp (y + 2 * L)) * step) := by
                  rw [Real.exp_add (β_arc s) step]; ring
              _ ≤ Real.exp (β_arc s) := by linarith
          have hlo := intervalIntegral.integral_mono_on hab_k intervalIntegrable_const hint_k hpt_lb
          simp only [intervalIntegral.integral_const, smul_eq_mul, hdiff_ab] at hlo
          linarith [show step * (Real.exp (β_arc a_k) - Real.exp (y + 2 * L) * step) =
            Real.exp (β_arc a_k) * step - Real.exp (y + 2 * L) * step ^ 2 by ring]
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        at hsum_bound
      have h_eq_2 : (K : ℝ) * 2 * (Real.exp (y + 2 * L) * step ^ 2) =
          2 * L * (Real.exp (y + 2 * L) * (L / (2 ^ m : ℝ))) := by
        dsimp [step, K]; push_cast; field_simp
      linarith [hsum_bound, h_eq_2]
    have htend_zero : Tendsto (fun m : ℕ ↦ 2 * L * (Real.exp (y + 2 * L) * (L / (2 ^ m : ℝ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Tendsto (fun m : ℕ ↦ 2 * L * (Real.exp (y + 2 * L) * (L * (1 / 2 : ℝ) ^ m)))
          atTop (𝓝 (2 * L * (Real.exp (y + 2 * L) * (L * 0)))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul h1))
      simpa [div_eq_mul_inv, one_div, inv_pow] using h2
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_const_nhds.add htend_zero) (Eventually.of_forall hmesh)
    simpa using hlim
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy))]
  exact le_antisymm hle hge

/-- Non-vacuity witness on $\mathbb{R}$: the $\epsilon = 1$ Busemann conformal deformation of
$\mathbb{R}$ based at $+\infty$ (`Metric.posInfReal`) and $0$ is a $2$-uniform metric space. -/
theorem isUniformMetricSpace_conformalDeformation_real_one :
    IsUniformMetricSpace
      (ConformalDeformation (busemannDensity (0 : ℝ) Metric.posInfReal 1)) 2 := by
  let ρ := busemannDensity (0 : ℝ) Metric.posInfReal 1
  have hncomp : ¬ CompleteSpace (ConformalDeformation ρ) :=
    not_completeSpace_conformalDeformation_of_ne_boundary Metric.isDeltaHyperbolic_real_zero
      zero_lt_one (0 : ℝ) Metric.posInfReal_ne_negInfReal.symm
  refine ⟨ConformalDeformation.instLocallyCompactSpaceBusemann (0 : ℝ) Metric.posInfReal 1,
    hncomp, by norm_num, fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x₀ : ℝ, ConformalDeformation.ofX x₀ = x := ⟨x.toX, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y₀ : ℝ, ConformalDeformation.ofX y₀ = y := ⟨y.toX, rfl⟩
  let γ : ℝ → ℝ := fun t ↦ x + t * (y - x)
  have hγ_seg : TauCeti.IsGeodesicSegment γ x y := isGeodesicSegment_affine_real x y
  have hrect_R : IsRectifiableOn γ 0 1 := by
    rw [isRectifiableOn_iff, hγ_seg.eVariationOn_eq, edist_dist]; exact ENNReal.ofReal_ne_top
  let β : ℝ → ConformalDeformation ρ := ConformalDeformation.ofX (ρ := ρ) ∘ γ
  have hβ_cont : ContinuousOn β (Icc 0 1) :=
    (ConformalDeformation.homeomorphOfIsGeodesicSpace
      (isConformalWeight_busemannDensity (0 : ℝ) Metric.posInfReal 1)).continuous.comp_continuousOn
      hγ_seg.continuousOn
  have hβ_join : TauCeti.IsCurveJoining β (ConformalDeformation.ofX x)
      (ConformalDeformation.ofX y) :=
    ⟨hβ_cont, by simp [β, hγ_seg.source], by simp [β, hγ_seg.target]⟩
  have hlen_tot := ConformalDeformation.curveLength_eq_pathIntegral
    (isConformalWeight_busemannDensity (0 : ℝ) Metric.posInfReal 1) zero_le_one
    hγ_seg.continuousOn hrect_R
  have hpi_tot : pathIntegral ρ γ 0 1 = |Real.exp y - Real.exp x| :=
    pathIntegral_affine_real_posInfReal_one x y
  have hpi_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      pathIntegral ρ γ a b = |Real.exp (γ b) - Real.exp (γ a)| := by
    intro a b ha hab hb
    let φ : ℝ → ℝ := fun s ↦ a + s * (b - a)
    have him : φ '' Icc 0 1 = Icc a b := by
      have hiv := intermediate_value_Icc (f := φ) zero_le_one
        ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
      simp only [φ, zero_mul, add_zero, one_mul, add_sub_cancel] at hiv
      refine le_antisymm ?_ hiv
      rintro _ ⟨s, hs, rfl⟩
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    have hcomp : pathIntegral ρ (γ ∘ φ) 0 1 = pathIntegral ρ γ a b :=
      pathIntegral_comp_monotoneOn ρ γ zero_le_one
        (fun _ _ _ _ h ↦ by dsimp [φ]; nlinarith [sub_nonneg.mpr hab])
        ((continuous_const.add (continuous_id.mul continuous_const)).continuousOn)
        him (hγ_seg.continuousOn.mono (Icc_subset_Icc ha hb)) (hrect_R.mono ha hb)
    have haff : γ ∘ φ = fun s : ℝ ↦ γ a + s * (γ b - γ a) := by
      ext s; dsimp [γ, φ]; ring
    rw [← hcomp, haff]
    exact pathIntegral_affine_real_posInfReal_one (γ a) (γ b)
  refine ⟨β, by norm_num, hβ_join, hlen_tot.1, ?_, fun t ht ↦ ?_⟩
  · rw [hlen_tot.2, hpi_tot, ConformalDeformation.dist_busemann_eq,
      ConformalDeformation.toX_ofX, ConformalDeformation.toX_ofX,
      conformalDist_real_posInfReal_one]
    linarith [abs_nonneg (Real.exp y - Real.exp x)]
  · have hlen0t := ConformalDeformation.curveLength_eq_pathIntegral
      (isConformalWeight_busemannDensity (0 : ℝ) Metric.posInfReal 1) ht.1
      (hγ_seg.continuousOn.mono (Icc_subset_Icc le_rfl ht.2)) (hrect_R.mono le_rfl ht.2)
    have hlent1 := ConformalDeformation.curveLength_eq_pathIntegral
      (isConformalWeight_busemannDensity (0 : ℝ) Metric.posInfReal 1) ht.2
      (hγ_seg.continuousOn.mono (Icc_subset_Icc ht.1 le_rfl)) (hrect_R.mono ht.1 le_rfl)
    have hbd_low : Real.exp (γ t) ≤
        2 * boundaryDistCompletion (ConformalDeformation.ofX (ρ := ρ) (γ t)) := by
      have h33 := le_boundaryDistCompletion_busemannDensity Metric.isDeltaHyperbolic_real_zero
        zero_lt_one (0 : ℝ) Metric.posInfReal hncomp (γ t)
      have hρ_eq : busemannDensity (0 : ℝ) Metric.posInfReal 1 (γ t) = Real.exp (γ t) :=
        busemannDensity_real_posInfReal_one (γ t)
      have hexp0 : Real.exp (-10 * 1 * 0) = 1 := by norm_num
      rw [hexp0, hρ_eq] at h33
      linarith
    rcases le_or_gt x y with hxy | hyx
    · have hx_le : x ≤ γ t := by dsimp [γ]; nlinarith [ht.1, sub_nonneg.mpr hxy]
      refine (min_le_left _ _).trans ?_
      change curveLength β 0 t ≤ 2 * boundaryDistCompletion (ConformalDeformation.ofX (γ t))
      rw [hlen0t.2, hpi_sub 0 t le_rfl ht.1 ht.2, hγ_seg.source,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hx_le))]
      linarith [Real.exp_pos x]
    · have hy_le : y ≤ γ t := by
        dsimp [γ]
        have h1 : (1 - t) * (x - y) ≥ 0 := mul_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr hyx).le
        linarith
      refine (min_le_right _ _).trans ?_
      change curveLength β t 1 ≤ 2 * boundaryDistCompletion (ConformalDeformation.ofX (γ t))
      rw [hlent1.2, hpi_sub t 1 ht.1 ht.2 le_rfl, hγ_seg.target, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hy_le))]
      linarith [Real.exp_pos y]

end NonVacuityWitness

end Papers.arxiv_2510_11114
