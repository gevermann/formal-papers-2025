module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.ZetaMLEConsistency

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Triangular-Array Bahadur Representation of the Zeta MLE (`arXiv:2512.24128v1`)

Formalizes the triangular-array Bahadur representation (`\eqref{eq:BRMLE}`) for the Zeta
maximum-likelihood estimator `\widehat{s}_n` from Section 2.1 of Bruno Ebner and Daniel Hlubinka,
*A goodness-of-fit test for the Zeta distribution with unknown parameter* (`arXiv:2512.24128v1`),
under standard Lean axioms:

* `Papers.arxiv_2512_24128.bahadur_zetaMLE_centered`: unconditional `s_n`-centered Bahadur
  expansion `√n (\widehat{s}_n - s_n) - I(s_n)⁻¹ n⁻¹/² ∑ u(X_{n,j}; s_n) → 0` in probability
  (and with `I(s_0)⁻¹`) for every triangular array `s_n → s_0 > 1`.
* `Papers.arxiv_2512_24128.bahadur_zetaMLE_of_tendsto_sqrt_mul_sq` &
  `Papers.arxiv_2512_24128.bahadur_zetaMLE_fixed_center_iff_of_deriv_ne_zero`: fixed-center
  `s_0`-centered Bahadur expansion `√n (\widehat{s}_n - s_0) - I(s_0)⁻¹ n⁻¹/² ∑ u(X_{n,j}; s_0) → 0`
  in probability under `√n (s_n - s_0)^2 → 0`, together with necessity of `√n (s_n - s_0)^2 → 0`
  whenever `I'(s_0) ≠ 0`.
* `Papers.arxiv_2512_24128.slowDriftParam` &
  `Papers.arxiv_2512_24128.bahadur_zetaMLE_fixed_center_counterexample`: explicit slow-drift
  triangular-array counterexample `s_n = 4 + (n + 1)^(-1/5) → 4` under which the literal
  `s_0`-centered display `\eqref{eq:BRMLE}` diverges to `+∞` in probability
  (`README.md#formalization-notes`, §3).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_24128

open RiemannZeta

/-! ### Triangular-Array Bahadur Representation (`\eqref{eq:BRMLE}`) -/

section BahadurRepresentation

private lemma abs_sub_le_abs_sub_of_mem_segment {x y u : ℝ} (hu : u ∈ segment ℝ x y) :
    |u - x| ≤ |y - x| := by
  have hu_mem : u ∈ uIcc x y := by rwa [segment_eq_uIcc] at hu
  rw [abs_le]
  rcases le_total x y with hle | hle
  · rw [uIcc_of_le hle] at hu_mem
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩
  · rw [uIcc_of_ge hle] at hu_mem
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    exact ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩

private lemma tendsto_sqrt_natCast_atTop : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.2 fun M ↦ ⟨Nat.ceil (max M 0 ^ 2), fun n hn ↦
    (le_max_left M 0).trans (Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn)))⟩

private lemma sampleMean_log_sub_negLogDerivZeta_eq {n : ℕ} (hn : 0 < n) (r : ℝ)
    (Y : Fin n → ℕ) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (Y j : ℝ) - negLogDerivZeta r =
      -(√(n : ℝ))⁻¹ * ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore r (Y j)) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [zetaScore_def, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  have hsq : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  calc (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (Y j : ℝ) - negLogDerivZeta r
      = (n : ℝ)⁻¹ * (∑ j : Fin n, Real.log (Y j : ℝ) - (n : ℝ) * negLogDerivZeta r) := by
          field_simp [hn_ne]
    _ = ((√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹) *
          (∑ j : Fin n, Real.log (Y j : ℝ) - (n : ℝ) * negLogDerivZeta r) := by rw [hsq]
    _ = -(√(n : ℝ))⁻¹ * ((√(n : ℝ))⁻¹ *
          (-∑ j : Fin n, Real.log (Y j : ℝ) + (n : ℝ) * negLogDerivZeta r)) := by ring

private lemma invNegLogDerivZeta_quadratic_bound {a b : ℝ} (ha : 0 < a) :
    ∃ C ≥ 0, ∀ y ∈ Set.Icc a b, ∀ y₀ ∈ Set.Icc a b,
      |invNegLogDerivZeta y - invNegLogDerivZeta y₀ +
          (zetaFisherInfo (invNegLogDerivZeta y₀))⁻¹ * (y - y₀)| ≤
        C * (y - y₀) ^ 2 := by
  let g := invNegLogDerivZeta
  let g' : ℝ → ℝ := fun u ↦ -(zetaFisherInfo (g u))⁻¹
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    continuousOn_invNegLogDerivZeta.mono fun _ h ↦ lt_of_lt_of_le ha h.1
  have hg_gt : ∀ u ∈ Set.Icc a b, 1 < g u := fun _ hu ↦
    (invNegLogDerivZeta_spec (lt_of_lt_of_le ha hu.1)).1
  have hg''_cont : ContinuousOn
      (fun u ↦ -deriv zetaFisherInfo (g u) / zetaFisherInfo (g u) ^ 3)
      (Set.Icc a b) := by
    have hI' : ContinuousOn (deriv zetaFisherInfo) (Set.Ioi 1) :=
      (contDiffOn_zetaFisherInfo.deriv_of_isOpen (m := 0) isOpen_Ioi
        (by simp)).continuousOn
    refine ContinuousOn.div (ContinuousOn.neg (hI'.comp hg_cont hg_gt))
      ((contDiffOn_zetaFisherInfo.continuousOn.comp hg_cont hg_gt).pow 3)
      fun u hu ↦ pow_ne_zero 3 (zetaFisherInfo_pos (hg_gt u hu)).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg''_cont
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  refine ⟨C, hC, fun y hy y₀ hy₀ ↦ ?_⟩
  have hg'_deriv : ∀ u ∈ segment ℝ y₀ y,
      HasDerivWithinAt g'
        (-deriv zetaFisherInfo (g u) / zetaFisherInfo (g u) ^ 3)
        (segment ℝ y₀ y) u := fun u hu ↦ by
    have hu_icc : u ∈ Set.Icc a b := (convex_Icc a b).segment_subset hy₀ hy hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu_icc.1
    have hsu : 1 < g u := (invNegLogDerivZeta_spec hu_pos).1
    have hgu : HasDerivAt g (-(zetaFisherInfo (g u))⁻¹) u :=
      hasDerivAt_invNegLogDerivZeta hu_pos
    have hIu : HasDerivAt zetaFisherInfo (deriv zetaFisherInfo (g u)) (g u) := by
      have h := hasDerivAt_zetaFisherInfo hsu
      rwa [← h.deriv] at h
    have hIu_ne : zetaFisherInfo (g u) ≠ 0 := (zetaFisherInfo_pos hsu).ne'
    have hinv := (hIu.comp u hgu).inv hIu_ne
    refine hinv.neg.hasDerivWithinAt.congr_deriv ?_
    simp only [Function.comp_apply]; field_simp [hIu_ne]
  have hg'_diff (u : ℝ) (hu : u ∈ segment ℝ y₀ y) : |g' u - g' y₀| ≤ C * |u - y₀| := by
    have hseg : segment ℝ y₀ u ⊆ segment ℝ y₀ y :=
      (convex_segment y₀ y).segment_subset (left_mem_segment ℝ y₀ y) hu
    have hbound : ∀ v ∈ segment ℝ y₀ u,
        ‖-deriv zetaFisherInfo (g v) / zetaFisherInfo (g v) ^ 3‖ ≤ C :=
      fun v hv ↦ by
      rw [Real.norm_eq_abs]
      exact (Real.norm_eq_abs _ ▸ hM v ((convex_Icc a b).segment_subset hy₀ hy (hseg hv))).trans
        (le_max_left M 0)
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv ↦ (hg'_deriv v (hseg hv)).mono hseg) hbound (convex_segment y₀ u)
      (left_mem_segment ℝ y₀ u) (right_mem_segment ℝ y₀ u)
    simpa only [Real.norm_eq_abs] using hle
  let φ : ℝ → ℝ := fun u ↦ g u - g y₀ - g' y₀ * (u - y₀)
  have hφ_deriv : ∀ u ∈ segment ℝ y₀ y,
      HasDerivWithinAt φ (g' u - g' y₀) (segment ℝ y₀ y) u := fun u hu ↦ by
    have hu_icc : u ∈ Set.Icc a b := (convex_Icc a b).segment_subset hy₀ hy hu
    have h1 := hasDerivAt_invNegLogDerivZeta (lt_of_lt_of_le ha hu_icc.1)
    have h2 : HasDerivAt (fun w ↦ g' y₀ * (w - y₀)) (g' y₀) u := by
      simpa using ((hasDerivAt_id u).sub_const y₀).const_mul (g' y₀)
    exact ((h1.sub_const _).sub h2).hasDerivWithinAt
  have hφ_bound : ∀ u ∈ segment ℝ y₀ y, ‖g' u - g' y₀‖ ≤ C * |y - y₀| := fun u hu ↦ by
    rw [Real.norm_eq_abs]
    exact (hg'_diff u hu).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_abs_sub_of_mem_segment hu) hC)
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
    (convex_segment y₀ y) (left_mem_segment ℝ y₀ y) (right_mem_segment ℝ y₀ y)
  have hφ0 : φ y₀ = 0 := by simp [φ]
  rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hres
  have hrew : g y - g y₀ + (zetaFisherInfo (g y₀))⁻¹ * (y - y₀) = φ y := by
    simp [φ, g']
  rw [hrew]
  calc |φ y|
      ≤ (C * |y - y₀|) * |y - y₀| := hres
    _ = C * (y - y₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Unconditional `s_n`-centered Bahadur representation (`\eqref{eq:BRMLE}`)**: for every
triangular array with `1 < s n` and `s n → s₀ > 1`,
`√n (s_hat_n - s_n) - I(s_n)⁻¹ n⁻¹/² ∑ u(X_{n,j}; s_n) → 0` in probability (and likewise with
`I(s₀)⁻¹`). -/
theorem bahadur_zetaMLE_centered {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    (∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
          (zetaFisherInfo (s n))⁻¹ * (√(n : ℝ))⁻¹ *
            ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
          (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
            ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|}) atTop (𝓝 0)) := by
  let y₀ := negLogDerivZeta s₀
  have hy₀ : 0 < y₀ := negLogDerivZeta_pos hs₀
  let a := y₀ / 2
  let b := 2 * y₀
  have ha : 0 < a := half_pos hy₀
  obtain ⟨C, _, hquad⟩ := invNegLogDerivZeta_quadratic_bound (b := b) ha
  have hy_lim : Tendsto (fun n ↦ negLogDerivZeta (s n)) atTop (𝓝 y₀) :=
    (contDiffOn_negLogDerivZeta.continuousOn.continuousAt
      (Ioi_mem_nhds hs₀)).tendsto.comp hs_lim
  have hI_lim : Tendsto (fun n ↦ zetaFisherInfo (s n)) atTop
      (𝓝 (zetaFisherInfo s₀)) :=
    (contDiffOn_zetaFisherInfo.continuousOn.continuousAt
      (Ioi_mem_nhds hs₀)).tendsto.comp hs_lim
  have hIinv_lim : Tendsto (fun n ↦ (zetaFisherInfo (s n))⁻¹) atTop
      (𝓝 (zetaFisherInfo s₀)⁻¹) :=
    hI_lim.inv₀ (zetaFisherInfo_pos hs₀).ne'
  obtain ⟨B, -, hB⟩ := tendsto_prob_sum_zetaScore_sq_bound hs_gt hs_lim hs₀ hindep hX_law
  have hlog_lim : ∀ δ > 0, Tendsto (fun n ↦ (P n) {ω | δ ≤
      |(n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
        negLogDerivZeta (s n)|}) atTop (𝓝 0) := by
    intro δ hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B / ((n : ℝ) * δ ^ 2))) atTop (𝓝 0) by
        simpa only [ENNReal.ofReal_zero, mul_zero, div_eq_mul_inv, Pi.inv_apply] using
          ENNReal.tendsto_ofReal
            ((tendsto_natCast_atTop_atTop.atTop_mul_const
              (sq_pos_of_pos hδ)).inv_tendsto_atTop.const_mul B))
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hB, eventually_ge_atTop 1] with n hnB hn_ge
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge)
    have hset : {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
          negLogDerivZeta (s n)|} =
        {ω | δ * √(n : ℝ) ≤ |(√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} := by
      ext ω
      simp only [Set.mem_ofPred_eq, sampleMean_log_sub_negLogDerivZeta_eq hn_ge, abs_mul,
        abs_neg, abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      rw [le_inv_mul_iff₀ hsqrt_pos, mul_comm]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
    refine ENNReal.ofReal_le_ofReal ((hnB _ (mul_pos hδ hsqrt_pos)).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm]
  have hL_sq_lim : ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
      √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
        negLogDerivZeta (s n)) ^ 2}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n : ℕ ↦ ENNReal.ofReal (B / (ε * √(n : ℝ)))) atTop (𝓝 0) by
        simpa only [ENNReal.ofReal_zero, mul_zero, div_eq_mul_inv, Pi.inv_apply] using
          ENNReal.tendsto_ofReal
            ((tendsto_sqrt_natCast_atTop.const_mul_atTop hε).inv_tendsto_atTop.const_mul B))
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hB, eventually_ge_atTop 1] with n hnB hn_ge
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge)
    have hset : {ω | ε ≤ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
          negLogDerivZeta (s n)) ^ 2} =
        {ω | √(ε * √(n : ℝ)) ≤ |(√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, sampleMean_log_sub_negLogDerivZeta_eq hn_ge,
        mul_pow, neg_sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hrew : √(n : ℝ) * ((n : ℝ)⁻¹ *
            ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) ^ 2) =
          (√(n : ℝ))⁻¹ * ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) ^ 2 := by
        nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n)]
        rw [sq]; field_simp [hsqrt_pos.ne']
      rw [hrew, le_inv_mul_iff₀ hsqrt_pos, ← sq_abs, Real.sqrt_le_left (abs_nonneg _), mul_comm]
    rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
    refine ENNReal.ofReal_le_ofReal ((hnB _ (Real.sqrt_pos.mpr (mul_pos hε hsqrt_pos))).trans_eq ?_)
    rw [Real.sq_sqrt (mul_nonneg hε.le hsqrt_pos.le)]
  have hpart1 : ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
      |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
        (zetaFisherInfo (s n))⁻¹ * (√(n : ℝ))⁻¹ *
          ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|}) atTop (𝓝 0) := by
    intro ε hε
    let C' := max C 1
    have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hsum_lim : Tendsto (fun n ↦
        (P n) {ω | y₀ / 4 ≤ |(n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
            negLogDerivZeta (s n)|} +
          (P n) {ω | ε / C' ≤ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ) -
            negLogDerivZeta (s n)) ^ 2}) atTop (𝓝 0) := by
      simpa only [add_zero] using
        (hlog_lim (y₀ / 4) (by positivity)).add (hL_sq_lim (ε / C') (div_pos hε hC'))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hy_lim.eventually (Metric.ball_mem_nhds y₀ (by positivity : 0 < y₀ / 4)),
      eventually_ge_atTop 1] with n hyn hn_ge
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hboth
    rcases hboth with ⟨hL_lt, hsq_lt⟩
    let L := (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (X n j.1 ω : ℝ)
    let yn := negLogDerivZeta (s n)
    have hyn_mem : yn ∈ Set.Icc a b := by
      rw [Real.dist_eq, abs_lt] at hyn
      exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hL_mem : L ∈ Set.Icc a b := by
      rw [abs_lt] at hL_lt
      rw [Real.dist_eq, abs_lt] at hyn
      exact ⟨by dsimp [a] at *; linarith, by dsimp [b] at *; linarith⟩
    have hident :
        (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω) = -√(n : ℝ) * (L - yn) := by
      rw [sampleMean_log_sub_negLogDerivZeta_eq hn_ge]
      have hsq : √(n : ℝ) * (√(n : ℝ))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge)).ne'
      calc (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)
          = (√(n : ℝ) * (√(n : ℝ))⁻¹) *
              ((√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) := by rw [hsq, one_mul]
        _ = _ := by ring
    have hdiff_eq : √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
          (zetaFisherInfo (s n))⁻¹ * (√(n : ℝ))⁻¹ *
            ∑ j : Fin n, zetaScore (s n) (X n j.1 ω) =
        √(n : ℝ) * (invNegLogDerivZeta L - invNegLogDerivZeta yn +
          (zetaFisherInfo (invNegLogDerivZeta yn))⁻¹ * (L - yn)) := by
      rw [mul_assoc, hident, zetaMLE_def, invNegLogDerivZeta_negLogDerivZeta (hs_gt n)]
      ring
    have hle := hquad L hL_mem yn hyn_mem
    rw [hdiff_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hω
    have hbound : ε ≤ √(n : ℝ) * (C' * (L - yn) ^ 2) := hω.trans
      (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
        (sq_nonneg _))) (Real.sqrt_nonneg _))
    have hbound' : ε / C' ≤ √(n : ℝ) * (L - yn) ^ 2 :=
      (div_le_iff₀ hC').mpr (by linarith [show √(n : ℝ) * (C' * (L - yn) ^ 2) =
        √(n : ℝ) * (L - yn) ^ 2 * C' by ring])
    exact not_le_of_gt hsq_lt hbound'
  refine ⟨hpart1, fun ε hε ↦ ?_⟩
  have hdiff_lim : Tendsto (fun n ↦ (P n) {ω | ε / 2 ≤
      |((zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹) *
        (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|}) atTop (𝓝 0) := by
    have hcoef_lim : Tendsto (fun n ↦ ENNReal.ofReal
        (B * ((zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹) ^ 2 /
          (ε / 2) ^ 2)) atTop (𝓝 0) := by
      simpa only [sub_self, zero_pow two_ne_zero, mul_zero, zero_div, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal
          ((((hIinv_lim.sub_const (zetaFisherInfo s₀)⁻¹).pow 2).const_mul B).div_const
            ((ε / 2) ^ 2))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcoef_lim
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [hB] with n hnB
    let d := |(zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹|
    by_cases hd0 : d = 0
    · have hzero : {ω | ε / 2 ≤
          |((zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹) *
            (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hd0' : (zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹ = 0 :=
          abs_eq_zero.mp hd0
        simp [hd0', half_pos hε]
      rw [hzero, measure_empty]; exact bot_le
    · have hd_pos : 0 < d := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd0)
      have hset : {ω | ε / 2 ≤
          |((zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹) *
            (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} =
          {ω | (ε / 2) / d ≤ |(√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} := by
        ext ω; simp only [Set.mem_ofPred_eq, mul_assoc, abs_mul, d]
        exact (div_le_iff₀' hd_pos).symm
      rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
      refine ENNReal.ofReal_le_ofReal ((hnB _ (div_pos (half_pos hε) hd_pos)).trans_eq ?_)
      rw [div_pow, div_div_eq_mul_div, sq_abs]
  have hsum_lim : Tendsto (fun n ↦ (P n) {ω | ε / 2 ≤
      |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
        (zetaFisherInfo (s n))⁻¹ * (√(n : ℝ))⁻¹ *
          ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} +
      (P n) {ω | ε / 2 ≤ |((zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹) *
        (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hpart1 (ε / 2) (half_pos hε)).add hdiff_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards with n
  refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
  by_contra! hlt
  have htri := abs_add_le
    (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
      (zetaFisherInfo (s n))⁻¹ * (√(n : ℝ))⁻¹ *
        ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))
    (((zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹) *
      (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))
  have hsum_eq : √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
        (zetaFisherInfo (s n))⁻¹ * (√(n : ℝ))⁻¹ *
          ∑ j : Fin n, zetaScore (s n) (X n j.1 ω) +
        (((zetaFisherInfo (s n))⁻¹ - (zetaFisherInfo s₀)⁻¹) *
          (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) =
      √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
        (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
          ∑ j : Fin n, zetaScore (s n) (X n j.1 ω) := by
    ring
  rw [hsum_eq] at htri
  linarith [hlt.1, hlt.2]

private lemma negLogDerivZeta_quadratic_bound {a b : ℝ} (ha : 1 < a) :
    ∃ M ≥ 0, ∀ r ∈ Set.Icc a b, ∀ s₀ ∈ Set.Icc a b,
      |negLogDerivZeta r - negLogDerivZeta s₀ +
          zetaFisherInfo s₀ * (r - s₀)| ≤ M * (r - s₀) ^ 2 := by
  let f := negLogDerivZeta
  let f' : ℝ → ℝ := fun u ↦ -zetaFisherInfo u
  have hI'_cont : ContinuousOn (fun u ↦ -deriv zetaFisherInfo u) (Set.Icc a b) := by
    have hI' : ContinuousOn (deriv zetaFisherInfo) (Set.Ioi 1) :=
      (contDiffOn_zetaFisherInfo.deriv_of_isOpen (m := 0) isOpen_Ioi
        (by simp)).continuousOn
    exact (hI'.mono fun _ (h : _ ∈ Set.Icc a b) ↦ lt_of_lt_of_le ha h.1).neg
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hI'_cont
  let M : ℝ := max K 0
  have hM : 0 ≤ M := le_max_right K 0
  refine ⟨M, hM, fun r hr s₀ hs₀ ↦ ?_⟩
  have hf'_diff (u : ℝ) (hu : u ∈ segment ℝ s₀ r) : |f' u - f' s₀| ≤ M * |u - s₀| := by
    have hseg : segment ℝ s₀ u ⊆ segment ℝ s₀ r :=
      (convex_segment s₀ r).segment_subset (left_mem_segment ℝ s₀ r) hu
    have hderiv : ∀ v ∈ segment ℝ s₀ u,
        HasDerivWithinAt f' (-deriv zetaFisherInfo v) (segment ℝ s₀ u) v :=
      fun v hv ↦ by
        have hv_icc : v ∈ Set.Icc a b := (convex_Icc a b).segment_subset hs₀ hr (hseg hv)
        have hv1 : 1 < v := lt_of_lt_of_le ha hv_icc.1
        have hI := hasDerivAt_zetaFisherInfo hv1
        rw [← hI.deriv] at hI
        exact hI.neg.hasDerivWithinAt
    have hbound : ∀ v ∈ segment ℝ s₀ u, ‖-deriv zetaFisherInfo v‖ ≤ M := fun v hv ↦ by
      rw [Real.norm_eq_abs]
      exact (Real.norm_eq_abs _ ▸ hK v ((convex_Icc a b).segment_subset hs₀ hr (hseg hv))).trans
        (le_max_left K 0)
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_segment s₀ u) (left_mem_segment ℝ s₀ u) (right_mem_segment ℝ s₀ u)
    simpa only [Real.norm_eq_abs] using hle
  let φ : ℝ → ℝ := fun u ↦ f u - f s₀ - f' s₀ * (u - s₀)
  have hφ_deriv : ∀ u ∈ segment ℝ s₀ r,
      HasDerivWithinAt φ (f' u - f' s₀) (segment ℝ s₀ r) u := fun u hu ↦ by
    have hu_icc : u ∈ Set.Icc a b := (convex_Icc a b).segment_subset hs₀ hr hu
    have h1 := hasDerivAt_negLogDerivZeta (lt_of_lt_of_le ha hu_icc.1)
    have h2 : HasDerivAt (fun w ↦ f' s₀ * (w - s₀)) (f' s₀) u := by
      simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (f' s₀)
    exact ((h1.sub_const _).sub h2).hasDerivWithinAt
  have hφ_bound : ∀ u ∈ segment ℝ s₀ r, ‖f' u - f' s₀‖ ≤ M * |r - s₀| := fun u hu ↦ by
    rw [Real.norm_eq_abs]
    exact (hf'_diff u hu).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_abs_sub_of_mem_segment hu) hM)
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
    (convex_segment s₀ r) (left_mem_segment ℝ s₀ r) (right_mem_segment ℝ s₀ r)
  have hφ0 : φ s₀ = 0 := by simp [φ]
  rw [hφ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hres
  have hrew : f r - f s₀ + zetaFisherInfo s₀ * (r - s₀) = φ r := by
    simp [φ, f']
  rw [hrew]
  calc |φ r|
      ≤ (M * |r - s₀|) * |r - s₀| := hres
    _ = M * (r - s₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- **Fixed-center Bahadur representation (`\eqref{eq:BRMLE}`)**: under the additional rate
`√n (s n - s₀) ^ 2 → 0`, the `s₀`-centered Bahadur expansion holds in probability. -/
theorem bahadur_zetaMLE_of_tendsto_sqrt_mul_sq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) (hsqrt_sq : Tendsto (fun n : ℕ ↦ √(n : ℝ) * (s n - s₀) ^ 2) atTop (𝓝 0))
    {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
          (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
            ∑ j : Fin n, zetaScore s₀ (X n j.1 ω)|}) atTop (𝓝 0) := by
  have hcen := (bahadur_zetaMLE_centered hs_gt hs_lim hs₀ hindep hX_law).2
  let a := (1 + s₀) / 2
  let b := 2 * s₀
  have ha : 1 < a := by dsimp [a]; linarith
  obtain ⟨M, _, hquad⟩ := negLogDerivZeta_quadratic_bound (b := b) ha
  have hI_pos : 0 < zetaFisherInfo s₀ := zetaFisherInfo_pos hs₀
  have hs₀_mem : s₀ ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  intro ε hε
  have hdet : ∀ᶠ n : ℕ in atTop,
      |√(n : ℝ) * (s n - s₀ + (zetaFisherInfo s₀)⁻¹ *
        (negLogDerivZeta (s n) - negLogDerivZeta s₀))| < ε / 2 := by
    have hM_lim : Tendsto (fun n : ℕ ↦
        (zetaFisherInfo s₀)⁻¹ * M * (√(n : ℝ) * (s n - s₀) ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsqrt_sq.const_mul ((zetaFisherInfo s₀)⁻¹ * M)
    filter_upwards [hs_lim.eventually (Metric.ball_mem_nhds s₀ (by positivity : 0 < (s₀ - 1) / 2)),
      hM_lim.eventually (gt_mem_nhds (half_pos hε))] with n hsn hMn
    have hsn_mem : s n ∈ Set.Icc a b := by
      rw [Real.dist_eq, abs_lt] at hsn
      exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hq := hquad (s n) hsn_mem s₀ hs₀_mem
    have hrew : s n - s₀ + (zetaFisherInfo s₀)⁻¹ *
          (negLogDerivZeta (s n) - negLogDerivZeta s₀) =
        (zetaFisherInfo s₀)⁻¹ * (negLogDerivZeta (s n) -
          negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀)) := by
      field_simp [hI_pos.ne']; ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hI_pos.le)]
    calc √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ *
          |negLogDerivZeta (s n) - negLogDerivZeta s₀ +
            zetaFisherInfo s₀ * (s n - s₀)|)
        ≤ √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ * (M * (s n - s₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hI_pos.le))
            (Real.sqrt_nonneg _)
      _ = (zetaFisherInfo s₀)⁻¹ * M * (√(n : ℝ) * (s n - s₀) ^ 2) := by ring
      _ < ε / 2 := hMn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcen (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hdet, eventually_ge_atTop 1] with n hn_det hn_ge
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hscore : ∑ j : Fin n, zetaScore s₀ (X n j.1 ω) =
      (∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) -
        (n : ℝ) * (negLogDerivZeta (s n) - negLogDerivZeta s₀) := by
    simp only [zetaScore_def, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]
    ring
  have hsq : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
    have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge)
    nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hsplit : √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
        (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
          ∑ j : Fin n, zetaScore s₀ (X n j.1 ω) =
      (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
        (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
          ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) +
        √(n : ℝ) * (s n - s₀ + (zetaFisherInfo s₀)⁻¹ *
          (negLogDerivZeta (s n) - negLogDerivZeta s₀)) := by
    rw [hscore]
    calc √(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
          (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
            (∑ j : Fin n, zetaScore (s n) (X n j.1 ω) -
              (n : ℝ) * (negLogDerivZeta (s n) - negLogDerivZeta s₀))
        = (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
              ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) +
            (√(n : ℝ) * (s n - s₀) + (zetaFisherInfo s₀)⁻¹ *
              ((√(n : ℝ))⁻¹ * (n : ℝ)) *
              (negLogDerivZeta (s n) - negLogDerivZeta s₀)) := by ring
      _ = _ := by rw [hsq]; ring
  rw [hsplit] at hω
  linarith [abs_add_le
    (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
      (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
        ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))
    (√(n : ℝ) * (s n - s₀ + (zetaFisherInfo s₀)⁻¹ *
      (negLogDerivZeta (s n) - negLogDerivZeta s₀)))]

/-- Second-order Peano Taylor expansion of `negLogDerivZeta` around `s₀ > 1`:
`negLogDerivZeta r - negLogDerivZeta s₀ = -I(s₀)(r - s₀) - (1/2) I'(s₀)(r - s₀)^2 + o((r - s₀)^2)`.
-/
theorem eventually_abs_negLogDerivZeta_sub_taylor_le {s₀ : ℝ} (hs₀ : 1 < s₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝 s₀,
      |negLogDerivZeta r - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (r - s₀) +
        (1 / 2 : ℝ) * deriv zetaFisherInfo s₀ * (r - s₀) ^ 2| ≤ ε * (r - s₀) ^ 2 := by
  have hI'_cont : ContinuousAt (deriv zetaFisherInfo) s₀ :=
    ((contDiffOn_zetaFisherInfo.deriv_of_isOpen (m := 0) isOpen_Ioi
      (by simp)).continuousOn).continuousAt (Ioi_mem_nhds hs₀)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.continuousAt_iff.mp hI'_cont ε hε
  let δ : ℝ := min δ₀ ((s₀ - 1) / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  filter_upwards [Metric.ball_mem_nhds s₀ hδ] with r hr
  have hr_sub (v : ℝ) (hv : v ∈ segment ℝ s₀ r) : v ∈ Metric.ball s₀ δ :=
    (convex_ball s₀ δ).segment_subset (Metric.mem_ball_self hδ) hr hv
  let g : ℝ → ℝ := fun u ↦
    -zetaFisherInfo u + zetaFisherInfo s₀ + deriv zetaFisherInfo s₀ * (u - s₀)
  have hg_diff (u : ℝ) (hu : u ∈ segment ℝ s₀ r) : |g u| ≤ ε * |u - s₀| := by
    have hseg : segment ℝ s₀ u ⊆ segment ℝ s₀ r :=
      (convex_segment s₀ r).segment_subset (left_mem_segment ℝ s₀ r) hu
    have hderiv : ∀ v ∈ segment ℝ s₀ u,
        HasDerivWithinAt g (-deriv zetaFisherInfo v + deriv zetaFisherInfo s₀)
          (segment ℝ s₀ u) v := fun v hv ↦ by
      have hv_ball := hr_sub v (hseg hv)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv_ball
      have hv1 : 1 < v := by linarith [hv_ball.1, min_le_right δ₀ ((s₀ - 1) / 2)]
      have hI := hasDerivAt_zetaFisherInfo hv1
      rw [← hI.deriv] at hI
      have hlin : HasDerivAt (fun w ↦ deriv zetaFisherInfo s₀ * (w - s₀))
          (deriv zetaFisherInfo s₀) v := by
        simpa using ((hasDerivAt_id v).sub_const s₀).const_mul (deriv zetaFisherInfo s₀)
      exact ((hI.neg.add_const (zetaFisherInfo s₀)).add hlin).hasDerivWithinAt
    have hbound : ∀ v ∈ segment ℝ s₀ u,
        ‖-deriv zetaFisherInfo v + deriv zetaFisherInfo s₀‖ ≤ ε := fun v hv ↦ by
      have hv_ball := hr_sub v (hseg hv)
      have hv_lt : dist v s₀ < δ₀ := lt_of_lt_of_le hv_ball (min_le_left _ _)
      have hd := hball₀ hv_lt
      rw [Real.dist_eq] at hd
      rw [Real.norm_eq_abs, show -deriv zetaFisherInfo v + deriv zetaFisherInfo s₀ =
        -(deriv zetaFisherInfo v - deriv zetaFisherInfo s₀) by ring, abs_neg]
      exact hd.le
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (convex_segment s₀ u) (left_mem_segment ℝ s₀ u) (right_mem_segment ℝ s₀ u)
    have hg0 : g s₀ = 0 := by simp [g]
    simpa only [hg0, sub_zero, Real.norm_eq_abs] using hle
  let ψ : ℝ → ℝ := fun u ↦
    negLogDerivZeta u - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (u - s₀) +
      (1 / 2 : ℝ) * deriv zetaFisherInfo s₀ * (u - s₀) ^ 2
  have hψ_deriv : ∀ u ∈ segment ℝ s₀ r, HasDerivWithinAt ψ (g u) (segment ℝ s₀ r) u :=
    fun u hu ↦ by
      have hu_ball := hr_sub u hu
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu_ball
      have hu1 : 1 < u := by linarith [hu_ball.1, min_le_right δ₀ ((s₀ - 1) / 2)]
      have h1 := hasDerivAt_negLogDerivZeta hu1
      have h2 : HasDerivAt (fun w ↦ zetaFisherInfo s₀ * (w - s₀)) (zetaFisherInfo s₀) u := by
        simpa using ((hasDerivAt_id u).sub_const s₀).const_mul (zetaFisherInfo s₀)
      have h3 : HasDerivAt (fun w ↦ (1 / 2 : ℝ) * deriv zetaFisherInfo s₀ * (w - s₀) ^ 2)
          (deriv zetaFisherInfo s₀ * (u - s₀)) u := by
        have hsq := ((hasDerivAt_id u).sub_const s₀).pow 2
        refine (hsq.const_mul ((1 / 2 : ℝ) * deriv zetaFisherInfo s₀)).congr_deriv ?_
        simp only [id_eq, Nat.add_one_sub_one, pow_one, mul_one]; ring
      exact (((h1.sub_const _).add h2).add h3).hasDerivWithinAt
  have hψ_bound : ∀ u ∈ segment ℝ s₀ r, ‖g u‖ ≤ ε * |r - s₀| := fun u hu ↦ by
    rw [Real.norm_eq_abs]
    exact (hg_diff u hu).trans
      (mul_le_mul_of_nonneg_left (abs_sub_le_abs_sub_of_mem_segment hu) hε.le)
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hψ_deriv hψ_bound
    (convex_segment s₀ r) (left_mem_segment ℝ s₀ r) (right_mem_segment ℝ s₀ r)
  have hψ0 : ψ s₀ = 0 := by simp [ψ]
  rw [hψ0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hres
  calc |ψ r|
      ≤ (ε * |r - s₀|) * |r - s₀| := hres
    _ = ε * (r - s₀) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Row-wise mutual independence of the canonical coordinate projections on
`Measure.pi (fun _ : Fin n ↦ zipfMeasure r)` (`1 < r`). -/
theorem iIndepFun_restrict_zipfPi {n : ℕ} {r : ℝ} (hr : 1 < r) :
    iIndepFun
      ((Finset.range n).restrict fun j (x : Fin n → ℕ) ↦ if hj : j < n then x ⟨j, hj⟩ else 0)
      (Measure.pi fun _ : Fin n ↦ zipfMeasure r) := by
  have := isProbabilityMeasure_zipfMeasure hr
  have hpi : iIndepFun (fun i : Fin n ↦ fun x : Fin n → ℕ ↦ x i)
      (Measure.pi fun _ : Fin n ↦ zipfMeasure r) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro S sets hsets
  classical
  let emb : ↥S ↪ Fin n :=
    ⟨fun j ↦ ⟨j.1.1, Finset.mem_range.mp j.1.2⟩,
     fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg Fin.val h))⟩
  let T : Finset (Fin n) := S.attach.map emb
  let sets' : Fin n → Set ℕ := fun k ↦
    if hk : k.1 ∈ Finset.range n then
      if hS : (⟨k.1, hk⟩ : ↥(Finset.range n)) ∈ S then sets ⟨k.1, hk⟩ else Set.univ
    else Set.univ
  have hsets' : ∀ k ∈ T, MeasurableSet (sets' k) := fun k _ ↦ by
    dsimp [sets']; split_ifs with hk hS
    · exact hsets ⟨k.1, hk⟩ hS
    · exact MeasurableSet.univ
    · exact MeasurableSet.univ
  have hemb_val (j : ↥S) : (emb j).1 = j.1.1 := rfl
  have hpre_eq :
      (⋂ i ∈ S, ((Finset.range n).restrict fun j (x : Fin n → ℕ) ↦
        if hj : j < n then x ⟨j, hj⟩ else 0) i ⁻¹' sets i) =
      ⋂ k ∈ T, (fun x : Fin n → ℕ ↦ x k) ⁻¹' sets' k := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, T, Finset.mem_map,
      Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro hx k ⟨i, hi, hiS, rfl⟩
      have hxi := hx ⟨i, hi⟩ hiS
      have hi' : i < n := Finset.mem_range.mp hi
      change (if hj : i < n then x ⟨i, hj⟩ else 0) ∈ sets ⟨i, hi⟩ at hxi
      simp only [hi', ↓reduceDIte] at hxi
      have hsets_eq : sets' (emb ⟨⟨i, hi⟩, hiS⟩) = sets ⟨i, hi⟩ := by
        dsimp only [sets']; simp only [hemb_val]; rw [dite_eq_left hi, dite_eq_left hiS]
      rwa [hsets_eq]
    · intro hx i hiS
      have hi : i.1 < n := Finset.mem_range.mp i.2
      have hxk := hx (emb ⟨i, hiS⟩) ⟨i.1, i.2, hiS, rfl⟩
      have hsets_eq : sets' (emb ⟨i, hiS⟩) = sets i := by
        dsimp only [sets']; simp only [hemb_val]; rw [dite_eq_left i.2, dite_eq_left hiS]
      rw [hsets_eq] at hxk
      change (if hj : i.1 < n then x ⟨i.1, hj⟩ else 0) ∈ sets i
      simp only [hi, ↓reduceDIte]
      exact hxk
  rw [hpre_eq, hpi T hsets']
  dsimp only [T]
  rw [Finset.prod_map]
  have hprod_congr :
      (∏ j ∈ S.attach, (Measure.pi fun _ : Fin n ↦ zipfMeasure r)
        ((fun x : Fin n → ℕ ↦ x (emb j)) ⁻¹' sets' (emb j))) =
      ∏ j ∈ S.attach, (Measure.pi fun _ : Fin n ↦ zipfMeasure r)
        (((Finset.range n).restrict fun j (x : Fin n → ℕ) ↦
          if hj : j < n then x ⟨j, hj⟩ else 0) j.1 ⁻¹' sets j.1) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : j.1.1 < n := Finset.mem_range.mp j.1.2
    have hsets_eq : sets' (emb j) = sets j.1 := by
      dsimp only [sets']; simp only [hemb_val]; rw [dite_eq_left j.1.2, dite_eq_left j.2]
    congr 1
    ext x
    simp only [Set.mem_preimage, hsets_eq]
    change x ⟨j.1.1, hj⟩ ∈ sets j.1 ↔ (if hm : j.1.1 < n then x ⟨j.1.1, hm⟩ else 0) ∈ sets j.1
    simp [hj]
  rw [hprod_congr]
  exact Finset.prod_attach S fun i ↦ (Measure.pi fun _ : Fin n ↦ zipfMeasure r)
    (((Finset.range n).restrict fun j (x : Fin n → ℕ) ↦
      if hj : j < n then x ⟨j, hj⟩ else 0) i ⁻¹' sets i)

/-- Coordinate marginal law `HasLaw` on `Measure.pi (fun _ : Fin n ↦ zipfMeasure r)` (`1 < r`). -/
theorem hasLaw_eval_zipfPi {n : ℕ} {r : ℝ} (hr : 1 < r) {j : ℕ} (hj : j < n) :
    HasLaw (fun x : Fin n → ℕ ↦ if hk : j < n then x ⟨j, hk⟩ else 0)
      (zipfMeasure r) (Measure.pi fun _ : Fin n ↦ zipfMeasure r) := by
  have := isProbabilityMeasure_zipfMeasure hr
  exact { aemeasurable := by
            simp only [hj, ↓reduceDIte]
            exact (measurable_pi_apply _).aemeasurable
          map_eq := by
            have hmp := measurePreserving_eval (fun _ : Fin n ↦ zipfMeasure r) ⟨j, hj⟩
            simp only [hj, ↓reduceDIte]
            exact hmp.map_eq }

/-- **Sharpness of `hsqrt_sq` for `\eqref{eq:BRMLE}`**: whenever `deriv zetaFisherInfo s₀ ≠ 0`
(for example `s₀ = 4`), the `s₀`-centered Bahadur expansion holds in probability along `s_n → s₀`
**if and only if** `√n (s_n - s₀)^2 → 0`. -/
theorem bahadur_zetaMLE_fixed_center_iff_of_deriv_ne_zero {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {s : ℕ → ℝ} {s₀ : ℝ} (hs_gt : ∀ n, 1 < s n) (hs_lim : Tendsto s atTop (𝓝 s₀))
    (hs₀ : 1 < s₀) (hderiv : deriv zetaFisherInfo s₀ ≠ 0)
    {X : (n : ℕ) → ℕ → Ω n → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n))
    (hX_law : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (s n)) (P n)) :
    (∀ ε > 0, Tendsto (fun n ↦ (P n) {ω | ε ≤
        |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
          (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ *
            ∑ j : Fin n, zetaScore s₀ (X n j.1 ω)|}) atTop (𝓝 0)) ↔
      Tendsto (fun n : ℕ ↦ √(n : ℝ) * (s n - s₀) ^ 2) atTop (𝓝 0) := by
  refine ⟨fun hfix ↦ ?_, fun hsqrt_sq ↦
    bahadur_zetaMLE_of_tendsto_sqrt_mul_sq hs_gt hs_lim hs₀ hsqrt_sq hindep hX_law⟩
  have hcen := (bahadur_zetaMLE_centered hs_gt hs_lim hs₀ hindep hX_law).2
  let D : ℕ → ℝ := fun n ↦
    √(n : ℝ) * (s n - s₀ + (zetaFisherInfo s₀)⁻¹ *
      (negLogDerivZeta (s n) - negLogDerivZeta s₀))
  have hD_zero : Tendsto (fun n ↦ |D n|) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hsum : Tendsto (fun n ↦
        (P n) {ω | δ / 2 ≤ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (X n j.1 ω)|} +
          (P n) {ω | δ / 2 ≤ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|})
        atTop (𝓝 0) := by
      simpa only [add_zero] using (hfix (δ / 2) (half_pos hδ)).add (hcen (δ / 2) (half_pos hδ))
    filter_upwards [hsum.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)),
      eventually_ge_atTop 1] with n hn_lt hn_ge
    rw [Real.dist_eq, sub_zero, abs_abs]
    by_contra! hge
    have hscore (ω : Ω n) : ∑ j : Fin n, zetaScore s₀ (X n j.1 ω) =
        (∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) -
          (n : ℝ) * (negLogDerivZeta (s n) - negLogDerivZeta s₀) := by
      simp only [zetaScore_def, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]; ring
    have hsq : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge)
      nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    have huniv : (Set.univ : Set (Ω n)) ⊆
        {ω | δ / 2 ≤ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (X n j.1 ω)|} ∪
          {ω | δ / 2 ≤ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} := by
      intro ω _
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra! hboth
      have hD_eq : D n =
          (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (X n j.1 ω)) -
          (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)) := by
        dsimp only [D]; rw [hscore ω]
        calc √(n : ℝ) * (s n - s₀ + (zetaFisherInfo s₀)⁻¹ *
              (negLogDerivZeta (s n) - negLogDerivZeta s₀))
            = √(n : ℝ) * (s n - s₀) + (zetaFisherInfo s₀)⁻¹ * ((√(n : ℝ))⁻¹ * (n : ℝ)) *
                (negLogDerivZeta (s n) - negLogDerivZeta s₀) := by rw [hsq]; ring
          _ = _ := by ring
      have htri := abs_sub
        (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
          (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (X n j.1 ω))
        (√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
          (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω))
      rw [← hD_eq] at htri
      linarith [hboth.1, hboth.2]
    have h1 : (1 : ℝ≥0∞) ≤
        (P n) {ω | δ / 2 ≤ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s₀) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore s₀ (X n j.1 ω)|} +
          (P n) {ω | δ / 2 ≤ |√(n : ℝ) * (zetaMLE n (fun j ↦ X n j.1 ω) - s n) -
            (zetaFisherInfo s₀)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore (s n) (X n j.1 ω)|} := by
      rw [← measure_univ (μ := P n)]
      exact (measure_mono huniv).trans (measure_union_le _ _)
    exact not_le_of_gt hn_lt h1
  have hI_pos : 0 < zetaFisherInfo s₀ := zetaFisherInfo_pos hs₀
  let κ : ℝ := |deriv zetaFisherInfo s₀| / 4
  have hκ : 0 < κ := div_pos (abs_pos.mpr hderiv) (by norm_num)
  have hpeano := hs_lim.eventually (eventually_abs_negLogDerivZeta_sub_taylor_le hs₀ hκ)
  have hc_pos : 0 < (zetaFisherInfo s₀)⁻¹ * κ := mul_pos (inv_pos.mpr hI_pos) hκ
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) ?_
    (by simpa only [mul_zero] using hD_zero.const_mul (((zetaFisherInfo s₀)⁻¹ * κ)⁻¹))
  filter_upwards [hpeano] with n hn_p
  have hlo : κ * (s n - s₀) ^ 2 ≤
      |negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀)| := by
    have htri := abs_sub_abs_le_abs_sub
      (((1 / 2 : ℝ) * deriv zetaFisherInfo s₀) * (s n - s₀) ^ 2)
      (-(negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀)))
    have hsub_eq : ((1 / 2 : ℝ) * deriv zetaFisherInfo s₀) * (s n - s₀) ^ 2 -
        -(negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀)) =
        negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀) +
          (1 / 2 : ℝ) * deriv zetaFisherInfo s₀ * (s n - s₀) ^ 2 := by ring
    rw [hsub_eq, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (sq_nonneg (s n - s₀))] at htri
    dsimp only [κ] at hn_p ⊢
    linarith
  have hD_abs : (zetaFisherInfo s₀)⁻¹ * κ * (√(n : ℝ) * (s n - s₀) ^ 2) ≤ |D n| := by
    have hrew : D n = √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ *
        (negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀))) := by
      dsimp only [D]; field_simp [hI_pos.ne']; ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hI_pos.le)]
    calc (zetaFisherInfo s₀)⁻¹ * κ * (√(n : ℝ) * (s n - s₀) ^ 2)
        = √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ * (κ * (s n - s₀) ^ 2)) := by ring
      _ ≤ √(n : ℝ) * ((zetaFisherInfo s₀)⁻¹ *
            |negLogDerivZeta (s n) - negLogDerivZeta s₀ + zetaFisherInfo s₀ * (s n - s₀)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hI_pos.le))
            (Real.sqrt_nonneg _)
  calc √(n : ℝ) * (s n - s₀) ^ 2
      = ((zetaFisherInfo s₀)⁻¹ * κ)⁻¹ *
          ((zetaFisherInfo s₀)⁻¹ * κ * (√(n : ℝ) * (s n - s₀) ^ 2)) := by
        rw [inv_mul_cancel_left₀ hc_pos.ne']
    _ ≤ ((zetaFisherInfo s₀)⁻¹ * κ)⁻¹ * |D n| :=
        mul_le_mul_of_nonneg_left hD_abs (inv_nonneg.mpr hc_pos.le)

/-- Slow-drift parameter sequence `s_n = s₀ + (n + 1)^(-1/5)` satisfying `1 < s_n`, `s_n → s₀`,
and `√n (s_n - s₀)^2 → +∞`. -/
def slowDriftParam (s₀ : ℝ) (n : ℕ) : ℝ :=
  s₀ + ((n + 1 : ℕ) : ℝ) ^ (-1 / 5 : ℝ)

/-- Definitional formula for `slowDriftParam`. -/
theorem slowDriftParam_def (s₀ : ℝ) (n : ℕ) :
    slowDriftParam s₀ n = s₀ + ((n + 1 : ℕ) : ℝ) ^ (-1 / 5 : ℝ) := rfl

/-- For `1 < s₀`, every term of `slowDriftParam s₀` exceeds `s₀` (hence exceeds `1`). -/
theorem one_lt_slowDriftParam {s₀ : ℝ} (hs₀ : 1 < s₀) (n : ℕ) :
    1 < slowDriftParam s₀ n := by
  rw [slowDriftParam_def]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (-1 / 5 : ℝ) :=
    Real.rpow_pos_of_pos (by positivity) _
  linarith

/-- Convergence `slowDriftParam s₀ n → s₀` as `n → ∞`. -/
theorem tendsto_slowDriftParam (s₀ : ℝ) :
    Tendsto (slowDriftParam s₀) atTop (𝓝 s₀) := by
  have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hrpow : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 / 5 : ℝ)) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp hnat).congr fun n ↦ ?_
    simp only [Function.comp_apply]
    norm_num
  have hadd := hrpow.const_add s₀
  rw [add_zero] at hadd
  exact hadd.congr fun n ↦ (slowDriftParam_def s₀ n).symm

/-- Divergence `√n (slowDriftParam s₀ n - s₀) → +∞` as `n → ∞`. -/
theorem tendsto_sqrt_mul_sub_slowDriftParam (s₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * (slowDriftParam s₀ n - s₀)) atTop atTop := by
  have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-1 / 5 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (Real.rpow_pos_of_pos zero_lt_two _)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hrpow_le : (2 * (n : ℝ)) ^ (-1 / 5 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hn1_pos hle2 (by norm_num)
  rw [slowDriftParam_def, add_sub_cancel_left]
  calc (2 : ℝ) ^ (-1 / 5 : ℝ) * (n : ℝ) ^ (3 / 10 : ℝ)
      = (n : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-1 / 5 : ℝ) * (n : ℝ) ^ (-1 / 5 : ℝ)) := by
        rw [show (3 / 10 : ℝ) = (1 / 2 : ℝ) + (-1 / 5 : ℝ) by norm_num, Real.rpow_add hn_pos]
        ring
    _ = √(n : ℝ) * (2 * (n : ℝ)) ^ (-1 / 5 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow zero_le_two hn_pos.le]
    _ ≤ √(n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-1 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg _)

/-- Divergence `√n (slowDriftParam s₀ n - s₀)^2 → +∞` as `n → ∞`. -/
theorem tendsto_sqrt_mul_sub_sq_slowDriftParam (s₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * (slowDriftParam s₀ n - s₀) ^ 2) atTop atTop := by
  have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-2 / 5 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ))
      atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (Real.rpow_pos_of_pos zero_lt_two _)
  refine tendsto_atTop_mono' atTop ?_ hdiv
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  have hrpow_le : (2 * (n : ℝ)) ^ (-2 / 5 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (-2 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hn1_pos hle2 (by norm_num)
  rw [slowDriftParam_def, add_sub_cancel_left]
  have hsq : (((n + 1 : ℕ) : ℝ) ^ (-1 / 5 : ℝ)) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ (-2 / 5 : ℝ) := by
    rw [sq, ← Real.rpow_add hn1_pos]; norm_num
  rw [hsq]
  calc (2 : ℝ) ^ (-2 / 5 : ℝ) * (n : ℝ) ^ (1 / 10 : ℝ)
      = (n : ℝ) ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-2 / 5 : ℝ) * (n : ℝ) ^ (-2 / 5 : ℝ)) := by
        rw [show (1 / 10 : ℝ) = (1 / 2 : ℝ) + (-2 / 5 : ℝ) by norm_num, Real.rpow_add hn_pos]
        ring
    _ = √(n : ℝ) * (2 * (n : ℝ)) ^ (-2 / 5 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.mul_rpow zero_le_two hn_pos.le]
    _ ≤ √(n : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hrpow_le (Real.sqrt_nonneg _)

/-- **Erratum 3 counterexample (`\eqref{eq:BRMLE}`, `main.tex:273–275`)**:
for `s₀ = 4` and `s_n = 4 + (n + 1)^(-1/5)`, the standing triangular-array hypotheses `1 < s_n`
and `s_n → 4 > 1` hold on `Measure.pi (fun _ : Fin n ↦ zipfMeasure (s_n))`, yet the literal
`s₀`-centered Bahadur remainder diverges to `+∞` in probability (and in particular does not
converge to `0` in probability). -/
theorem bahadur_zetaMLE_fixed_center_counterexample :
    (∀ n, 1 < slowDriftParam 4 n) ∧
      Tendsto (slowDriftParam 4) atTop (𝓝 (4 : ℝ)) ∧
      (∀ M : ℝ, Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | M ≤
            |√(n : ℝ) * (zetaMLE n x - 4) -
              (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
                ∑ j : Fin n, zetaScore 4 (x j)|}) atTop (𝓝 1)) ∧
      ¬ (∀ ε > 0, Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n))
          {x : Fin n → ℕ | ε ≤
            |√(n : ℝ) * (zetaMLE n x - 4) -
              (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
                ∑ j : Fin n, zetaScore 4 (x j)|}) atTop (𝓝 0)) := by
  have hs4 : (1 : ℝ) < 4 := by norm_num
  have hs_gt : ∀ n, 1 < slowDriftParam 4 n := one_lt_slowDriftParam hs4
  have hs_lim : Tendsto (slowDriftParam 4) atTop (𝓝 (4 : ℝ)) := tendsto_slowDriftParam 4
  have : ∀ n, IsProbabilityMeasure
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) := fun n ↦ by
    have := isProbabilityMeasure_zipfMeasure (hs_gt n); infer_instance
  let X : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ :=
    fun n j x ↦ if hj : j < n then x ⟨j, hj⟩ else 0
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n))
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) :=
    fun n ↦ iIndepFun_restrict_zipfPi (hs_gt n)
  have hlaw : ∀ n, ∀ j < n, HasLaw (X n j) (zipfMeasure (slowDriftParam 4 n))
      (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)) :=
    fun n _ hj ↦ hasLaw_eval_zipfPi (hs_gt n) hj
  have heq_app (n : ℕ) (x : Fin n → ℕ) (j : Fin n) : X n j.1 x = x j := by
    simp [X, j.2]
  have hcen := (bahadur_zetaMLE_centered hs_gt hs_lim hs4 hindep hlaw).2
  have hI_pos : 0 < zetaFisherInfo 4 := zetaFisherInfo_pos hs4
  let κ : ℝ := |deriv zetaFisherInfo 4| / 4
  have hκ : 0 < κ := div_pos (abs_pos.mpr deriv_zetaFisherInfo_four_neg.ne) (by norm_num)
  have hpeano := hs_lim.eventually (eventually_abs_negLogDerivZeta_sub_taylor_le hs4 hκ)
  have hD_div : Tendsto (fun n : ℕ ↦
      |√(n : ℝ) * (slowDriftParam 4 n - 4 + (zetaFisherInfo 4)⁻¹ *
        (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4))|) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_sqrt_mul_sub_sq_slowDriftParam 4).const_mul_atTop
        (mul_pos (inv_pos.mpr hI_pos) hκ))
    filter_upwards [hpeano] with n hn_p
    have hlo : κ * (slowDriftParam 4 n - 4) ^ 2 ≤
        |negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4 +
          zetaFisherInfo 4 * (slowDriftParam 4 n - 4)| := by
      have htri := abs_sub_abs_le_abs_sub
        (((1 / 2 : ℝ) * deriv zetaFisherInfo 4) * (slowDriftParam 4 n - 4) ^ 2)
        (-(negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4 +
          zetaFisherInfo 4 * (slowDriftParam 4 n - 4)))
      have hsub_eq : ((1 / 2 : ℝ) * deriv zetaFisherInfo 4) * (slowDriftParam 4 n - 4) ^ 2 -
          -(negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4 +
            zetaFisherInfo 4 * (slowDriftParam 4 n - 4)) =
          negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4 +
            zetaFisherInfo 4 * (slowDriftParam 4 n - 4) +
            (1 / 2 : ℝ) * deriv zetaFisherInfo 4 * (slowDriftParam 4 n - 4) ^ 2 := by ring
      rw [hsub_eq, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (sq_nonneg (slowDriftParam 4 n - 4))] at htri
      dsimp only [κ] at hn_p ⊢; linarith
    have hrew : √(n : ℝ) * (slowDriftParam 4 n - 4 + (zetaFisherInfo 4)⁻¹ *
          (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4)) =
        √(n : ℝ) * ((zetaFisherInfo 4)⁻¹ *
          (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4 +
            zetaFisherInfo 4 * (slowDriftParam 4 n - 4))) := by
      field_simp [hI_pos.ne']; ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (inv_nonneg.mpr hI_pos.le)]
    calc (zetaFisherInfo 4)⁻¹ * κ * (√(n : ℝ) * (slowDriftParam 4 n - 4) ^ 2)
        = √(n : ℝ) * ((zetaFisherInfo 4)⁻¹ * (κ * (slowDriftParam 4 n - 4) ^ 2)) := by ring
      _ ≤ √(n : ℝ) * ((zetaFisherInfo 4)⁻¹ *
            |negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4 +
              zetaFisherInfo 4 * (slowDriftParam 4 n - 4)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hI_pos.le))
            (Real.sqrt_nonneg _)
  refine ⟨hs_gt, hs_lim, fun M ↦ ?_, fun h0 ↦ ?_⟩
  · have hcen1 : Tendsto (fun n ↦
        (Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)).real
          {x : Fin n → ℕ | 1 ≤ |√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) -
            (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
              ∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)|}) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hcen 1 zero_lt_one)
      refine h.congr fun n ↦ ?_
      simp only [Function.comp_apply, Measure.real, heq_app]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hcen1) tendsto_const_nhds
      ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [hD_div.eventually_ge_atTop (max M 0 + 1), eventually_ge_atTop 1] with
      n hDn hn_ge
    let μn := Measure.pi fun _ : Fin n ↦ zipfMeasure (slowDriftParam 4 n)
    have hmeas_ev : MeasurableSet {x : Fin n → ℕ | 1 ≤
        |√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) -
          (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
            ∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)|} :=
      measurableSet_le measurable_const (measurable_of_countable _)
    have hcompl : 1 - μn.real {x : Fin n → ℕ | 1 ≤
          |√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) -
            (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
              ∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)|} =
        μn.real ({x : Fin n → ℕ | 1 ≤
          |√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) -
            (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
              ∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)|}ᶜ) :=
      (probReal_compl_eq_one_sub hmeas_ev).symm
    rw [hcompl]
    refine measureReal_mono fun x hx ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have hscore : ∑ j : Fin n, zetaScore 4 (x j) =
        (∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)) -
          (n : ℝ) * (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4) := by
      simp only [zetaScore_def, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]; ring
    have hsq : (√(n : ℝ))⁻¹ * (n : ℝ) = √(n : ℝ) := by
      have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_ge)
      nth_rw 2 [← Real.sq_sqrt (Nat.cast_nonneg n)]
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    have hsplit : √(n : ℝ) * (zetaMLE n x - 4) -
          (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ * ∑ j : Fin n, zetaScore 4 (x j) =
        (√(n : ℝ) * (slowDriftParam 4 n - 4 + (zetaFisherInfo 4)⁻¹ *
          (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4))) +
        (√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) -
          (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
            ∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)) := by
      rw [hscore]
      calc √(n : ℝ) * (zetaMLE n x - 4) -
            (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
              (∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j) -
                (n : ℝ) * (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4))
          = √(n : ℝ) * (slowDriftParam 4 n - 4) +
              (zetaFisherInfo 4)⁻¹ * ((√(n : ℝ))⁻¹ * (n : ℝ)) *
                (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4) +
              (√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) -
                (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
                  ∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)) := by ring
        _ = _ := by rw [hsq]; ring
    have htri := abs_sub_abs_le_abs_sub
      (√(n : ℝ) * (slowDriftParam 4 n - 4 + (zetaFisherInfo 4)⁻¹ *
        (negLogDerivZeta (slowDriftParam 4 n) - negLogDerivZeta 4)))
      (-(√(n : ℝ) * (zetaMLE n x - slowDriftParam 4 n) -
        (zetaFisherInfo 4)⁻¹ * (√(n : ℝ))⁻¹ *
          ∑ j : Fin n, zetaScore (slowDriftParam 4 n) (x j)))
    rw [sub_neg_eq_add, ← hsplit, abs_neg] at htri
    linarith [le_max_left M 0]
  · have hiff := (bahadur_zetaMLE_fixed_center_iff_of_deriv_ne_zero hs_gt hs_lim hs4
      deriv_zetaFisherInfo_four_neg.ne hindep hlaw).mp fun ε hε ↦
        (h0 ε hε).congr fun n ↦ by simp only [heq_app]
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_sqrt_mul_sub_sq_slowDriftParam 4) 0 hiff

end BahadurRepresentation

end Papers.arxiv_2512_24128
