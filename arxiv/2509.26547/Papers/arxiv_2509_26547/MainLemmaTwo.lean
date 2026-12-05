module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.MainLemmaOne
public import Papers.arxiv_2509_26547.WaveletPullback

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Dyadic Square-Sum Carleson Bound (Lemma `lemaux`) for arXiv:2509.26547

Formalizes Lemma `lemaux` (`\label{lemaux}`, equations `\eqref{eqfuf7}`–`\eqref{eqfuf10}`) from
Section 2 of Xavier Tolsa's paper *Riesz transforms and the BAUPP and BWGL criteria for uniform
rectifiability* (`arXiv:2509.26547`, lines 566–643): coordinate pigeonhole, wavelet $L^2$ energy
lower bound, the unconditional square-sum $L^2$ oscillation bound `\eqref{eqfuf7}`
(`lemmaAux_l2_oscillation`), and the unconditional Carleson measure bounds `\eqref{eqfuf10}`
(`lemmaAux`, `lemmaAux_carleson`).

## Main declarations

* `Papers.«arxiv-2509.26547».cylinderRieszDiff`: difference of normalized Riesz means on the
  rotated top and bottom cylinders $P_t(Q), P_b(Q)$ of a two-cylinder configuration.
* `Papers.«arxiv-2509.26547».lemmaAux_l2_oscillation`: unconditional square-sum $L^2$ bound
  `\eqref{eqfuf7}` bounding $\sum_{Q \in F} \|m_{P_t(Q)} - m_{P_b(Q)}\|^2 \mu(Q)$ by
  $C_{\mathrm{L2}} \|T_{\mu,\varepsilon_{\mathrm{tr}}}^n
  \mathbf{1}_{B(x_R, 4\ell(R))}\|_{L^2(\mu)}^2$ on any finite subcollection $F$ of deep cubes in
  $\mathcal{D}(R) \cap \mathcal{B}_m^*(\delta)$.
* `Papers.«arxiv-2509.26547».lemmaAux`: unconditional quantitative deep-cube Carleson bound
  `\eqref{eqfuf10}` with constant $C_{\mathrm{aux}}$ independent of $\mu$, $\mathcal{D}$, and $R$.
* `Papers.«arxiv-2509.26547».lemmaAux_carleson`: unconditional `IsCarlesonFamilyOn` Carleson
  estimate on `dyadicFilteredBad n μ D m δ ε₀`.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 2, Lemma `lemaux`,
  lines 566–643).

-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

private lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx]; norm_num

private lemma memLp_proj {n : ℕ} {μ : Measure (Euc n)} {p : ℝ≥0∞} {f : Euc n → Euc n}
    (hf : MemLp f p μ) (i : Fin (n + 1)) :
    MemLp (fun x ↦ f x i) p μ :=
  hf.of_le_mul (c := (1 : ℝ))
    ((EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le (f x) i)

/-- Difference of normalized $\Phi_*\mu$-means of
$T_{\Phi_*\mu, \varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B(\Phi x_R, 4\ell(R))}$ on the rotated top
and bottom cylinders $(P_t, P_b)$. -/
noncomputable def cylinderRieszDiff {n : ℕ} (μ : Measure (Euc n))
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P_t P_b : ClosedCylinder n)
    (R_center : Euc n) (R_sideLength ε_tr : ℝ) : Euc n :=
  setMean (Measure.map Φ μ) P_t.carrier
      (truncatedRieszTransform n (Measure.map Φ μ) ε_tr
        ((Metric.ball (Φ R_center) (4 * R_sideLength)).indicator 1)) -
    setMean (Measure.map Φ μ) P_b.carrier
      (truncatedRieszTransform n (Measure.map Φ μ) ε_tr
        ((Metric.ball (Φ R_center) (4 * R_sideLength)).indicator 1))

/-- Definitional expansion of `Papers.«arxiv-2509.26547».cylinderRieszDiff`. -/
theorem cylinderRieszDiff_def {n : ℕ} (μ : Measure (Euc n))
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P_t P_b : ClosedCylinder n)
    (R_center : Euc n) (R_sideLength ε_tr : ℝ) :
    cylinderRieszDiff μ Φ P_t P_b R_center R_sideLength ε_tr =
      setMean (Measure.map Φ μ) P_t.carrier
          (truncatedRieszTransform n (Measure.map Φ μ) ε_tr
            ((Metric.ball (Φ R_center) (4 * R_sideLength)).indicator 1)) -
        setMean (Measure.map Φ μ) P_b.carrier
          (truncatedRieszTransform n (Measure.map Φ μ) ε_tr
            ((Metric.ball (Φ R_center) (4 * R_sideLength)).indicator 1)) := by rfl

section MainLemmaTwo

private lemma exists_coord_abs_ge_of_norm_ge {n : ℕ} {v : Euc n} {τ : ℝ} (hv : τ ≤ ‖v‖) :
    ∃ i : Fin (n + 1), τ / ((n : ℝ) + 1) ≤ |v i| := by
  have hnorm_sum : ‖v‖ ≤ ∑ i : Fin (n + 1), |v i| := by
    have hv_sum : v = ∑ i : Fin (n + 1), (v i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc ‖v‖ = ‖∑ i : Fin (n + 1), (v i) • EuclideanSpace.single i (1 : ℝ)‖ := by
          conv_lhs => rw [hv_sum]
      _ ≤ ∑ i : Fin (n + 1), ‖(v i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), |v i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single 2 (fun _ : Fin (n + 1) ↦ ℝ),
            norm_one, mul_one]
  by_contra! hall
  have hsum_lt : ∑ i : Fin (n + 1), |v i| < τ := by
    calc ∑ i : Fin (n + 1), |v i| < ∑ _ : Fin (n + 1), (τ / ((n : ℝ) + 1)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall i
      _ = ((n : ℝ) + 1) * (τ / ((n : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_add, Nat.cast_one]
      _ = τ := mul_div_cancel₀ _ (by positivity)
  linarith

private lemma inner_cylinderStepDiff_coord_eq {n : ℕ} {μ : Measure (Euc n)}
    (Φ : Euc n ≃ₗᵢ[ℝ] Euc n) (P_t P_b : ClosedCylinder n) (Q_carrier : Set (Euc n))
    {f : Euc n → Euc n} (hf_t : IntegrableOn f (Φ ⁻¹' P_t.carrier) μ)
    (hf_b : IntegrableOn f (Φ ⁻¹' P_b.carrier) μ) (i : Fin (n + 1)) :
    ∫ x, cylinderStepDiff n μ Φ P_t P_b Q_carrier x * f x i ∂μ =
      (μ.real Q_carrier) ^ (1 / 2 : ℝ) *
        (setMean μ (Φ ⁻¹' P_t.carrier) f - setMean μ (Φ ⁻¹' P_b.carrier) f) i := by
  let S_t := Φ ⁻¹' P_t.carrier; let S_b := Φ ⁻¹' P_b.carrier
  have ht_comm : ∫ x in S_t, f x i ∂μ = (∫ x in S_t, f x ∂μ) i :=
    (EuclideanSpace.proj i).integral_comp_comm hf_t
  have hb_comm : ∫ x in S_b, f x i ∂μ = (∫ x in S_b, f x ∂μ) i :=
    (EuclideanSpace.proj i).integral_comp_comm hf_b
  have h_ind_term : ∀ (S : Set (Euc n)), MeasurableSet S → IntegrableOn (fun x ↦ f x i) S μ →
      Integrable (fun x ↦ (S.indicator (1 : Euc n → ℝ) x / μ.real S) * f x i) μ ∧
      ∫ x, (S.indicator (1 : Euc n → ℝ) x / μ.real S) * f x i ∂μ =
        (μ.real S)⁻¹ * ∫ x in S, f x i ∂μ := fun S hSm hfS ↦ by
    rw [show (fun x ↦ (S.indicator (1 : Euc n → ℝ) x / μ.real S) * f x i) =
        S.indicator (fun x ↦ (μ.real S)⁻¹ * f x i) from by
      ext x; by_cases hx : x ∈ S <;> simp [hx, div_eq_mul_inv]]
    exact ⟨IntegrableOn.integrable_indicator (hfS.const_mul _) hSm,
      by rw [integral_indicator hSm, integral_const_mul]⟩
  obtain ⟨hint_t, heq_t⟩ := h_ind_term S_t
    (Φ.continuous.measurable P_t.measurableSet_carrier)
    ((EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).integrable_comp hf_t)
  obtain ⟨hint_b, heq_b⟩ := h_ind_term S_b
    (Φ.continuous.measurable P_b.measurableSet_carrier)
    ((EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).integrable_comp hf_b)
  rw [show (fun x ↦ cylinderStepDiff n μ Φ P_t P_b Q_carrier x * f x i) =
      fun x ↦ (μ.real Q_carrier) ^ (1 / 2 : ℝ) *
        ((S_t.indicator (1 : Euc n → ℝ) x / μ.real S_t) * f x i -
         (S_b.indicator (1 : Euc n → ℝ) x / μ.real S_b) * f x i) from by
      ext x; rw [cylinderStepDiff_apply]; ring,
    integral_const_mul, integral_sub hint_t hint_b, heq_t, heq_b,
    PiLp.sub_apply, setMean_apply, setMean_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, ht_comm, hb_comm]

private lemma cube_wavelet_energy_ge {n : ℕ} {C C_R : ℝ} {μ : Measure (Euc n)}
    (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    (hRiesz : HasL2BoundedRieszTransformWith n C_R μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {R Q : D.Cube}
    {m N : ℕ} {δ ε₀ ε₁ ε_tr τ t_col : ℝ}
    (hN : 3 ≤ N) (hε₀_pos : 0 < ε₀) (hτ_pos : 0 < τ) (hε_tr_pos : 0 < ε_tr)
    (hε₁_lo : 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁)
    (cfg : CylinderPair n C μ D Q m N δ ε₁)
    (hQ_sc : ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support)
    (hA_grow : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) μ)
    (ht_pos : 0 < t_col) (ht_le : t_col ≤ auxCollarRatio n m C C_R ε₀ τ)
    (hosc_rot : τ ≤
      ‖cylinderRieszDiff μ cfg.Φ cfg.P_t cfg.P_b R.center R.sideLength ε_tr‖) :
    let f := truncatedRieszTransform n μ ε_tr
      ((Metric.ball R.center (4 * R.sideLength)).indicator 1)
    let ψ_Q := cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier
      (t_col * (Q.ancestor cfg.j).sideLength)
    (‖cylinderRieszDiff μ cfg.Φ cfg.P_t cfg.P_b R.center R.sideLength ε_tr‖ /
        (2 * ((n : ℝ) + 1))) ^ 2 * μ.real Q.carrier ≤
      ∑ i : Fin (n + 1), (∫ x, f x i * ψ_Q x ∂μ) ^ 2 := by
  intro f ψ_Q
  have hC_pos : 0 < C := hμ.pos_constant
  have hR_len : 0 < R.sideLength := R.sideLength_pos
  have hQ_len : 0 < Q.sideLength := Q.sideLength_pos
  let v_Q := cylinderRieszDiff μ cfg.Φ cfg.P_t cfg.P_b R.center R.sideLength ε_tr
  let A := (8 : ℝ) ^ (n + 1) * C; let C₂ := 6 * (2 : ℝ) ^ m
  let c_cube_lo := C⁻¹ * (1 / 1024 : ℝ) ^ n
  let c_P_ratio := (C⁻¹ * (5 / 128 : ℝ) ^ n) / (C * (2 : ℝ) ^ n)
  let c_P_hi := A * (7 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n * c_cube_lo⁻¹
  let C_collar := 200 * A * (6 : ℝ) ^ n * ((2 : ℝ) ^ m) ^ n * c_cube_lo⁻¹
  let K_diff := 8 * (C_collar / c_P_ratio ^ 2 + c_P_hi * (C_collar / c_P_ratio ^ 2) ^ 2)
  let c_low := c_cube_lo / C₂ ^ n; let c_S := c_cube_lo / (A * C₂ ^ n)
  let K_bmo := bmoOscillationConst n A C_R c_low c_S * (A * C₂ ^ n * c_cube_lo⁻¹)
  let τ_coord := ‖v_Q‖ / (2 * ((n : ℝ) + 1))
  have hv_pos : 0 < ‖v_Q‖ := lt_of_lt_of_le hτ_pos hosc_rot
  have hA_pos : 0 < A := by positivity
  have hC₂_ge_one : 1 ≤ C₂ := by
    dsimp only [C₂]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two; linarith
  have hc_cube_lo_pos : 0 < c_cube_lo := by positivity
  have hc_low_pos : 0 < c_low := by positivity
  have hc_S_pos : 0 < c_S := by positivity
  have hK_diff_pos : 0 < K_diff := by positivity
  have hK_bmo_nn : 0 ≤ K_bmo :=
    mul_nonneg (bmoOscillationConst_nonneg n A C_R c_low c_S) (by positivity)
  have hτ_coord_pos : 0 < τ_coord := by positivity
  have ht_le' : t_col ≤ min (1 / 2)
      (min (25 * ε₀) ((τ / (2 * ((n : ℝ) + 1))) ^ 2 / (K_diff * K_bmo + 1))) := ht_le
  obtain ⟨hQ_lo, _, hQ_pos, _⟩ := cube_measure_real_bounds hμ Q hQ_sc
  let B_R := Metric.ball R.center (4 * R.sideLength); let g_R : Euc n → ℝ := B_R.indicator 1
  have hg_R_meas : Measurable g_R := measurable_const.indicator measurableSet_ball
  have hg_R_bound : ∀ x, |g_R x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ B_R <;> simp [g_R, hx]
  have hBR_fin :=
    ball_measure_ne_top_of_growth hA_grow R.center (by positivity : 0 < 4 * R.sideLength)
  have hg_R_memLp : MemLp g_R 2 μ := memLp_indicator_one measurableSet_ball hBR_fin
  have hf_memLp : MemLp f 2 μ := hRiesz.memLp hε_tr_pos hg_R_memLp
  let B_Q := Metric.ball Q.center (C₂ * Q.sideLength)
  have hBQ_fin :=
    ball_measure_ne_top_of_growth hA_grow Q.center (by positivity : 0 < C₂ * Q.sideLength)
  have : Fact (μ B_Q < ⊤) := ⟨hBQ_fin.lt_top⟩
  have hB_R_pre : ∀ z, ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator
      (1 : Euc n → ℝ)) (cfg.Φ z) = g_R z := fun z ↦ by
    have hmem : cfg.Φ z ∈ Metric.ball (cfg.Φ R.center) (4 * R.sideLength) ↔ z ∈ B_R := by
      simp [B_R, Metric.mem_ball, cfg.Φ.dist_map]
    dsimp only [g_R]
    by_cases hz : z ∈ B_R
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  have hf_rot_eq : ∀ z, truncatedRieszTransform n (Measure.map cfg.Φ μ) ε_tr
      ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1) (cfg.Φ z) = cfg.Φ (f z) :=
    fun z ↦ by
      have hint_z : IntegrableOn (fun w ↦
          ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator
            (1 : Euc n → ℝ)) (cfg.Φ w) • rieszLayerKernel n (z - w))
          {w | ε_tr < dist z w} μ := by
        simp_rw [hB_R_pre]
        exact integrableOn_smul_rieszLayerKernel_of_growth hn hA_grow hε_tr_pos hg_R_memLp z
      rw [truncatedRieszTransform_map_pullback cfg.Φ hint_z]
      congr 1; dsimp only [f]; congr 1; ext w; exact hB_R_pre w
  let S_t := cfg.Φ ⁻¹' cfg.P_t.carrier; let S_b := cfg.Φ ⁻¹' cfg.P_b.carrier
  have hSt_m : MeasurableSet S_t := cfg.Φ.continuous.measurable cfg.P_t.measurableSet_carrier
  have hSb_m : MeasurableSet S_b := cfg.Φ.continuous.measurable cfg.P_b.measurableSet_carrier
  let ρ : ℝ := t_col * (Q.ancestor cfg.j).sideLength
  have ht_half : t_col ≤ 1 / 2 := ht_le'.trans (min_le_left _ _)
  have hρ_le_sj : ρ ≤ (Q.ancestor cfg.j).sideLength := by
    dsimp only [ρ]; nlinarith [(Q.ancestor cfg.j).sideLength_pos]
  have hS_sub_BQ : ∀ {P : ClosedCylinder n},
      P.carrier ⊆ Metric.ball (cfg.Φ (Q.ancestor cfg.j).center)
        (4 * (Q.ancestor cfg.j).sideLength) →
      cfg.Φ ⁻¹' P.carrier ⊆ B_Q := fun {P} hPb _ hx ↦ ball_ancestor_j_five_subset_ball_Q Q
    (by have := cfg.hj; omega) (preimage_thickening_subset_ball cfg.Φ hPb hρ_le_sj
      (Metric.self_subset_thickening
        (mul_pos ht_pos (Q.ancestor cfg.j).sideLength_pos) P.carrier hx))
  have hSt_sub_BQ := hS_sub_BQ cfg.hP_t_ball; have hSb_sub_BQ := hS_sub_BQ cfg.hP_b_ball
  have hSt_fin : μ S_t ≠ ⊤ := ne_top_of_le_ne_top hBQ_fin (measure_mono hSt_sub_BQ)
  have hSb_fin : μ S_b ≠ ⊤ := ne_top_of_le_ne_top hBQ_fin (measure_mono hSb_sub_BQ)
  have hf_int_BQ : IntegrableOn f B_Q μ := (hf_memLp.restrict B_Q).integrable one_le_two
  have hv_unrot : ‖v_Q‖ ≤ ‖setMean μ S_t f - setMean μ S_b f‖ := by
    have hmean_eq : ∀ (P : ClosedCylinder n) (hPm : MeasurableSet P.carrier)
        (hsub : cfg.Φ ⁻¹' P.carrier ⊆ B_Q),
        setMean (Measure.map cfg.Φ μ) P.carrier (truncatedRieszTransform n (Measure.map cfg.Φ μ)
          ε_tr ((Metric.ball (cfg.Φ R.center) (4 * R.sideLength)).indicator 1)) =
          cfg.Φ (setMean μ (cfg.Φ ⁻¹' P.carrier) f) := fun P hPm hsub ↦ by
      rw [setMean_map_pullback cfg.Φ hPm]
      have hcomm := cfg.Φ.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm
        (hf_int_BQ.mono_set hsub)
      change ∫ z in cfg.Φ ⁻¹' P.carrier, cfg.Φ (f z) ∂μ =
        cfg.Φ (∫ z in cfg.Φ ⁻¹' P.carrier, f z ∂μ) at hcomm
      rw [setMean_apply, setMean_apply, map_smul, ← hcomm]
      congr 1
      exact setIntegral_congr_fun (cfg.Φ.continuous.measurable hPm) fun z _ ↦ hf_rot_eq z
    dsimp only [v_Q, cylinderRieszDiff]
    rw [hmean_eq cfg.P_t cfg.P_t.measurableSet_carrier hSt_sub_BQ,
      hmean_eq cfg.P_b cfg.P_b.measurableSet_carrier hSb_sub_BQ, ← map_sub, cfg.Φ.norm_map]
  obtain ⟨i₀, hi₀⟩ := exists_coord_abs_ge_of_norm_ge hv_unrot
  let η := cylinderStepDiff n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier
  have hη_inner : 2 * τ_coord * (μ.real Q.carrier) ^ (1 / 2 : ℝ) ≤ |∫ x, η x * f x i₀ ∂μ| := by
    rw [inner_cylinderStepDiff_coord_eq cfg.Φ cfg.P_t cfg.P_b Q.carrier
        (hf_int_BQ.mono_set hSt_sub_BQ) (hf_int_BQ.mono_set hSb_sub_BQ) i₀,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hQ_pos.le _),
      mul_comm ((μ.real Q.carrier) ^ (1 / 2 : ℝ)) _,
      show 2 * τ_coord = ‖v_Q‖ / ((n : ℝ) + 1) by dsimp only [τ_coord]; field_simp]
    exact mul_le_mul_of_nonneg_right hi₀ (Real.rpow_nonneg hQ_pos.le _)
  let m_Q : ℝ := setMean μ Q.carrier (fun y ↦ f y i₀)
  have hη_zero : ∫ x, η x ∂μ = 0 := by
    have hpos_t : 0 < μ.real S_t := by
      have h1 := cfg.hmeas_P_t.2.2.1
      rwa [Measure.real, Measure.map_apply cfg.Φ.continuous.measurable
        cfg.P_t.measurableSet_carrier] at h1
    have hpos_b : 0 < μ.real S_b := by
      have h1 := cfg.hmeas_P_b.2.2.1
      rwa [Measure.real, Measure.map_apply cfg.Φ.continuous.measurable
        cfg.P_b.measurableSet_carrier] at h1
    have h_const :
        ∫ x, η x * (fun _ : Euc n ↦ EuclideanSpace.single i₀ (1 : ℝ)) x i₀ ∂μ = 0 := by
      rw [inner_cylinderStepDiff_coord_eq cfg.Φ cfg.P_t cfg.P_b Q.carrier
        (integrableOn_const hSt_fin) (integrableOn_const hSb_fin) i₀]
      have hm_single : ∀ S : Set (Euc n), 0 < μ.real S →
          setMean μ S (fun _ ↦ EuclideanSpace.single i₀ (1 : ℝ)) =
            EuclideanSpace.single i₀ (1 : ℝ) := fun S hS ↦ by
        rw [setMean_apply, setIntegral_const, ← mul_smul, inv_mul_cancel₀ hS.ne', one_smul]
      rw [hm_single S_t hpos_t, hm_single S_b hpos_b, sub_self, PiLp.zero_apply, mul_zero]
    simpa [PiLp.single_apply] using h_const
  have hψ_props := cylinderWavelet_properties hμ cfg ht_pos (by linarith) hQ_sc hA_grow
  have hη_supp : ∀ x, η x ≠ 0 → x ∈ B_Q := fun x hx ↦ by
    by_contra hnot; apply hx
    dsimp only [η]; rw [cylinderStepDiff_apply]
    simp [Set.indicator_of_notMem (fun hxS ↦ hnot (hSt_sub_BQ hxS)),
      Set.indicator_of_notMem (fun hxS ↦ hnot (hSb_sub_BQ hxS))]
  have hdiff_L2 : ∫ x, (η x - ψ_Q x) ^ 2 ∂μ ≤ K_diff * t_col := by
    refine (integral_sq_cylinderStepDiff_sub_wavelet_le hμ cfg hN hε₀_pos hε₁_lo
      ht_pos (le_min ht_half ((ht_le'.trans (min_le_right _ _)).trans (min_le_left _ _)))
      hQ_sc hA_grow).trans_eq ?_
    congr 1; dsimp only [K_diff, C_collar, c_P_hi, c_P_ratio, c_cube_lo, A]
    simp only [one_div, inv_pow]; field_simp [hC_pos.ne']
  have hQ_sub_BQ : Q.carrier ⊆ B_Q := Q.carrier_subset_ball.trans (Metric.ball_subset_ball (by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
    dsimp only [C₂]; nlinarith [Q.sideLength_pos]))
  have hBQ_hi_raw : μ.real B_Q ≤ A * (C₂ * Q.sideLength) ^ n := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ A * (C₂ * Q.sideLength) ^ n)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (hA_grow.2 Q.center (C₂ * Q.sideLength) (by positivity))
  have hBQ_low : c_low * (C₂ * Q.sideLength) ^ n ≤ μ.real B_Q := by
    calc c_low * (C₂ * Q.sideLength) ^ n
        = (c_cube_lo / C₂ ^ n) * (C₂ ^ n * Q.sideLength ^ n) := by rw [mul_pow]
      _ = c_cube_lo * Q.sideLength ^ n := by
          rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      _ ≤ μ.real Q.carrier := hQ_lo
      _ ≤ μ.real B_Q := ENNReal.toReal_mono hBQ_fin (measure_mono hQ_sub_BQ)
  have hQ_low_BQ : c_S * μ.real B_Q ≤ μ.real Q.carrier := by
    calc c_S * μ.real B_Q ≤ c_S * (A * (C₂ * Q.sideLength) ^ n) := by gcongr
      _ = (c_cube_lo / (A * C₂ ^ n)) * ((A * C₂ ^ n) * Q.sideLength ^ n) := by
          rw [mul_pow]; ring
      _ = c_cube_lo * Q.sideLength ^ n := by
          rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      _ ≤ μ.real Q.carrier := hQ_lo
  have hbmo_coord : ∫ x in B_Q, (f x i₀ - m_Q) ^ 2 ∂μ ≤ K_bmo * μ.real Q.carrier := by
    have hpt : ∀ x, (f x i₀ - m_Q) ^ 2 ≤ ‖f x - setMean μ Q.carrier f‖ ^ 2 := fun x ↦ by
      have hm_eq : m_Q = (setMean μ Q.carrier f) i₀ := by
        dsimp only [m_Q]; rw [setMean_apply, setMean_apply, PiLp.smul_apply, smul_eq_mul]
        congr 1
        exact (EuclideanSpace.proj i₀).integral_comp_comm (hf_int_BQ.mono_set hQ_sub_BQ)
      rw [hm_eq, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f x - setMean μ Q.carrier f) i₀)
    have hBQ_hi : μ.real B_Q ≤ A * C₂ ^ n * c_cube_lo⁻¹ * μ.real Q.carrier := by
      have hQr : Q.sideLength ^ n ≤ c_cube_lo⁻¹ * μ.real Q.carrier := by
        refine (cube_sideLength_pow_le_measure hμ Q hQ_sc).trans_eq ?_
        dsimp only [c_cube_lo]; rw [mul_inv, inv_inv, ← inv_pow, one_div, inv_inv]
      calc μ.real B_Q ≤ A * (C₂ * Q.sideLength) ^ n := hBQ_hi_raw
        _ = A * C₂ ^ n * Q.sideLength ^ n := by rw [mul_pow]; ring
        _ ≤ A * C₂ ^ n * (c_cube_lo⁻¹ * μ.real Q.carrier) := by gcongr
        _ = A * C₂ ^ n * c_cube_lo⁻¹ * μ.real Q.carrier := by ring
    calc ∫ x in B_Q, (f x i₀ - m_Q) ^ 2 ∂μ
        ≤ ∫ x in B_Q, ‖f x - setMean μ Q.carrier f‖ ^ 2 ∂μ :=
          setIntegral_mono_on
            ((((memLp_proj (hf_memLp.restrict B_Q) i₀).sub (memLp_const m_Q)).integrable_norm_pow
              two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp [sq_abs]))
            ((((hf_memLp.restrict B_Q).sub
              (memLp_const (setMean μ Q.carrier f))).integrable_norm_pow two_ne_zero).congr
              (ae_of_all _ fun _ ↦ rfl))
            measurableSet_ball fun _ _ ↦ hpt _
      _ ≤ bmoOscillationConst n A C_R c_low c_S * μ.real B_Q :=
          setIntegral_norm_truncatedRieszTransform_sub_setMean_sq_le_all_scale hn hA_grow hRiesz
            hg_R_meas hg_R_bound hg_R_memLp Q.center (by positivity) hε_tr_pos
            Q.measurableSet_carrier hQ_sub_BQ hBQ_fin hc_low_pos hBQ_low hc_S_pos hQ_low_BQ
      _ ≤ bmoOscillationConst n A C_R c_low c_S * (A * C₂ ^ n * c_cube_lo⁻¹ * μ.real Q.carrier) :=
          mul_le_mul_of_nonneg_left hBQ_hi (bmoOscillationConst_nonneg n A C_R c_low c_S)
      _ = K_bmo * μ.real Q.carrier := by dsimp only [K_bmo]; ring
  have hψ_bounds : MemLp ψ_Q 2 μ ∧ Integrable ψ_Q μ := by
    let y₀ : Euc n := Q.center + EuclideanSpace.single 0 (C₂ * Q.sideLength)
    have hC₂_pos : 0 < C₂ := lt_of_lt_of_le zero_lt_one hC₂_ge_one
    have hy₀_dist : dist y₀ Q.center = C₂ * Q.sideLength := by
      rw [dist_eq_norm, add_sub_cancel_left,
        PiLp.norm_single 2 (fun _ : Fin (n + 1) ↦ ℝ), Real.norm_eq_abs,
        abs_of_pos (mul_pos hC₂_pos hQ_len)]
    have hy₀_out : y₀ ∉ B_Q := by rw [Metric.mem_ball, hy₀_dist]; exact lt_irrefl _
    have hψ_y₀ : ψ_Q y₀ = 0 := by_contra fun hne ↦ hy₀_out (hψ_props.1 y₀ hne)
    let L_ψ : ℝ := 2 * (C * (2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (C * (128 / 5 : ℝ) ^ n) * t_col⁻¹ *
      Q.sideLength ^ (-(n : ℝ) / 2 - 1)
    let M_ψ : ℝ := L_ψ * (2 * (C₂ * Q.sideLength))
    have hL_nn : 0 ≤ L_ψ := by positivity
    have hM_nn : 0 ≤ M_ψ := by positivity
    have hψ_le_ind : ∀ x, |ψ_Q x| ≤ M_ψ * B_Q.indicator (1 : Euc n → ℝ) x := fun x ↦ by
      by_cases hx : x ∈ B_Q
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one, ← sub_zero (ψ_Q x), ← hψ_y₀,
          ← Real.dist_eq]
        have hdist : dist x y₀ ≤ 2 * (C₂ * Q.sideLength) := by
          linarith [dist_triangle x Q.center y₀, Metric.mem_ball.mp hx, dist_comm Q.center y₀]
        have hlip := hψ_props.2.2.dist_le_mul x y₀
        rw [Real.coe_toNNReal _ hL_nn] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left hdist hL_nn)
      · have h0 : ψ_Q x = 0 := by_contra fun hne ↦ hx (hψ_props.1 x hne)
        simp [hx, h0]
    have haesm : AEStronglyMeasurable ψ_Q μ := hψ_props.2.2.continuous.aestronglyMeasurable
    refine ⟨((memLp_indicator_one measurableSet_ball hBQ_fin).const_mul M_ψ).mono' haesm
        (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hψ_le_ind x),
      (((integrableOn_const (C := (1 : ℝ)) hBQ_fin).integrable_indicator
          measurableSet_ball).const_mul M_ψ).mono' haesm
        (ae_of_all _ fun x ↦ by
          have hx_le := hψ_le_ind x
          rw [show (1 : Euc n → ℝ) = fun _ ↦ (1 : ℝ) from rfl] at hx_le
          simpa [Real.norm_eq_abs] using hx_le)⟩
  obtain ⟨hψ_memLp, hψ_int⟩ := hψ_bounds
  have hη_memLp : MemLp η 2 μ := by
    have heq : η = fun x ↦ (μ.real Q.carrier) ^ (1 / 2 : ℝ) *
        (S_t.indicator (1 : Euc n → ℝ) x * (μ.real S_t)⁻¹ -
         S_b.indicator (1 : Euc n → ℝ) x * (μ.real S_b)⁻¹) := by
      ext x; dsimp only [η, S_t, S_b]; rw [cylinderStepDiff_apply]; simp [div_eq_mul_inv]
    rw [heq]
    exact (((memLp_indicator_one hSt_m hSt_fin).mul_const (μ.real S_t)⁻¹).sub
      ((memLp_indicator_one hSb_m hSb_fin).mul_const (μ.real S_b)⁻¹)).const_mul
      ((μ.real Q.carrier) ^ (1 / 2 : ℝ))
  have hη_int : Integrable η μ :=
    (((integrableOn_const hSt_fin).integrable_indicator hSt_m).div_const _).sub
      (((integrableOn_const hSb_fin).integrable_indicator hSb_m).div_const _) |>.const_mul _
  have hsub_memLp := hη_memLp.sub hψ_memLp
  have hf_i_memLp := memLp_proj hf_memLp i₀
  have h_err_sq : (∫ x, (η x - ψ_Q x) * f x i₀ ∂μ) ^ 2 ≤ τ_coord ^ 2 * μ.real Q.carrier := by
    have h_eq_setInt : ∫ x, (η x - ψ_Q x) * f x i₀ ∂μ =
        ∫ x in B_Q, (η x - ψ_Q x) * (f x i₀ - m_Q) ∂μ := by
      have hind_f : (fun x ↦ (η x - ψ_Q x) * f x i₀) =
          B_Q.indicator (fun x ↦ (η x - ψ_Q x) * f x i₀) := by
        ext x; by_cases hx : x ∈ B_Q; · simp [hx]
        · have h1 : η x = 0 := by by_contra hne; exact hx (hη_supp x hne)
          have h2 : ψ_Q x = 0 := by by_contra hne; exact hx (hψ_props.1 x hne)
          simp [hx, h1, h2]
      have hind_sub : (fun x ↦ (η x - ψ_Q x)) = B_Q.indicator (fun x ↦ η x - ψ_Q x) := by
        ext x; by_cases hx : x ∈ B_Q; · simp [hx]
        · have h1 : η x = 0 := by by_contra hne; exact hx (hη_supp x hne)
          have h2 : ψ_Q x = 0 := by by_contra hne; exact hx (hψ_props.1 x hne)
          simp [hx, h1, h2]
      have hzero2 : ∫ x in B_Q, (η x - ψ_Q x) * m_Q ∂μ = 0 := by
        rw [integral_mul_const, ← integral_indicator measurableSet_ball, ← hind_sub,
          integral_sub hη_int hψ_int, hη_zero, hψ_props.2.1, sub_self, zero_mul]
      have hint1 : IntegrableOn (fun x ↦ (η x - ψ_Q x) * f x i₀) B_Q μ :=
        (hsub_memLp.restrict B_Q).integrable_mul (hf_i_memLp.restrict B_Q)
      have hint2 : IntegrableOn (fun x ↦ (η x - ψ_Q x) * m_Q) B_Q μ :=
        ((hη_int.sub hψ_int).mul_const m_Q).integrableOn
      rw [hind_f, integral_indicator measurableSet_ball, ← sub_zero (∫ x in B_Q, _ ∂μ),
        ← hzero2, ← integral_sub hint1 hint2]
      exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ by ring
    rw [h_eq_setInt]
    have hsub_B_le : ∫ x in B_Q, (η x - ψ_Q x) ^ 2 ∂μ ≤ ∫ x, (η x - ψ_Q x) ^ 2 ∂μ :=
      setIntegral_le_integral
        ((hsub_memLp.integrable_norm_pow two_ne_zero).congr (ae_of_all _ fun _ ↦ by simp))
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hK_prod : K_diff * K_bmo * t_col ≤ τ_coord ^ 2 := by
      have h1 : (K_diff * K_bmo + 1) * t_col ≤ (τ / (2 * ((n : ℝ) + 1))) ^ 2 :=
        (le_div_iff₀' (by positivity)).mp
          ((ht_le'.trans (min_le_right _ _)).trans (min_le_right _ _))
      have h2 : (τ / (2 * ((n : ℝ) + 1))) ^ 2 ≤ τ_coord ^ 2 := by
        have hlo : 0 ≤ τ / (2 * ((n : ℝ) + 1)) := by positivity
        have hτc_nn : 0 ≤ τ_coord := by positivity
        have hhi : τ / (2 * ((n : ℝ) + 1)) ≤ τ_coord :=
          div_le_div_of_nonneg_right hosc_rot (by positivity)
        exact sq_le_sq' (le_trans (neg_nonpos.mpr hτc_nn) hlo) hhi
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht_pos.le).trans
        (h1.trans h2)
    calc (∫ x in B_Q, (η x - ψ_Q x) * (f x i₀ - m_Q) ∂μ) ^ 2
        ≤ (∫ x in B_Q, (η x - ψ_Q x) ^ 2 ∂μ) * (∫ x in B_Q, (f x i₀ - m_Q) ^ 2 ∂μ) :=
          TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq (hsub_memLp.restrict B_Q)
            ((hf_i_memLp.restrict B_Q).sub (memLp_const m_Q))
      _ ≤ (∫ x, (η x - ψ_Q x) ^ 2 ∂μ) * (∫ x in B_Q, (f x i₀ - m_Q) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right hsub_B_le
            (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
      _ ≤ (K_diff * t_col) * (K_bmo * μ.real Q.carrier) :=
          mul_le_mul hdiff_L2 hbmo_coord
            (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (K_diff * K_bmo * t_col) * μ.real Q.carrier := by ring
      _ ≤ τ_coord ^ 2 * μ.real Q.carrier :=
          mul_le_mul_of_nonneg_right hK_prod ENNReal.toReal_nonneg
  have hsq_half : (τ_coord * (μ.real Q.carrier) ^ (1 / 2 : ℝ)) ^ 2 =
      τ_coord ^ 2 * μ.real Q.carrier := by
    rw [mul_pow, rpow_half_sq hQ_pos.le]
  have h_err_abs :
      |∫ x, (η x - ψ_Q x) * f x i₀ ∂μ| ≤ τ_coord * (μ.real Q.carrier) ^ (1 / 2 : ℝ) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, hsq_half]; exact h_err_sq
  have h_tri : |∫ x, η x * f x i₀ ∂μ| ≤
      |∫ x, (η x - ψ_Q x) * f x i₀ ∂μ| + |∫ x, ψ_Q x * f x i₀ ∂μ| := by
    have h_eq_add : (fun x ↦ η x * f x i₀) =
        fun x ↦ (η x - ψ_Q x) * f x i₀ + ψ_Q x * f x i₀ := by ext x; ring
    have hint1 : Integrable (fun x ↦ (η x - ψ_Q x) * f x i₀) μ :=
      hsub_memLp.integrable_mul hf_i_memLp
    have hint2 : Integrable (fun x ↦ ψ_Q x * f x i₀) μ :=
      hψ_memLp.integrable_mul hf_i_memLp
    rw [h_eq_add, integral_add hint1 hint2]
    exact abs_add_le _ _
  have hψ_i₀_sq : τ_coord ^ 2 * μ.real Q.carrier ≤ (∫ x, f x i₀ * ψ_Q x ∂μ) ^ 2 := by
    rw [← show (∫ x, ψ_Q x * f x i₀ ∂μ) ^ 2 = (∫ x, f x i₀ * ψ_Q x ∂μ) ^ 2 by simp_rw [mul_comm],
      ← sq_abs (∫ x, ψ_Q x * f x i₀ ∂μ), ← hsq_half]
    exact (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (by linarith)
  exact hψ_i₀_sq.trans
    (Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (∫ x, f x i * ψ_Q x ∂μ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

private lemma cylinder_l2_oscillation_of_pairs {n : ℕ} {C C_R : ℝ} {m N : ℕ} {δ ε₀ τ : ℝ}
    (hn : 1 ≤ n) (hN : 3 ≤ N) (hε₀_pos : 0 < ε₀) (hτ_pos : 0 < τ) :
    ∃ C_L2 : ℝ, 0 ≤ C_L2 ∧
      ∀ {μ : Measure (Euc n)},
        IsADRegularMeasureWith n C μ →
        HasL2BoundedRieszTransformWith n C_R μ →
        ∀ (D : DavidSemmesLattice (n + 1) μ.support)
          (R : D.Cube) (ε_tr : ℝ) (F : Finset D.Cube),
        ENNReal.ofReal (8 * (2 : ℝ) ^ m * R.sideLength) ≤ Metric.ediam μ.support →
        0 < ε_tr →
        (∀ Q ∈ F, Q.IsDescendantOf R) →
        ∀ (ε₁_fn : ∀ Q ∈ F, ℝ)
          (cfg_fn : ∀ Q (hQ : Q ∈ F), CylinderPair n C μ D Q m N δ (ε₁_fn Q hQ)),
        (∀ Q (hQ : Q ∈ F), 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁_fn Q hQ) →
        (∀ Q (hQ : Q ∈ F), τ ≤
          ‖cylinderRieszDiff μ (cfg_fn Q hQ).Φ (cfg_fn Q hQ).P_t (cfg_fn Q hQ).P_b
            R.center R.sideLength ε_tr‖) →
        (∑ Q ∈ F.attach,
          ENNReal.ofReal
            (‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t
              (cfg_fn Q.1 Q.2).P_b R.center R.sideLength ε_tr‖ ^ 2) *
            μ Q.1.carrier) ≤
          ENNReal.ofReal C_L2 *
            ENNReal.ofReal (∫ x, ‖truncatedRieszTransform n μ ε_tr
              ((Metric.ball R.center (4 * R.sideLength)).indicator 1) x‖ ^ 2 ∂μ) := by
  let C' := max C 1; let CR' := max C_R 0
  let A := (8 : ℝ) ^ (n + 1) * C'; let C₂ := 6 * (2 : ℝ) ^ m
  let t_col := auxCollarRatio n m C' CR' ε₀ τ
  let C₃ := 2 * (C' * (2 : ℝ) ^ n) ^ (1 / 2 : ℝ) * (C' * (128 / 5 : ℝ) ^ n) * t_col⁻¹
  let C_L2 := (2 * ((n : ℝ) + 1)) ^ 2 * waveletSquareSumConst n A C₂ C₃
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCR'_nn : 0 ≤ CR' := le_max_right _ _; have hA_pos : 0 < A := by positivity
  have hC₂_ge_one : 1 ≤ C₂ := by
    dsimp only [C₂]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two; linarith
  have hτ_coord_pos : 0 < τ / (2 * ((n : ℝ) + 1)) := by positivity
  have ht_pos : 0 < t_col := by
    dsimp only [t_col]; rw [auxCollarRatio_def]
    refine lt_min (by norm_num) (lt_min (by positivity) (div_pos (sq_pos_of_pos hτ_coord_pos) ?_))
    have h1 := bmoOscillationConst_nonneg n ((8 : ℝ) ^ (n + 1) * C') CR'
      (C'⁻¹ * (1 / 1024 : ℝ) ^ n / (6 * (2 : ℝ) ^ m) ^ n)
      (C'⁻¹ * (1 / 1024 : ℝ) ^ n / ((8 : ℝ) ^ (n + 1) * C' * (6 * (2 : ℝ) ^ m) ^ n))
    positivity
  have hC₃_pos : 0 < C₃ := by positivity
  have hC_L2_nn : 0 ≤ C_L2 :=
    mul_nonneg (sq_nonneg _)
      (waveletSquareSumConst_nonneg n hA_pos.le (zero_le_one.trans hC₂_ge_one))
  refine ⟨C_L2, hC_L2_nn, ?_⟩
  intro μ hμ hRiesz D R ε_tr F hR_scale hε_tr_pos hF_desc ε₁_fn cfg_fn hε₁_lo hlow
  classical
  have hR_len : 0 < R.sideLength := R.sideLength_pos
  have hC'_eq : C' = C := max_eq_left (hμ.one_le_of_ediam_pos (hμ.ediam_support_pos hn))
  have hCR'_eq : CR' = C_R := max_eq_left hRiesz.nonneg_constant
  have hA_grow : HasUpperGrowth n A μ := by
    simpa only [A, hC'_eq] using hμ.hasUpperGrowth (hμ.ediam_support_pos hn)
  have hA_grow_C : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) μ :=
    hμ.hasUpperGrowth (hμ.ediam_support_pos hn)
  let B_R := Metric.ball R.center (4 * R.sideLength); let g_R : Euc n → ℝ := B_R.indicator 1
  have hBR_meas := hA_grow.2 R.center (4 * R.sideLength) (by positivity)
  have hg_R_memLp : MemLp g_R 2 μ :=
    memLp_indicator_one measurableSet_ball (hBR_meas.trans_lt ENNReal.ofReal_lt_top).ne
  let f := truncatedRieszTransform n μ ε_tr g_R; have hf_memLp := hRiesz.memLp hε_tr_pos hg_R_memLp
  let ψ : D.Cube → Euc n → ℝ := fun Q x ↦
    if hQ : Q ∈ F then
      let cfg := cfg_fn Q hQ
      cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier (t_col * (Q.ancestor cfg.j).sideLength) x
    else 0
  have hQ_scale_of_desc : ∀ {Q : D.Cube}, Q.IsDescendantOf R →
      ENNReal.ofReal (2 * Q.sideLength) ≤ Metric.ediam μ.support := fun {Q} hQR ↦ by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hR_scale
    have hlen := cube_sideLength_le_of_isDescendantOf hQR
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two; nlinarith [Q.sideLength_pos]
  have hψ_props :
      (∀ Q x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength)) ∧
      (∀ Q, ∫ x, ψ Q x ∂μ = 0) ∧
      (∀ Q, LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q)) := by
    have hact : ∀ (Q : D.Cube) (hQ : Q ∈ F),
        (∀ x, ψ Q x ≠ 0 → x ∈ Metric.ball Q.center (C₂ * Q.sideLength)) ∧ (∫ x, ψ Q x ∂μ = 0) ∧
        LipschitzWith (Real.toNNReal (C₃ * Q.sideLength ^ (-(n : ℝ) / 2 - 1))) (ψ Q) :=
      fun Q hQ ↦ by
        let cfg := cfg_fn Q hQ
        have hψQ_eq : ψ Q = cylinderWavelet n μ cfg.Φ cfg.P_t cfg.P_b Q.carrier
            (t_col * (Q.ancestor cfg.j).sideLength) := by
          ext x; exact dite_eq_left hQ
        have ht_le1 : t_col ≤ 1 := by
          dsimp only [t_col]; rw [auxCollarRatio_def]
          exact (min_le_left _ _).trans (by norm_num)
        simpa only [← hψQ_eq, C₂, C₃, hC'_eq] using cylinderWavelet_properties hμ cfg ht_pos ht_le1
          (hQ_scale_of_desc (hF_desc Q hQ)) hA_grow_C
    have h_zero : ∀ (Q : D.Cube), Q ∉ F → ψ Q = 0 := fun Q hQ ↦ by
      ext x; exact dite_eq_right hQ
    refine ⟨fun Q x hx ↦ ?_, fun Q ↦ ?_, fun Q ↦ ?_⟩
    · by_cases hQ : Q ∈ F; · exact (hact Q hQ).1 x hx
      · simp [h_zero Q hQ] at hx
    · by_cases hQ : Q ∈ F; · exact (hact Q hQ).2.1
      · simp [h_zero Q hQ]
    · by_cases hQ : Q ∈ F; · exact (hact Q hQ).2.2
      · rw [h_zero Q hQ]; exact (LipschitzWith.const' 0).weaken (by positivity)
  have hcube_sq : ∀ Q : D.Cube, (hQ : Q ∈ F) →
      (‖cylinderRieszDiff μ (cfg_fn Q hQ).Φ (cfg_fn Q hQ).P_t (cfg_fn Q hQ).P_b
          R.center R.sideLength ε_tr‖ / (2 * ((n : ℝ) + 1))) ^ 2 * μ.real Q.carrier ≤
        ∑ i : Fin (n + 1), (∫ x, f x i * ψ Q x ∂μ) ^ 2 := fun Q hQ ↦ by
    have h := cube_wavelet_energy_ge hn hμ hRiesz hN hε₀_pos hτ_pos hε_tr_pos
      (hε₁_lo Q hQ) (cfg_fn Q hQ) (hQ_scale_of_desc (hF_desc Q hQ)) hA_grow_C ht_pos
      (by simpa only [t_col, hC'_eq, hCR'_eq] using (le_rfl : t_col ≤ t_col))
      (hlow Q hQ)
    have hψQ_eq : ψ Q = cylinderWavelet n μ (cfg_fn Q hQ).Φ (cfg_fn Q hQ).P_t
        (cfg_fn Q hQ).P_b Q.carrier (t_col * (Q.ancestor (cfg_fn Q hQ).j).sideLength) := by
      ext x; exact dite_eq_left hQ
    simpa only [hψQ_eq] using h
  let D_den : ℝ := 2 * ((n : ℝ) + 1)
  have hD_pos : 0 < D_den := by positivity
  have hsum_real : ∑ Q ∈ F.attach,
      ‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t (cfg_fn Q.1 Q.2).P_b
        R.center R.sideLength ε_tr‖ ^ 2 * μ.real Q.1.carrier ≤
      C_L2 * ∫ x, ‖f x‖ ^ 2 ∂μ := by
    have hint_sq_i : ∀ i : Fin (n + 1), Integrable (fun x ↦ (f x i) ^ 2) μ := fun i ↦ by
      dsimp only [f]
      simpa [Real.norm_eq_abs, sq_abs] using (memLp_proj hf_memLp i).integrable_norm_pow two_ne_zero
    have hnorm_eq : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ∑ i : Fin (n + 1), (f x i) ^ 2 := by
      ext x; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    have hstep : (D_den ^ 2)⁻¹ * ∑ Q ∈ F.attach,
        ‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t (cfg_fn Q.1 Q.2).P_b
          R.center R.sideLength ε_tr‖ ^ 2 * μ.real Q.1.carrier ≤
        waveletSquareSumConst n A C₂ C₃ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
      calc (D_den ^ 2)⁻¹ * ∑ Q ∈ F.attach,
            ‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t (cfg_fn Q.1 Q.2).P_b
              R.center R.sideLength ε_tr‖ ^ 2 * μ.real Q.1.carrier
          = ∑ Q ∈ F.attach,
              (‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t
                (cfg_fn Q.1 Q.2).P_b R.center R.sideLength ε_tr‖ / D_den) ^ 2 *
                μ.real Q.1.carrier := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
            rw [div_pow]; ring
        _ ≤ ∑ Q ∈ F.attach, ∑ i : Fin (n + 1), (∫ x, f x i * ψ Q.1 x ∂μ) ^ 2 :=
            Finset.sum_le_sum fun Q _ ↦ hcube_sq Q.1 Q.2
        _ = ∑ i : Fin (n + 1), ∑ Q ∈ F.attach, (∫ x, f x i * ψ Q.1 x ∂μ) ^ 2 := Finset.sum_comm
        _ = ∑ i : Fin (n + 1), ∑ Q ∈ F, (∫ x, f x i * ψ Q x ∂μ) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Finset.sum_attach F (fun Q ↦ (∫ x, f x i * ψ Q x ∂μ) ^ 2)
        _ = ∑ i : Fin (n + 1), ∑' Q : D.Cube, (∫ x, f x i * ψ Q x ∂μ) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ (tsum_eq_sum (s := F) fun Q hQ ↦ ?_).symm
            have hz : ψ Q = 0 := by ext x; exact dite_eq_right hQ
            simp [hz]
        _ ≤ ∑ i : Fin (n + 1), waveletSquareSumConst n A C₂ C₃ * ∫ x, (f x i) ^ 2 ∂μ :=
            Finset.sum_le_sum fun i _ ↦ sum_inner_wavelet_sq_le hC₂_ge_one hC₃_pos.le hA_grow
              hψ_props.1 hψ_props.2.1 hψ_props.2.2 (memLp_proj hf_memLp i)
        _ = waveletSquareSumConst n A C₂ C₃ * ∑ i : Fin (n + 1), ∫ x, (f x i) ^ 2 ∂μ :=
            (Finset.mul_sum _ _ _).symm
        _ = waveletSquareSumConst n A C₂ C₃ * ∫ x, ‖f x‖ ^ 2 ∂μ := by
            rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_sq_i i), ← hnorm_eq]
    have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg D_den)
    rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hD_pos).ne', one_mul,
      ← mul_assoc] at hmul
  have hf_int_nn : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_enn : ∑ Q ∈ F.attach,
      ENNReal.ofReal
        (‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t (cfg_fn Q.1 Q.2).P_b
          R.center R.sideLength ε_tr‖ ^ 2) * μ Q.1.carrier =
      ENNReal.ofReal (∑ Q ∈ F.attach,
        ‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t (cfg_fn Q.1 Q.2).P_b
          R.center R.sideLength ε_tr‖ ^ 2 * μ.real Q.1.carrier) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    dsimp only [Measure.real]
    rw [ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_toReal
        (cube_measure_real_bounds hμ Q.1 (hQ_scale_of_desc (hF_desc Q.1 Q.2))).2.2.2]
  rw [hsum_enn, ← ENNReal.ofReal_mul hC_L2_nn]
  exact ENNReal.ofReal_le_ofReal hsum_real

private lemma descendant_ancestor_of_level_add_le {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} {Q R : D.Cube} {k : ℕ}
    (hQR : Q.IsDescendantOf R) (hlev : R.level + k ≤ Q.level) :
    (Q.ancestor k).IsDescendantOf R := by
  obtain ⟨d, rfl⟩ := hQR
  simp only [DavidSemmesLattice.Cube.ancestor_level] at hlev
  have hkd : k ≤ d := by omega
  exact ⟨d - k, by rw [Q.ancestor_add, Nat.add_sub_cancel' hkd]⟩

private lemma sum_measure_descendants_level_lt_le {m d : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin m))} (hμ : IsADRegularMeasureWith d C μ)
    {D : DavidSemmesLattice m μ.support} (R : D.Cube) (k : ℕ) :
    (∑' Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q.level < R.level + k}, μ Q.1.carrier) ≤
      ENNReal.ofReal k * μ R.carrier := by
  classical
  refine ((CompleteLattice.summable (α := ℝ≥0∞)).tsum_le_of_sum_le fun F ↦ ?_)
  have hsplit : ∑ Q ∈ F, μ Q.1.carrier =
      ∑ j ∈ Finset.range k,
        ∑ Q ∈ F.filter (fun Q ↦ Q.1.level = R.level + j), μ Q.1.carrier := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range k)
      (g := fun Q ↦ (Q.1.level - R.level).toNat)
      (fun Q _ ↦ Finset.mem_range.mpr (by
        obtain ⟨d₀, hd₀, _⟩ := DavidSemmesLattice.Cube.isDescendantOf_iff.mp Q.2.1
        have := Q.2.2
        rw [hd₀, add_sub_cancel_left, Int.toNat_natCast]
        omega))]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext Q
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    obtain ⟨d₀, hd₀, _⟩ := DavidSemmesLattice.Cube.isDescendantOf_iff.mp Q.2.1
    refine ⟨fun ⟨hQF, hsub⟩ ↦ ⟨hQF, ?_⟩, fun ⟨hQF, heq⟩ ↦ ⟨hQF, ?_⟩⟩
    · rw [hd₀, add_sub_cancel_left, Int.toNat_natCast] at hsub
      rw [hd₀, hsub]
    · rw [heq, add_sub_cancel_left, Int.toNat_natCast]
  rw [hsplit]
  have hfib : ∀ j ∈ Finset.range k,
      ∑ Q ∈ F.filter (fun Q ↦ Q.1.level = R.level + j), μ Q.1.carrier ≤ μ R.carrier := by
    intro j _
    let ι : {Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q.level < R.level + k} //
          Q ∈ F.filter (fun Q ↦ Q.1.level = R.level + j)} →
        {Q' : D.Cube // Q'.IsDescendantOf R ∧ Q'.level = R.level + j} :=
      fun Q ↦ ⟨Q.1.1, Q.1.2.1, (Finset.mem_filter.mp Q.2).2⟩
    have hι_inj : Function.Injective ι := fun a b h ↦ by
      have hval : a.1.1 = b.1.1 := congrArg
        (fun (Q' : {Q' : D.Cube // Q'.IsDescendantOf R ∧ Q'.level = R.level + j}) ↦ Q'.1) h
      exact Subtype.ext (Subtype.ext hval)
    calc ∑ Q ∈ F.filter (fun Q ↦ Q.1.level = R.level + j), μ Q.1.carrier
        = ∑ Q ∈ (F.filter (fun Q ↦ Q.1.level = R.level + j)).attach, μ (ι Q).1.carrier := by
            rw [← Finset.sum_attach]
      _ = ∑ Q ∈ ((F.filter (fun Q ↦ Q.1.level = R.level + j)).attach).image ι,
            μ Q.1.carrier :=
            (Finset.sum_image (f := fun Q' : {Q' : D.Cube //
                Q'.IsDescendantOf R ∧ Q'.level = R.level + j} ↦ μ Q'.1.carrier)
              (fun _ _ _ _ h ↦ hι_inj h)).symm
      _ ≤ ∑' Q' : {Q' : D.Cube // Q'.IsDescendantOf R ∧ Q'.level = R.level + j},
            μ Q'.1.carrier :=
            sum_le_tsum _
      _ = μ R.carrier :=
            R.sum_measure_descendants_level (isADRegularMeasureOn_support hμ) j
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_natCast]

private lemma deep_filteredBad_exists_pairs {n : ℕ} {C : ℝ}
    {μ : Measure (Euc n)} (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {R : D.Cube}
    {N m : ℕ} {δ ε₀ : ℝ}
    (hN3 : 3 ≤ N) (hN_min : lemma1MinN n C ≤ N)
    (hm_ge : (bauppPlaneCountBound n C + 1) * (N + 1) ≤ m)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_max : 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ ≤
      lemma1MaxEps n C N)
    (hε₀_16384 : 16384 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ)
    (hR_scale : ENNReal.ofReal (8 * (2 : ℝ) ^ m * R.sideLength) ≤ Metric.ediam μ.support)
    (F : Finset D.Cube)
    (hF : ∀ Q ∈ F, Q.IsDescendantOf R ∧ Q ∈ dyadicFilteredBad n μ D m δ ε₀ ∧
      R.level + m ≤ Q.level) :
    ∃ (ε₁_fn : ∀ Q ∈ F, ℝ)
      (cfg_fn : ∀ Q (hQ : Q ∈ F), CylinderPair n C μ D Q m N δ (ε₁_fn Q hQ))
      (ε_tr_max : ℝ), 0 < ε_tr_max ∧
      (∀ Q (hQ : Q ∈ F), 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁_fn Q hQ) ∧
      (∀ {ε_tr : ℝ}, 0 < ε_tr → ε_tr ≤ ε_tr_max →
        ∀ Q (hQ : Q ∈ F), lemma1LowerConst n C ≤
          ‖cylinderRieszDiff μ (cfg_fn Q hQ).Φ (cfg_fn Q hQ).P_t
            (cfg_fn Q hQ).P_b R.center R.sideLength ε_tr‖) := by
  classical
  by_cases hF_ne : F.Nonempty
  · have hε₀_small : 1024 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ := by
      have hnn : (0 : ℝ) ≤ (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ := by
        positivity
      linarith [hε₀_16384, hnn]
    have hR_scale_8 : ENNReal.ofReal (8 * R.sideLength) ≤ Metric.ediam μ.support := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans hR_scale
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
      nlinarith [R.sideLength_pos]
    have hex_cfg : ∀ Q ∈ F,
        ∃ ε₁ : ℝ, 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁ ∧
          ε₁ ≤ 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ ∧
          ε₁ ≤ δ / (16 * (2 : ℝ) ^ m) ∧
          Nonempty (CylinderPair n C μ D Q m N δ ε₁) := by
      intro Q hQ
      have hm_desc : (Q.ancestor m).IsDescendantOf R :=
        descendant_ancestor_of_level_add_le (hF Q hQ).1 (hF Q hQ).2.2
      have hscale_m :
          ENNReal.ofReal (2 * (Q.ancestor m).sideLength) ≤ Metric.ediam μ.support := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans hR_scale_8
        obtain ⟨d_anc, hd_lev, _⟩ := DavidSemmesLattice.Cube.isDescendantOf_iff.mp hm_desc
        have hsm_le : (Q.ancestor m).sideLength ≤ R.sideLength := by
          change twoScale (Q.ancestor m).level ≤ twoScale R.level
          exact twoScale_anti (by omega)
        nlinarith [(Q.ancestor m).sideLength_pos]
      exact exists_cylinderPair hn hμ hN3 hm_ge hδ_pos hδ_le_one hε₀_pos hε₀_small
        hscale_m (hF Q hQ).2.1
    choose ε₁_fn h1 h2 _ hcfg using hex_cfg
    let cfg_fn : ∀ Q (hQ : Q ∈ F), CylinderPair n C μ D Q m N δ (ε₁_fn Q hQ) :=
      fun Q hQ ↦ Classical.choice (hcfg Q hQ)
    let clearance : D.Cube → ℝ := fun Q ↦
      if hQ : Q ∈ F then
        (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁_fn Q hQ *
          (Q.ancestor ((cfg_fn Q hQ).j + N)).sideLength
      else 1
    have hclear_pos : ∀ Q ∈ F, 0 < clearance Q := fun Q hQ ↦ by
      dsimp only [clearance]; simp only [hQ, ↓reduceDIte]
      have hε₁_pos : 0 < ε₁_fn Q hQ := lt_of_lt_of_le (by positivity) (h1 Q hQ)
      have hs_pos := (Q.ancestor ((cfg_fn Q hQ).j + N)).sideLength_pos
      positivity
    let m_inf := F.inf' hF_ne clearance
    have hm_inf_pos : 0 < m_inf := (Finset.lt_inf'_iff hF_ne).mpr hclear_pos
    refine ⟨ε₁_fn, cfg_fn, (1 / 4 : ℝ) * m_inf, by positivity, h1, fun {ε_tr} hε_tr hle Q hQ ↦ ?_⟩
    have hm_desc : (Q.ancestor m).IsDescendantOf R :=
      descendant_ancestor_of_level_add_le (hF Q hQ).1 (hF Q hQ).2.2
    have hε₁_pos : 0 < ε₁_fn Q hQ := lt_of_lt_of_le (by positivity) (h1 Q hQ)
    have hε₁_max : ε₁_fn Q hQ ≤ lemma1MaxEps n C N := (h2 Q hQ).trans hε₀_max
    have hε₁_m : 256 * (2 : ℝ) ^ m * ε₁_fn Q hQ ≤ δ := by
      calc 256 * (2 : ℝ) ^ m * ε₁_fn Q hQ
          ≤ 256 * (2 : ℝ) ^ m *
              (64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀) := by
            gcongr; exact h2 Q hQ
        _ = 16384 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ := by
            rw [two_mul, pow_add]; ring
        _ ≤ δ := hε₀_16384
    have hε_tr_small : 4 * ε_tr ≤
        (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁_fn Q hQ *
          (Q.ancestor ((cfg_fn Q hQ).j + N)).sideLength := by
      have hmin_le : m_inf ≤ clearance Q := Finset.inf'_le clearance hQ
      have hcl : clearance Q =
          (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁_fn Q hQ *
            (Q.ancestor ((cfg_fn Q hQ).j + N)).sideLength := by
        dsimp only [clearance]; simp only [hQ, ↓reduceDIte]
      linarith
    rw [cylinderRieszDiff_def]
    exact lemma1 hn hμ (cfg_fn Q hQ) hN_min hε₁_pos hε₁_max hε₁_m hR_scale_8 hm_desc
      hε_tr hε_tr_small
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF_ne]
    exact ⟨fun Q hQ ↦ False.elim (Finset.notMem_empty Q hQ),
      fun Q hQ ↦ False.elim (Finset.notMem_empty Q hQ), 1, zero_lt_one,
      fun Q hQ ↦ False.elim (Finset.notMem_empty Q hQ),
      fun _ _ Q hQ ↦ False.elim (Finset.notMem_empty Q hQ)⟩

/-- **Unconditional $L^2$ Square-Sum Oscillation Bound (`BAUP-BWGL.tex`, Lemma `lemaux`,
`\eqref{eqfuf7}`)**:
under the standing Section 2 parameters $(m, N, \delta, \varepsilon_0)$, there exists a uniform
constant $C_{\mathrm{L2}} \ge 0$ depending only on $(n, C, C_R, m, \varepsilon_0)$ such that
for every $n$-ADR measure $\mu$ with $L^2(\mu)$-bounded Riesz transform, every David–Semmes cube
$R$ with $8 \cdot 2^m \ell(R) \le \mathrm{diam}(\mathrm{supp}\,\mu)$, and every finite
subcollection $F$ of deep cubes in $\mathcal{D}(R) \cap \mathcal{B}_m^*(\delta)$
($\mathrm{level}(Q) \ge \mathrm{level}(R) + m$), there exist two-cylinder pairs $(P_t(Q), P_b(Q))$
and a truncation threshold $\varepsilon_{\mathrm{tr}}^{\max} > 0$ satisfying both the Lemma 1
lower bound and
$$\sum_{Q \in F} \|m_{P_t(Q)}(T_{\mu, \varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B_R}) -
  m_{P_b(Q)}(T_{\mu, \varepsilon_{\mathrm{tr}}}^n \mathbf{1}_{B_R})\|^2 \mu(Q) \le
  C_{\mathrm{L2}} \int \|T_{\mu, \varepsilon_{\mathrm{tr}}}^n
  \mathbf{1}_{B(x_R, 4\ell(R))}\|^2 \, d\mu$$
for all $0 < \varepsilon_{\mathrm{tr}} \le \varepsilon_{\mathrm{tr}}^{\max}$. -/
theorem lemmaAux_l2_oscillation {n : ℕ} {C C_R : ℝ} {m N : ℕ} {δ ε₀ : ℝ}
    (hn : 1 ≤ n) (hC : 0 < C) (hN3 : 3 ≤ N) (hN_min : lemma1MinN n C ≤ N)
    (hm_ge : (bauppPlaneCountBound n C + 1) * (N + 1) ≤ m)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_max : 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ ≤
      lemma1MaxEps n C N)
    (hε₀_16384 : 16384 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ) :
    ∃ C_L2 : ℝ, 0 ≤ C_L2 ∧
      ∀ {μ : Measure (Euc n)},
        IsADRegularMeasureWith n C μ →
        HasL2BoundedRieszTransformWith n C_R μ →
        ∀ (D : DavidSemmesLattice (n + 1) μ.support) (R : D.Cube) (F : Finset D.Cube),
        ENNReal.ofReal (8 * (2 : ℝ) ^ m * R.sideLength) ≤ Metric.ediam μ.support →
        (∀ Q ∈ F, Q.IsDescendantOf R ∧ Q ∈ dyadicFilteredBad n μ D m δ ε₀ ∧
          R.level + m ≤ Q.level) →
        ∃ (ε₁_fn : ∀ Q ∈ F, ℝ)
          (cfg_fn : ∀ Q (hQ : Q ∈ F), CylinderPair n C μ D Q m N δ (ε₁_fn Q hQ))
          (ε_tr_max : ℝ), 0 < ε_tr_max ∧
          ∀ {ε_tr : ℝ}, 0 < ε_tr → ε_tr ≤ ε_tr_max →
            (∀ Q (hQ : Q ∈ F), lemma1LowerConst n C ≤
              ‖cylinderRieszDiff μ (cfg_fn Q hQ).Φ (cfg_fn Q hQ).P_t
                (cfg_fn Q hQ).P_b R.center R.sideLength ε_tr‖) ∧
            (∑ Q ∈ F.attach,
              ENNReal.ofReal
                (‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t
                  (cfg_fn Q.1 Q.2).P_b R.center R.sideLength ε_tr‖ ^ 2) *
                μ Q.1.carrier) ≤
              ENNReal.ofReal C_L2 *
                ENNReal.ofReal (∫ x, ‖truncatedRieszTransform n μ ε_tr
                  ((Metric.ball R.center (4 * R.sideLength)).indicator 1) x‖ ^ 2 ∂μ) := by
  obtain ⟨C_L2, hC_L2_nn, hosc⟩ :=
    cylinder_l2_oscillation_of_pairs (C := C) (C_R := C_R) (m := m) (N := N) (δ := δ)
      hn hN3 hε₀_pos (lemma1LowerConst_pos n hC)
  refine ⟨C_L2, hC_L2_nn, fun {μ} hμ hRiesz D R F hR_scale hF ↦ ?_⟩
  obtain ⟨ε₁_fn, cfg_fn, ε_tr_max, hε_tr_max_pos, hε₁_lo, hlow⟩ :=
    deep_filteredBad_exists_pairs hn hμ hN3 hN_min hm_ge hδ_pos hδ_le_one hε₀_pos
      hε₀_max hε₀_16384 hR_scale F hF
  refine ⟨ε₁_fn, cfg_fn, ε_tr_max, hε_tr_max_pos, fun {ε_tr} hε_tr hle ↦
    ⟨hlow hε_tr hle, hosc hμ hRiesz D R ε_tr F hR_scale hε_tr
      (fun Q hQ ↦ (hF Q hQ).1) ε₁_fn cfg_fn hε₁_lo (hlow hε_tr hle)⟩⟩

/-- **Unconditional Deep-Cube Carleson Bound (`BAUP-BWGL.tex`, Lemma `lemaux`,
`\eqref{eqfuf10}`)**:
under the standing Section 2 parameters $(m, N, \delta, \varepsilon_0)$, there exists
$C_{\mathrm{aux}} \ge 0$ depending only on $(n, C, C_R, m, \varepsilon_0)$ such that for every
$n$-ADR measure $\mu$ with $L^2(\mu)$-bounded Riesz transform, David–Semmes lattice $\mathcal{D}$,
and cube $R$ with $8 \cdot 2^m \ell(R) \le \mathrm{diam}(\mathrm{supp}\,\mu)$,
$$\sum_{\substack{Q \in \mathcal{D}(R) \cap \mathcal{B}_m^*(\delta) \\
  \mathrm{level}(Q) \ge \mathrm{level}(R) + m}} \mu(Q) \le C_{\mathrm{aux}} \, \mu(R).$$ -/
theorem lemmaAux {n : ℕ} {C C_R : ℝ} {m N : ℕ} {δ ε₀ : ℝ}
    (hn : 1 ≤ n) (hC : 0 < C) (hN3 : 3 ≤ N) (hN_min : lemma1MinN n C ≤ N)
    (hm_ge : (bauppPlaneCountBound n C + 1) * (N + 1) ≤ m)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_max : 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ ≤
      lemma1MaxEps n C N)
    (hε₀_16384 : 16384 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ) :
    ∃ C_aux : ℝ, 0 ≤ C_aux ∧
      ∀ {μ : Measure (Euc n)},
        IsADRegularMeasureWith n C μ →
        HasL2BoundedRieszTransformWith n C_R μ →
        ∀ (D : DavidSemmesLattice (n + 1) μ.support) (R : D.Cube),
        ENNReal.ofReal (8 * (2 : ℝ) ^ m * R.sideLength) ≤ Metric.ediam μ.support →
        (∑' Q : {Q : D.Cube //
          Q.IsDescendantOf R ∧ Q ∈ dyadicFilteredBad n μ D m δ ε₀ ∧ R.level + m ≤ Q.level},
          μ Q.1.carrier) ≤ ENNReal.ofReal C_aux * μ R.carrier := by
  obtain ⟨C_L2, hC_L2_nn, hL2_osc⟩ :=
    lemmaAux_l2_oscillation (C := C) (C_R := C_R) (m := m) (N := N) (δ := δ) (ε₀ := ε₀)
      hn hC hN3 hN_min hm_ge hδ_pos hδ_le_one hε₀_pos hε₀_max hε₀_16384
  let τ := lemma1LowerConst n C
  have hτ_pos : 0 < τ := lemma1LowerConst_pos n hC
  let C' := max C 1; let CR' := max C_R 0; let A := (8 : ℝ) ^ (n + 1) * C'
  let c_cube_lo := C'⁻¹ * (1 / 1024 : ℝ) ^ n
  let C_aux := (C_L2 * (CR' ^ 2 * A * (4 : ℝ) ^ n * c_cube_lo⁻¹)) / τ ^ 2
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCR'_nn : 0 ≤ CR' := le_max_right _ _; have hA_pos : 0 < A := by positivity
  have hc_cube_lo_pos : 0 < c_cube_lo := by positivity
  have hC_aux_nn : 0 ≤ C_aux :=
    div_nonneg (mul_nonneg hC_L2_nn (by positivity)) (sq_nonneg _)
  refine ⟨C_aux, hC_aux_nn, ?_⟩
  intro μ hμ hRiesz D R hR_scale
  classical
  have hR_len : 0 < R.sideLength := R.sideLength_pos
  have hC'_eq : C' = C := max_eq_left (hμ.one_le_of_ediam_pos (hμ.ediam_support_pos hn))
  have hCR'_eq : CR' = C_R := max_eq_left hRiesz.nonneg_constant
  have hA_grow : HasUpperGrowth n A μ := by
    simpa only [A, hC'_eq] using hμ.hasUpperGrowth (hμ.ediam_support_pos hn)
  have hR_scale_2 : ENNReal.ofReal (2 * R.sideLength) ≤ Metric.ediam μ.support := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hR_scale
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two; nlinarith [R.sideLength_pos]
  obtain ⟨_, _, _, hR_fin⟩ := cube_measure_real_bounds hμ R hR_scale_2
  let B_R := Metric.ball R.center (4 * R.sideLength); let g_R : Euc n → ℝ := B_R.indicator 1
  have hBR_meas := hA_grow.2 R.center (4 * R.sideLength) (by positivity)
  have hg_R_memLp : MemLp g_R 2 μ :=
    memLp_indicator_one measurableSet_ball (hBR_meas.trans_lt ENNReal.ofReal_lt_top).ne
  refine ((CompleteLattice.summable (α := ℝ≥0∞)).tsum_le_of_sum_le fun F_sub ↦ ?_)
  let F : Finset D.Cube := F_sub.image Subtype.val
  have hF_prop : ∀ Q ∈ F,
      Q.IsDescendantOf R ∧ Q ∈ dyadicFilteredBad n μ D m δ ε₀ ∧ R.level + m ≤ Q.level := by
    intro Q hQ
    rcases Finset.mem_image.mp hQ with ⟨Q', _, rfl⟩
    exact Q'.2
  obtain ⟨ε₁_fn, cfg_fn, ε_tr, hε_tr_pos, hε_bounds⟩ :=
    hL2_osc hμ hRiesz D R F hR_scale hF_prop
  obtain ⟨hlow, htsum_osc⟩ := hε_bounds hε_tr_pos le_rfl
  have hf_L2_le : ∫ x, ‖truncatedRieszTransform n μ ε_tr g_R x‖ ^ 2 ∂μ ≤
      CR' ^ 2 * A * (4 : ℝ) ^ n * c_cube_lo⁻¹ * μ.real R.carrier := by
    have hRr_le : R.sideLength ^ n ≤ c_cube_lo⁻¹ * μ.real R.carrier := by
      dsimp only [c_cube_lo]; rw [hC'_eq]
      exact (cube_sideLength_pow_le_measure hμ R hR_scale_2).trans_eq
        (by rw [mul_inv, inv_inv, ← inv_pow, one_div, inv_inv])
    have hg_sq : ∫ x, g_R x ^ 2 ∂μ ≤ A * (4 * R.sideLength) ^ n := by
      rw [show (fun x ↦ g_R x ^ 2) = B_R.indicator (fun _ ↦ (1 : ℝ)) from by
          ext x; by_cases hx : x ∈ B_R <;> simp [g_R, hx],
        integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, ← ENNReal.toReal_ofReal (by positivity : 0 ≤ A * (4 * R.sideLength) ^ n)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBR_meas
    calc ∫ x, ‖truncatedRieszTransform n μ ε_tr g_R x‖ ^ 2 ∂μ
        ≤ C_R ^ 2 * ∫ x, g_R x ^ 2 ∂μ := hRiesz.integral_norm_sq_le hε_tr_pos hg_R_memLp
      _ ≤ CR' ^ 2 * (A * (4 * R.sideLength) ^ n) := by
          rw [hCR'_eq]; exact mul_le_mul_of_nonneg_left hg_sq (sq_nonneg C_R)
      _ = CR' ^ 2 * A * (4 : ℝ) ^ n * R.sideLength ^ n := by rw [mul_pow]; ring
      _ ≤ CR' ^ 2 * A * (4 : ℝ) ^ n * (c_cube_lo⁻¹ * μ.real R.carrier) := by gcongr
      _ = _ := by ring
  let ι : {Q : {Q : D.Cube //
        Q.IsDescendantOf R ∧ Q ∈ dyadicFilteredBad n μ D m δ ε₀ ∧ R.level + m ≤ Q.level} //
        Q ∈ F_sub} → {Q : D.Cube // Q ∈ F} :=
    fun Q ↦ ⟨Q.1.1, Finset.mem_image_of_mem _ Q.2⟩
  have hι_inj : Function.Injective ι := fun a b h ↦ by
    have hval : a.1.1 = b.1.1 := congrArg (fun (Q : {Q : D.Cube // Q ∈ F}) ↦ Q.1) h
    exact Subtype.ext (Subtype.ext hval)
  have hF_sub_le : ∑ Q ∈ F_sub, μ Q.1.carrier ≤ ∑ Q ∈ F.attach, μ Q.1.carrier := by
    calc ∑ Q ∈ F_sub, μ Q.1.carrier
        = ∑ Q ∈ F_sub.attach, μ (ι Q).1.carrier := by rw [← Finset.sum_attach]
      _ = ∑ Q ∈ F_sub.attach.image ι, μ Q.1.carrier :=
          (Finset.sum_image (f := fun Q : {Q : D.Cube // Q ∈ F} ↦ μ Q.1.carrier)
            (fun _ _ _ _ h ↦ hι_inj h)).symm
      _ ≤ ∑ Q ∈ F.attach, μ Q.1.carrier :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have htau_sum : ENNReal.ofReal (τ ^ 2) * ∑ Q ∈ F.attach, μ Q.1.carrier ≤
      ENNReal.ofReal C_L2 *
        ENNReal.ofReal (∫ x, ‖truncatedRieszTransform n μ ε_tr g_R x‖ ^ 2 ∂μ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun Q _ ↦ ?_).trans htsum_osc
    have hτ_sq : τ ^ 2 ≤
        ‖cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ (cfg_fn Q.1 Q.2).P_t
          (cfg_fn Q.1 Q.2).P_b R.center R.sideLength ε_tr‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (cylinderRieszDiff μ (cfg_fn Q.1 Q.2).Φ
        (cfg_fn Q.1 Q.2).P_t (cfg_fn Q.1 Q.2).P_b R.center R.sideLength ε_tr)])
        (hlow Q.1 Q.2)
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hτ_sq) _
  have htau_pos_enn : ENNReal.ofReal (τ ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hτ_pos)).ne'
  have htau_ne_top : ENNReal.ofReal (τ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine hF_sub_le.trans ?_
  rw [← ENNReal.mul_le_mul_iff_right htau_pos_enn htau_ne_top]
  refine htau_sum.trans ?_
  rw [← ENNReal.ofReal_toReal hR_fin, ← ENNReal.ofReal_mul hC_L2_nn,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg τ)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcancel : τ ^ 2 * (C_aux * μ.real R.carrier) =
      C_L2 * (CR' ^ 2 * A * (4 : ℝ) ^ n * c_cube_lo⁻¹ * μ.real R.carrier) := by
    dsimp only [C_aux]; field_simp [(sq_pos_of_pos hτ_pos).ne']
  dsimp only [Measure.real] at hcancel
  rw [hcancel]
  exact mul_le_mul_of_nonneg_left hf_L2_le hC_L2_nn

/-- **Unconditional `IsCarlesonFamilyOn` Estimate on Filtered Bad Cubes (`BAUP-BWGL.tex`,
`\eqref{eqfuf10}`)**:
combining `lemmaAux` (levels $\ge \mathrm{level}(R) + m$) with the trivial $m$-level packing bound
yields `IsCarlesonFamilyOn D μ (dyadicFilteredBad n μ D m δ ε₀) C_car (8 * 2 ^ m)` unconditionally
for every $n$-ADR measure $\mu$ with $L^2(\mu)$-bounded Riesz transform and David–Semmes lattice
`D`. -/
theorem lemmaAux_carleson {n : ℕ} {C C_R : ℝ} {m N : ℕ} {δ ε₀ : ℝ}
    (hn : 1 ≤ n) (hC : 0 < C) (hN3 : 3 ≤ N) (hN_min : lemma1MinN n C ≤ N)
    (hm_ge : (bauppPlaneCountBound n C + 1) * (N + 1) ≤ m)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_max : 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ ≤
      lemma1MaxEps n C N)
    (hε₀_16384 : 16384 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ) :
    ∃ C_car : ℝ, 0 ≤ C_car ∧
      ∀ {μ : Measure (Euc n)},
        IsADRegularMeasureWith n C μ →
        HasL2BoundedRieszTransformWith n C_R μ →
        ∀ (D : DavidSemmesLattice (n + 1) μ.support),
          IsCarlesonFamilyOn D μ (dyadicFilteredBad n μ D m δ ε₀) C_car (8 * (2 : ℝ) ^ m) := by
  obtain ⟨C_aux, hC_aux_nn, hbound⟩ :=
    lemmaAux (C := C) (C_R := C_R) (m := m) (N := N) (δ := δ) (ε₀ := ε₀)
      hn hC hN3 hN_min hm_ge hδ_pos hδ_le_one hε₀_pos hε₀_max hε₀_16384
  refine ⟨C_aux + (m : ℝ), by positivity, fun {μ} hμ hRiesz D ↦ ?_⟩
  classical
  rw [isCarlesonFamilyOn_iff]
  refine ⟨by positivity, fun R hR_scale ↦ ?_⟩
  refine ((CompleteLattice.summable (α := ℝ≥0∞)).tsum_le_of_sum_le fun F ↦ ?_).trans
    (by rw [ENNReal.ofReal_add hC_aux_nn (Nat.cast_nonneg m), add_mul])
  let F_top := F.filter (fun Q ↦ Q.1.level < R.level + m)
  let F_deep := F.filter (fun Q ↦ ¬ Q.1.level < R.level + m)
  have hF_split : ∑ Q ∈ F, μ Q.1.carrier =
      ∑ Q ∈ F_top, μ Q.1.carrier + ∑ Q ∈ F_deep, μ Q.1.carrier :=
    (Finset.sum_filter_add_sum_filter_not F (fun Q ↦ Q.1.level < R.level + m)
      (fun Q ↦ μ Q.1.carrier)).symm
  have htop_le : ∑ Q ∈ F_top, μ Q.1.carrier ≤ ENNReal.ofReal m * μ R.carrier := by
    let ι : {Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ dyadicFilteredBad n μ D m δ ε₀} //
          Q ∈ F_top} →
        {Q' : D.Cube // Q'.IsDescendantOf R ∧ Q'.level < R.level + m} :=
      fun Q ↦ ⟨Q.1.1, Q.1.2.1, (Finset.mem_filter.mp Q.2).2⟩
    have hι_inj : Function.Injective ι := fun a b h ↦ by
      have hval : a.1.1 = b.1.1 := congrArg
        (fun (Q' : {Q' : D.Cube // Q'.IsDescendantOf R ∧ Q'.level < R.level + m}) ↦ Q'.1) h
      exact Subtype.ext (Subtype.ext hval)
    calc ∑ Q ∈ F_top, μ Q.1.carrier
        = ∑ Q ∈ F_top.attach, μ (ι Q).1.carrier := by rw [← Finset.sum_attach]
      _ = ∑ Q ∈ F_top.attach.image ι, μ Q.1.carrier :=
          (Finset.sum_image (f := fun Q' : {Q' : D.Cube //
              Q'.IsDescendantOf R ∧ Q'.level < R.level + m} ↦ μ Q'.1.carrier)
            (fun _ _ _ _ h ↦ hι_inj h)).symm
      _ ≤ ∑' Q' : {Q' : D.Cube // Q'.IsDescendantOf R ∧ Q'.level < R.level + m},
            μ Q'.1.carrier :=
          sum_le_tsum _
      _ ≤ ENNReal.ofReal m * μ R.carrier := sum_measure_descendants_level_lt_le hμ R m
  have hdeep_le : ∑ Q ∈ F_deep, μ Q.1.carrier ≤ ENNReal.ofReal C_aux * μ R.carrier := by
    let ι : {Q : {Q : D.Cube // Q.IsDescendantOf R ∧ Q ∈ dyadicFilteredBad n μ D m δ ε₀} //
          Q ∈ F_deep} →
        {Q' : D.Cube //
          Q'.IsDescendantOf R ∧ Q' ∈ dyadicFilteredBad n μ D m δ ε₀ ∧ R.level + m ≤ Q'.level} :=
      fun Q ↦ ⟨Q.1.1, Q.1.2.1, Q.1.2.2, not_lt.mp (Finset.mem_filter.mp Q.2).2⟩
    have hι_inj : Function.Injective ι := fun a b h ↦ by
      have hval : a.1.1 = b.1.1 := congrArg (fun (Q' : {Q' : D.Cube //
          Q'.IsDescendantOf R ∧ Q' ∈ dyadicFilteredBad n μ D m δ ε₀ ∧
            R.level + m ≤ Q'.level}) ↦ Q'.1) h
      exact Subtype.ext (Subtype.ext hval)
    calc ∑ Q ∈ F_deep, μ Q.1.carrier
        = ∑ Q ∈ F_deep.attach, μ (ι Q).1.carrier := by rw [← Finset.sum_attach]
      _ = ∑ Q ∈ F_deep.attach.image ι, μ Q.1.carrier :=
          (Finset.sum_image (f := fun Q' : {Q' : D.Cube //
              Q'.IsDescendantOf R ∧ Q' ∈ dyadicFilteredBad n μ D m δ ε₀ ∧
                R.level + m ≤ Q'.level} ↦ μ Q'.1.carrier)
            (fun _ _ _ _ h ↦ hι_inj h)).symm
      _ ≤ ∑' Q' : {Q' : D.Cube //
            Q'.IsDescendantOf R ∧ Q' ∈ dyadicFilteredBad n μ D m δ ε₀ ∧ R.level + m ≤ Q'.level},
            μ Q'.1.carrier :=
          sum_le_tsum _
      _ ≤ ENNReal.ofReal C_aux * μ R.carrier := hbound hμ hRiesz D R hR_scale
  rw [hF_split, add_comm]
  exact add_le_add hdeep_le htop_le

end MainLemmaTwo

end Papers.arxiv_2509_26547
