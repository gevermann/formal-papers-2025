module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, "Spaces with the maximal
   projection constant revisited", arXiv:2505.24526 (v2), https://arxiv.org/abs/2505.24526v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_24526.SphereFrameMeasure

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Stability of Nearly Extremal Tight Frames (Theorem 4.2)

This module formalizes Theorem 4.2 from Section 4 of Tomasz Kobos,
*Spaces with the maximal projection constant revisited* (`arXiv:2505.24526v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2505_24526.exists_subseq_partition_of_tendsto_konigTomczakBound`: stability
  theorem for sequences of finite `1`-tight frames whose weighted coherence approaches
  `konigTomczakBound 𝕜 n`, extracting a maximal ETF `w`, a subsequence, and index partitions
  satisfying asymptotic equidistribution and directional concentration.

## Source correspondence

Corresponds to Theorem 4.2 (`\label{twrboundstab}`, lines 679–784) of
`MaxProjConstRevised.tex` (`arXiv:2505.24526v2`).

## Formalization notes

None in this module (see `Papers/arxiv_2505_24526/README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_24526

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal ENNReal

section FrameStabilityHelpers

private lemma exists_subseq_limit_measure_etf {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {N : ℕ → ℕ}
    {u : ∀ m, Fin (N m) → EuclideanSpace 𝕜 (Fin n)}
    (hu : ∀ m, HasTightFrameConstant 𝕜 1 (u m))
    {t : ∀ m, Fin (N m) → ℝ} (ht0 : ∀ m i, 0 ≤ t m i)
    (ht1 : ∀ m, ∑ i : Fin (N m), (t m i) ^ 2 = 1)
    (hlim : Tendsto (fun m ↦ ∑ i : Fin (N m), ∑ j : Fin (N m),
        t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖) atTop (𝓝 (konigTomczakBound 𝕜 n)))
    (hcond4_full : Tendsto (fun m ↦ ∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2)
        atTop (𝓝 0))
    [MeasurableSpace (EuclideanUnitSphere 𝕜 n)]
    [BorelSpace (EuclideanUnitSphere 𝕜 n)] :
    let S := Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1
    let d := Matrix.gerzonBound 𝕜 n
    ∃ (ν₀ : ProbabilityMeasure S) (φ : ℕ → ℕ)
      (w : Fin d → EuclideanSpace 𝕜 (Fin n)),
      StrictMono φ ∧
      Tendsto (fun m ↦ sphereFrameMeasure (by omega : 1 ≤ n) (hu (φ m))) atTop (𝓝 ν₀) ∧
      IsMaximalETF 𝕜 w ∧
      (∀ x ∈ (ν₀ : Measure S).support, ∃ j : Fin d, ∃ η : 𝕜, ‖η‖ = 1 ∧ x.1 = η • w j) ∧
      (∀ j : Fin d,
        (ν₀ : Measure S) {x : S | ∃ η : 𝕜, ‖η‖ = 1 ∧ x.1 = η • w j} =
          ENNReal.ofReal (1 / (d : ℝ))) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let E := EuclideanSpace 𝕜 (Fin n)
  let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  have _ : SecondCountableTopology E :=
    (Module.finBasis ℝ E).equivFunL.toHomeomorph.secondCountableTopology
  let νs : ℕ → ProbabilityMeasure S := fun m ↦ sphereFrameMeasure hn1 (hu m)
  obtain ⟨ν₀, φ, hφ_mono, hν_tend⟩ := CompactSpace.tendsto_subseq νs
  let uS : S → E := fun x ↦ √(n : ℝ) • x.1
  have huS_cont : Continuous uS := continuous_subtype_val.const_smul √(n : ℝ)
  have hν₀_tight : HasIntegralTightFrame 𝕜 ν₀ uS :=
    hasIntegralTightFrame_of_tendsto hν_tend fun m ↦
      hasIntegralTightFrame_sphereFrameMeasure hn1 (hu (φ m))
  have hprod_tend : Tendsto (fun m ↦ (νs (φ m)).prod (νs (φ m))) atTop (𝓝 (ν₀.prod ν₀)) :=
    (ProbabilityMeasure.continuous_prod (α := S) (β := S)).continuousAt.tendsto.comp
      (hν_tend.prodMk_nhds hν_tend)
  have hcoh_lim_nu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hprod_tend
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun p : S × S ↦ ‖⟪uS p.2, uS p.1⟫_𝕜‖,
        ((huS_cont.comp continuous_snd).inner (huS_cont.comp continuous_fst)).norm⟩)
  have hcoh_diff :
      Tendsto (fun m ↦
          (∫ p : S × S, ‖⟪uS p.2, uS p.1⟫_𝕜‖ ∂(((νs m).prod (νs m)).toMeasure)) -
            ∑ i : Fin (N m), ∑ j : Fin (N m), t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖)
        atTop (𝓝 0) := by
    have hpert := tendsto_sum_sub_mul_matrix_zero
      (N := N) (a := fun m i ↦ ‖u m i‖) (b := fun m i ↦ √(n : ℝ) * t m i)
      (C := √(n : ℝ)) (Real.sqrt_pos.mpr hn_pos)
      (fun _ _ ↦ norm_nonneg _) (fun m i ↦ mul_nonneg (Real.sqrt_nonneg _) (ht0 m i))
      (fun m ↦ by rw [(hu m).sum_norm_sq])
      (fun m ↦ by
        have hsq : ∑ i : Fin (N m), (√(n : ℝ) * t m i) ^ 2 = (n : ℝ) := by
          simp_rw [mul_pow, Real.sq_sqrt hn_pos.le, ← Finset.mul_sum, ht1 m, mul_one]
        rw [hsq])
      (by simpa [Function.comp_def] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hcond4_full)
      (g := fun m i j ↦ ‖⟪u m j, u m i⟫_𝕜‖)
      (fun m i j ↦ ⟨norm_nonneg _, by rw [norm_inner_symm]; exact norm_inner_le_norm _ _⟩)
    have hpert_sc : Tendsto (fun m ↦ (1 / (n : ℝ)) * ∑ i : Fin (N m), ∑ j : Fin (N m),
        (‖u m i‖ * ‖u m j‖ - (√(n : ℝ) * t m i) * (√(n : ℝ) * t m j)) * ‖⟪u m j, u m i⟫_𝕜‖)
        atTop (𝓝 0) := by simpa using hpert.const_mul (1 / (n : ℝ))
    refine hpert_sc.congr fun m ↦ ?_
    rw [prod_integral_sphereFrameMeasure_coherence hn1 (hu m)]
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hsub : (∑ i : Fin (N m), ∑ j : Fin (N m),
          (‖u m i‖ * ‖u m j‖ - (√(n : ℝ) * t m i) * (√(n : ℝ) * t m j)) *
            ‖⟪u m j, u m i⟫_𝕜‖) =
        (∑ i : Fin (N m), ∑ j : Fin (N m), ‖u m i‖ * ‖u m j‖ * ‖⟪u m j, u m i⟫_𝕜‖) -
          (n : ℝ) * ∑ i : Fin (N m), ∑ j : Fin (N m), t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      calc (√(n : ℝ) * t m i) * (√(n : ℝ) * t m j) * ‖⟪u m j, u m i⟫_𝕜‖
          = (√(n : ℝ) * √(n : ℝ)) * (t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖) := by ring
        _ = (n : ℝ) * (t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖) := by rw [hsq]
    rw [hsub, mul_sub]; congr 1; field_simp [hn_pos.ne']
  have hcoh_lim_kt :
      Tendsto (fun m ↦ ∫ p : S × S, ‖⟪uS p.2, uS p.1⟫_𝕜‖
          ∂(((νs (φ m)).prod (νs (φ m))).toMeasure))
        atTop (𝓝 (konigTomczakBound 𝕜 n)) := by
    have hadd := (hcoh_diff.comp hφ_mono.tendsto_atTop).add (hlim.comp hφ_mono.tendsto_atTop)
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hadd
  have hcoh_eq :
      (∫ p : S × S, ‖⟪uS p.2, uS p.1⟫_𝕜‖ ∂((ν₀.prod ν₀).toMeasure)) =
        konigTomczakBound 𝕜 n :=
    tendsto_nhds_unique hcoh_lim_nu hcoh_lim_kt
  obtain ⟨_, _, w, hw_etf, hsupp, hmeas_circle⟩ :=
    integral_frame_coherence_eq_konigTomczakBound_imp hn hν₀_tight huS_cont hcoh_eq
  have huS_norm (x : S) : ‖uS x‖ = √(n : ℝ) := by
    have hx_unit : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hx_unit, mul_one]
  have huS_unit (x : S) : (‖uS x‖⁻¹ : ℝ) • uS x = x.1 := by
    dsimp [uS]; rw [huS_norm x, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', one_smul]
  refine ⟨ν₀, φ, w, hφ_mono, hν_tend, hw_etf, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, η, hη, hvec⟩ := hsupp x hx
    exact ⟨j, η, hη, by rwa [huS_unit x] at hvec⟩
  · intro j
    have hset : {x : S | ∃ η : 𝕜, ‖η‖ = 1 ∧ x.1 = η • w j} =
        {x : S | uS x ≠ 0 ∧ ∃ η : 𝕜, ‖η‖ = 1 ∧ (‖uS x‖⁻¹ : ℝ) • uS x = η • w j} := by
      ext x
      have hne : uS x ≠ 0 := by
        rw [← norm_ne_zero_iff, huS_norm x]; exact (Real.sqrt_pos.mpr hn_pos).ne'
      simp [hne, huS_unit x]
    rw [hset]; exact hmeas_circle j

private lemma tendsto_sum_distSq_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn1 : 1 ≤ n)
    [MeasurableSpace (EuclideanUnitSphere 𝕜 n)]
    [BorelSpace (EuclideanUnitSphere 𝕜 n)]
    {N : ℕ → ℕ}
    {u : ∀ m, Fin (N m) → EuclideanSpace 𝕜 (Fin n)}
    (hu : ∀ m, HasTightFrameConstant 𝕜 1 (u m))
    {t : ∀ m, Fin (N m) → ℝ} (ht0 : ∀ m i, 0 ≤ t m i)
    (ht1 : ∀ m, ∑ i : Fin (N m), (t m i) ^ 2 = 1)
    (hcond4 : Tendsto (fun m ↦ ∑ i : Fin (N m), (‖u m i‖ - √(n : ℝ) * t m i) ^ 2) atTop (𝓝 0))
    {ν₀ : ProbabilityMeasure (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1)}
    (hν_tend : Tendsto (fun m ↦ sphereFrameMeasure hn1 (hu m)) atTop (𝓝 ν₀))
    {v : EuclideanSpace 𝕜 (Fin n)} (hv : ‖v‖ = 1) {θ : ℝ}
    (hV_diff_C_null : (ν₀ : Measure (Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1))
      ({x | θ ≤ ‖⟪x.1, v⟫_𝕜‖} \ {x | ∃ η : 𝕜, ‖η‖ = 1 ∧ x.1 = η • v}) = 0) :
    let A : ∀ m, Finset (Fin (N m)) := fun m ↦
      Finset.univ.filter fun i ↦ u m i ≠ 0 ∧ θ < ‖⟪(‖u m i‖⁻¹ : ℝ) • u m i, v⟫_𝕜‖
    Tendsto (fun m ↦ ∑ i ∈ A m, (t m i) ^ 2 *
      (⨅ α : {α : 𝕜 // ‖α‖ = 1}, ‖(‖u m i‖⁻¹ : ℝ) • u m i - α.1 • v‖) ^ 2) atTop (𝓝 0) := by
  classical
  intro A
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let S := Metric.sphere (0 : EuclideanSpace 𝕜 (Fin n)) 1
  let distSq : ∀ m, Fin (N m) → ℝ := fun m i ↦
    (⨅ α : {α : 𝕜 // ‖α‖ = 1}, ‖(‖u m i‖⁻¹ : ℝ) • u m i - α.1 • v‖) ^ 2
  have hdistSq_eq (m : ℕ) (i : Fin (N m)) (hi : i ∈ A m) :
      distSq m i = 2 - 2 * ‖⟪(‖u m i‖⁻¹ : ℝ) • u m i, v⟫_𝕜‖ :=
    ciInf_norm_sub_smul_unit_sq (norm_inv_norm_smul (Finset.mem_filter.mp hi).2.1) hv
  have hdistSq_bounds (m : ℕ) (i : Fin (N m)) (hi : i ∈ A m) :
      0 ≤ distSq m i ∧ distSq m i ≤ 2 := by
    rw [hdistSq_eq m i hi]
    have hcs : ‖⟪(‖u m i‖⁻¹ : ℝ) • u m i, v⟫_𝕜‖ ≤ 1 :=
      (norm_inner_le_norm _ _).trans_eq
        (by rw [norm_inv_norm_smul (Finset.mem_filter.mp hi).2.1, hv, one_mul])
    have hnn := norm_nonneg ⟪(‖u m i‖⁻¹ : ℝ) • u m i, v⟫_𝕜
    exact ⟨by linarith only [hcs], by linarith only [hnn]⟩
  have ha_lim : Tendsto (fun m ↦ ∑ i ∈ A m, (‖u m i‖ ^ 2 / (n : ℝ)) * distSq m i)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by positivity
    let Fδ : Set S := {x : S | θ ≤ ‖⟪x.1, v⟫_𝕜‖ ∧ δ ≤ 2 - 2 * ‖⟪x.1, v⟫_𝕜‖}
    have hFδ_closed : IsClosed Fδ :=
      (isClosed_le continuous_const ((continuous_subtype_val.inner continuous_const).norm)).inter
        (isClosed_le continuous_const (continuous_const.sub (continuous_const.mul
          ((continuous_subtype_val.inner continuous_const).norm))))
    have hFδ_null : (ν₀ : Measure S) Fδ = 0 := by
      refine measure_mono_null (s := Fδ)
        (t := {x : S | θ ≤ ‖⟪x.1, v⟫_𝕜‖} \ {x : S | ∃ η : 𝕜, ‖η‖ = 1 ∧ x.1 = η • v})
        (fun x ⟨hxV, hxδ⟩ ↦ ⟨hxV, fun hxC ↦ ?_⟩) hV_diff_C_null
      have hx_unit : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
      obtain ⟨η, hη, hxeq⟩ := hxC
      have h1 := (norm_inner_unit_eq_one_iff hx_unit hv).mpr ⟨η, hη, hxeq⟩
      linarith only [hxδ, h1, hδ]
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_toReal_measure_zero_of_isClosed hν_tend hFδ_closed hFδ_null) (ε / 4) (by positivity)
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hFδ_small : ((sphereFrameMeasure hn1 (hu m) : Measure S) Fδ).toReal < ε / 4 := by
      have := hM₀ m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
    let Bδ : Finset (Fin (N m)) := (A m).filter fun i ↦ δ ≤ distSq m i
    have hBδ_le : ∑ i ∈ Bδ, ‖u m i‖ ^ 2 / (n : ℝ) ≤
        ((sphereFrameMeasure hn1 (hu m) : Measure S) Fδ).toReal := by
      rw [sphereFrameMeasure_toReal_apply hn1 (hu m)
        (fun x ↦ θ ≤ ‖⟪x, v⟫_𝕜‖ ∧ δ ≤ 2 - 2 * ‖⟪x, v⟫_𝕜‖) hFδ_closed.measurableSet]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ by positivity)
      have hiA := (Finset.mem_filter.mp hi).1
      have hiδ := (Finset.mem_filter.mp hi).2
      rw [hdistSq_eq m i hiA] at hiδ
      have hmA := (Finset.mem_filter.mp hiA).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmA.1, le_of_lt hmA.2, hiδ⟩
    have hsplit : ∑ i ∈ A m, (‖u m i‖ ^ 2 / (n : ℝ)) * distSq m i =
        (∑ i ∈ (A m).filter (fun i ↦ ¬ δ ≤ distSq m i),
          (‖u m i‖ ^ 2 / (n : ℝ)) * distSq m i) +
        ∑ i ∈ Bδ, (‖u m i‖ ^ 2 / (n : ℝ)) * distSq m i :=
      (Finset.sum_filter_add_sum_filter_not (A m) (fun i ↦ δ ≤ distSq m i) _).symm.trans
        (add_comm _ _)
    have hpart1 : ∑ i ∈ (A m).filter (fun i ↦ ¬ δ ≤ distSq m i),
          (‖u m i‖ ^ 2 / (n : ℝ)) * distSq m i ≤ δ := by
      calc _ ≤ (∑ i ∈ (A m).filter (fun i ↦ ¬ δ ≤ distSq m i),
            ‖u m i‖ ^ 2 / (n : ℝ)) * δ := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (not_le.mp (Finset.mem_filter.mp hi).2).le (by positivity)
        _ ≤ (∑ i : Fin (N m), ‖u m i‖ ^ 2 / (n : ℝ)) * δ :=
            mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ ↦ by positivity) hδ.le
        _ = δ := by rw [← Finset.sum_div, (hu m).sum_norm_sq, div_self hn_pos.ne', one_mul]
    have hpart2 : ∑ i ∈ Bδ, (‖u m i‖ ^ 2 / (n : ℝ)) * distSq m i ≤
        2 * ((sphereFrameMeasure hn1 (hu m) : Measure S) Fδ).toReal := by
      calc _ ≤ 2 * ∑ i ∈ Bδ, ‖u m i‖ ^ 2 / (n : ℝ) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i hi ↦ (mul_le_mul_of_nonneg_left
              (hdistSq_bounds m i (Finset.mem_filter.mp hi).1).2 (by positivity)).trans_eq
              (mul_comm _ _)
        _ ≤ 2 * ((sphereFrameMeasure hn1 (hu m) : Measure S) Fδ).toReal := by linarith only [hBδ_le]
    have hsum_nn : 0 ≤ ∑ i ∈ A m, (‖u m i‖ ^ 2 / (n : ℝ)) * distSq m i :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (by positivity) (hdistSq_bounds m i hi).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
    dsimp only [δ] at hpart1
    linarith only [hsplit, hpart1, hpart2, hFδ_small]
  have hdiff := tendsto_sum_norm_sq_div_sub_sq_zero hn1 hu ht0 ht1 hcond4 A distSq
    (by norm_num : (0 : ℝ) ≤ 2)
    (fun m i hi ↦ by
      rw [abs_of_nonneg (hdistSq_bounds m i hi).1]; exact (hdistSq_bounds m i hi).2)
  have hsub := ha_lim.sub hdiff
  simp only [sub_zero] at hsub
  exact hsub.congr fun m ↦ by simp only [sub_mul, Finset.sum_sub_distrib, sub_sub_cancel, distSq]

/-- **Theorem 4.2** (`\label{twrboundstab}`, `MaxProjConstRevised.tex:679-784`): stability of
sequences of finite `1`-tight frames whose weighted coherence converges to
`konigTomczakBound 𝕜 n`. Extracts a maximal ETF `w`, a strictly increasing subsequence `φ`, and
index partitions `Finset.univ = A₀ m ⊔ ⨆ j, A m j` satisfying asymptotic concentration of weights
and normalized frame vectors around the ETF directions `w j`, together with `ℓ₂`-convergence of
`‖u (φ m) i‖` to `√n * t (φ m) i`. -/
theorem exists_subseq_partition_of_tendsto_konigTomczakBound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (hn : 2 ≤ n) {N : ℕ → ℕ}
    {u : ∀ m, Fin (N m) → EuclideanSpace 𝕜 (Fin n)}
    (hu : ∀ m, HasTightFrameConstant 𝕜 1 (u m))
    {t : ∀ m, Fin (N m) → ℝ} (ht0 : ∀ m i, 0 ≤ t m i)
    (ht1 : ∀ m, ∑ i : Fin (N m), (t m i) ^ 2 = 1)
    (hlim : Tendsto (fun m ↦ ∑ i : Fin (N m), ∑ j : Fin (N m),
        t m i * t m j * ‖⟪u m j, u m i⟫_𝕜‖) atTop (𝓝 (konigTomczakBound 𝕜 n))) :
    ∃ (w : Fin (Matrix.gerzonBound 𝕜 n) → EuclideanSpace 𝕜 (Fin n))
      (φ : ℕ → ℕ)
      (A₀ : ∀ m, Finset (Fin (N (φ m))))
      (A : ∀ m, Fin (Matrix.gerzonBound 𝕜 n) → Finset (Fin (N (φ m)))),
      IsMaximalETF 𝕜 w ∧
      StrictMono φ ∧
      (∀ m, (∀ j, Disjoint (A₀ m) (A m j)) ∧
        Pairwise (fun j₁ j₂ ↦ Disjoint (A m j₁) (A m j₂)) ∧
        A₀ m ∪ Finset.univ.biUnion (A m) = Finset.univ) ∧
      (Tendsto (fun m ↦ ∑ i ∈ A₀ m, (t (φ m) i) ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∑ i ∈ A₀ m, ‖u (φ m) i‖ ^ 2) atTop (𝓝 0) ∧
        ∀ m i, u (φ m) i = 0 → i ∈ A₀ m) ∧
      (∀ j : Fin (Matrix.gerzonBound 𝕜 n),
        Tendsto (fun m ↦ ∑ i ∈ A m j, (t (φ m) i) ^ 2 *
          (⨅ α : {α : 𝕜 // ‖α‖ = 1},
            ‖(‖u (φ m) i‖⁻¹ : ℝ) • u (φ m) i - α.1 • w j‖) ^ 2) atTop (𝓝 0)) ∧
      (∀ j : Fin (Matrix.gerzonBound 𝕜 n),
        Tendsto (fun m ↦ ∑ i ∈ A m j, (t (φ m) i) ^ 2) atTop
          (𝓝 (1 / (Matrix.gerzonBound 𝕜 n : ℝ)))) ∧
      Tendsto (fun m ↦ ∑ i : Fin (N (φ m)),
        (‖u (φ m) i‖ - √(n : ℝ) * t (φ m) i) ^ 2) atTop (𝓝 0) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcond4_full := tendsto_sum_norm_sub_sqrt_mul_sq_zero hn hu ht0 ht1 hlim
  let E := EuclideanSpace 𝕜 (Fin n)
  let S := Metric.sphere (0 : E) 1
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  obtain ⟨ν₀, φ, w, hφ_mono, hν_tend, hw_etf, hsupp, hC_meas⟩ :=
    exists_subseq_limit_measure_etf hn hu ht0 ht1 hlim hcond4_full
  let d := Matrix.gerzonBound 𝕜 n
  have hd_gt : 1 < d := Matrix.one_lt_gerzonBound 𝕜 (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := (7 + Matrix.welchMaxCoherence 𝕜 n) / 8
  have hθ_lt : θ < 1 := by
    dsimp [θ]; linarith [Matrix.welchMaxCoherence_lt_one 𝕜 (by omega)]
  let U : Fin d → Set S := fun j ↦ {x : S | θ < ‖⟪x.1, w j⟫_𝕜‖}
  let V : Fin d → Set S := fun j ↦ {x : S | θ ≤ ‖⟪x.1, w j⟫_𝕜‖}
  let C : Fin d → Set S := fun j ↦ {x : S | ∃ η : 𝕜, ‖η‖ = 1 ∧ x.1 = η • w j}
  have hU_open (j : Fin d) : IsOpen (U j) :=
    isOpen_lt continuous_const ((continuous_subtype_val.inner continuous_const).norm)
  have hV_closed (j : Fin d) : IsClosed (V j) :=
    isClosed_le continuous_const ((continuous_subtype_val.inner continuous_const).norm)
  have hV_disj : Pairwise fun j₁ j₂ : Fin d ↦ Disjoint (V j₁) (V j₂) :=
    disjoint_closed_etf_neighborhoods hn hw_etf
  have hC_sub_U (j : Fin d) : C j ⊆ U j := by
    rintro x ⟨η, hη, hx⟩
    have hx_unit : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    have h1 := (norm_inner_unit_eq_one_iff hx_unit (hw_etf.norm_eq_one j)).mpr ⟨η, hη, hx⟩
    change θ < ‖⟪x.1, w j⟫_𝕜‖; linarith only [h1, hθ_lt]
  have hV_diff_C_null (j : Fin d) : (ν₀ : Measure S) (V j \ C j) = 0 := by
    refine measure_mono_null (s := V j \ C j) (t := ((ν₀ : Measure S).support)ᶜ)
      (fun x ⟨hxV, hxC⟩ hxK ↦ ?_) Measure.measure_compl_support
    obtain ⟨k, η, hη, hvec⟩ := hsupp x hxK
    by_cases hkj : k = j
    · exact hxC (hkj ▸ ⟨η, hη, hvec⟩)
    · exact Set.disjoint_left.mp (hV_disj hkj)
        (show θ ≤ ‖⟪x.1, w k⟫_𝕜‖ from le_of_lt (hC_sub_U k ⟨η, hη, hvec⟩)) hxV
  have hU_meas (j : Fin d) : (ν₀ : Measure S) (U j) = ENNReal.ofReal (1 / (d : ℝ)) := by
    rw [← hC_meas j]
    refine le_antisymm ?_ (measure_mono (hC_sub_U j))
    calc (ν₀ : Measure S) (U j)
        ≤ (ν₀ : Measure S) (C j ∪ (V j \ C j)) :=
          measure_mono fun x hx ↦ by
            by_cases hC : x ∈ C j
            · exact Or.inl hC
            · exact Or.inr ⟨show θ ≤ ‖⟪x.1, w j⟫_𝕜‖ from le_of_lt hx, hC⟩
      _ ≤ (ν₀ : Measure S) (C j) + (ν₀ : Measure S) (V j \ C j) := measure_union_le _ _
      _ = (ν₀ : Measure S) (C j) := by rw [hV_diff_C_null j, add_zero]
  have hU_frontier_null (j : Fin d) : (ν₀ : Measure S) (frontier (U j)) = 0 := by
    refine measure_mono_null (s := frontier (U j)) (t := V j \ C j)
      (fun x ⟨hxcl, hxint⟩ ↦ ?_) (hV_diff_C_null j)
    rw [(hU_open j).interior_eq] at hxint
    exact ⟨closure_minimal (s := U j) (fun y hy ↦
        show θ ≤ ‖⟪y.1, w j⟫_𝕜‖ from le_of_lt hy) (hV_closed j) hxcl,
      fun hxC ↦ hxint (hC_sub_U j hxC)⟩
  let A : ∀ m, Fin d → Finset (Fin (N (φ m))) := fun m j ↦
    Finset.univ.filter fun i ↦
      u (φ m) i ≠ 0 ∧ θ < ‖⟪(‖u (φ m) i‖⁻¹ : ℝ) • u (φ m) i, w j⟫_𝕜‖
  let A₀ : ∀ m, Finset (Fin (N (φ m))) := fun m ↦ Finset.univ \ Finset.univ.biUnion (A m)
  have hA_disj (m : ℕ) : Pairwise fun j₁ j₂ : Fin d ↦ Disjoint (A m j₁) (A m j₂) := by
    intro j₁ j₂ hne; rw [Finset.disjoint_left]; intro i hi₁ hi₂
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact (Set.disjoint_left.mp (hV_disj hne))
      (show θ ≤ ‖⟪(unitSphereVec hi₁.1 : E), w j₁⟫_𝕜‖ by
        rw [coe_unitSphereVec]; exact le_of_lt hi₁.2)
      (show θ ≤ ‖⟪(unitSphereVec hi₁.1 : E), w j₂⟫_𝕜‖ by
        rw [coe_unitSphereVec]; exact le_of_lt hi₂.2)
  have hA₀_disj (m : ℕ) (j : Fin d) : Disjoint (A₀ m) (A m j) :=
    Finset.disjoint_left.mpr fun _ hi₀ hij ↦
      (Finset.mem_sdiff.mp hi₀).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hij⟩)
  have hA_union (m : ℕ) : A₀ m ∪ Finset.univ.biUnion (A m) = Finset.univ := by
    ext i; simp only [A₀, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hA_zero (m : ℕ) (i : Fin (N (φ m))) (hi : u (φ m) i = 0) : i ∈ A₀ m := by
    simp only [A₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, A,
      Finset.mem_filter, not_exists, not_and]
    intro _ hne _; exact hne hi
  have hcond4 := hcond4_full.comp hφ_mono.tendsto_atTop
  have hA_u_lim (j : Fin d) :
      Tendsto (fun m ↦ ∑ i ∈ A m j, ‖u (φ m) i‖ ^ 2 / (n : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    have htend_real := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν_tend (hU_frontier_null j))
    rw [hU_meas j, ENNReal.toReal_ofReal (by positivity)] at htend_real
    exact htend_real.congr fun m ↦ sphereFrameMeasure_toReal_apply hn1 (hu (φ m))
      (fun x ↦ θ < ‖⟪x, w j⟫_𝕜‖) (hU_open j).measurableSet
  have hcond3 (j : Fin d) :
      Tendsto (fun m ↦ ∑ i ∈ A m j, (t (φ m) i) ^ 2) atTop (𝓝 (1 / (d : ℝ))) := by
    have hdiff := tendsto_sum_norm_sq_div_sub_sq_zero hn1
      (fun m ↦ hu (φ m)) (fun m ↦ ht0 (φ m)) (fun m ↦ ht1 (φ m)) hcond4
      (fun m ↦ A m j) (fun _ _ ↦ 1) zero_le_one (fun _ _ _ ↦ by simp)
    have hsub := (hA_u_lim j).sub hdiff
    simp only [sub_zero] at hsub
    exact hsub.congr fun m ↦ by simp only [mul_one, Finset.sum_sub_distrib, sub_sub_cancel]
  have hsum_d_one : (∑ _j : Fin d, (1 / (d : ℝ))) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hd_pos.ne'
  have hA₀_disj_biUnion (m : ℕ) : Disjoint (A₀ m) (Finset.univ.biUnion (A m)) :=
    Finset.disjoint_left.mpr fun _ hi₀ hiU ↦ (Finset.mem_sdiff.mp hi₀).2 hiU
  have hA₀_t_lim : Tendsto (fun m ↦ ∑ i ∈ A₀ m, (t (φ m) i) ^ 2) atTop (𝓝 0) := by
    have hsum_j := hsum_d_one ▸ tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦ hcond3 j
    have hsub : Tendsto (fun m ↦ 1 - ∑ j : Fin d, ∑ i ∈ A m j, (t (φ m) i) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsum_j
    refine hsub.congr fun m ↦ ?_
    have htot : (∑ i ∈ A₀ m, (t (φ m) i) ^ 2) + ∑ j : Fin d, ∑ i ∈ A m j, (t (φ m) i) ^ 2 = 1 := by
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ hA_disj m hne),
        ← Finset.sum_union (hA₀_disj_biUnion m), hA_union m, ht1 (φ m)]
    linarith only [htot]
  have hA₀_u_lim : Tendsto (fun m ↦ ∑ i ∈ A₀ m, ‖u (φ m) i‖ ^ 2) atTop (𝓝 0) := by
    have hsum_j := hsum_d_one ▸
      tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ ↦ hA_u_lim j
    have hsub : Tendsto (fun m ↦ (n : ℝ) * (1 - ∑ j : Fin d, ∑ i ∈ A m j,
        ‖u (φ m) i‖ ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hsum_j).const_mul (n : ℝ)
    refine hsub.congr fun m ↦ ?_
    have htot : (∑ i ∈ A₀ m, ‖u (φ m) i‖ ^ 2 / (n : ℝ)) +
        ∑ j : Fin d, ∑ i ∈ A m j, ‖u (φ m) i‖ ^ 2 / (n : ℝ) = 1 := by
      rw [← Finset.sum_biUnion (fun j₁ _ j₂ _ hne ↦ hA_disj m hne),
        ← Finset.sum_union (hA₀_disj_biUnion m),
        hA_union m, ← Finset.sum_div, (hu (φ m)).sum_norm_sq, div_self hn_pos.ne']
    have hmul : (n : ℝ) * (∑ i ∈ A₀ m, ‖u (φ m) i‖ ^ 2 / (n : ℝ)) =
        ∑ i ∈ A₀ m, ‖u (φ m) i‖ ^ 2 := by rw [← Finset.sum_div, mul_div_cancel₀ _ hn_pos.ne']
    have h1 : 1 - ∑ j : Fin d, ∑ i ∈ A m j, ‖u (φ m) i‖ ^ 2 / (n : ℝ) =
        ∑ i ∈ A₀ m, ‖u (φ m) i‖ ^ 2 / (n : ℝ) := by linarith only [htot]
    rw [h1, hmul]
  have hcond2 (j : Fin d) := tendsto_sum_distSq_zero hn1 (fun m ↦ hu (φ m))
    (fun m ↦ ht0 (φ m)) (fun m ↦ ht1 (φ m)) hcond4 hν_tend (hw_etf.norm_eq_one j)
    (hV_diff_C_null j)
  exact ⟨w, φ, A₀, A, hw_etf, hφ_mono, fun m ↦ ⟨hA₀_disj m, hA_disj m, hA_union m⟩,
    ⟨hA₀_t_lim, hA₀_u_lim, hA_zero⟩, hcond2, hcond3, hcond4⟩

end FrameStabilityHelpers

end Papers.arxiv_2505_24526
