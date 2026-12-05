module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.GlobalErrorCore

/-!
# Filtered Quadratic Global Error Bound and Filtration Upgrade (`arXiv:2508.16485v1`)

This module proves the filtered third-order (`O(h^3)`) global `L_2` error bound
(`global_quadratic_filtered`) via conditional expectation and Young's inequality on the squared
coordinate-transformed error, together with the augmented natural-filtration construction
(`unfiltered_to_filtered_version`) reducing unfiltered `IndepFun` hypotheses to adapted filtered
Brownian motion, all under standard Lean axioms.

## Source correspondence

* `thm:global_error_bound` (lines 356–375) and Appendix D (`thm:global_error_bound_app`,
  lines 1992–2141) in `arXiv:2508.16485v1`.

## Formalization notes

* Same small-step condition `0 < h ≤ quicsortMaxStep γ u m M₁` documented in `GlobalErrorCore.lean`
  and `GlobalError.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

/-! ### Filtered Quadratic Global `L_2` Bound (Order 3) -/

section FilteredQuadraticBounds

/-- Filtered quadratic global `L_2` phase-space error bound used for order 3 (`O(h^3)`). -/
theorem global_quadratic_filtered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {ℱ : Filtration ℝ≥0 mΩ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u)
    (hgam : ((3 + Real.sqrt 3) / 2) * u * M₁ < γ ^ 2)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsFilteredStandardBrownianVec ℱ W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : Measurable[ℱ 0] X₀) (hx₀ : Measurable[ℱ 0] x₀) (hv₀ : Measurable[ℱ 0] v₀)
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀_mem : MemLp (fun ω ↦ X₀ ω - x₀ ω) 2 P) (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let Q := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω)) n
    let α := quicsortContractRate γ u m M₁ 0 h
    let Cs := localStrongCX3 γ u M₁ M₂ + localStrongCV3 γ u M₁ M₂ M₃
    let Cw := localWeakCX3 γ u M₁ M₂ + localWeakCV3 γ u M₁ M₂ M₃
    let κ := coordCondNum 0 γ
    let Cq := quicsortGrowthConst γ u M₁
    (MemLp (fun ω ↦ (Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω) 2 P ∧
      MemLp (fun ω ↦ (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω) 2 P) ∧
    lpNorm (fun ω ↦ phasePack d
        ((Q ω).1 - uldPos f γ u W x₀ v₀ (t n) ω,
          (Q ω).2 - uldVel f γ u W x₀ v₀ (t n) ω)) 2 P ≤
      κ * Real.exp (-((n : ℝ) * (α / 2) * h)) * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
        κ * (Cs / Real.sqrt α + (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
  intro t Q α Cs Cw κ Cq
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hW' := hW.toIsStandardBrownianVec
  have hh1 : h ≤ 1 := hh_le.trans (quicsortMaxStep_le_one γ u m M₁)
  have hβ_pos := globalErrBeta_pos_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam
  have hα_pos : 0 < α := by
    have hge := quicsortContractRate_ge_half_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam hh_le
    rw [← globalErrBeta_def] at hge
    exact lt_of_lt_of_le hβ_pos hge
  have hαh : α * h ≤ 1 / 2 :=
    quicsortContractRate_mul_le_half_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam hh0.le hh_le
  have hx₀_g : Measurable x₀ := hx₀.mono (ℱ.le 0) le_rfl
  have hv₀_g : Measurable v₀ := hv₀.mono (ℱ.le 0) le_rfl
  let tₙ : ℕ → ℝ≥0 := fun k ↦ ⟨(k : ℝ) * h, mul_nonneg (Nat.cast_nonneg k) hh0.le⟩
  let Qp := quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, v₀ ω))
  let xp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ uldPos f γ u W x₀ v₀ (t k) ω
  let vp : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ uldVel f γ u W x₀ v₀ (t k) ω
  have hQp_m : ∀ k, Measurable (Qp k) := fun k ↦
    (measurable_quicsortProcess_filtration ha2 hh0 hW hX₀ hv₀ k).mono (ℱ.le _) le_rfl
  have hxp_m : ∀ k, Measurable (xp k) := fun k ↦
    measurable_uldPos ha2 γ u hW.continuous_path (fun s ↦ hW'.measurable_eval s)
      hx₀_g hv₀_g (tₙ k).coe_nonneg
  have hvp_m : ∀ k, Measurable (vp k) := fun k ↦
    measurable_uldVel ha2 γ u hW.continuous_path (fun s ↦ hW'.measurable_eval s)
      hx₀_g hv₀_g (tₙ k).coe_nonneg
  have hloc_3 : ∀ k : ℕ,
      let err := fun ω ↦ phasePack d
        ((quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).1 - xp (k + 1) ω,
          (quicsortNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
            (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)).2 - vp (k + 1) ω)
      (MemLp err 2 P ∧ lpNorm err 2 P ≤ Cs * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ)) ∧
      (MemLp P[err | ℱ (tₙ k)] 2 P ∧
        lpNorm P[err | ℱ (tₙ k)] 2 P ≤ Cw * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) := fun k ↦ by
    have hsub_t : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
    have htn : (tₙ k : ℝ) = t k := NNReal.coe_mk _ _
    have hlt : (tₙ k : ℝ) < t (k + 1) := by
      change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
    have hsub_nn : t (k + 1) - (tₙ k : ℝ) = h := by rw [htn]; exact hsub_t
    have hhh1 : t (k + 1) - (tₙ k : ℝ) ≤ 1 := by rwa [hsub_nn]
    obtain ⟨hs, _, hc⟩ := local_error_phase_three ha1 ha2 ha3 ha4 hγ hu hW hx₀ hv₀ hz₀
      (tₙ k) hlt hhh1
    rw [htn, hsub_t] at hs hc
    exact ⟨hs, hc⟩
  have hmem_ind := quicsort_uld_memLp_ind ha1 ha2 hγ hu.le hh0 hh1 hW hX₀ hx₀ hv₀ hX₀_mem
    (fun k ↦ (hloc_3 k).1.1)
  let eTilde : ℕ → ℝ := fun k ↦
    lpNorm (fun ω ↦ coordTransform 0 γ (phasePack d ((Qp k ω).1 - xp k ω, (Qp k ω).2 - vp k ω)))
      2 P
  have hσmax : 0 ≤ coordSigmaMax 0 γ := coordSigmaMax_nonneg 0 γ
  have hmin_pos : 0 < coordSigmaMin 0 γ := coordSigmaMin_pos hγ.ne
  have hκ_nn : 0 ≤ κ := (coordCondNum_pos hγ.ne).le
  have hCq_nn : 0 ≤ Cq := (quicsortGrowthConst_pos hγ hu.le ha2.nonneg).le
  have hCs_nn : 0 ≤ Cs :=
    (add_pos (localStrongCX3_pos hγ hu ha2.nonneg ha3.nonneg)
      (localStrongCV3_pos hγ hu ha2.nonneg ha3.nonneg ha4.nonneg)).le
  have hCw_nn : 0 ≤ Cw :=
    (add_pos (localWeakCX3_pos hγ hu ha2.nonneg ha3.nonneg)
      (localWeakCV3_pos hγ hu ha2.nonneg ha3.nonneg ha4.nonneg)).le
  let B_strong : ℝ := coordSigmaMax 0 γ * Cs * (d : ℝ) ^ (1.5 : ℝ)
  let B_weak : ℝ := coordSigmaMax 0 γ * (Cw + κ * Cq * Cs) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4
  have heTilde_step : ∀ k, eTilde (k + 1) ^ 2 ≤ (1 - α * h) * eTilde k ^ 2 +
      (B_strong ^ 2 * h ^ 7 + B_weak ^ 2 / (α * h)) := by
    intro k
    have hsub_t : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
    have hlt : (tₙ k : ℝ) < t (k + 1) := by
      change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
    let Qhat : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun ω ↦
      quicsortNext f γ u h (xp k ω) (vp k ω)
        (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω)
    let yTilde : Ω → EuclideanSpace ℝ (Fin (d + d)) := fun ω ↦
      coordTransform 0 γ
        (phasePack d ((Qp (k + 1) ω).1 - (Qhat ω).1, (Qp (k + 1) ω).2 - (Qhat ω).2))
    let yHat : Ω → EuclideanSpace ℝ (Fin (d + d)) := fun ω ↦
      coordTransform 0 γ (phasePack d ((Qhat ω).1 - xp (k + 1) ω, (Qhat ω).2 - vp (k + 1) ω))
    let y₀ : Ω → EuclideanSpace ℝ (Fin (d + d)) := fun ω ↦
      coordTransform 0 γ (phasePack d ((Qp k ω).1 - xp k ω, (Qp k ω).2 - vp k ω))
    let Δy : Ω → EuclideanSpace ℝ (Fin (d + d)) := fun ω ↦ yTilde ω - y₀ ω
    have hy_eq : (fun ω ↦ coordTransform 0 γ
        (phasePack d ((Qp (k + 1) ω).1 - xp (k + 1) ω, (Qp (k + 1) ω).2 - vp (k + 1) ω))) =
        fun ω ↦ yTilde ω + yHat ω := funext fun ω ↦ by
      dsimp only [yTilde, yHat]; rw [← map_add, ← map_add]; congr 1; ext; simp
    have hQ1_m : AEStronglyMeasurable (fun ω ↦ (Qp k ω).1) P :=
      (measurable_fst.comp (hQp_m k)).aestronglyMeasurable
    have hQ2_m : AEStronglyMeasurable (fun ω ↦ (Qp k ω).2) P :=
      (measurable_snd.comp (hQp_m k)).aestronglyMeasurable
    have hbmW_m : AEStronglyMeasurable (bmW W (t k) (t (k + 1))) P :=
      (measurable_bmW hW' (tₙ k) hlt).aestronglyMeasurable
    have hbmH_m : AEStronglyMeasurable (bmH W (t k) (t (k + 1))) P :=
      (measurable_bmH hW' (tₙ k) hlt).aestronglyMeasurable
    have hbmK_m : AEStronglyMeasurable (bmK W (t k) (t (k + 1))) P :=
      (measurable_bmK hW' (tₙ k) hlt).aestronglyMeasurable
    have hstep := quicsort_step_coord_contract ha1 ha2 hγ hu.le hh0 hh1
      hQ1_m hQ2_m (hxp_m k).aestronglyMeasurable (hvp_m k).aestronglyMeasurable
      hbmW_m hbmH_m hbmK_m (hmem_ind k).1 (hmem_ind k).2
    have hQp_succ : ∀ ω, Qp (k + 1) ω = quicsortNext f γ u h (Qp k ω).1 (Qp k ω).2
        (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
        (bmK W (t k) (t (k + 1)) ω) := fun ω ↦ by
      simp [Qp, quicsortProcess_succ, hsub_t]
    have hyTilde_mem : MemLp yTilde 2 P := by
      have h1 := hstep.1
      have h2 := hstep.2.1
      dsimp only at h1 h2
      simp_rw [← hQp_succ] at h1 h2
      exact (lpNorm_coordTransform_bounds 0 γ (lpNorm_phasePack_le h1 h2).1).1
    have hyTilde_bd : lpNorm yTilde 2 P ^ 2 ≤ (1 - 2 * α * h) * eTilde k ^ 2 := by
      have h2 := hstep.2.2
      dsimp only at h2
      simp_rw [← hQp_succ] at h2
      have hsq := pow_le_pow_left₀ lpNorm_nonneg h2 2
      have hnonneg : 0 ≤ 1 - 2 * quicsortContractRate γ u m M₁ 0 h * h :=
        one_sub_two_mul_quicsortContractRate_mul_nonneg (m := m) hu.le ha2.nonneg le_rfl
          (by linarith : (0 : ℝ) < γ / 2) h
      rwa [mul_pow, Real.sq_sqrt hnonneg] at hsq
    have hyHat_b := lpNorm_coordTransform_bounds 0 γ (hloc_3 k).1.1
    have hyHat_lp : lpNorm yHat 2 P ≤ B_strong * h ^ (3.5 : ℝ) := by
      refine hyHat_b.2.2.trans ?_
      calc coordSigmaMax 0 γ * lpNorm _ 2 P
          ≤ coordSigmaMax 0 γ * (Cs * (d : ℝ) ^ (1.5 : ℝ) * h ^ (3.5 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hloc_3 k).1.2 hσmax
        _ = B_strong * h ^ (3.5 : ℝ) := by simp only [B_strong]; ring
    have hyHat_sq : lpNorm yHat 2 P ^ 2 ≤ B_strong ^ 2 * h ^ 7 := by
      have hsq := pow_le_pow_left₀ lpNorm_nonneg hyHat_lp 2
      have hpow : (h ^ (3.5 : ℝ)) ^ 2 = h ^ 7 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh0.le]
        norm_num
      rwa [mul_pow, hpow] at hsq
    have hk_mem : MemLp (fun ω ↦ phasePack d ((Qp k ω).1 - xp k ω, (Qp k ω).2 - vp k ω)) 2 P :=
      (lpNorm_phasePack_le (hmem_ind k).1 (hmem_ind k).2).1
    have hy₀_mem : MemLp y₀ 2 P := (lpNorm_coordTransform_bounds 0 γ hk_mem).1
    have hΔy_mem : MemLp Δy 2 P := hyTilde_mem.sub hy₀_mem
    have hy₀_m : Measurable[ℱ (tₙ k)] y₀ := by
      have hq : Measurable[ℱ (tₙ k)] (Qp k) :=
        measurable_quicsortProcess_filtration ha2 hh0 hW hX₀ hv₀ k
      have htn : (tₙ k : ℝ) = t k := NNReal.coe_mk _ _
      have hflow := measurable_uldFlow_filtration ℱ ha2 γ u hW.continuous_path hW.adapted
        hx₀ hv₀ (tₙ k)
      rw [htn] at hflow
      have hxp_eq : xp k = phaseFst d ∘ uldFlow f γ u W x₀ v₀ (t k) :=
        funext fun ω ↦ uldPos_def f γ u W x₀ v₀ (t k) ω
      have hvp_eq : vp k = phaseSnd d ∘ uldFlow f γ u W x₀ v₀ (t k) :=
        funext fun ω ↦ uldVel_def f γ u W x₀ v₀ (t k) ω
      have hxp_f : Measurable[ℱ (tₙ k)] (xp k) := by
        rw [hxp_eq]; exact (phaseFst d).continuous.measurable.comp hflow
      have hvp_f : Measurable[ℱ (tₙ k)] (vp k) := by
        rw [hvp_eq]; exact (phaseSnd d).continuous.measurable.comp hflow
      exact (coordTransform 0 γ).continuous.measurable.comp
        ((phasePack d).continuous.measurable.comp
          (((measurable_fst.comp hq).sub hxp_f).prodMk ((measurable_snd.comp hq).sub hvp_f)))
    have hce_yHat : P[yHat | ℱ (tₙ k)] =ᵐ[P] fun ω ↦ coordTransform 0 γ
        (P[fun ω ↦ phasePack d ((Qhat ω).1 - xp (k + 1) ω, (Qhat ω).2 - vp (k + 1) ω) |
          ℱ (tₙ k)] ω) :=
      condExp_comp_clm (ℱ (tₙ k)) (ℱ.le _) (coordTransform 0 γ)
        ((hloc_3 k).1.1.integrable one_le_two)
    have hce_yHat_lp : lpNorm P[yHat | ℱ (tₙ k)] 2 P ≤
        coordSigmaMax 0 γ * Cw * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4 := by
      have hcb := (lpNorm_coordTransform_bounds 0 γ (hloc_3 k).2.1).2.2
      rw [show lpNorm P[yHat | ℱ (tₙ k)] 2 P = lpNorm (fun ω ↦ coordTransform 0 γ
          (P[fun ω ↦ phasePack d ((Qhat ω).1 - xp (k + 1) ω, (Qhat ω).2 - vp (k + 1) ω) |
            ℱ (tₙ k)] ω)) 2 P by simp only [lpNorm, eLpNorm_congr_ae hce_yHat]]
      calc lpNorm _ 2 P
          ≤ coordSigmaMax 0 γ * lpNorm _ 2 P := hcb
        _ ≤ coordSigmaMax 0 γ * (Cw * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) :=
            mul_le_mul_of_nonneg_left (hloc_3 k).2.2 hσmax
        _ = _ := by ring
    have hinner1 : ∫ ω, ⟪y₀ ω, yHat ω⟫ ∂P ≤
        eTilde k * (coordSigmaMax 0 γ * Cw * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) :=
      (integral_inner_le_lpNorm_condExp (ℱ (tₙ k)) (ℱ.le _) hy₀_m hy₀_mem hyHat_b.1).trans
        (mul_le_mul_of_nonneg_left hce_yHat_lp lpNorm_nonneg)
    have hΔy_lp : lpNorm Δy 2 P ≤ κ * Cq * h * eTilde k := by
      let δ := fun ω ↦ phasePack d
        (((Qp (k + 1) ω).1 - (Qp k ω).1) - ((Qhat ω).1 - xp k ω),
          ((Qp (k + 1) ω).2 - (Qp k ω).2) - ((Qhat ω).2 - vp k ω))
      have hΔ_eq : Δy = fun ω ↦ coordTransform 0 γ (δ ω) := funext fun ω ↦ by
        dsimp only [Δy, yTilde, y₀, δ]
        rw [← map_sub, ← map_sub, Prod.mk_sub_mk]
        exact congrArg (fun p ↦ coordTransform 0 γ (phasePack d p))
          (Prod.ext (by dsimp only; abel) (by dsimp only; abel))
      have hδ_mem : MemLp δ 2 P := by
        have h1 : MemLp (fun ω ↦ ((Qp (k + 1) ω).1 - (Qp k ω).1) - ((Qhat ω).1 - xp k ω)) 2 P := by
          have heq : (fun ω ↦ ((Qp (k + 1) ω).1 - (Qp k ω).1) - ((Qhat ω).1 - xp k ω)) =
              fun ω ↦ ((Qp (k + 1) ω).1 - (Qhat ω).1) - ((Qp k ω).1 - xp k ω) :=
            funext fun ω ↦ by abel
          rw [heq]
          have hs1 := hstep.1
          dsimp only at hs1
          simp_rw [← hQp_succ] at hs1
          exact hs1.sub (hmem_ind k).1
        have h2 : MemLp (fun ω ↦ ((Qp (k + 1) ω).2 - (Qp k ω).2) - ((Qhat ω).2 - vp k ω)) 2 P := by
          have heq : (fun ω ↦ ((Qp (k + 1) ω).2 - (Qp k ω).2) - ((Qhat ω).2 - vp k ω)) =
              fun ω ↦ ((Qp (k + 1) ω).2 - (Qhat ω).2) - ((Qp k ω).2 - vp k ω) :=
            funext fun ω ↦ by abel
          rw [heq]
          have hs2 := hstep.2.1
          dsimp only at hs2
          simp_rw [← hQp_succ] at hs2
          exact hs2.sub (hmem_ind k).2
        exact (lpNorm_phasePack_le h1 h2).1
      have hδ_euclid := lpNorm_quicsortNext_sub_euclid_le ha2 hγ hu.le hh0 hh1
        hQ1_m hQ2_m (hxp_m k).aestronglyMeasurable (hvp_m k).aestronglyMeasurable
        hbmW_m hbmH_m hbmK_m (hmem_ind k).1 (hmem_ind k).2
      have hδ_eq_sq : lpNorm δ 2 P = Real.sqrt
          (lpNorm (fun ω ↦ (quicsortXNext f γ u h (Qp k ω).1 (Qp k ω).2
              (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
              (bmK W (t k) (t (k + 1)) ω) - (Qp k ω).1) -
            (quicsortXNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω) - xp k ω)) 2 P ^ 2 +
          lpNorm (fun ω ↦ (quicsortVNext f γ u h (Qp k ω).1 (Qp k ω).2
              (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
              (bmK W (t k) (t (k + 1)) ω) - (Qp k ω).2) -
            (quicsortVNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω) - vp k ω)) 2 P ^ 2) := by
        have hm1 : MemLp (fun ω ↦ ((Qp (k + 1) ω).1 - (Qp k ω).1) - ((Qhat ω).1 - xp k ω)) 2 P :=
          (memLp_phaseFst_snd_of_phasePack hδ_mem).1
        have hm2 : MemLp (fun ω ↦ ((Qp (k + 1) ω).2 - (Qp k ω).2) - ((Qhat ω).2 - vp k ω)) 2 P :=
          (memLp_phaseFst_snd_of_phasePack hδ_mem).2
        have hq1 : (fun ω ↦ (quicsortXNext f γ u h (Qp k ω).1 (Qp k ω).2
              (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
              (bmK W (t k) (t (k + 1)) ω) - (Qp k ω).1) -
            (quicsortXNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω) - xp k ω)) =
            fun ω ↦ ((Qp (k + 1) ω).1 - (Qp k ω).1) - ((Qhat ω).1 - xp k ω) :=
          funext fun ω ↦ by simp only [hQp_succ, Qhat, quicsortNext_fst]
        have hq2 : (fun ω ↦ (quicsortVNext f γ u h (Qp k ω).1 (Qp k ω).2
              (bmW W (t k) (t (k + 1)) ω) (bmH W (t k) (t (k + 1)) ω)
              (bmK W (t k) (t (k + 1)) ω) - (Qp k ω).2) -
            (quicsortVNext f γ u h (xp k ω) (vp k ω) (bmW W (t k) (t (k + 1)) ω)
              (bmH W (t k) (t (k + 1)) ω) (bmK W (t k) (t (k + 1)) ω) - vp k ω)) =
            fun ω ↦ ((Qp (k + 1) ω).2 - (Qp k ω).2) - ((Qhat ω).2 - vp k ω) :=
          funext fun ω ↦ by simp only [hQp_succ, Qhat, quicsortNext_snd]
        rw [← Real.sqrt_sq lpNorm_nonneg, lpNorm_phasePack_sq hm1 hm2, hq1, hq2]
      have hk_low : lpNorm (fun ω ↦ phasePack d ((Qp k ω).1 - xp k ω, (Qp k ω).2 - vp k ω)) 2 P ≤
          eTilde k / coordSigmaMin 0 γ :=
        (le_div_iff₀' hmin_pos).mpr (lpNorm_coordTransform_bounds 0 γ hk_mem).2.1
      have hk_sq_eq : Real.sqrt (lpNorm (fun ω ↦ (Qp k ω).1 - xp k ω) 2 P ^ 2 +
            lpNorm (fun ω ↦ (Qp k ω).2 - vp k ω) 2 P ^ 2) =
          lpNorm (fun ω ↦ phasePack d ((Qp k ω).1 - xp k ω, (Qp k ω).2 - vp k ω)) 2 P := by
        rw [← lpNorm_phasePack_sq (hmem_ind k).1 (hmem_ind k).2, Real.sqrt_sq lpNorm_nonneg]
      rw [hΔ_eq]
      calc lpNorm (fun ω ↦ coordTransform 0 γ (δ ω)) 2 P
          ≤ coordSigmaMax 0 γ * lpNorm δ 2 P := (lpNorm_coordTransform_bounds 0 γ hδ_mem).2.2
        _ ≤ coordSigmaMax 0 γ * (Cq * (eTilde k / coordSigmaMin 0 γ) * h) := by
            gcongr
            rw [hδ_eq_sq]
            refine hδ_euclid.trans ?_
            rw [hk_sq_eq]
            gcongr
        _ = κ * Cq * h * eTilde k := by dsimp only [κ]; rw [coordCondNum_def]; ring
    have hinner2 : ∫ ω, ⟪Δy ω, yHat ω⟫ ∂P ≤
        eTilde k * (coordSigmaMax 0 γ * (κ * Cq * Cs) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) := by
      have hh45 : h ^ (4.5 : ℝ) ≤ h ^ 4 := by
        rw [← Real.rpow_natCast h 4]
        exact Real.rpow_le_rpow_of_exponent_ge hh0 hh1 (by norm_num)
      have hh1_35 : h * h ^ (3.5 : ℝ) = h ^ (4.5 : ℝ) := by
        calc h * h ^ (3.5 : ℝ) = h ^ (1 : ℝ) * h ^ (3.5 : ℝ) := by rw [Real.rpow_one]
          _ = h ^ (1 + 3.5 : ℝ) := (Real.rpow_add hh0 _ _).symm
          _ = h ^ (4.5 : ℝ) := by norm_num
      calc ∫ ω, ⟪Δy ω, yHat ω⟫ ∂P
          ≤ lpNorm Δy 2 P * lpNorm yHat 2 P := integral_inner_le_lpNorm_two hΔy_mem hyHat_b.1
        _ ≤ (κ * Cq * h * eTilde k) * (B_strong * h ^ (3.5 : ℝ)) :=
            mul_le_mul hΔy_lp hyHat_lp lpNorm_nonneg
              (mul_nonneg (mul_nonneg (mul_nonneg hκ_nn hCq_nn) hh0.le) lpNorm_nonneg)
        _ = eTilde k * (coordSigmaMax 0 γ * (κ * Cq * Cs) * (d : ℝ) ^ (1.5 : ℝ) *
              (h * h ^ (3.5 : ℝ))) := by simp only [B_strong]; ring
        _ = eTilde k * (coordSigmaMax 0 γ * (κ * Cq * Cs) * (d : ℝ) ^ (1.5 : ℝ) *
              h ^ (4.5 : ℝ)) := by rw [hh1_35]
        _ ≤ eTilde k * (coordSigmaMax 0 γ * (κ * Cq * Cs) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh45 ?_) lpNorm_nonneg
            exact mul_nonneg (mul_nonneg hσmax (mul_nonneg (mul_nonneg hκ_nn hCq_nn) hCs_nn))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hinner_split : ∫ ω, ⟪yTilde ω, yHat ω⟫ ∂P =
        ∫ ω, ⟪y₀ ω, yHat ω⟫ ∂P + ∫ ω, ⟪Δy ω, yHat ω⟫ ∂P := by
      have hid : (fun ω ↦ ⟪yTilde ω, yHat ω⟫) = fun ω ↦ ⟪y₀ ω, yHat ω⟫ + ⟪Δy ω, yHat ω⟫ :=
        funext fun ω ↦ by
          dsimp only [Δy]
          rw [← inner_add_left, add_sub_cancel]
      have i1 : Integrable (fun ω ↦ ⟪y₀ ω, yHat ω⟫) P :=
        (hy₀_mem.norm.integrable_mul hyHat_b.1.norm).mono'
          (hy₀_mem.aestronglyMeasurable.inner hyHat_b.1.aestronglyMeasurable)
          (.of_forall fun ω ↦ abs_real_inner_le_norm _ _)
      have i2 : Integrable (fun ω ↦ ⟪Δy ω, yHat ω⟫) P :=
        (hΔy_mem.norm.integrable_mul hyHat_b.1.norm).mono'
          (hΔy_mem.aestronglyMeasurable.inner hyHat_b.1.aestronglyMeasurable)
          (.of_forall fun ω ↦ abs_real_inner_le_norm _ _)
      rw [hid, integral_add i1 i2]
    have hcross : 2 * ∫ ω, ⟪yTilde ω, yHat ω⟫ ∂P ≤ 2 * (eTilde k * B_weak) := by
      have hb_eq : eTilde k * (coordSigmaMax 0 γ * Cw * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) +
            eTilde k * (coordSigmaMax 0 γ * (κ * Cq * Cs) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 4) =
          eTilde k * B_weak := by
        simp only [B_weak]; ring
      linarith
    have hyoung : 2 * (eTilde k * B_weak) ≤ (α * h) * eTilde k ^ 2 + B_weak ^ 2 / (α * h) := by
      have hαh_pos : 0 < α * h := mul_pos hα_pos hh0
      have hsq : 0 ≤ (Real.sqrt (α * h) * eTilde k - B_weak / Real.sqrt (α * h)) ^ 2 :=
        sq_nonneg _
      have hrt : Real.sqrt (α * h) ≠ 0 := (Real.sqrt_pos.mpr hαh_pos).ne'
      have hmul_eq :
          Real.sqrt (α * h) * eTilde k * (B_weak / Real.sqrt (α * h)) = eTilde k * B_weak := by
        field_simp
      have hsq_eq : (Real.sqrt (α * h) * eTilde k - B_weak / Real.sqrt (α * h)) ^ 2 =
          (α * h) * eTilde k ^ 2 + B_weak ^ 2 / (α * h) - 2 * (eTilde k * B_weak) := by
        calc _ = Real.sqrt (α * h) ^ 2 * eTilde k ^ 2 + B_weak ^ 2 / Real.sqrt (α * h) ^ 2 -
              2 * (Real.sqrt (α * h) * eTilde k * (B_weak / Real.sqrt (α * h))) := by ring
          _ = (α * h) * eTilde k ^ 2 + B_weak ^ 2 / (α * h) - 2 * (eTilde k * B_weak) := by
              rw [Real.sq_sqrt hαh_pos.le, hmul_eq]
      linarith
    have hnorm_sq : eTilde (k + 1) ^ 2 =
        lpNorm yTilde 2 P ^ 2 + 2 * ∫ ω, ⟪yTilde ω, yHat ω⟫ ∂P + lpNorm yHat 2 P ^ 2 := by
      have hy_mem : MemLp (fun ω ↦ yTilde ω + yHat ω) 2 P := hyTilde_mem.add hyHat_b.1
      change lpNorm (fun ω ↦ coordTransform 0 γ
          (phasePack d ((Qp (k + 1) ω).1 - xp (k + 1) ω, (Qp (k + 1) ω).2 - vp (k + 1) ω)))
        2 P ^ 2 = _
      rw [hy_eq, lpNorm_two_sq_eq_integral hy_mem.aestronglyMeasurable,
        lpNorm_two_sq_eq_integral hyTilde_mem.aestronglyMeasurable,
        lpNorm_two_sq_eq_integral hyHat_b.1.aestronglyMeasurable]
      have h1 : Integrable (fun ω ↦ ‖yTilde ω‖ ^ 2) P :=
        hyTilde_mem.integrable_norm_pow (by norm_num)
      have h2 : Integrable (fun ω ↦ 2 * ⟪yTilde ω, yHat ω⟫) P :=
        ((hyTilde_mem.norm.integrable_mul hyHat_b.1.norm).mono'
          (hyTilde_mem.aestronglyMeasurable.inner hyHat_b.1.aestronglyMeasurable)
          (.of_forall fun ω ↦ abs_real_inner_le_norm _ _)).const_mul 2
      have h12 : Integrable (fun ω ↦ ‖yTilde ω‖ ^ 2 + 2 * ⟪yTilde ω, yHat ω⟫) P := h1.add h2
      have h3 : Integrable (fun ω ↦ ‖yHat ω‖ ^ 2) P := hyHat_b.1.integrable_norm_pow (by norm_num)
      simp_rw [norm_add_sq_real]
      rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul]
    linarith
  have hrec := global_recurrence_quadratic (e := eTilde) hα_pos hh0 hαh
    (add_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hh0.le 7))
      (div_nonneg (sq_nonneg _) (mul_pos hα_pos hh0).le)) heTilde_step n
  have h0_mem : MemLp (fun ω ↦ phasePack d ((Qp 0 ω).1 - xp 0 ω, (Qp 0 ω).2 - vp 0 ω)) 2 P :=
    (lpNorm_phasePack_le (hmem_ind 0).1 (hmem_ind 0).2).1
  have heTilde_0 : eTilde 0 ≤ coordSigmaMax 0 γ * lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P := by
    have h0_lp := (lpNorm_coordTransform_bounds 0 γ h0_mem).2.2
    have h0_eq : (fun ω ↦ phasePack d ((Qp 0 ω).1 - xp 0 ω, (Qp 0 ω).2 - vp 0 ω)) =
        fun ω ↦ phasePack d (X₀ ω - x₀ ω, 0) := funext fun ω ↦ by simp [Qp, xp, vp, t]
    rw [h0_eq, lpNorm_phasePack_zero_right hX₀_mem] at h0_lp
    exact h0_lp
  have hrec_rt : eTilde n ≤ Real.exp (-((n : ℝ) * (α / 2) * h)) * eTilde 0 +
      ((coordSigmaMax 0 γ * Cs / Real.sqrt α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 +
        (coordSigmaMax 0 γ * (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) := by
    have hA_eq : B_strong ^ 2 * h ^ 7 / (α * h) =
        ((coordSigmaMax 0 γ * Cs / Real.sqrt α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) ^ 2 := by
      simp only [B_strong]
      field_simp [hα_pos.ne', hh0.ne', (Real.sqrt_pos.mpr hα_pos).ne']
      rw [Real.sq_sqrt hα_pos.le]
    have hB_eq : B_weak ^ 2 / (α * h) / (α * h) =
        ((coordSigmaMax 0 γ * (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) ^ 2 := by
      simp only [B_weak]
      field_simp [hα_pos.ne', hh0.ne']
    have hdiv_eq : (B_strong ^ 2 * h ^ 7 + B_weak ^ 2 / (α * h)) / (α * h) =
        ((coordSigmaMax 0 γ * Cs / Real.sqrt α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) ^ 2 +
        ((coordSigmaMax 0 γ * (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) ^ 2 := by
      rw [add_div, hA_eq, hB_eq]
    rw [hdiv_eq, ← add_assoc] at hrec
    have hA_nn : 0 ≤ (coordSigmaMax 0 γ * Cs / Real.sqrt α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hσmax hCs_nn) (Real.sqrt_nonneg _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hh0.le 3)
    have hB_nn :
        0 ≤ (coordSigmaMax 0 γ * (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hσmax (add_nonneg hCw_nn
        (mul_nonneg (mul_nonneg hκ_nn hCq_nn) hCs_nn))) hα_pos.le)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hh0.le 3)
    have hrt := (Real.sqrt_le_sqrt hrec).trans
      (sqrt_add3_le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _) (sq_nonneg _))
    rw [Real.sqrt_sq lpNorm_nonneg, Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_sq lpNorm_nonneg,
      Real.sqrt_sq hA_nn, Real.sqrt_sq hB_nn] at hrt
    have hexp_rt : Real.sqrt (Real.exp (-((n : ℝ) * α * h))) =
        Real.exp (-((n : ℝ) * (α / 2) * h)) := by
      rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
    rw [hexp_rt] at hrt
    linarith
  have hn_mem : MemLp (fun ω ↦ phasePack d ((Qp n ω).1 - xp n ω, (Qp n ω).2 - vp n ω)) 2 P :=
    (lpNorm_phasePack_le (hmem_ind n).1 (hmem_ind n).2).1
  have hen_low := (lpNorm_coordTransform_bounds 0 γ hn_mem).2.1
  have hdiv : lpNorm (fun ω ↦ phasePack d ((Qp n ω).1 - xp n ω, (Qp n ω).2 - vp n ω)) 2 P ≤
      eTilde n / coordSigmaMin 0 γ := (le_div_iff₀' hmin_pos).mpr hen_low
  have heTilde_bd : eTilde n ≤ coordSigmaMax 0 γ * Real.exp (-((n : ℝ) * (α / 2) * h)) *
        lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P +
      coordSigmaMax 0 γ * (Cs / Real.sqrt α + (Cw + κ * Cq * Cs) / α) *
        (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
    have h1 : Real.exp (-((n : ℝ) * (α / 2) * h)) * eTilde 0 ≤
        coordSigmaMax 0 γ * Real.exp (-((n : ℝ) * (α / 2) * h)) *
          lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P := by
      calc Real.exp (-((n : ℝ) * (α / 2) * h)) * eTilde 0
          ≤ Real.exp (-((n : ℝ) * (α / 2) * h)) * (coordSigmaMax 0 γ *
              lpNorm (fun ω ↦ X₀ ω - x₀ ω) 2 P) :=
            mul_le_mul_of_nonneg_left heTilde_0 (Real.exp_pos _).le
        _ = _ := by ring
    have hsum_eq :
        (coordSigmaMax 0 γ * Cs / Real.sqrt α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 +
          (coordSigmaMax 0 γ * (Cw + κ * Cq * Cs) / α) * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 =
        coordSigmaMax 0 γ * (Cs / Real.sqrt α + (Cw + κ * Cq * Cs) / α) *
          (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
      ring
    linarith [hrec_rt, h1, hsum_eq]
  refine ⟨hmem_ind n, hdiv.trans ((div_le_div_of_nonneg_right heTilde_bd hmin_pos.le).trans_eq ?_)⟩
  dsimp only [κ]
  rw [coordCondNum_def]
  ring

end FilteredQuadraticBounds

/-! ### Unfiltered-to-Filtered Upgrade Helper -/

section FiltrationUpgrade

/-- Upgrade `IndepFun (X₀, x₀, v₀) W` and stationary Gibbs law to measurable versions
`(X₀', x₀', v₀')` adapted at `t = 0` for the augmented Brownian filtration `ℱ`. -/
theorem unfiltered_to_filtered_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} (ha1 : HasPotentialA1 m f)
    (u : ℝ) {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P)
    (hX₀ : MemLp X₀ 2 P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P) :
    ∃ (X₀' x₀' v₀' : Ω → EuclideanSpace ℝ (Fin d))
      (hX₀' : Measurable X₀') (hx₀' : Measurable x₀') (hv₀' : Measurable v₀'),
      let ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω› :=
        { seq := fun t ↦
            MeasurableSpace.comap (fun ω ↦ (X₀' ω, x₀' ω, v₀' ω)) inferInstance ⊔
              Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
                (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) t
          mono' := fun _ _ hst ↦ sup_le_sup_left
            ((Filtration.natural (u := fun (r : ℝ≥0) ω ↦ W (r : ℝ) ω)
              (fun r ↦ (hW.measurable_eval r).stronglyMeasurable)).mono hst) _
          le' := fun t ↦ sup_le (hX₀'.prodMk (hx₀'.prodMk hv₀')).comap_le
            ((Filtration.natural (u := fun (r : ℝ≥0) ω ↦ W (r : ℝ) ω)
              (fun r ↦ (hW.measurable_eval r).stronglyMeasurable)).le t) }
      IsFilteredStandardBrownianVec ℱ W P ∧
      Measurable[ℱ 0] X₀' ∧ Measurable[ℱ 0] x₀' ∧ Measurable[ℱ 0] v₀' ∧
      HasLaw (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) (gibbsMeasure f u) P ∧
      MemLp (fun ω ↦ X₀' ω - x₀' ω) 2 P ∧
      MemLp (fun ω ↦ X₀ ω - x₀ ω) 2 P ∧
      X₀ =ᵐ[P] X₀' ∧ x₀ =ᵐ[P] x₀' ∧ v₀ =ᵐ[P] v₀' := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hx₀_aem : AEMeasurable x₀ P :=
    ((phaseFst d).continuous.measurable.comp_aemeasurable hz₀.aemeasurable).congr
      (.of_forall fun ω ↦ phaseFst_phasePack _ _)
  have hv₀_aem : AEMeasurable v₀ P :=
    ((phaseSnd d).continuous.measurable.comp_aemeasurable hz₀.aemeasurable).congr
      (.of_forall fun ω ↦ phaseSnd_phasePack _ _)
  have hX₀_aem : AEMeasurable X₀ P := hX₀.aestronglyMeasurable.aemeasurable
  let X₀' := hX₀_aem.mk X₀
  let x₀' := hx₀_aem.mk x₀
  let v₀' := hv₀_aem.mk v₀
  have hX₀' : Measurable X₀' := hX₀_aem.measurable_mk
  have hx₀' : Measurable x₀' := hx₀_aem.measurable_mk
  have hv₀' : Measurable v₀' := hv₀_aem.measurable_mk
  have hX_ae : X₀ =ᵐ[P] X₀' := hX₀_aem.ae_eq_mk
  have hx_ae : x₀ =ᵐ[P] x₀' := hx₀_aem.ae_eq_mk
  have hv_ae : v₀ =ᵐ[P] v₀' := hv₀_aem.ae_eq_mk
  have hae_trip : (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) =ᵐ[P] fun ω ↦ (X₀' ω, x₀' ω, v₀' ω) := by
    filter_upwards [hX_ae, hx_ae, hv_ae] with ω h1 h2 h3
    simp [h1, h2, h3]
  have hind' : IndepFun (fun ω ↦ (X₀' ω, x₀' ω, v₀' ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
    hind.congr hae_trip .rfl
  have hW_f := isFilteredStandardBrownianVec_sup_comap hW (hX₀'.prodMk (hx₀'.prodMk hv₀')) hind'
  have hX₀_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (X₀' ω, x₀' ω, v₀' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) 0)] X₀' :=
    (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hx₀_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (X₀' ω, x₀' ω, v₀' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) 0)] x₀' :=
    ((measurable_fst.comp measurable_snd).comp
      (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hv₀_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (X₀' ω, x₀' ω, v₀' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) 0)] v₀' :=
    ((measurable_snd.comp measurable_snd).comp
      (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hae_z : (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) =ᵐ[P] fun ω ↦ phasePack d (x₀' ω, v₀' ω) := by
    filter_upwards [hx_ae, hv_ae] with ω h2 h3; simp [h2, h3]
  have hz₀' : HasLaw (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) (gibbsMeasure f u) P :=
    hz₀.congr hae_z.symm
  have hx₀_mem : MemLp x₀ 2 P := by
    have hfst : HasLaw x₀ (targetGibbsMeasure f) P := by
      have hfst_m : HasLaw (phaseFst d) (targetGibbsMeasure f) (gibbsMeasure f u) :=
        ⟨(phaseFst d).continuous.measurable.aemeasurable, map_phaseFst_gibbsMeasure f u⟩
      exact (hfst_m.comp hz₀).congr (.of_forall fun ω ↦ (phaseFst_phasePack _ _).symm)
    have hmem := ha1.memLp_id_targetGibbsMeasure (p := 2) ENNReal.ofNat_ne_top
    rw [← hfst.map_eq, memLp_map_measure_iff measurable_id.aestronglyMeasurable hx₀_aem] at hmem
    exact hmem
  have hsub_mem : MemLp (fun ω ↦ X₀ ω - x₀ ω) 2 P := hX₀.sub hx₀_mem
  have hae_sub : (fun ω ↦ X₀ ω - x₀ ω) =ᵐ[P] fun ω ↦ X₀' ω - x₀' ω := by
    filter_upwards [hX_ae, hx_ae] with ω h1 h2; simp [h1, h2]
  exact ⟨X₀', x₀', v₀', hX₀', hx₀', hv₀', hW_f, hX₀_f, hx₀_f, hv₀_f, hz₀',
    hsub_mem.ae_eq hae_sub, hsub_mem, hX_ae, hx_ae, hv_ae⟩

end FiltrationUpgrade

end Papers.arxiv_2508_16485

end
