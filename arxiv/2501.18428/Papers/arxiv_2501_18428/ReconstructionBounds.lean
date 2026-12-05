module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.SchemeReconstruction

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Initial Discrete Entropy Bound and Uniform `L^∞(0, T; L¹(I_P))` Estimates

Formalizes Lemmas `\label{lem.boundinitent}` and `\label{lem.LinftyL1estime}`
(`\label{LinftyL1.paxu.patu}`) of `arXiv:2501.18428` under standard Lean axioms:

1. Lemma `\label{lem.boundinitent}`: `initEntropyBoundC0`, `sum_dx_entropyF_schemeIC_le_integral`,
   and `sum_dx_entropyF_schemeIC_le`.
2. Lemma `\label{lem.LinftyL1estime}`: `unifL1BoundC1`, `schemeSolution_properties_of_linfty`,
   `q1ExtDx_l1_bound_of_h4`, `q1ExtDt_l1_bound_of_h4`, `abs_q1Ext_le_of_h1`,
   `lemma_LinftyL1_q1Ext_Icc`, and `lemma_LinftyL1_q1Ext`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{lem.boundinitent}`: `initEntropyBoundC0`, `sum_dx_entropyF_schemeIC_le_integral`,
  `sum_dx_entropyF_schemeIC_le`.
* `\label{lem.LinftyL1estime}`, `\label{LinftyL1.paxu.patu}`, `\label{bounded ux}`, `\label{ut}`,
  `\label{estimationLPPLP}`: `unifL1BoundC1`, `q1ExtDx_l1_bound_of_h4`, `q1ExtDt_l1_bound_of_h4`,
  `abs_q1Ext_le_of_h1`, `lemma_LinftyL1_q1Ext`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

private lemma gridDx_mul_two_nat'' (P : ℝ) {N : ℕ} (hN : 0 < N) :
    gridDx P N * (2 * N : ℝ) = 2 * P := by
  rw [gridDx_def]; field_simp [Nat.cast_ne_zero.mpr hN.ne']

private lemma gridDt_mul_nat' (T : ℝ) {NT : ℕ} (hNT : 0 < NT) : (NT : ℝ) * gridDt T NT = T := by
  rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr hNT.ne']

private lemma sum_range_zmod' {n : ℕ} [NeZero n] {α : Type*} [AddCommMonoid α]
    (f : ZMod n → α) : ∑ j ∈ Finset.range n, f (j : ZMod n) = ∑ j : ZMod n, f j := by
  refine Finset.sum_bij (fun k _ ↦ (k : ZMod n)) (fun _ _ ↦ Finset.mem_univ _) ?_
    (fun b _ ↦ ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩)
    (fun _ _ ↦ rfl)
  intro a ha b hb h; rw [Finset.mem_range] at ha hb
  have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

/-! ### Uniform Initial Discrete Gradient Entropy Bound (`\label{lem.boundinitent}`) -/

/-- Explicit `P`-uniform upper bound `C₀(dv₀, v₀)` for Lemma `\label{lem.boundinitent}`. -/
noncomputable def initEntropyBoundC0 (dv₀ v₀ : ℝ → ℝ) : ℝ :=
  let cL := linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹)
  1 + (llogLNorm dv₀ volume + 2 * cL) +
    6 * linftyNormReal v₀ * Real.log (1 + llogLNorm dv₀ volume + 2 * cL)

theorem initEntropyBoundC0_def (dv₀ v₀ : ℝ → ℝ) :
    initEntropyBoundC0 dv₀ v₀ =
      let cL := linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹)
      1 + (llogLNorm dv₀ volume + 2 * cL) +
        6 * linftyNormReal v₀ * Real.log (1 + llogLNorm dv₀ volume + 2 * cL) := by rfl

theorem initEntropyBoundC0_pos (dv₀ v₀ : ℝ → ℝ) : 0 < initEntropyBoundC0 dv₀ v₀ := by
  rw [initEntropyBoundC0_def]; dsimp only
  have hlog2 : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
  have heinv : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
  set cL := linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹)
  have hcL : 0 ≤ cL := mul_nonneg (linftyNormReal_nonneg v₀) (by positivity)
  have hM : 0 ≤ llogLNorm dv₀ volume + 2 * cL :=
    add_nonneg (llogLNorm_nonneg dv₀ volume) (by positivity)
  have hlogM : 0 ≤ Real.log (1 + llogLNorm dv₀ volume + 2 * cL) := Real.log_nonneg (by linarith)
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (linftyNormReal_nonneg v₀)) hlogM]

theorem memLlogL_const_Ico (P c : ℝ) :
    MemLlogL (fun _ : ℝ ↦ c) (volume.restrict (Ico (-P) P)) := by
  have : IsFiniteMeasure (volume.restrict (Ico (-P) P)) := ⟨by simp⟩
  have h1 : MemLlogL (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ico (-P) P)) :=
    (integrable_entropyF_iff_memLlogL (integrable_const 1)
      (Eventually.of_forall fun _ ↦ zero_le_one)).1 (integrable_const _)
  rw [show (fun _ : ℝ ↦ c) = c • (fun _ : ℝ ↦ (1 : ℝ)) from funext fun _ ↦ by simp]
  exact memLlogL_iff.2 (MemOrlicz.const_smul isYoungFunction_zygmundYoung c (memLlogL_iff.1 h1))

private lemma setIntegral_Ico_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Ico a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ico_ae_eq_Ioc]

theorem setIntegral_Ico_eq_sum_cells {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N)
    (f : ℝ → ℝ) (hf_per : Function.Periodic f (2 * P))
    (hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    ∫ x in Ico (-P) P, f x =
      ∑ j ∈ Finset.range (2 * N),
        ∫ x in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N), f x := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * gridDx P N
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hf_int (a k) (a (k + 1)))]
  simp only [a, Nat.cast_zero, zero_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_comm, gridDx_mul_two_nat'' P hN, ← zero_add (2 * P),
    hf_per.intervalIntegral_add_eq 0 (-P), show -P + 2 * P = P by ring,
    ← setIntegral_Ico_eq_intervalIntegral (by linarith)]

/-- Jensen bound for initial discrete gradient entropy under `(H4)`:
`∑ i, Δx * f(θ^{P, 0}_{i + 1/2} + L^P) ≤ ∫_{I_P} f(du₀ + L^P)`. -/
theorem sum_dx_entropyF_schemeIC_le_integral {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) {N : ℕ} (hN : 0 < N) [NeZero (2 * N)] :
    ∑ i : ZMod (2 * N), gridDx P N * entropyF (discreteGrad P N (schemeIC u₀ P N) i + LP) ≤
      ∫ x in Ico (-P) P, entropyF (du₀ x + LP) := by
  have hP := h4.P_pos; have hdx := gridDx_pos hP hN
  have hwd_per := (hasPeriodicWeakDeriv_iff P u₀ du₀).1 h4.weakDeriv
  have hdu_loc := ((hasWeakSpatialDeriv_iff u₀ du₀).1 (h4.weakDeriv.toHasWeakSpatialDeriv hP)).2.1
  let μP : Measure ℝ := volume.restrict (Ico (-P) P)
  have hw_mem : MemLlogL (fun x ↦ du₀ x + LP) μP :=
    memLlogL_iff.2 (MemOrlicz.add isYoungFunction_zygmundYoung
      (memLlogL_iff.1 h4.du_llogL) (memLlogL_iff.1 (memLlogL_const_Ico P LP)))
  have hf_int_Ico : IntegrableOn (fun x ↦ entropyF (du₀ x + LP)) (Ico (-P) P) volume :=
    (integrable_entropyF_iff_memLlogL hw_mem.integrable
      (ae_restrict_of_ae h4.du_add_ae_nonneg)).2 hw_mem
  have hf_per : Function.Periodic (fun x ↦ entropyF (du₀ x + LP)) (2 * P) := fun x ↦ by
    dsimp only; rw [hwd_per.2.1 x]
  have hf_int_all : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ entropyF (du₀ x + LP)) volume a b := by
    refine hf_per.intervalIntegrable (by linarith) (t := -P) ?_
    rw [show -P + 2 * P = P by ring, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    dsimp only [IntegrableOn]; rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  have hf_on_0_2P : IntegrableOn (fun x ↦ entropyF (du₀ x + LP)) (Ico 0 (2 * P)) volume := by
    dsimp only [IntegrableOn]; rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 (hf_int_all 0 (2 * P))
  have hcell : ∀ k ∈ Finset.range (2 * N),
      gridDx P N * entropyF (discreteGrad P N (schemeIC u₀ P N) (k : ZMod (2 * N)) + LP) ≤
        ∫ y in ((k : ℝ) * gridDx P N)..(((k + 1 : ℕ) : ℝ) * gridDx P N),
          entropyF (du₀ y + LP) := fun k hk ↦ by
    rw [Finset.mem_range] at hk; set xk := (k : ℝ) * gridDx P N
    have hxk1 : ((k + 1 : ℕ) : ℝ) * gridDx P N = xk + gridDx P N := by
      dsimp only [xk]; push_cast; ring
    rw [hxk1]
    have hvol_ico : volume.real (Ico xk (xk + gridDx P N)) = gridDx P N := by
      rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]; ring
    have hdu_int : IntegrableOn (fun y ↦ du₀ y + LP) (Ico xk (xk + gridDx P N)) volume :=
      ((hdu_loc.add (locallyIntegrable_const LP)).integrableOn_isCompact isCompact_Icc).mono_set
        Ico_subset_Icc_self
    have havg_eq : discreteGrad P N (schemeIC u₀ P N) (k : ZMod (2 * N)) + LP =
        ⨍ y in Ico xk (xk + gridDx P N), (du₀ y + LP) := by
      rw [discreteGrad_def, schemeIC_apply, schemeIC_apply, periodic_gridPoint_add_one h4.per hN _,
        gridPoint_coe_natCast P hk, h4.sub_eq_intervalIntegral xk (xk + gridDx P N),
        ← setIntegral_Ico_eq_intervalIntegral (by linarith), setAverage_eq, smul_eq_mul, hvol_ico,
        integral_add ((hdu_loc.integrableOn_isCompact isCompact_Icc).mono_set Ico_subset_Icc_self)
          (integrableOn_const (by simp [Real.volume_Ico])),
        setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (by linarith), show xk + gridDx P N - xk = gridDx P N by ring]
      field_simp [hdx.ne']
    have hsub_0_2P : Ico xk (xk + gridDx P N) ⊆ Ico 0 (2 * P) := fun y hy ↦ by
      refine ⟨(mul_nonneg (Nat.cast_nonneg k) hdx.le).trans hy.1, hy.2.trans_le ?_⟩
      rw [← hxk1]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hdx.le).trans_eq
        (by push_cast; rw [mul_comm, gridDx_mul_two_nat'' P hN])
    have hjensen := convexOn_entropyF.map_set_average_le continuous_entropyF.continuousOn
      isClosed_Ici (by rw [Real.volume_Ico]; simp [hdx]) measure_Ico_lt_top.ne
      (ae_restrict_of_ae h4.du_add_ae_nonneg) hdu_int (hf_on_0_2P.mono_set hsub_0_2P)
    rw [← havg_eq] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hdx.le
    rwa [setAverage_eq, smul_eq_mul, hvol_ico, mul_inv_cancel_left₀ hdx.ne',
      setIntegral_Ico_eq_intervalIntegral (by linarith)] at hmul
  rw [← sum_range_zmod', setIntegral_Ico_eq_sum_cells hP hN _ hf_per hf_int_all]
  exact Finset.sum_le_sum hcell

/-- **Lemma (`\label{lem.boundinitent}`)**: uniform-in-`(P ≥ 1, M, N, NT)` discrete gradient
entropy bound at time `n = 0` for `periodicInitialData v₀ P` under `(H1)`. -/
theorem sum_dx_entropyF_schemeIC_le {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 1 ≤ P) {N : ℕ} (hN : 0 < N) [NeZero (2 * N)] :
    ∑ i : ZMod (2 * N), gridDx P N *
        entropyF (discreteGrad P N (schemeIC (periodicInitialData v₀ P) P N) i +
          periodicSlopeLP v₀ P) ≤
      initEntropyBoundC0 dv₀ v₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨h4, _, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  refine (sum_dx_entropyF_schemeIC_le_integral h4 hN).trans ?_
  let μP : Measure ℝ := volume.restrict (Ico (-P) P)
  set LP : ℝ := periodicSlopeLP v₀ P; set duP : ℝ → ℝ := periodicInitialDeriv v₀ dv₀ P
  let w : ℝ → ℝ := fun x ↦ duP x + LP
  have hLP_nn : 0 ≤ LP := periodicSlopeLP_nonneg hv hP0
  have hdu_llog := periodicInitialData_llogL_bound hv hP
  have hLP_mem : MemLlogL (fun _ : ℝ ↦ LP) μP := memLlogL_const_Ico P LP
  have hw_mem : MemLlogL w μP := memLlogL_iff.2 (MemOrlicz.add isYoungFunction_zygmundYoung
    (memLlogL_iff.1 hdu_llog.1) (memLlogL_iff.1 hLP_mem))
  have h_ent := integral_entropyF_le_llogLNorm hw_mem (ae_restrict_of_ae h4.du_add_ae_nonneg)
  set cL : ℝ := linftyNormReal v₀ * (1 + 2 * Real.log (1 + Real.exp 2) + 2 * (Real.exp 1)⁻¹)
  have hP_mul : periodicSlopeLP v₀ P * P ≤ linftyNormReal v₀ := by
    rw [mul_comm]; exact mul_periodicSlopeLP_le hv hP0
  have hLP_norm : llogLNorm (fun _ : ℝ ↦ LP) μP ≤ cL := by
    rw [show (fun _ : ℝ ↦ LP) = LP • (fun _ : ℝ ↦ (1 : ℝ)) from funext fun _ ↦ by simp,
      llogLNorm_const_smul, abs_of_nonneg hLP_nn]
    have h1_le := llogLNorm_const_one_Ico_le hP0.le
    have hP_le : LP ≤ linftyNormReal v₀ :=
      (periodicSlopeLP_le hv hP0).trans (div_le_self (linftyNormReal_nonneg v₀) hP)
    have hmul := mul_le_mul_of_nonneg_left h1_le hLP_nn
    have hc1 : 0 ≤ Real.log (1 + Real.exp 2) := Real.log_nonneg (by linarith [Real.exp_pos 2])
    have hc2 : 0 ≤ (Real.exp 1)⁻¹ := inv_nonneg.2 (Real.exp_pos 1).le
    calc LP * llogLNorm (fun _ : ℝ ↦ (1 : ℝ)) μP
        ≤ LP + 2 * (LP * P) * Real.log (1 + Real.exp 2) + 2 * (LP * P) * (Real.exp 1)⁻¹ := by
          linarith
      _ ≤ linftyNormReal v₀ + 2 * linftyNormReal v₀ * Real.log (1 + Real.exp 2) +
            2 * linftyNormReal v₀ * (Real.exp 1)⁻¹ := by gcongr
      _ = cL := by dsimp only [cL]; ring
  have hw_norm : llogLNorm w μP ≤ llogLNorm dv₀ volume + 2 * cL := by
    have htri := llogLNorm_add_le hdu_llog.1 hLP_mem
    change llogLNorm (duP + fun _ : ℝ ↦ LP) μP ≤ _; linarith [htri, hdu_llog.2, hLP_norm]
  have hw_int_le : ∫ x, w x ∂μP ≤ 6 * linftyNormReal v₀ := by
    have hdu_le : ∫ x in Ico (-P) P, duP x ≤ 4 * linftyNormReal v₀ :=
      (setIntegral_mono h4.du_l1 h4.du_l1.abs fun _ ↦ le_abs_self _).trans
        (periodicInitialData_l1_bound hv hP0)
    have hLP_val : ∫ _ in Ico (-P) P, LP = 2 * P * LP := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (by linarith)]; ring
    change ∫ x in Ico (-P) P, (duP x + LP) ≤ 6 * linftyNormReal v₀
    rw [integral_add h4.du_l1 (integrableOn_const (by simp [Real.volume_Ico])), hLP_val]
    linarith [hP_mul]
  have hprod_le : (∫ x, w x ∂μP) * Real.log (1 + llogLNorm w μP) ≤
      6 * linftyNormReal v₀ * Real.log (1 + llogLNorm dv₀ volume + 2 * cL) :=
    mul_le_mul hw_int_le (Real.log_le_log (by linarith [llogLNorm_nonneg w μP]) (by linarith))
      (Real.log_nonneg (by linarith [llogLNorm_nonneg w μP]))
      (by linarith [linftyNormReal_nonneg v₀])
  rw [initEntropyBoundC0_def]; change ∫ x, entropyF (w x) ∂μP ≤ _
  linarith [h_ent, hw_norm, hprod_le]

/-! ### Uniform `L^∞` and `L^∞(0, T; L¹(I_P))` Bounds (`\label{lem.LinftyL1estime}`) -/

/-- Explicit `(P, M, N, NT)`-uniform `L^∞(0, T; L¹(I_P))` bound constant `C₁(T, K, v₀)` for
Lemma `\label{lem.LinftyL1estime}`. -/
noncomputable def unifL1BoundC1 (T : ℝ) (K v₀ : ℝ → ℝ) : ℝ :=
  max
    (8 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) +
      10 * (2 * linftyNormReal v₀) * l1NormReal K *
        Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) *
        (2 * linftyNormReal v₀ +
          4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)))
    1

theorem unifL1BoundC1_def (T : ℝ) (K v₀ : ℝ → ℝ) :
    unifL1BoundC1 T K v₀ =
      max
        (8 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) +
          10 * (2 * linftyNormReal v₀) * l1NormReal K *
            Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) *
            (2 * linftyNormReal v₀ +
              4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)))
        1 := by rfl

theorem unifL1BoundC1_pos (T : ℝ) (K v₀ : ℝ → ℝ) : 0 < unifL1BoundC1 T K v₀ :=
  lt_max_of_lt_right zero_lt_one

/-- Deduce discrete monotonicity (`0 ≤ θ + L^P`) and `TV` bounds for any bounded `IsSchemeSolution`
under `scheme_wellposed` assumptions. -/
theorem schemeSolution_properties_of_linfty {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) :
    (∀ n i, 0 ≤ discreteGrad P N (u n) i + LP) ∧
      (∀ n, discreteTV (u n) ≤ periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)) := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  obtain ⟨w, ⟨hw_sol, hw_linf, hw_grad, hw_tv⟩, _⟩ :=
    scheme_wellposed hK h3 h4 hMN hT hNT hcflT hcflR
  have hu_sol' := (isSchemeSolution_iff T P LP K u₀ M N NT u).1 hu_sol
  have hw_sol' := (isSchemeSolution_iff T P LP K u₀ M N NT w).1 hw_sol
  have h_eq : ∀ m (hm : m < NT + 1), u ⟨m, hm⟩ = w ⟨m, hm⟩ := by
    intro m; induction m with
    | zero =>
      intro hm; rw [show (⟨0, hm⟩ : Fin (NT + 1)) = 0 from Fin.ext rfl, hu_sol'.1, hw_sol'.1]
    | succ j ih =>
      intro hj; have hj_lt : j < NT := Nat.lt_of_succ_lt_succ hj
      have h_ex := scheme_step_exists_unique hK.integrable hP hM hMN hT hNT h4.LP_nonneg hcflT hcflR
        (fun i ↦ hw_linf ⟨j, Nat.lt_succ_of_lt hj_lt⟩ i)
      have hu_step : schemeStepEq T P LP K M N NT (w ⟨j, Nat.lt_succ_of_lt hj_lt⟩)
          (u ⟨j + 1, hj⟩) := by rw [← ih (Nat.lt_succ_of_lt hj_lt)]; exact hu_sol'.2 ⟨j, hj_lt⟩
      exact h_ex.unique ⟨fun i ↦ (hu_linf ⟨j + 1, hj⟩ i).trans (by linarith), hu_step⟩
        ⟨fun i ↦ (hw_linf ⟨j + 1, hj⟩ i).trans (by linarith), hw_sol'.2 ⟨j, hj_lt⟩⟩
  rw [show u = w from funext fun ⟨k, hk⟩ ↦ h_eq k hk]
  exact ⟨hw_grad, hw_tv⟩

/-- Spatial slicewise `L¹(I_P)` estimate (`\label{bounded ux}`) for `q1ExtDx` under `(H4)`. -/
theorem q1ExtDx_l1_bound_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t| ≤
      2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K) := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : 0 < N := lt_of_lt_of_le hM hMN
  have hdx := gridDx_pos hP hN; have hdt := gridDt_pos hT hNT
  have htv := (schemeSolution_properties_of_linfty hK h3 h4 hMN hT hNT hcflT hcflR hu_sol
    hu_linf).2
  obtain ⟨n, hn, ht_mem, _⟩ := exists_cell_time_of_mem_Icc hT hNT ht
  set rt := (t - (n : ℝ) * gridDt T NT) / gridDt T NT
  have hrt0 : 0 ≤ rt := div_nonneg (sub_nonneg.2 ht_mem.1) hdt.le
  have hrt1 : rt ≤ 1 := (div_le_one hdt).2 (by linarith [ht_mem.2])
  rw [setIntegral_Ico_eq_sum_cells hP hN (fun x ↦ |q1ExtDx P T N NT u x t|)
    (fun x ↦ congrArg abs (q1ExtDx_per hP hN u x t))
    (fun a b ↦ (intervalIntegrable_q1ExtDx_x P T N NT u t a b).abs)]
  have hcell : ∀ j ∈ Finset.range (2 * N),
      ∫ x in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          |q1ExtDx P T N NT u x t| ≤
        |u ⟨n + 1, Nat.succ_lt_succ hn⟩ ((j : ZMod (2 * N)) + 1) -
            u ⟨n + 1, Nat.succ_lt_succ hn⟩ (j : ZMod (2 * N))| +
          |u ⟨n, Nat.lt_succ_of_lt hn⟩ ((j : ZMod (2 * N)) + 1) -
            u ⟨n, Nat.lt_succ_of_lt hn⟩ (j : ZMod (2 * N))| := fun j _ ↦ by
    set xj := (j : ℝ) * gridDx P N
    rw [show ((j + 1 : ℕ) : ℝ) * gridDx P N = xj + gridDx P N by dsimp only [xj]; push_cast; ring]
    set c : ℝ := |discreteGrad P N (u ⟨n + 1, Nat.succ_lt_succ hn⟩) (j : ZMod (2 * N))| +
      |discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (j : ZMod (2 * N))|
    have hbd_ae : ∀ᵐ x ∂volume, x ∈ Ioc xj (xj + gridDx P N) → |q1ExtDx P T N NT u x t| ≤ c := by
      filter_upwards [ae_iff.2 (by simp : volume {x : ℝ | ¬ x ≠ xj + gridDx P N} = 0)]
        with x hx_ne hx_ioc
      have hx_ico : x ∈ Ico (((j : ℤ) : ℝ) * gridDx P N) ((((j : ℤ) : ℝ) + 1) * gridDx P N) := by
        rw [Int.cast_natCast, show ((j : ℝ) + 1) * gridDx P N = xj + gridDx P N by
          dsimp only [xj]; ring]
        exact ⟨hx_ioc.1.le, lt_of_le_of_ne hx_ioc.2 hx_ne⟩
      rw [q1ExtDx_cell_eq hP hT hN hNT u hn hx_ico ht_mem, Int.cast_natCast]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hrt0, abs_mul, abs_of_nonneg (sub_nonneg.2 hrt1)]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hrt1)
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
    have hmono : ∫ x in xj..(xj + gridDx P N), |q1ExtDx P T N NT u x t| ≤
        ∫ _ in xj..(xj + gridDx P N), c := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_on_ae
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
          (intervalIntegrable_q1ExtDx_x P T N NT u t xj (xj + gridDx P N)).abs)
        (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc hbd_ae
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show xj + gridDx P N - xj = gridDx P N by ring]
    dsimp only [c]; rw [mul_add, discreteGrad_def, discreteGrad_def, abs_div, abs_div,
      abs_of_pos hdx, mul_div_cancel₀ _ hdx.ne', mul_div_cancel₀ _ hdx.ne']
  refine (Finset.sum_le_sum hcell).trans ?_
  rw [Finset.sum_add_distrib, ← discreteTV_def, ← discreteTV_def]
  have h1 := htv ⟨n + 1, Nat.succ_lt_succ hn⟩; have h0 := htv ⟨n, Nat.lt_succ_of_lt hn⟩
  linarith [show 2 * periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K) =
    periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K) +
      periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K) by ring]

theorem exists_cell_q1ExtDt_eq {P T : ℝ} (hT : 0 < T) {N NT : ℕ} (hNT : 0 < NT)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ n : ℕ, n < NT ∧ ∃ s ∈ Ico ((n : ℝ) * gridDt T NT) (((n : ℝ) + 1) * gridDt T NT),
      ∀ x, q1ExtDt P T N NT u x t = q1ExtDt P T N NT u x s := by
  have hdt := gridDt_pos hT hNT; have hNTne : (NT : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNT.ne'
  obtain ⟨n, hn, _, hco⟩ := exists_cell_time_of_mem_Icc hT hNT ht
  rcases eq_or_lt_of_le ht.2 with heq | hlt
  · refine ⟨NT - 1, Nat.sub_lt hNT zero_lt_one,
      ((NT - 1 : ℕ) : ℝ) * gridDt T NT + gridDt T NT / 2, ⟨by linarith, by linarith⟩, fun x ↦ ?_⟩
    by_cases hcond : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
    · have hNT1 : ((NT - 1 : ℕ) : ℝ) + 1 = (NT : ℝ) := by exact_mod_cast Nat.sub_add_cancel hNT
      have hs_T : ((NT - 1 : ℕ) : ℝ) * gridDt T NT + gridDt T NT / 2 ≤ T :=
        (by linarith : ((NT - 1 : ℕ) : ℝ) * gridDt T NT + gridDt T NT / 2 ≤
          (((NT - 1 : ℕ) : ℝ) + 1) * gridDt T NT).trans_eq
            (by rw [hNT1]; exact gridDt_mul_nat' T hNT)
      have hm_t : min (NT - 1) (Int.toNat ⌊T / gridDt T NT⌋) = NT - 1 := by
        rw [gridDt_def, show T / (T / (NT : ℝ)) = ((NT : ℤ) : ℝ) by
          push_cast; field_simp [hT.ne', hNTne], Int.floor_intCast, Int.toNat_natCast]
        exact min_eq_left (Nat.sub_le NT 1)
      have hdiv_s : (((NT - 1 : ℕ) : ℝ) * gridDt T NT + gridDt T NT / 2) / gridDt T NT =
          ((NT - 1 : ℕ) : ℝ) + 1 / 2 := by field_simp [hdt.ne']
      have hfl_s : ⌊(((NT - 1 : ℕ) : ℝ) * gridDt T NT + gridDt T NT / 2) / gridDt T NT⌋ =
          ((NT - 1 : ℕ) : ℤ) :=
        Int.floor_eq_iff.2 ⟨by rw [hdiv_s]; push_cast; linarith,
          by rw [hdiv_s]; push_cast; linarith⟩
      have hm_s : min (NT - 1) (Int.toNat ⌊(((NT - 1 : ℕ) : ℝ) * gridDt T NT + gridDt T NT / 2) /
          gridDt T NT⌋) = NT - 1 := by rw [hfl_s, Int.toNat_natCast]; exact min_eq_left le_rfl
      rw [heq]
      simp only [q1ExtDt_def, ite_eq_left_iff.mpr fun hc ↦ (hc hcond).elim,
        max_eq_left hT.le, min_eq_left le_rfl,
        max_eq_left (by positivity : 0 ≤ ((NT - 1 : ℕ) : ℝ) * gridDt T NT + gridDt T NT / 2),
        min_eq_left hs_T, hm_t, hm_s]
    · simp only [q1ExtDt_def, ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim]
  · exact ⟨n, hn, t, hco hlt, fun _ ↦ rfl⟩

private lemma integral_linInterp_cell (a d c0 c1 : ℝ) (hd : 0 < d) :
    ∫ x in a..(a + d), (((x - a) / d) * c1 + (1 - (x - a) / d) * c0) = (d / 2) * (c0 + c1) := by
  have hrx_cont : Continuous fun x ↦ (x - a) / d := by fun_prop
  have ha : IntervalIntegrable (fun x ↦ ((x - a) / d) * c1) volume a (a + d) :=
    (hrx_cont.mul continuous_const).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun x ↦ (1 - (x - a) / d) * c0) volume a (a + d) :=
    ((continuous_const.sub hrx_cont).mul continuous_const).intervalIntegrable _ _
  have hint_rx : ∫ x in a..(a + d), (x - a) / d = d / 2 := by
    have hderiv : ∀ x ∈ uIcc a (a + d),
        HasDerivAt (fun y ↦ (y - a) ^ 2 / (2 * d)) ((x - a) / d) x := fun x _ ↦ by
      refine ((((hasDerivAt_id x).sub_const a).pow 2).div_const (2 * d)).congr_deriv ?_
      dsimp only [id_eq]; norm_num; field_simp [hd.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hrx_cont.intervalIntegrable _ _)]
    field_simp [hd.ne']; ring
  have hint_1rx : ∫ x in a..(a + d), (1 - (x - a) / d) = d / 2 := by
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hrx_cont.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul, hint_rx]
    ring
  rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, hint_rx, hint_1rx]; ring

theorem sum_dx_discreteGrad_add_LP {P LP : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N)
    [NeZero (2 * N)] (v : ZMod (2 * N) → ℝ) :
    ∑ j : ZMod (2 * N), gridDx P N * (discreteGrad P N v j + LP) = 2 * P * LP := by
  have hdx := gridDx_pos hP hN
  have htele : ∑ j : ZMod (2 * N), (v (j + 1) - v j) = 0 := by
    rw [Finset.sum_sub_distrib, Fintype.sum_equiv (Equiv.addRight 1)
      (fun j ↦ v (j + 1)) (fun j ↦ v j) (fun _ ↦ rfl), sub_self]
  have hterm : ∀ j : ZMod (2 * N),
      gridDx P N * (discreteGrad P N v j + LP) = (v (j + 1) - v j) + gridDx P N * LP :=
    fun j ↦ by rw [discreteGrad_def]; field_simp [hdx.ne']
  simp_rw [hterm, Finset.sum_add_distrib, htele, zero_add, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
    mul_comm (2 * (N : ℝ)), gridDx_mul_two_nat'' P hN]

theorem discreteTimeSlope_abs_le_of_h4 {T P LP : ℝ} {K : ℝ → ℝ} {M N NT : ℕ}
    (hK : Integrable K volume) (hP : 0 < P) (hM : 0 < M) (hMN : M ≤ N)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (n : Fin NT)
    (hstep : schemeStepEq T P LP K M N NT (u n.castSucc) (u n.succ)) {B : ℝ}
    (hu_bd : ∀ i, |u n.succ i| ≤ B) (hgrad : ∀ i, 0 ≤ discreteGrad P N (u n.castSucc) i + LP)
    (j : ZMod (2 * N)) :
    |discreteTimeSlope T N NT u n.1 j| ≤ 5 * l1NormReal K * B *
      ((discreteGrad P N (u n.castSucc) j + LP) +
        (discreteGrad P N (u n.castSucc) (j - 1) + LP)) := by
  set vel := discreteVelocity P K M N (u n.succ) j
  set θ0 := discreteGrad P N (u n.castSucc) j + LP
  set θ1 := discreteGrad P N (u n.castSucc) (j - 1) + LP
  have hθ0 := hgrad j; have hθ1 := hgrad (j - 1)
  have hvel := abs_discreteVelocity_le hK hP hM hMN hu_bd j
  have hpos_le := (posPart_le_abs _).trans hvel; have hneg_le := (negPart_le_abs _).trans hvel
  rw [discreteTimeSlope_eq_of_schemeStep n hstep j]
  calc |posPart vel * θ0 - negPart vel * θ1|
      ≤ |posPart vel * θ0| + |negPart vel * θ1| := abs_sub _ _
    _ = posPart vel * θ0 + negPart vel * θ1 := by
        rw [abs_of_nonneg (mul_nonneg (posPart_nonneg _) hθ0),
          abs_of_nonneg (mul_nonneg (negPart_nonneg _) hθ1)]
    _ ≤ (5 * l1NormReal K * B) * θ0 + (5 * l1NormReal K * B) * θ1 :=
        add_le_add (mul_le_mul_of_nonneg_right hpos_le hθ0) (mul_le_mul_of_nonneg_right hneg_le hθ1)
    _ = _ := by ring

/-- Temporal slicewise `L¹(I_P)` estimate (`\label{ut}`) for `q1ExtDt` under `(H4)`. -/
theorem q1ExtDt_l1_bound_of_h4 {T P LP : ℝ} {K u₀ du₀ : ℝ → ℝ} {M N NT : ℕ}
    (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (h4 : IsPeriodicInitialDataH4 P LP u₀ du₀) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P LP K u₀ NT) (hcflR : SatisfiesCFLRatio T P LP K u₀ N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ} (hu_sol : IsSchemeSolution T P LP K u₀ M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P LP T K u₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ x in Ico (-P) P, |q1ExtDt P T N NT u x t| ≤
      10 * linftyAlpha P LP T K u₀ * l1NormReal K *
        (2 * P * LP + periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)) := by
  obtain ⟨hP, hM⟩ := (isPeriodicParamsH3_iff P M).1 h3
  have hN : 0 < N := lt_of_lt_of_le hM hMN; have : NeZero (2 * N) := ⟨by omega⟩
  have hdx := gridDx_pos hP hN
  have hgrad := (schemeSolution_properties_of_linfty hK h3 h4 hMN hT hNT hcflT hcflR hu_sol
    hu_linf).1
  obtain ⟨n, hn, s, hs_co, hs_eq⟩ := exists_cell_q1ExtDt_eq (P := P) hT hNT u ht
  rw [show (fun x ↦ |q1ExtDt P T N NT u x t|) = fun x ↦ |q1ExtDt P T N NT u x s| from
    funext fun x ↦ congrArg abs (hs_eq x)]
  rw [setIntegral_Ico_eq_sum_cells hP hN (fun x ↦ |q1ExtDt P T N NT u x s|)
    (fun x ↦ congrArg abs (q1ExtDt_per hP hN u x s))
    (fun a b ↦ (intervalIntegrable_q1ExtDt_x P T N NT u s a b).abs)]
  set τ : ZMod (2 * N) → ℝ := discreteTimeSlope T N NT u n
  have hcell : ∀ j ∈ Finset.range (2 * N),
      ∫ x in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          |q1ExtDt P T N NT u x s| ≤
        (gridDx P N / 2) * (|τ (j : ZMod (2 * N))| + |τ ((j : ZMod (2 * N)) + 1)|) := fun j _ ↦ by
    set xj := (j : ℝ) * gridDx P N
    rw [show ((j + 1 : ℕ) : ℝ) * gridDx P N = xj + gridDx P N by dsimp only [xj]; push_cast; ring]
    have hle_on : ∀ x ∈ Icc xj (xj + gridDx P N), |q1ExtDt P T N NT u x s| ≤
        ((x - xj) / gridDx P N) * |τ ((j : ZMod (2 * N)) + 1)| +
          (1 - (x - xj) / gridDx P N) * |τ (j : ZMod (2 * N))| := fun x hx ↦ by
      have hx' : x ∈ Icc (((j : ℤ) : ℝ) * gridDx P N) ((((j : ℤ) : ℝ) + 1) * gridDx P N) := by
        simp only [Int.cast_natCast]; exact ⟨hx.1, by dsimp only [xj] at hx; linarith [hx.2]⟩
      rw [q1ExtDt_cell_eq hP hT hN hNT u hn hx' hs_co]; dsimp only [τ]
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_one]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.2 hx.1) hdx.le),
        abs_mul, abs_of_nonneg (sub_nonneg.2 ((div_le_one hdx).2 (by linarith [hx.2])))]
    have hrx : Continuous fun x ↦ (x - xj) / gridDx P N := by fun_prop
    exact (intervalIntegral.integral_mono_on (by linarith)
      (intervalIntegrable_q1ExtDt_x P T N NT u s xj (xj + gridDx P N)).abs
      (((hrx.mul continuous_const).add ((continuous_const.sub hrx).mul
        continuous_const)).intervalIntegrable _ _) hle_on).trans_eq
      (integral_linInterp_cell xj (gridDx P N) _ _ hdx)
  have hsum_tau : ∑ j ∈ Finset.range (2 * N),
      (gridDx P N / 2) * (|τ (j : ZMod (2 * N))| + |τ ((j : ZMod (2 * N)) + 1)|) =
      ∑ j : ZMod (2 * N), gridDx P N * |τ j| := by
    rw [sum_range_zmod' (fun j ↦ (gridDx P N / 2) * (|τ j| + |τ (j + 1)|))]; simp_rw [mul_add]
    rw [Finset.sum_add_distrib, Fintype.sum_equiv (Equiv.addRight 1)
      (fun j ↦ (gridDx P N / 2) * |τ (j + 1)|) (fun j ↦ (gridDx P N / 2) * |τ j|)
      (fun _ ↦ rfl), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu_step := ((isSchemeSolution_iff T P LP K u₀ M N NT u).1 hu_sol).2 ⟨n, hn⟩
  have hsum_grad := sum_dx_discreteGrad_add_LP hP hN (LP := LP) (u ⟨n, Nat.lt_succ_of_lt hn⟩)
  have hsum_grad_sub : ∑ j : ZMod (2 * N),
      gridDx P N * (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (j - 1) + LP) = 2 * P * LP := by
    rw [Fintype.sum_equiv (Equiv.subRight 1)
      (fun j ↦ gridDx P N * (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (j - 1) + LP))
      (fun j ↦ gridDx P N * (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) j + LP))
      (fun _ ↦ rfl), hsum_grad]
  refine (Finset.sum_le_sum hcell).trans ?_; rw [hsum_tau]
  calc ∑ j : ZMod (2 * N), gridDx P N * |τ j|
      ≤ ∑ j : ZMod (2 * N), gridDx P N * (5 * l1NormReal K * linftyAlpha P LP T K u₀ *
          ((discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) j + LP) +
            (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (j - 1) + LP))) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (discreteTimeSlope_abs_le_of_h4 hK.integrable hP hM hMN ⟨n, hn⟩ hu_step
            (hu_linf ⟨n + 1, Nat.succ_lt_succ hn⟩) (hgrad ⟨n, Nat.lt_succ_of_lt hn⟩) j) hdx.le
    _ = 5 * l1NormReal K * linftyAlpha P LP T K u₀ *
          (∑ j : ZMod (2 * N),
              gridDx P N * (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) j + LP) +
           ∑ j : ZMod (2 * N),
              gridDx P N * (discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩) (j - 1) + LP)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 10 * linftyAlpha P LP T K u₀ * l1NormReal K * (2 * P * LP) := by
        rw [hsum_grad, hsum_grad_sub]; ring
    _ ≤ 10 * linftyAlpha P LP T K u₀ * l1NormReal K *
          (2 * P * LP + periodicTV P u₀ * Real.exp (10 * LP * T * l1NormReal K)) :=
        mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (periodicTV_nonneg P u₀) (Real.exp_pos _).le))
          (mul_nonneg (mul_nonneg (by norm_num) (linftyAlpha_nonneg P LP T K u₀))
            (l1NormReal_nonneg K))

theorem linftyAlpha_periodicInitialData_le {v₀ dv₀ : ℝ → ℝ} (hv : IsInitialDataH1 v₀ dv₀)
    {P : ℝ} (hP : 1 ≤ P) {T : ℝ} (hT : 0 < T) (K : ℝ → ℝ) :
    Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤
        Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) ∧
      linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) ≤
        2 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨_, hlinf_per, _⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  have hLP_le : periodicSlopeLP v₀ P ≤ linftyNormReal v₀ :=
    (periodicSlopeLP_le hv hP0).trans (div_le_self (linftyNormReal_nonneg v₀) hP)
  have hexp_le : Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤
      Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by
    refine Real.exp_le_exp.2 ?_; have := l1NormReal_nonneg K; gcongr
  refine ⟨hexp_le, ?_⟩; rw [linftyAlpha_def]
  exact mul_le_mul hlinf_per hexp_le (Real.exp_pos _).le
    (mul_nonneg zero_le_two (linftyNormReal_nonneg v₀))

/-- Uniform-in-`(P ≥ 1, N, NT)` `L^∞` bound for `q1Ext` under `(H1)`. -/
theorem abs_q1Ext_le_of_h1 {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hP : 1 ≤ P) (hT : 0 < T)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    (x t : ℝ) :
    |q1Ext P T N NT u x t| ≤
      2 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) :=
  (abs_q1Ext_le P T N NT u hu_linf x t).trans (linftyAlpha_periodicInitialData_le hv hP hT K).2

/-- Uniform-in-`(P ≥ 1, M, N, NT)` `L^∞(0, T; L¹(I_P))` estimate on `q1ExtDx` and `q1ExtDt`
for all `t ∈ [0, T]` under `(H1)`. -/
theorem lemma_LinftyL1_q1Ext_Icc {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t|) +
        (∫ x in Ico (-P) P, |q1ExtDt P T N NT u x t|) ≤
      unifL1BoundC1 T K v₀ := by
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨h4, _, htv_per⟩ := isPeriodicInitialDataH4_periodicInitialData hv hP
  obtain ⟨hexp_le, halpha_le⟩ := linftyAlpha_periodicInitialData_le hv hP hT K
  have hdx_bd := q1ExtDx_l1_bound_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  have hdt_bd := q1ExtDt_l1_bound_of_h4 hK h3 h4 hMN hT hNT hcflT hcflR hu_sol hu_linf ht
  have hP_mul : P * periodicSlopeLP v₀ P ≤ linftyNormReal v₀ := mul_periodicSlopeLP_le hv hP0
  have hK_nn := l1NormReal_nonneg K; have hv_nn := linftyNormReal_nonneg v₀
  have htv_nn := periodicTV_nonneg P (periodicInitialData v₀ P)
  have hdx_unif : 2 * periodicTV P (periodicInitialData v₀ P) *
        Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤
      8 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by
    calc 2 * periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K)
        ≤ 2 * (4 * linftyNormReal v₀) *
            Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) := by gcongr
      _ = _ := by ring
  have hdt_unif : 10 * linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) *
        l1NormReal K * (2 * P * periodicSlopeLP v₀ P +
          periodicTV P (periodicInitialData v₀ P) *
            Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K)) ≤
      10 * (2 * linftyNormReal v₀) * l1NormReal K *
        Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) *
        (2 * linftyNormReal v₀ +
          4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)) := by
    have hpre : 10 * linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P) *
          l1NormReal K ≤
        10 * (2 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K)) *
          l1NormReal K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left halpha_le (by norm_num)) hK_nn
    have hpost : 2 * P * periodicSlopeLP v₀ P + periodicTV P (periodicInitialData v₀ P) *
          Real.exp (10 * periodicSlopeLP v₀ P * T * l1NormReal K) ≤
        2 * linftyNormReal v₀ +
          4 * linftyNormReal v₀ * Real.exp (10 * linftyNormReal v₀ * T * l1NormReal K) :=
      add_le_add (by linarith) (mul_le_mul htv_per hexp_le (Real.exp_pos _).le (by positivity))
    exact (mul_le_mul hpre hpost (add_nonneg (mul_nonneg (by positivity)
      (periodicSlopeLP_nonneg hv hP0)) (mul_nonneg htv_nn (Real.exp_pos _).le))
      (by positivity)).trans_eq (by ring)
  rw [unifL1BoundC1_def]
  exact (add_le_add (hdx_bd.trans hdx_unif) (hdt_bd.trans hdt_unif)).trans (le_max_left _ _)

/-- **Lemma (`\label{lem.LinftyL1estime}`, `\label{LinftyL1.paxu.patu}`)**: uniform-in-
`(P ≥ 1, M, N, NT)` `L^∞(0, T; L¹(I_P))` bound on `q1ExtDx` and `q1ExtDt` for `t ∈ (0, T)`. -/
theorem lemma_LinftyL1_q1Ext {T P : ℝ} {K v₀ dv₀ : ℝ → ℝ} {M N NT : ℕ}
    (hv : IsInitialDataH1 v₀ dv₀) (hK : IsKernelH2 K) (h3 : IsPeriodicParamsH3 P M)
    (hP : 1 ≤ P) (hMN : M ≤ N) (hT : 0 < T) (hNT : 0 < NT)
    (hcflT : SatisfiesCFLTime T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) NT)
    (hcflR : SatisfiesCFLRatio T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) N NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hu_sol : IsSchemeSolution T P (periodicSlopeLP v₀ P) K (periodicInitialData v₀ P) M N NT u)
    (hu_linf : ∀ n i, |u n i| ≤ linftyAlpha P (periodicSlopeLP v₀ P) T K (periodicInitialData v₀ P))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ x in Ico (-P) P, |q1ExtDx P T N NT u x t|) +
        (∫ x in Ico (-P) P, |q1ExtDt P T N NT u x t|) ≤
      unifL1BoundC1 T K v₀ :=
  lemma_LinftyL1_q1Ext_Icc hv hK h3 hP hMN hT hNT hcflT hcflR hu_sol hu_linf
    (Ioo_subset_Icc_self ht)

end Papers.arxiv_2501_18428
