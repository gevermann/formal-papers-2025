module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Yuqian Zhang, Qiaosheng Zhang,
   "Community Detection for Contextual-LSBM: Theoretical Limitations of Misclassification Rate
   and Efficient Algorithms", arXiv:2501.11139 (v3), https://arxiv.org/abs/2501.11139. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11139.Defs
public import Papers.arxiv_2501_11139.Spectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2501_11139.PerturbedModel
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Counterexample Setup and Concentration Bounds for `lem:spec`

Constructs the `K = 2, L = 1, d = 2` CLSBM sequence `(ceAlpha, ceP, ceMu)` satisfying every
standing and asymptotic hypothesis of `thm:main` and `lem:spec` (including `p̄ = ω(log(n)/n)`,
`p̄ = ω(1/n)`, `p̄ = o(1)`, `η₂ = o(n)`, `limsup (s̄ / s) ≤ 1` via a degree estimator, and
`n · spectralSNR = ω(1)`), and proves probability lower bounds for the bad weight event
`ceWSmall` and typical Gaussian/assignment events `ceGoodX` and `ceGoodSigma`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2501_11139

/-! ### 1. Counterexample Parameters and Verification of All Model Assumptions -/

/-- Equal community prior `(1/2, 1/2)` on `Fin 2`. -/
noncomputable def ceAlpha : Fin 2 → ℝ := fun _ ↦ 1 / 2
theorem ceAlpha_def : ceAlpha = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := by rfl

/-- Zero contextual means `μ₀ = μ₁ = 0 ∈ ℝ²`. -/
def ceMu : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
theorem ceMu_def : ceMu = (0 : Fin 2 → EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Base edge probability `min(1/4, n^{-1/4})` (taking `1/4` at `n = 0`). -/
noncomputable def ceProb (n : ℕ) : ℝ :=
  if n = 0 then 1 / 4 else min (1 / 4) ((n : ℝ) ^ (-(1 / 4 : ℝ)))

theorem ceProb_def (n : ℕ) :
    ceProb n = if n = 0 then 1 / 4 else min (1 / 4) ((n : ℝ) ^ (-(1 / 4 : ℝ))) := by rfl

theorem ceProb_pos (n : ℕ) : 0 < ceProb n := by
  rw [ceProb_def]
  split_ifs with hn
  · norm_num
  · exact lt_min (by norm_num) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) _)

theorem ceProb_le (n : ℕ) : ceProb n ≤ 1 / 4 := by
  rw [ceProb_def]
  split_ifs
  · norm_num
  · exact min_le_left _ _

theorem ceProb_eq_rpow {n : ℕ} (hn : 256 ≤ n) : ceProb n = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hle : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : (4 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
      calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hpow (by norm_num)
    rw [Real.rpow_neg (Nat.cast_nonneg n), one_div]
    exact inv_anti₀ (by norm_num) (by simpa [one_div] using h4)
  rw [ceProb_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0, min_eq_right hle]

/-- Symmetric `2 × 2 × 2` edge-label tensor with `P(1,1,1) = 2 * ceProb n` and `ceProb n`
elsewhere. -/
noncomputable def ceP (n : ℕ) : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j l ↦
  let p := if i = 1 ∧ j = 1 then 2 * ceProb n else ceProb n
  if l = 1 then p else 1 - p

theorem ceP_def (n : ℕ) : ceP n = fun i j l ↦
    let p := if i = 1 ∧ j = 1 then 2 * ceProb n else ceProb n
    if l = 1 then p else 1 - p := by rfl

/-- Threshold sequence `s(n) = n^{1/2}` (`o(n)`). -/
noncomputable def ceS (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
theorem ceS_def (n : ℕ) : ceS n = (n : ℝ) ^ (1 / 2 : ℝ) := by rfl

theorem isValidAlpha_ceAlpha : IsValidAlpha ceAlpha := (isValidAlpha_iff ceAlpha).mpr
  ⟨fun _ ↦ by norm_num [ceAlpha_def], by rw [Fin.sum_univ_two]; norm_num [ceAlpha_def]⟩

theorem isValidEdgeProb_ceP (n : ℕ) : IsValidEdgeProb (ceP n) := (isValidEdgeProb_iff (ceP n)).mpr
  ⟨fun i j l ↦ by
    have hp := ceProb_pos n
    have hle := ceProb_le n
    rw [ceP_def]; dsimp only
    by_cases hl : l = 1 <;> by_cases hij : i = 1 ∧ j = 1 <;> simp [hl, hij] <;> linarith,
   fun i j ↦ by
    rw [Fin.sum_univ_two, ceP_def]
    by_cases hij : i = 1 ∧ j = 1 <;> simp [hij],
   fun i j l ↦ by
    rw [ceP_def]
    by_cases hl : l = 1 <;> by_cases hij : i = 1 ∧ j = 1 <;> simp [hl, hij, and_comm]⟩

theorem assumption1_ceP (n : ℕ) : Assumption1 (ceP n) ceMu 2 1 := (assumption1_iff _ _ _ _).mpr
  ⟨by norm_num, by norm_num,
   fun l i j k ↦ by
    have hp := ceProb_pos n
    have hle := ceProb_le n
    fin_cases l <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [ceP_def] <;> linarith,
   fun k ↦ by simp [ceMu_def]⟩

theorem edgeMaxProb_ceP (n : ℕ) : edgeMaxProb (ceP n) = 2 * ceProb n := by
  have hp := ceProb_pos n
  refine le_antisymm ((edgeMaxProb_le_iff (ceP n)).mpr fun i j l ↦ ?_) ?_
  · rw [ceP_def, Fin.eq_zero l, Fin.succ_zero_eq_one]; dsimp only
    by_cases hij : i = 1 ∧ j = 1 <;> [simp [hij]; (simp [hij]; linarith)]
  · exact (le_edgeMaxProb (ceP n) 1 1 0).trans_eq' (by simp [ceP_def])

theorem tendsto_ceP_zero : Tendsto (fun n : ℕ ↦ edgeMaxProb (ceP n)) atTop (𝓝 0) := by
  simp_rw [edgeMaxProb_ceP]
  have hpow : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 256] with n hn
  rw [ceProb_eq_rpow hn]

theorem tendsto_ceP_mul_n :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * edgeMaxProb (ceP n)) atTop atTop := by
  simp_rw [edgeMaxProb_ceP]
  have hpow : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 256] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [ceProb_eq_rpow hn]
  calc 2 * (n : ℝ) ^ (3 / 4 : ℝ) = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
        rw [← Real.rpow_add hn_pos]; norm_num
    _ = (n : ℝ) * (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring

theorem tendsto_ceP_div_log_div_n :
    Tendsto (fun n : ℕ ↦ edgeMaxProb (ceP n) / (Real.log n / n)) atTop atTop := by
  refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) ?_
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 256] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have hn_sq : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    have hlog1 : Real.log (Real.sqrt n) ≤ Real.sqrt n - 1 := Real.log_le_sub_one_of_pos hrt_pos
    calc Real.log (n : ℝ) = Real.log (Real.sqrt n ^ 2) := by rw [← hn_sq]
      _ = 2 * Real.log (Real.sqrt n) := by rw [Real.log_pow]; ring
      _ ≤ 2 * Real.sqrt n := by linarith
  have hnum : (n : ℝ) ^ (1 / 4 : ℝ) * Real.log n ≤ (n : ℝ) * (2 * ceProb n) := by
    rw [ceProb_eq_rpow hn]
    have h1 : (n : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.sqrt n) = 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hn_pos]; norm_num
    have h2 : (n : ℝ) * (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) = 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      calc (n : ℝ) * (2 * (n : ℝ) ^ (-(1 / 4 : ℝ)))
          = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
        _ = 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    rw [h2, ← h1]
    exact mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hn_pos.le _)
  rw [edgeMaxProb_ceP, div_div_eq_mul_div, mul_comm (2 * ceProb n) n]
  exact (le_div_iff₀ hlog_pos).mpr hnum

theorem spectralSNR_ceP (n : ℕ) :
    spectralSNR (by decide : 2 ≤ 2) (ceP n) ceMu n = ceProb n ^ 2 / 4 := by
  rw [spectralSNR_def]
  have hval (a b : Fin 2) (hab : a ≠ b) : ∑ j : Fin 2, ((expectedBlockMatrix (ceP n) a j -
      expectedBlockMatrix (ceP n) b j) + (n : ℝ)⁻¹ * ⟪ceMu a - ceMu b, ceMu j⟫) ^ 2 =
      ceProb n ^ 2 / 4 := by
    fin_cases a <;> fin_cases b <;> first
      | exact absurd rfl hab
      | (simp only [ceMu_def, Pi.zero_apply, sub_zero, inner_zero_right, mul_zero, add_zero,
          Fin.sum_univ_two, expectedBlockMatrix_apply, Fin.sum_univ_one, Fin.succ_zero_eq_one,
          ceP_def]; norm_num; ring)
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun p hp ↦ ?_)
  · exact (Finset.inf'_le _ (by decide : ((0, 1) : Fin 2 × Fin 2) ∈ Finset.univ.filter _)).trans_eq
      (hval 0 1 (by decide))
  · exact (hval p.1 p.2 (Finset.mem_filter.mp hp).2).ge

theorem tendsto_n_mul_spectralSNR_ceP :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * spectralSNR (by decide : 2 ≤ 2) (ceP n) ceMu n)
      atTop atTop := by
  simp_rw [spectralSNR_ceP]
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 : ℝ) / 4) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop 256] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [ceProb_eq_rpow hn, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  calc (n : ℝ) ^ (1 / 2 : ℝ) / 4 = ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) / 4 := by
        rw [← Real.rpow_add hn_pos]; norm_num
    _ = (n : ℝ) * ((n : ℝ) ^ (-(1 / 4 : ℝ) * (2 : ℕ)) / 4) := by
        rw [Real.rpow_one]; norm_num; ring

theorem tendsto_ceS_div_n : Tendsto (fun n : ℕ ↦ ceS n / (n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  rw [ceS_def, eq_div_iff hn_pos.ne']
  calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)
      = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num

/-! ### 2. Shared Pairwise-Independent Chebyshev Helper -/

/-- General Chebyshev bound for sums of pairwise-independent finite-variance random variables. -/
theorem chebyshev_pairwise_sum_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) (Z : ι → Ω → ℝ)
    (hMem : ∀ i ∈ s, MemLp (Z i) 2 μ)
    (hInd : (s : Set ι).Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    {m v c : ℝ} (hc : 0 < c) (hm : ∑ i ∈ s, ∫ ω, Z i ω ∂μ = m)
    (hv : ∑ i ∈ s, Var[Z i; μ] ≤ v) :
    μ { ω | c ≤ |∑ i ∈ s, Z i ω - m| } ≤ ENNReal.ofReal (v / c ^ 2) := by
  have hSumMem : MemLp (fun ω ↦ ∑ i ∈ s, Z i ω) 2 μ := by
    simpa only [Finset.sum_apply] using memLp_finsetSum s hMem
  have hE : ∫ ω, ∑ i ∈ s, Z i ω ∂μ = m := by
    rw [integral_finsetSum s fun i hi ↦ (hMem i hi).integrable one_le_two, hm]
  have hV : Var[fun ω ↦ ∑ i ∈ s, Z i ω; μ] = ∑ i ∈ s, Var[Z i; μ] := by
    have hfun : (fun ω ↦ ∑ i ∈ s, Z i ω) = ∑ i ∈ s, Z i := by ext ω; simp
    rw [hfun, variance_sum' hMem]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j hj hne ↦ (hInd hi hj hne.symm).covariance_eq_zero
      (hMem i hi) (hMem j hj)) (fun h ↦ absurd hi h),
      covariance_self (hMem i hi).aemeasurable]
  have hcheb := meas_ge_le_variance_div_sq hSumMem hc
  rw [hE, hV] at hcheb
  exact hcheb.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv (sq_nonneg c)))

/-! ### 3. Degree Estimator Achieves `limsup (misclassificationRate / ceS) ≤ 1` -/

private noncomputable def ceDegEst (n : ℕ) : Estimator 1 2 n 2 := fun A _ i ↦
  if ∑ j ∈ Finset.univ.erase i, A 1 i j ≤ (23 / 20 : ℝ) * n * ceProb n then 0 else 1

private lemma measurable_ceDegEst (n : ℕ) : Measurable (Function.uncurry (ceDegEst n)) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hdeg : Measurable fun p : (Fin 2 → Matrix (Fin n) (Fin n) ℝ) ×
      (Fin n → EuclideanSpace ℝ (Fin 2)) ↦ ∑ j ∈ Finset.univ.erase i, p.1 1 i j :=
    Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ((measurable_pi_apply 1).comp
        measurable_fst))
  exact Measurable.ite (measurableSet_Iic.preimage hdeg) measurable_const measurable_const

private lemma cePrior_small_community_le {n : ℕ} (hn : 256 ≤ n) (i : Fin n) :
    (Measure.pi fun _ : Fin n ↦ (alphaPMF isValidAlpha_ceAlpha).toMeasure)
      { σ : Fin n → Fin 2 |
        ((Finset.univ.erase i |>.filter fun j ↦ σ j = 1).card : ℝ) < (3 / 8 : ℝ) * n } ≤
      ENNReal.ofReal (50 / n) := by
  let ν : Measure (Fin n → Fin 2) :=
    Measure.pi fun _ : Fin n ↦ (alphaPMF isValidAlpha_ceAlpha).toMeasure
  let s : Finset (Fin n) := Finset.univ.erase i
  let Z (j : Fin n) (σ : Fin n → Fin 2) : ℝ := if σ j = 1 then 1 else 0
  have hMem_all (j : Fin n) : MemLp (Z j) 2 ν := MemLp.of_bound
    (measurable_of_finite (Z j)).aestronglyMeasurable 1
    (Eventually.of_forall fun σ ↦ by dsimp [Z]; split_ifs <;> norm_num)
  have hMem j (_ : j ∈ s) : MemLp (Z j) 2 ν := hMem_all j
  have hInd_σ : iIndepFun (fun j (σ : Fin n → Fin 2) ↦ σ j) ν :=
    iIndepFun_pi (X := fun _ : Fin n ↦ id) fun _ ↦ aemeasurable_id
  have hZ_eq (j : Fin n) :
      Z j = (fun a : Fin 2 ↦ if a = 1 then (1 : ℝ) else 0) ∘ (fun σ : Fin n → Fin 2 ↦ σ j) :=
    rfl
  have hInd : (s : Set (Fin n)).Pairwise fun j₁ j₂ ↦ IndepFun (Z j₁) (Z j₂) ν := by
    intro j₁ _ j₂ _ hne
    rw [hZ_eq j₁, hZ_eq j₂]
    exact (hInd_σ.indepFun hne).comp (measurable_of_finite _) (measurable_of_finite _)
  have hMean_j (j : Fin n) : ∫ σ, Z j σ ∂ν = 1 / 2 := by
    have hm := integral_map (μ := ν) (measurable_pi_apply j).aemeasurable
      (f := fun a : Fin 2 ↦ if a = 1 then (1 : ℝ) else 0)
      (measurable_of_finite _).aestronglyMeasurable
    rw [(measurePreserving_eval _ j).map_eq, integral_fintype Integrable.of_finite] at hm
    change ∫ σ, Z j σ ∂ν = 1 / 2
    rw [← hm, Fin.sum_univ_two]
    simp only [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      alphaPMF_apply, smul_eq_mul, ceAlpha_def]
    norm_num
  have hVar_j (j : Fin n) : Var[Z j; ν] ≤ 1 / 2 := by
    refine (variance_le_expectation_sq (hMem_all j).aestronglyMeasurable).trans ?_
    have hsq (σ : Fin n → Fin 2) : Z j σ ^ 2 = Z j σ := by
      dsimp [Z]; split_ifs <;> norm_num
    simp_rw [Pi.pow_apply, hsq, hMean_j]; exact le_rfl
  have hcard : s.card = n - 1 := by simp [s]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm : ∑ j ∈ s, ∫ σ, Z j σ ∂ν = ((n : ℝ) - 1) / 2 := by
    simp_rw [hMean_j, Finset.sum_const, hcard, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have hv : ∑ j ∈ s, Var[Z j; ν] ≤ (n : ℝ) / 2 := by
    calc ∑ j ∈ s, Var[Z j; ν] ≤ ∑ _ ∈ s, (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hVar_j j
      _ = ((n : ℝ) - 1) / 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      _ ≤ (n : ℝ) / 2 := by linarith
  have hcheb := chebyshev_pairwise_sum_le ν s Z hMem hInd (m := ((n : ℝ) - 1) / 2)
    (v := (n : ℝ) / 2) (c := (n : ℝ) / 10) (by positivity) hm hv
  have hsub : { σ : Fin n → Fin 2 |
      ((Finset.univ.erase i |>.filter fun j ↦ σ j = 1).card : ℝ) < (3 / 8 : ℝ) * n } ⊆
      { σ | (n : ℝ) / 10 ≤ |∑ j ∈ s, Z j σ - ((n : ℝ) - 1) / 2| } := by
    intro σ hσ
    change ((s.filter fun j ↦ σ j = 1).card : ℝ) < (3 / 8 : ℝ) * n at hσ
    have hsum_eq : ∑ j ∈ s, Z j σ = ((s.filter fun j ↦ σ j = 1).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by dsimp [Z]; split_ifs <;> simp
    change (n : ℝ) / 10 ≤ |∑ j ∈ s, Z j σ - ((n : ℝ) - 1) / 2|
    rw [hsum_eq, abs_of_nonpos (by
      have : (256 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)]
    have : (256 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [show ((n : ℝ) / 2) / ((n : ℝ) / 10) ^ 2 = 50 / (n : ℝ) by field_simp [hn_pos.ne']; ring]

private lemma graphCond_deg_error_le {n : ℕ} (hn : 256 ≤ n) (i : Fin n) (σ : Fin n → Fin 2)
    (hgood : σ i = 0 ∨
      (3 / 8 : ℝ) * n ≤ ((Finset.univ.erase i |>.filter fun j ↦ σ j = 1).card : ℝ)) :
    graphCondMeasure (isValidEdgeProb_ceP n) σ
      { e | ceDegEst n (adjMatrices 1 n e) (fun _ ↦ 0) i ≠ σ i } ≤
      ENNReal.ofReal (100 / ((n : ℝ) * ceProb n)) := by
  let ν := graphCondMeasure (isValidEdgeProb_ceP n) σ
  let s : Finset (Fin n) := Finset.univ.erase i
  let Y (j : Fin n) (e : UpperPair n → Fin 2) : ℝ := adjMatrices 1 n e 1 i j
  have hMem j (_ : j ∈ s) : MemLp (Y j) 2 ν :=
    MemLp.of_bound (measurable_of_finite (Y j)).aestronglyMeasurable 1
      (Eventually.of_forall fun e ↦ by
        rcases adjMatrices_zero_or_one 1 n e 1 i j with h | h <;> simp [Y, h])
  have hY_eq (j : Fin n) (hj : j ≠ i) :
      Y j = (fun l : Fin 2 ↦ if l = 1 then (1 : ℝ) else 0) ∘
        (fun e : UpperPair n → Fin 2 ↦ e (edgeBetween i j hj)) := by
    ext e; dsimp only [Y, Function.comp_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [adjMatrices_apply_lt 1 n e 1 hij, edgeBetween_def, dite_eq_right (not_lt_of_gt hij)]
    · exact absurd rfl hj
    · rw [adjMatrices_apply_gt 1 n e 1 hji, edgeBetween_def, dite_eq_left hji]
  have hInd_e : iIndepFun (fun u (e : UpperPair n → Fin 2) ↦ e u) ν := by
    rw [show ν = _ from graphCondMeasure_def (isValidEdgeProb_ceP n) σ]
    exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hInd : (s : Set (Fin n)).Pairwise fun j₁ j₂ ↦ IndepFun (Y j₁) (Y j₂) ν := by
    intro j₁ hj₁ j₂ hj₂ hne
    have h1 : j₁ ≠ i := Finset.ne_of_mem_erase hj₁
    have h2 : j₂ ≠ i := Finset.ne_of_mem_erase hj₂
    have hu : edgeBetween i j₁ h1 ≠ edgeBetween i j₂ h2 := fun heq ↦ hne (by
      simpa [otherEnd_edgeBetween] using congrArg (otherEnd i) heq)
    rw [hY_eq j₁ h1, hY_eq j₂ h2]
    exact (hInd_e.indepFun hu).comp (measurable_of_finite _) (measurable_of_finite _)
  have hMean_j j (hj : j ∈ s) : ∫ e, Y j e ∂ν = ceP n (σ i) (σ j) 1 := by
    simpa [Y, (Finset.ne_of_mem_erase hj).symm] using
      integral_graphCondMeasure_adjMatrices (isValidEdgeProb_ceP n) σ 0 i j
  have hVar_j j (hj : j ∈ s) : Var[Y j; ν] ≤ 2 * ceProb n := by
    refine (variance_le_expectation_sq (hMem j hj).aestronglyMeasurable).trans ?_
    have hsq e : Y j e ^ 2 = Y j e := by
      rcases adjMatrices_zero_or_one 1 n e 1 i j with h | h <;> simp [Y, h]
    simp_rw [Pi.pow_apply, hsq, hMean_j j hj]
    simp only [ceP_def, ↓reduceIte]
    split_ifs <;> linarith [ceProb_pos n]
  have hp_pos : 0 < ceProb n := ceProb_pos n
  have hn_pos : (0 : ℝ) < n := by positivity
  have hcard : s.card = n - 1 := by simp [s]
  have hn256 : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : ∑ j ∈ s, ∫ e, Y j e ∂ν = ∑ j ∈ s, ceP n (σ i) (σ j) 1 :=
    Finset.sum_congr rfl hMean_j
  have hv : ∑ j ∈ s, Var[Y j; ν] ≤ 2 * n * ceProb n := by
    calc ∑ j ∈ s, Var[Y j; ν] ≤ ∑ _ ∈ s, (2 * ceProb n) :=
          Finset.sum_le_sum fun j hj ↦ hVar_j j hj
      _ = ((n : ℝ) - 1) * (2 * ceProb n) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      _ ≤ 2 * n * ceProb n := by nlinarith
  have hcheb := chebyshev_pairwise_sum_le ν s Y hMem hInd
    (m := ∑ j ∈ s, ceP n (σ i) (σ j) 1) (v := 2 * n * ceProb n)
    (c := (3 / 20 : ℝ) * n * ceProb n) (by positivity) hm hv
  have hsub : { e : UpperPair n → Fin 2 |
      ceDegEst n (adjMatrices 1 n e) (fun _ ↦ 0) i ≠ σ i } ⊆
      { e | (3 / 20 : ℝ) * n * ceProb n ≤
        |∑ j ∈ s, Y j e - ∑ j ∈ s, ceP n (σ i) (σ j) 1| } := by
    intro e he
    change ceDegEst n (adjMatrices 1 n e) (fun _ ↦ 0) i ≠ σ i at he
    change (3 / 20 : ℝ) * n * ceProb n ≤
      |∑ j ∈ s, Y j e - ∑ j ∈ s, ceP n (σ i) (σ j) 1|
    rcases hgood with h0 | h1
    · have hlt : (23 / 20 : ℝ) * n * ceProb n < ∑ j ∈ s, Y j e := by
        dsimp only [ceDegEst] at he
        split_ifs at he with hdeg
        · exact absurd h0 he.symm
        · exact not_le.mp hdeg
      have hm_eq : ∑ j ∈ s, ceP n (σ i) (σ j) 1 = ((n : ℝ) - 1) * ceProb n := by
        have h0' : ∀ j ∈ s, ceP n (σ i) (σ j) 1 = ceProb n := fun j _ ↦ by
          simp [ceP_def, h0]
        rw [Finset.sum_congr rfl h0', Finset.sum_const, hcard, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hm_eq, abs_of_nonneg (by nlinarith)]; nlinarith
    · by_cases h0 : σ i = 0
      · have hlt : (23 / 20 : ℝ) * n * ceProb n < ∑ j ∈ s, Y j e := by
          dsimp only [ceDegEst] at he
          split_ifs at he with hdeg
          · exact absurd h0 he.symm
          · exact not_le.mp hdeg
        have hm_eq : ∑ j ∈ s, ceP n (σ i) (σ j) 1 = ((n : ℝ) - 1) * ceProb n := by
          have h0' : ∀ j ∈ s, ceP n (σ i) (σ j) 1 = ceProb n := fun j _ ↦ by
            simp [ceP_def, h0]
          rw [Finset.sum_congr rfl h0', Finset.sum_const, hcard, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hm_eq, abs_of_nonneg (by nlinarith)]; nlinarith
      · have h1i : σ i = 1 := by ext; omega
        have hle : ∑ j ∈ s, Y j e ≤ (23 / 20 : ℝ) * n * ceProb n := by
          dsimp only [ceDegEst] at he
          split_ifs at he with hdeg
          · exact hdeg
          · exact absurd h1i he.symm
        have hm_ge : (11 / 8 * (n : ℝ) - 1) * ceProb n ≤ ∑ j ∈ s, ceP n (σ i) (σ j) 1 := by
          have hterm j : ceP n (σ i) (σ j) 1 =
              ceProb n + if σ j = 1 then ceProb n else 0 := by
            simp [ceP_def, h1i]; split_ifs <;> ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Finset.sum_ite, Finset.sum_const_zero,
            add_zero, Finset.sum_const, nsmul_eq_mul]
          nlinarith [h1]
        rw [abs_of_nonpos (by nlinarith)]
        nlinarith
  refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [show (2 * (n : ℝ) * ceProb n) / ((3 / 20 : ℝ) * n * ceProb n) ^ 2 =
      (800 / 9 : ℝ) / ((n : ℝ) * ceProb n) by field_simp [hn_pos.ne', hp_pos.ne']; ring]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem ce_misclassificationRate_limsup_le :
    Filter.limsup (fun n : ℕ ↦
      ((misclassificationRate (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu / ceS n : ℝ) :
        EReal)) atTop ≤ 1 := by
  have hmis_le : ∀ᶠ (n : ℕ) in atTop,
      ((misclassificationRate (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu / ceS n : ℝ) :
        EReal) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (300000 ^ 4)] with n hn
    have hn256 : 256 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by positivity
    have hp_pos : 0 < ceProb n := ceProb_pos n
    have hp_le : ceProb n ≤ 1 := (ceProb_le n).trans (by norm_num)
    have hS_pos : 0 < ceS n := by rw [ceS_def]; positivity
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff, div_le_one hS_pos]
    refine (misclassificationRate_le_expectedMisclassified (isValidEdgeProb_ceP n) ceAlpha ceMu
      1 (ceDegEst n) (measurable_ceDegEst n)).trans ?_
    have := isProbabilityMeasure_clsbmMeasure (n := n) (isValidEdgeProb_ceP n)
      isValidAlpha_ceAlpha ceMu
    let E (i : Fin n) : Set (CLSBMSpace 1 2 n 2) :=
      { ω | ceDegEst n (adjMatrices 1 n ω.2.1) ω.2.2 i ≠ ω.1 i }
    have hEm (i : Fin n) : MeasurableSet (E i) :=
      (Set.toFinite {p : Fin 2 × Fin 2 | p.1 ≠ p.2}).measurableSet.preimage <|
        ((measurable_pi_apply i).comp ((measurable_ceDegEst n).comp
          (((measurable_adjMatrices 1 n).comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp measurable_snd)))).prodMk
          ((measurable_pi_apply i).comp measurable_fst)
    have hsum ω : (misclassifiedCount (1 : Equiv.Perm (Fin 2))
        (ceDegEst n (adjMatrices 1 n ω.2.1) ω.2.2) ω.1 : ℝ) =
        ∑ i : Fin n, (E i).indicator (fun _ ↦ (1 : ℝ)) ω := by
      rw [misclassifiedCount_def, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : ω ∈ E i
      · have h' : ceDegEst n (adjMatrices 1 n ω.2.1) ω.2.2 i ≠ ω.1 i := h
        simp [h, h']
      · have h' : ¬ ceDegEst n (adjMatrices 1 n ω.2.1) ω.2.2 i ≠ ω.1 i := h
        simp [h, h']
    rw [expectedMisclassified_def]; simp_rw [hsum]
    rw [integral_finsetSum Finset.univ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hEm i)]
    have hi_le (i : Fin n) : ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂
        (clsbmMeasure (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu) ≤
        150 / ((n : ℝ) * ceProb n) := by
      rw [show (fun _ : CLSBMSpace 1 2 n 2 ↦ (1 : ℝ)) = 1 from rfl,
        integral_indicator_one (hEm i), Measure.real_def]
      let νPrior : Measure (Fin n → Fin 2) :=
        Measure.pi fun _ : Fin n ↦ (alphaPMF isValidAlpha_ceAlpha).toMeasure
      let G : Set (Fin n → Fin 2) :=
        { σ | (3 / 8 : ℝ) * n ≤ ((Finset.univ.erase i |>.filter fun j ↦ σ j = 1).card : ℝ) }
      have hPrior_bad : νPrior Gᶜ ≤ ENNReal.ofReal (50 / n) := by
        have hG_eq : Gᶜ = { σ : Fin n → Fin 2 |
            ((Finset.univ.erase i |>.filter fun j ↦ σ j = 1).card : ℝ) < (3 / 8 : ℝ) * n } := by
          ext σ; simp [G]
        dsimp only [νPrior]; rw [hG_eq]; exact cePrior_small_community_le hn256 i
      have hPrior_wt (σ : Fin n → Fin 2) :
          ENNReal.ofReal (∏ j : Fin n, ceAlpha (σ j)) = νPrior {σ} := by
        rw [Measure.pi_singleton, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by norm_num [ceAlpha_def]]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), alphaPMF_apply]
      have hterm_le σ : ((graphCondMeasure (isValidEdgeProb_ceP n) σ).prod
          (attrCondMeasure ceMu σ)) { obs | (σ, obs) ∈ E i } ≤
          if σ ∈ G then ENNReal.ofReal (100 / ((n : ℝ) * ceProb n)) else 1 := by
        have hpre : { obs : (UpperPair n → Fin 2) × (Fin n → EuclideanSpace ℝ (Fin 2)) |
            (σ, obs) ∈ E i } =
            { e | ceDegEst n (adjMatrices 1 n e) (fun _ ↦ 0) i ≠ σ i } ×ˢ Set.univ := by
          ext ⟨e, X⟩; simp [E, ceDegEst]
        rw [hpre, Measure.prod_prod, measure_univ, mul_one]
        split_ifs with hσG
        · exact graphCond_deg_error_le hn256 i σ (Or.inr hσG)
        · exact prob_le_one
      have hsum_bad : ∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ G), νPrior {σ} ≤
          ENNReal.ofReal (50 / n) := by
        calc ∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ G), νPrior {σ}
            = νPrior (⋃ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ G), {σ}) := by
              rw [measure_biUnion_finset (fun σ₁ _ σ₂ _ hne ↦ by simp [hne])
                fun _ _ ↦ measurableSet_singleton _]
          _ = νPrior Gᶜ := by congr 1; ext σ; simp
          _ ≤ ENNReal.ofReal (50 / n) := hPrior_bad
      have hsum_tot : (∑ σ : Fin n → Fin 2, νPrior {σ}) = 1 := by
        rw [← measure_biUnion_finset (fun σ₁ _ σ₂ _ hne ↦ by simp [hne])
          fun _ _ ↦ measurableSet_singleton _,
          show (⋃ σ ∈ (Finset.univ : Finset (Fin n → Fin 2)), ({σ} : Set _)) = Set.univ by
            ext; simp,
          measure_univ]
      have hmeas_le : clsbmMeasure (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu (E i) ≤
          ENNReal.ofReal (150 / ((n : ℝ) * ceProb n)) := by
        rw [clsbmMeasure_apply (isValidEdgeProb_ceP n) ceAlpha ceMu (hEm i)]
        calc ∑ σ : Fin n → Fin 2, ENNReal.ofReal (∏ j, ceAlpha (σ j)) *
              ((graphCondMeasure (isValidEdgeProb_ceP n) σ).prod (attrCondMeasure ceMu σ))
                { obs | (σ, obs) ∈ E i }
            ≤ ∑ σ : Fin n → Fin 2, νPrior {σ} *
                (if σ ∈ G then ENNReal.ofReal (100 / ((n : ℝ) * ceProb n)) else 1) := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              rw [hPrior_wt σ]; exact mul_le_mul_of_nonneg_left (hterm_le σ) zero_le
          _ ≤ ∑ σ : Fin n → Fin 2, (νPrior {σ} * ENNReal.ofReal (100 / ((n : ℝ) * ceProb n)) +
                if σ ∉ G then νPrior {σ} else 0) := by
              refine Finset.sum_le_sum fun σ _ ↦ ?_
              by_cases h : σ ∈ G <;> simp [h]
          _ = (∑ σ : Fin n → Fin 2, νPrior {σ}) * ENNReal.ofReal (100 / ((n : ℝ) * ceProb n)) +
                ∑ σ ∈ Finset.univ.filter (fun σ ↦ σ ∉ G), νPrior {σ} := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite,
                Finset.sum_const_zero, add_zero]
          _ ≤ ENNReal.ofReal (100 / ((n : ℝ) * ceProb n)) + ENNReal.ofReal (50 / n) := by
              rw [hsum_tot, one_mul]; exact add_le_add le_rfl hsum_bad
          _ = ENNReal.ofReal (100 / ((n : ℝ) * ceProb n) + 50 / n) :=
              (ENNReal.ofReal_add (by positivity) (by positivity)).symm
          _ ≤ ENNReal.ofReal (150 / ((n : ℝ) * ceProb n)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have : 50 / (n : ℝ) ≤ 50 / ((n : ℝ) * ceProb n) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  (mul_le_of_le_one_right hn_pos.le hp_le)
              rw [show (150 : ℝ) / ((n : ℝ) * ceProb n) =
                100 / ((n : ℝ) * ceProb n) + 50 / ((n : ℝ) * ceProb n) by ring]
              exact add_le_add le_rfl this
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc ∑ i : Fin n, ∫ ω, (E i).indicator (fun _ ↦ (1 : ℝ)) ω ∂
            (clsbmMeasure (n := n) (isValidEdgeProb_ceP n) ceAlpha ceMu)
        ≤ ∑ _ : Fin n, 150 / ((n : ℝ) * ceProb n) := Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = 150 / ceProb n := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
      _ = 150 * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [ceProb_eq_rpow hn256, Real.rpow_neg hn_pos.le, div_inv_eq_mul]
      _ ≤ ceS n := by
          rw [ceS_def]
          have h150 : (150 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
            have hpow : (300000 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
            calc (150 : ℝ) ≤ 300000 := by norm_num
              _ = ((300000 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hpow (by norm_num)
          have hsplit : (n : ℝ) ^ (1 / 2 : ℝ) =
              (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          rw [hsplit]
          exact mul_le_mul_of_nonneg_right h150 (Real.rpow_nonneg hn_pos.le _)
  exact Filter.limsup_le_of_le (h := hmis_le)

/-! ### 4. Small-Weight and Typical-Sample Events with Lower Probability Bounds -/

/-- Small-weight event `{ w : Fin 1 → ℝ | w 0 ∈ [0, (100 n)⁻¹] }`. -/
def ceWSmall (n : ℕ) : Set (Fin 1 → ℝ) := { w | w 0 ∈ Icc 0 ((100 * (n : ℝ))⁻¹) }
theorem ceWSmall_def (n : ℕ) :
    ceWSmall n = { w : Fin 1 → ℝ | w 0 ∈ Icc 0 ((100 * (n : ℝ))⁻¹) } := by rfl

theorem measurableSet_ceWSmall (n : ℕ) : MeasurableSet (ceWSmall n) :=
  measurableSet_Icc.preimage (measurable_pi_apply 0)

theorem weightMeasure_ceWSmall {n : ℕ} (hn : 1 ≤ n) :
    weightMeasure 1 (ceWSmall n) = ENNReal.ofReal ((100 * (n : ℝ))⁻¹) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
  have mp : MeasurePreserving (Function.eval 0) (weightMeasure 1)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [weightMeasure_def]; exact measurePreserving_eval _ 0
  have hsub : Icc (0 : ℝ) ((100 * (n : ℝ))⁻¹) ⊆ Icc 0 1 := by
    intro x hx; refine ⟨hx.1, hx.2.trans ?_⟩
    exact inv_le_one_of_one_le₀ (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith)
  rw [ceWSmall_def, show { w : Fin 1 → ℝ | w 0 ∈ Icc 0 ((100 * (n : ℝ))⁻¹) } =
      Function.eval 0 ⁻¹' Icc 0 ((100 * (n : ℝ))⁻¹) from rfl,
    mp.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc, sub_zero]

/-- Good Gaussian attribute event `ceGoodX n`. -/
def ceGoodX (n : ℕ) : Set (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  { X | (∀ r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i r| ≤ (1 / 100 : ℝ)) ∧
        (∀ r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 - 1| ≤ (1 / 100 : ℝ)) ∧
        |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| ≤ (1 / 100 : ℝ) ∧
        (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) ≤ 24 ∧
        (3 / 4 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| }

theorem ceGoodX_def (n : ℕ) : ceGoodX n =
    { X | (∀ r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i r| ≤ (1 / 100 : ℝ)) ∧
          (∀ r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 - 1| ≤ (1 / 100 : ℝ)) ∧
          |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| ≤ (1 / 100 : ℝ) ∧
          (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) ≤ 24 ∧
          (3 / 4 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| } := by rfl

theorem measurableSet_ceGoodX (n : ℕ) : MeasurableSet (ceGoodX n) := by
  have hc (i : Fin n) (r : Fin 2) :
      Measurable fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) r).measurable.comp (measurable_pi_apply i)
  have hm1 (r : Fin 2) :
      MeasurableSet { X : Fin n → EuclideanSpace ℝ (Fin 2) |
        |(n : ℝ)⁻¹ * ∑ i : Fin n, X i r| ≤ (1 / 100 : ℝ) } :=
    measurableSet_le (_root_.continuous_abs.measurable.comp
      (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ hc i r) _)) measurable_const
  have hm2 (r : Fin 2) :
      MeasurableSet { X : Fin n → EuclideanSpace ℝ (Fin 2) |
        |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 - 1| ≤ (1 / 100 : ℝ) } :=
    measurableSet_le (_root_.continuous_abs.measurable.comp ((Measurable.const_mul
      (Finset.measurable_sum _ fun i _ ↦ (hc i r).pow_const 2) _).sub measurable_const))
      measurable_const
  have hm3 : MeasurableSet { X : Fin n → EuclideanSpace ℝ (Fin 2) |
      |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| ≤ (1 / 100 : ℝ) } :=
    measurableSet_le (_root_.continuous_abs.measurable.comp (Measurable.const_mul
      (Finset.measurable_sum _ fun i _ ↦ (hc i 0).mul (hc i 1)) _)) measurable_const
  have hm4 : MeasurableSet { X : Fin n → EuclideanSpace ℝ (Fin 2) |
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) ≤ 24 } :=
    measurableSet_le (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦
      ((hc i 0).pow_const 4).add ((hc i 1).pow_const 4)) _) measurable_const
  have hm5 : MeasurableSet { X : Fin n → EuclideanSpace ℝ (Fin 2) |
      (3 / 4 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| } :=
    measurableSet_le measurable_const (Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦
      _root_.continuous_abs.measurable.comp (hc i 0)) _)
  rw [ceGoodX_def, show { X : Fin n → EuclideanSpace ℝ (Fin 2) |
      (∀ r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n, X i r| ≤ (1 / 100 : ℝ)) ∧
      (∀ r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 - 1| ≤ (1 / 100 : ℝ)) ∧
      |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| ≤ (1 / 100 : ℝ) ∧
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) ≤ 24 ∧
      (3 / 4 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| } =
      (⋂ r : Fin 2, { X | |(n : ℝ)⁻¹ * ∑ i : Fin n, X i r| ≤ (1 / 100 : ℝ) }) ∩
      (⋂ r : Fin 2, { X | |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 - 1| ≤ (1 / 100 : ℝ) }) ∩
      { X | |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| ≤ (1 / 100 : ℝ) } ∩
      { X | (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) ≤ 24 } ∩
      { X | (3 / 4 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| } by
    ext X; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; tauto]
  exact ((((MeasurableSet.iInter hm1).inter (MeasurableSet.iInter hm2)).inter hm3).inter
    hm4).inter hm5

/-- Canonical i.i.d. `N(0, I_2)` attribute measure on `Fin n → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ceGaussN (n : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi fun _ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1

theorem ceGaussN_def (n : ℕ) :
    ceGaussN n = Measure.pi fun _ ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rfl

private lemma ceGaussN_coord_law (n : ℕ) (i : Fin n) (r : Fin 2) :
    MeasurePreserving (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r)
      (ceGaussN n) (gaussianReal 0 1) := by
  have mp1 : MeasurePreserving (Function.eval i) (ceGaussN n)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [ceGaussN_def]; exact measurePreserving_eval _ i
  have mp2 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 2) ↦ v r)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1) (gaussianReal 0 1) := by
    simpa using measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := r)
  exact mp2.comp mp1

private lemma ceGaussN_coord_moment_stats (n : ℕ) (i : Fin n) (r : Fin 2) :
    MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r) 2 (ceGaussN n) ∧
    (∫ X, X i r ∂(ceGaussN n) = 0) ∧
    Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r; ceGaussN n] = 1 ∧
    MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i r) ^ 2) 2 (ceGaussN n) ∧
    (∫ X, (X i r) ^ 2 ∂(ceGaussN n) = 1) ∧
    Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i r) ^ 2; ceGaussN n] = 2 ∧
    Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i r) ^ 4) (ceGaussN n) ∧
    (∫ X, (X i r) ^ 4 ∂(ceGaussN n) = 3) ∧
    MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ |X i r|) 2 (ceGaussN n) ∧
    (∫ X, |X i r| ∂(ceGaussN n) = Real.sqrt (2 / π)) ∧
    Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ |X i r|; ceGaussN n] ≤ 1 := by
  have mp := ceGaussN_coord_law n i r
  have : IsProbabilityMeasure (ceGaussN n) := by rw [ceGaussN_def]; infer_instance
  have hm1 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hm1_X : MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r) 2 (ceGaussN n) :=
    hm1.comp_measurePreserving mp
  have hint1 : ∫ X, X i r ∂(ceGaussN n) = 0 := by
    have hm := integral_map (μ := ceGaussN n) mp.measurable.aemeasurable (f := fun x : ℝ ↦ x)
      measurable_id.aestronglyMeasurable
    rw [mp.map_eq, integral_id_gaussianReal] at hm
    exact hm.symm
  have hint2 : ∫ X, (X i r) ^ 2 ∂(ceGaussN n) = 1 := by
    have hm := integral_map (μ := ceGaussN n) mp.measurable.aemeasurable (f := fun x : ℝ ↦ x ^ 2)
      (continuous_pow 2).measurable.aestronglyMeasurable
    rw [mp.map_eq, TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one] at hm
    exact hm.symm.trans (by ring)
  have hint4 : ∫ X, (X i r) ^ 4 ∂(ceGaussN n) = 3 := by
    have h := TauCeti.Probability.integral_sub_pow_four_gaussianReal (0 : ℝ) 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at h
    have hm := integral_map (μ := ceGaussN n) mp.measurable.aemeasurable (f := fun x : ℝ ↦ x ^ 4)
      (continuous_pow 4).measurable.aestronglyMeasurable
    rw [mp.map_eq, h] at hm
    exact hm.symm
  have hi4_real : Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
    have h4 := (IsGaussian.memLp_id (gaussianReal (0 : ℝ) 1) 4 (by norm_num)).integrable_norm_rpow
      (by norm_num) (by norm_num)
    refine h4.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num,
      Real.rpow_natCast]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
  have hi4 : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i r) ^ 4) (ceGaussN n) :=
    (mp.integrable_comp (continuous_pow 4).measurable.aestronglyMeasurable).mpr hi4_real
  have hm2_X : MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i r) ^ 2) 2 (ceGaussN n) :=
    (memLp_two_iff_integrable_sq
      ((continuous_pow 2).measurable.comp mp.measurable).aestronglyMeasurable).mpr
      (by simpa [← pow_mul] using hi4)
  have hvar1 : Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r; ceGaussN n] = 1 := by
    rw [variance_eq_sub hm1_X, show ((fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i r) ^ 2) =
      fun X ↦ (X i r) ^ 2 from rfl, hint2, hint1]; norm_num
  have hvar2 : Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i r) ^ 2; ceGaussN n] = 2 := by
    rw [variance_eq_sub hm2_X, show ((fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i r) ^ 2) ^ 2) =
      fun X ↦ (X i r) ^ 4 from funext fun X ↦ by dsimp only [Pi.pow_apply]; ring,
      hint4, hint2]; norm_num
  have hm_abs : MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ |X i r|) 2 (ceGaussN n) :=
    hm1_X.norm
  have hint_abs : ∫ X, |X i r| ∂(ceGaussN n) = Real.sqrt (2 / π) := by
    have hm := integral_map (μ := ceGaussN n) mp.measurable.aemeasurable (f := fun x : ℝ ↦ |x|)
      continuous_abs.measurable.aestronglyMeasurable
    rw [mp.map_eq, TauCeti.Probability.integral_abs_gaussianReal, NNReal.coe_one, mul_one] at hm
    exact hm.symm
  have hvar_abs : Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ |X i r|; ceGaussN n] ≤ 1 := by
    refine (variance_le_expectation_sq hm_abs.aestronglyMeasurable).trans_eq ?_
    simp_rw [Pi.pow_apply, sq_abs, hint2]
  exact ⟨hm1_X, hint1, hvar1, hm2_X, hint2, hvar2, hi4, hint4, hm_abs, hint_abs, hvar_abs⟩

private lemma ceGaussN_cross_moment_stats (n : ℕ) (i : Fin n) :
    MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i 0 * X i 1) 2 (ceGaussN n) ∧
    (∫ X, X i 0 * X i 1 ∂(ceGaussN n) = 0) ∧
    Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i 0 * X i 1; ceGaussN n] = 1 := by
  have : IsProbabilityMeasure (ceGaussN n) := by rw [ceGaussN_def]; infer_instance
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hν_eq : ν = μ₂.map (WithLp.toLp 2) := by
    rw [show ν = multivariateGaussian 0 1 from rfl, multivariateGaussian_zero_one,
      ← map_pi_eq_stdGaussian]
  have mp_toLp : MeasurePreserving (WithLp.toLp 2) μ₂ ν :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable, hν_eq.symm⟩
  have mp_eval : MeasurePreserving (Function.eval i) (ceGaussN n) ν := by
    rw [ceGaussN_def]; exact measurePreserving_eval _ i
  have hInd : IndepFun (fun z : Fin 2 → ℝ ↦ z 0) (fun z ↦ z 1) μ₂ :=
    (iIndepFun_pi (X := fun _ : Fin 2 ↦ id) fun _ ↦ aemeasurable_id).indepFun (by decide)
  have hm_k (k : Fin 2) : MemLp (fun z : Fin 2 → ℝ ↦ z k) 2 μ₂ :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).comp_measurePreserving
      (measurePreserving_eval _ k)
  have hi_k (k : Fin 2) : ∫ z, z k ∂μ₂ = 0 := by
    have hm := integral_map (μ := μ₂)
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) k).measurable.aemeasurable
      (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) k).map_eq,
      integral_id_gaussianReal] at hm
    exact hm.symm
  have hisq_k (k : Fin 2) : ∫ z, z k ^ 2 ∂μ₂ = 1 := by
    have hm := integral_map (μ := μ₂)
      (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) k).measurable.aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).measurable.aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) k).map_eq,
      TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one] at hm
    exact hm.symm.trans (by ring)
  have hint_prod : ∫ v : EuclideanSpace ℝ (Fin 2), v 0 * v 1 ∂ν = 0 := by
    have hm_v : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * v 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.mul
        (PiLp.continuous_apply 2 _ 1).measurable
    have hm := integral_map (μ := μ₂) mp_toLp.measurable.aemeasurable hm_v.aestronglyMeasurable
    rw [mp_toLp.map_eq] at hm
    refine hm.trans ?_
    change ∫ z : Fin 2 → ℝ, ((fun u : Fin 2 → ℝ ↦ u 0) * (fun u : Fin 2 → ℝ ↦ u 1)) z ∂μ₂ = 0
    rw [hInd.integral_mul_eq_mul_integral ((hm_k 0).integrable one_le_two).aestronglyMeasurable
      ((hm_k 1).integrable one_le_two).aestronglyMeasurable, hi_k 0, zero_mul]
  have hint_sq_prod : ∫ v : EuclideanSpace ℝ (Fin 2), (v 0 * v 1) ^ 2 ∂ν = 1 := by
    have hm_v : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 * v 1) ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.mul
        (PiLp.continuous_apply 2 _ 1).measurable).pow_const 2
    have hm := integral_map (μ := μ₂) mp_toLp.measurable.aemeasurable hm_v.aestronglyMeasurable
    rw [mp_toLp.map_eq] at hm
    refine hm.trans ?_
    simp_rw [mul_pow]
    change ∫ z : Fin 2 → ℝ,
      ((fun u : Fin 2 → ℝ ↦ u 0 ^ 2) * (fun u : Fin 2 → ℝ ↦ u 1 ^ 2)) z ∂μ₂ = 1
    have hInd2 : IndepFun (fun z : Fin 2 → ℝ ↦ z 0 ^ 2) (fun z ↦ z 1 ^ 2) μ₂ :=
      hInd.comp (continuous_pow 2).measurable (continuous_pow 2).measurable
    rw [hInd2.integral_mul_eq_mul_integral ((hm_k 0).integrable_sq.aestronglyMeasurable)
      ((hm_k 1).integrable_sq.aestronglyMeasurable), hisq_k 0, hisq_k 1, mul_one]
  have hMem_prod_μ₂ : MemLp (fun z : Fin 2 → ℝ ↦ z 0 * z 1) 2 μ₂ := by
    refine (memLp_two_iff_integrable_sq
      (((measurable_pi_apply 0).mul (measurable_pi_apply 1)).aestronglyMeasurable)).mpr ?_
    simp_rw [mul_pow]
    exact (hInd.comp (continuous_pow 2).measurable (continuous_pow 2).measurable).integrable_mul
      (hm_k 0).integrable_sq (hm_k 1).integrable_sq
  have hMem_prod_ν : MemLp (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * v 1) 2 ν := by
    rw [← mp_toLp.map_eq]
    exact (memLp_map_measure_iff ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).mul
      (PiLp.continuous_apply 2 _ 1)).measurable.aestronglyMeasurable
      mp_toLp.measurable.aemeasurable).mpr (by simpa [Function.comp_def] using hMem_prod_μ₂)
  have hMem_X : MemLp (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i 0 * X i 1) 2 (ceGaussN n) :=
    hMem_prod_ν.comp_measurePreserving mp_eval
  have hint_X : ∫ X, X i 0 * X i 1 ∂(ceGaussN n) = 0 := by
    have hm_v : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 * v 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.mul
        (PiLp.continuous_apply 2 _ 1).measurable
    have hm := integral_map (μ := ceGaussN n) mp_eval.measurable.aemeasurable
      hm_v.aestronglyMeasurable
    rw [mp_eval.map_eq, hint_prod] at hm
    exact hm.symm
  have hint_sq_X : ∫ X, (X i 0 * X i 1) ^ 2 ∂(ceGaussN n) = 1 := by
    have hm_v : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 * v 1) ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.mul
        (PiLp.continuous_apply 2 _ 1).measurable).pow_const 2
    have hm := integral_map (μ := ceGaussN n) mp_eval.measurable.aemeasurable
      hm_v.aestronglyMeasurable
    rw [mp_eval.map_eq, hint_sq_prod] at hm
    exact hm.symm
  have hvar_X :
      Var[fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i 0 * X i 1; ceGaussN n] = 1 := by
    rw [variance_eq_sub hMem_X,
      show ((fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ X i 0 * X i 1) ^ 2) =
        fun X ↦ (X i 0 * X i 1) ^ 2 from rfl,
      hint_sq_X, hint_X]; norm_num
  exact ⟨hMem_X, hint_X, hvar_X⟩

theorem ceGaussN_ceGoodX_ge_half {n : ℕ} (hn : 300000 ≤ n) :
    ENNReal.ofReal (1 / 2) ≤ ceGaussN n (ceGoodX n) := by
  have : IsProbabilityMeasure (ceGaussN n) := by rw [ceGaussN_def]; infer_instance
  have hn_pos : (0 : ℝ) < n := by positivity
  have hInd_X : iIndepFun (fun i (X : Fin n → EuclideanSpace ℝ (Fin 2)) ↦ X i) (ceGaussN n) :=
    ceGaussN_def n ▸ iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hE1 (r : Fin 2) :
      ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i r| } ≤
        ENNReal.ofReal (10000 / n) := by
    let Z (i : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ := X i r
    have hMem i (_ : i ∈ Finset.univ) := (ceGaussN_coord_moment_stats n i r).1
    have hInd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j ↦
        IndepFun (Z i) (Z j) (ceGaussN n) :=
      fun i _ j _ hij ↦ (hInd_X.indepFun hij).comp
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) r).measurable
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) r).measurable
    have hm : ∑ i : Fin n, ∫ X, Z i X ∂(ceGaussN n) = 0 := by
      simp [Z, (ceGaussN_coord_moment_stats n _ r).2.1]
    have hv : ∑ i : Fin n, Var[Z i; ceGaussN n] ≤ n := by
      simp [Z, (ceGaussN_coord_moment_stats n _ r).2.2.1]
    have hcheb := chebyshev_pairwise_sum_le (ceGaussN n) Finset.univ Z hMem hInd
      (m := 0) (v := n) (c := (n : ℝ) / 100) (by positivity) hm hv
    have hsub : { X : Fin n → EuclideanSpace ℝ (Fin 2) |
        (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i r| } ⊆
        { X | (n : ℝ) / 100 ≤ |∑ i : Fin n, Z i X - 0| } := by
      intro X hX; change (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i, X i r| at hX
      change (n : ℝ) / 100 ≤ |∑ i, Z i X - 0|
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul, lt_div_iff₀ hn_pos] at hX
      rw [sub_zero]; linarith
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [show (n : ℝ) / ((n : ℝ) / 100) ^ 2 = 10000 / n by field_simp [hn_pos.ne']; ring]
  have hE2 (r : Fin 2) :
      ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 - 1| } ≤
        ENNReal.ofReal (20000 / n) := by
    let Z (i : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ := (X i r) ^ 2
    have hMem i (_ : i ∈ Finset.univ) := (ceGaussN_coord_moment_stats n i r).2.2.2.1
    have hInd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j ↦
        IndepFun (Z i) (Z j) (ceGaussN n) :=
      fun i _ j _ hij ↦ (hInd_X.indepFun hij).comp
        ((continuous_pow 2).measurable.comp (PiLp.continuous_apply 2 _ r).measurable)
        ((continuous_pow 2).measurable.comp (PiLp.continuous_apply 2 _ r).measurable)
    have hm : ∑ i : Fin n, ∫ X, Z i X ∂(ceGaussN n) = n := by
      simp [Z, (ceGaussN_coord_moment_stats n _ r).2.2.2.2.1]
    have hv : ∑ i : Fin n, Var[Z i; ceGaussN n] ≤ 2 * n := by
      simp [Z, (ceGaussN_coord_moment_stats n _ r).2.2.2.2.2.1]; ring_nf; exact le_rfl
    have hcheb := chebyshev_pairwise_sum_le (ceGaussN n) Finset.univ Z hMem hInd
      (m := n) (v := 2 * n) (c := (n : ℝ) / 100) (by positivity) hm hv
    have hsub : { X : Fin n → EuclideanSpace ℝ (Fin 2) |
        (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 - 1| } ⊆
        { X | (n : ℝ) / 100 ≤ |∑ i : Fin n, Z i X - n| } := by
      intro X hX; change (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i, (X i r) ^ 2 - 1| at hX
      change (n : ℝ) / 100 ≤ |∑ i, Z i X - n|
      have heq : ∑ i : Fin n, Z i X - n = n * ((n : ℝ)⁻¹ * (∑ i, (X i r) ^ 2) - 1) := by
        dsimp [Z]; field_simp [hn_pos.ne']
      rw [heq, abs_mul, abs_of_pos hn_pos]
      nlinarith
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [show (2 * (n : ℝ)) / ((n : ℝ) / 100) ^ 2 = 20000 / n by field_simp [hn_pos.ne']; ring]
  have hE3 : ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| } ≤
      ENNReal.ofReal (10000 / n) := by
    let Z (i : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ := X i 0 * X i 1
    have hMem i (_ : i ∈ Finset.univ) := (ceGaussN_cross_moment_stats n i).1
    have hInd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j ↦
        IndepFun (Z i) (Z j) (ceGaussN n) :=
      fun i _ j _ hij ↦ (hInd_X.indepFun hij).comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.mul
          (PiLp.continuous_apply 2 _ 1).measurable)
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.mul
          (PiLp.continuous_apply 2 _ 1).measurable)
    have hm : ∑ i : Fin n, ∫ X, Z i X ∂(ceGaussN n) = 0 := by
      simp [Z, (ceGaussN_cross_moment_stats n _).2.1]
    have hv : ∑ i : Fin n, Var[Z i; ceGaussN n] ≤ n := by
      simp [Z, (ceGaussN_cross_moment_stats n _).2.2]
    have hcheb := chebyshev_pairwise_sum_le (ceGaussN n) Finset.univ Z hMem hInd
      (m := 0) (v := n) (c := (n : ℝ) / 100) (by positivity) hm hv
    have hsub : { X : Fin n → EuclideanSpace ℝ (Fin 2) |
        (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| } ⊆
        { X | (n : ℝ) / 100 ≤ |∑ i : Fin n, Z i X - 0| } := by
      intro X hX; change (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i, X i 0 * X i 1| at hX
      change (n : ℝ) / 100 ≤ |∑ i, Z i X - 0|
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul, lt_div_iff₀ hn_pos] at hX
      rw [sub_zero]; linarith
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [show (n : ℝ) / ((n : ℝ) / 100) ^ 2 = 10000 / n by field_simp [hn_pos.ne']; ring]
  have hE4 : ceGaussN n { X | (24 : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) } ≤
      ENNReal.ofReal (1 / 4) := by
    let f (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
      (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4)
    have hf_int : Integrable f (ceGaussN n) := (integrable_finsetSum Finset.univ fun i _ ↦
      (ceGaussN_coord_moment_stats n i 0).2.2.2.2.2.2.1.add
        (ceGaussN_coord_moment_stats n i 1).2.2.2.2.2.2.1).const_mul _
    have hf_nn : 0 ≤ᵐ[ceGaussN n] f := Eventually.of_forall fun X ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ by positivity)
    have hf_mean : ∫ X, f X ∂(ceGaussN n) = 6 := by
      dsimp [f]; rw [integral_const_mul]
      have hint_i (i : Fin n) :
          Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦ (X i 0) ^ 4 + (X i 1) ^ 4)
            (ceGaussN n) :=
        (ceGaussN_coord_moment_stats n i 0).2.2.2.2.2.2.1.add
          (ceGaussN_coord_moment_stats n i 1).2.2.2.2.2.2.1
      rw [integral_finsetSum (f := fun i (X : Fin n → EuclideanSpace ℝ (Fin 2)) ↦
        (X i 0) ^ 4 + (X i 1) ^ 4) Finset.univ fun i _ ↦ hint_i i]
      have hterm i : ∫ X, ((X i 0) ^ 4 + (X i 1) ^ 4) ∂(ceGaussN n) = 6 := by
        rw [integral_add (ceGaussN_coord_moment_stats n i 0).2.2.2.2.2.2.1
          (ceGaussN_coord_moment_stats n i 1).2.2.2.2.2.2.1,
          (ceGaussN_coord_moment_stats n i 0).2.2.2.2.2.2.2.1,
          (ceGaussN_coord_moment_stats n i 1).2.2.2.2.2.2.2.1]; norm_num
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    have hmark := mul_meas_ge_le_integral_of_nonneg hf_nn hf_int 24
    rw [hf_mean, Measure.real_def] at hmark
    have hreal : (ceGaussN n { X | (24 : ℝ) ≤ f X }).toReal ≤ 1 / 4 := by linarith
    refine (measure_mono (s := { X | (24 : ℝ) < f X }) (t := { X | (24 : ℝ) ≤ f X })
      fun X (hX : (24 : ℝ) < f X) ↦ show (24 : ℝ) ≤ f X from hX.le).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ceGaussN n) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hE5 : ceGaussN n { X | (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| < (3 / 4 : ℝ) } ≤
      ENNReal.ofReal (625 / n) := by
    let Z (i : Fin n) (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ := |X i 0|
    let m₀ : ℝ := Real.sqrt (2 / π)
    have hMem i (_ : i ∈ Finset.univ) := (ceGaussN_coord_moment_stats n i 0).2.2.2.2.2.2.2.2.1
    have hInd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j ↦
        IndepFun (Z i) (Z j) (ceGaussN n) :=
      fun i _ j _ hij ↦ (hInd_X.indepFun hij).comp
        (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ 0).measurable)
        (continuous_abs.measurable.comp (PiLp.continuous_apply 2 _ 0).measurable)
    have hm : ∑ i : Fin n, ∫ X, Z i X ∂(ceGaussN n) = n * m₀ := by
      simp [Z, m₀, (ceGaussN_coord_moment_stats n _ 0).2.2.2.2.2.2.2.2.2.1]
    have hv : ∑ i : Fin n, Var[Z i; ceGaussN n] ≤ n := by
      calc ∑ i : Fin n, Var[Z i; ceGaussN n] ≤ ∑ _ : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ (ceGaussN_coord_moment_stats n i 0).2.2.2.2.2.2.2.2.2.2
        _ = n := by simp
    have hm₀_gt : (79 / 100 : ℝ) < m₀ := by
      have hpi : π < 3.15 := Real.pi_lt_d2
      have hsq : (79 / 100 : ℝ) ^ 2 < 2 / π := by
        rw [lt_div_iff₀ Real.pi_pos]; nlinarith
      calc (79 / 100 : ℝ) = Real.sqrt ((79 / 100 : ℝ) ^ 2) :=
            (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt (2 / π) := Real.sqrt_lt_sqrt (by positivity) hsq
    have hcheb := chebyshev_pairwise_sum_le (ceGaussN n) Finset.univ Z hMem hInd
      (m := n * m₀) (v := n) (c := (n : ℝ) / 25) (by positivity) hm hv
    have hsub : { X : Fin n → EuclideanSpace ℝ (Fin 2) |
        (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| < (3 / 4 : ℝ) } ⊆
        { X | (n : ℝ) / 25 ≤ |∑ i : Fin n, Z i X - n * m₀| } := by
      intro X hX; change (n : ℝ)⁻¹ * ∑ i, |X i 0| < 3 / 4 at hX
      change (n : ℝ) / 25 ≤ |∑ i, Z i X - n * m₀|
      have hsum_lt : ∑ i : Fin n, Z i X < (3 / 4 : ℝ) * n := by
        rw [inv_mul_lt_iff₀ hn_pos] at hX; linarith
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [show (n : ℝ) / ((n : ℝ) / 25) ^ 2 = 625 / n by field_simp [hn_pos.ne']; ring]
  have hcov : (ceGoodX n)ᶜ ⊆
      { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0| } ∪
      { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 1| } ∪
      { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i 0) ^ 2 - 1| } ∪
      { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i 1) ^ 2 - 1| } ∪
      { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| } ∪
      { X | (24 : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) } ∪
      { X | (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| < (3 / 4 : ℝ) } := by
    intro X hX
    rw [Set.mem_compl_iff, ceGoodX_def] at hX
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨h10, h11⟩, h20⟩, h21⟩, h3⟩, h4⟩, h5⟩
    exact hX ⟨fun r ↦ by fin_cases r <;> assumption, fun r ↦ by fin_cases r <;> assumption,
      h3, h4, h5⟩
  have hcomp_le : ceGaussN n (ceGoodX n)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have hbad_sum : (10000 / (n : ℝ)) + (10000 / n) + (20000 / n) + (20000 / n) +
        (10000 / n) + (1 / 4) + (625 / n) ≤ 1 / 2 := by
      have hn3 : (300000 : ℝ) ≤ n := by exact_mod_cast hn
      have h70 : (70625 : ℝ) / n ≤ 70625 / 300000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3
      rw [show (10000 / (n : ℝ)) + (10000 / n) + (20000 / n) + (20000 / n) +
        (10000 / n) + (1 / 4) + (625 / n) = 70625 / n + 1 / 4 by ring]
      linarith
    calc ceGaussN n (ceGoodX n)ᶜ
        ≤ ceGaussN n ({ X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0| } ∪
            { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 1| } ∪
            { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i 0) ^ 2 - 1| } ∪
            { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i 1) ^ 2 - 1| } ∪
            { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| } ∪
            { X | (24 : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) } ∪
            { X | (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| < (3 / 4 : ℝ) }) := measure_mono hcov
      _ ≤ ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0| } +
            ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 1| } +
            ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i 0) ^ 2 - 1| } +
            ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, (X i 1) ^ 2 - 1| } +
            ceGaussN n { X | (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, X i 0 * X i 1| } +
            ceGaussN n { X | (24 : ℝ) < (n : ℝ)⁻¹ * ∑ i : Fin n, ((X i 0) ^ 4 + (X i 1) ^ 4) } +
            ceGaussN n { X | (n : ℝ)⁻¹ * ∑ i : Fin n, |X i 0| < (3 / 4 : ℝ) } := by
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
          exact measure_union_le _ _
      _ ≤ ENNReal.ofReal (10000 / n) + ENNReal.ofReal (10000 / n) +
            ENNReal.ofReal (20000 / n) + ENNReal.ofReal (20000 / n) +
            ENNReal.ofReal (10000 / n) + ENNReal.ofReal (1 / 4) +
            ENNReal.ofReal (625 / n) :=
          add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (hE1 0) (hE1 1)) (hE2 0)) (hE2 1)) hE3) hE4) hE5
      _ = ENNReal.ofReal ((10000 / (n : ℝ)) + (10000 / n) + (20000 / n) + (20000 / n) +
            (10000 / n) + (1 / 4) + (625 / n)) := by
          repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hbad_sum
  have htot : ceGaussN n (ceGoodX n) + ceGaussN n (ceGoodX n)ᶜ = 1 :=
    (measure_add_measure_compl (measurableSet_ceGoodX n)).trans measure_univ
  have hone : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hle : ceGaussN n (ceGoodX n) + ENNReal.ofReal (1 / 2) ≥
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := hone
      _ = ceGaussN n (ceGoodX n) + ceGaussN n (ceGoodX n)ᶜ := htot.symm
      _ ≤ ceGaussN n (ceGoodX n) + ENNReal.ofReal (1 / 2) := add_le_add le_rfl hcomp_le
  exact ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top |>.mp hle

/-- Typical community assignment event `ceGoodSigma n X`. -/
def ceGoodSigma (n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin 2)) : Set (Fin n → Fin 2) :=
  { σ | (∀ k : Fin 2, |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = k).card : ℝ) -
          1 / 2| ≤ (1 / 100 : ℝ)) ∧
        (∀ k r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n,
          ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r| ≤ (1 / 50 : ℝ)) }

theorem ceGoodSigma_def (n : ℕ) (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ceGoodSigma n X =
    { σ | (∀ k : Fin 2, |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = k).card : ℝ) -
            1 / 2| ≤ (1 / 100 : ℝ)) ∧
          (∀ k r : Fin 2, |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ((if σ i = k then (1 : ℝ) else 0) - 1 / 2) * X i r| ≤ (1 / 50 : ℝ)) } := by rfl

/-- Uniform prior measure `cePriorMeasure n` on `Fin n → Fin 2`. -/
noncomputable def cePriorMeasure (n : ℕ) : Measure (Fin n → Fin 2) :=
  Measure.pi fun _ ↦ (alphaPMF isValidAlpha_ceAlpha).toMeasure

theorem cePriorMeasure_def (n : ℕ) :
    cePriorMeasure n = Measure.pi fun _ : Fin n ↦ (alphaPMF isValidAlpha_ceAlpha).toMeasure := by
  rfl

theorem cePriorMeasure_ceGoodSigma_ge_half {n : ℕ} (hn : 300000 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : X ∈ ceGoodX n) :
    ENNReal.ofReal (1 / 2) ≤ cePriorMeasure n (ceGoodSigma n X) := by
  have : IsProbabilityMeasure (cePriorMeasure n) := by rw [cePriorMeasure_def]; infer_instance
  have hn_pos : (0 : ℝ) < n := by positivity
  have hInd_σ : iIndepFun (fun i (σ : Fin n → Fin 2) ↦ σ i) (cePriorMeasure n) :=
    cePriorMeasure_def n ▸ iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hE_sz : cePriorMeasure n { σ : Fin n → Fin 2 | (1 / 100 : ℝ) <
      |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = 0).card : ℝ) - 1 / 2| } ≤
      ENNReal.ofReal (2500 / n) := by
    let Z (i : Fin n) (σ : Fin n → Fin 2) : ℝ := if σ i = 0 then 1 else 0
    have hMem i (_ : i ∈ Finset.univ) : MemLp (Z i) 2 (cePriorMeasure n) := MemLp.of_bound
      (measurable_of_finite (Z i)).aestronglyMeasurable 1
      (Eventually.of_forall fun σ ↦ by dsimp [Z]; split_ifs <;> norm_num)
    have hZ_eq (i : Fin n) :
        Z i = (fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0) ∘
          (fun σ : Fin n → Fin 2 ↦ σ i) := rfl
    have hInd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j ↦
        IndepFun (Z i) (Z j) (cePriorMeasure n) := by
      intro i _ j _ hij
      rw [hZ_eq i, hZ_eq j]
      exact (hInd_σ.indepFun hij).comp (measurable_of_finite _) (measurable_of_finite _)
    have hMean i : ∫ σ, Z i σ ∂(cePriorMeasure n) = 1 / 2 := by
      have hm := integral_map (μ := cePriorMeasure n) (measurable_pi_apply i).aemeasurable
        (f := fun a : Fin 2 ↦ if a = 0 then (1 : ℝ) else 0)
        (measurable_of_finite _).aestronglyMeasurable
      rw [cePriorMeasure_def, (measurePreserving_eval _ i).map_eq,
        integral_fintype Integrable.of_finite] at hm
      change ∫ σ, Z i σ ∂(cePriorMeasure n) = 1 / 2
      rw [cePriorMeasure_def, ← hm, Fin.sum_univ_two]
      simp only [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        alphaPMF_apply, smul_eq_mul, ceAlpha_def,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hVar i : Var[Z i; cePriorMeasure n] ≤ 1 / 4 := by
      rw [variance_eq_integral (hMem i (Finset.mem_univ i)).aemeasurable, hMean i]
      have hsq σ : (Z i σ - 1 / 2) ^ 2 = 1 / 4 := by dsimp [Z]; split_ifs <;> norm_num
      simp_rw [hsq, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]; exact le_rfl
    have hm : ∑ i : Fin n, ∫ σ, Z i σ ∂(cePriorMeasure n) = (n : ℝ) / 2 := by
      simp_rw [hMean, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hv : ∑ i : Fin n, Var[Z i; cePriorMeasure n] ≤ (n : ℝ) / 4 := by
      calc ∑ i : Fin n, Var[Z i; cePriorMeasure n] ≤ ∑ _ : Fin n, (1 / 4 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ hVar i
        _ = (n : ℝ) / 4 := by simp; ring
    have hcheb := chebyshev_pairwise_sum_le (cePriorMeasure n) Finset.univ Z hMem hInd
      (m := (n : ℝ) / 2) (v := (n : ℝ) / 4) (c := (n : ℝ) / 100) (by positivity) hm hv
    have hsub : { σ : Fin n → Fin 2 | (1 / 100 : ℝ) <
        |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = 0).card : ℝ) - 1 / 2| } ⊆
        { σ | (n : ℝ) / 100 ≤ |∑ i : Fin n, Z i σ - (n : ℝ) / 2| } := by
      intro σ hσ
      change (1 / 100 : ℝ) < |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i ↦ σ i = 0).card : ℝ) - 1 / 2|
        at hσ
      change (n : ℝ) / 100 ≤ |∑ i : Fin n, Z i σ - (n : ℝ) / 2|
      have hsum_eq : ∑ i : Fin n, Z i σ = ((Finset.univ.filter fun i ↦ σ i = 0).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by dsimp [Z]; split_ifs <;> simp
      have hmul_eq : ∑ i : Fin n, Z i σ - (n : ℝ) / 2 =
          (n : ℝ) * ((n : ℝ)⁻¹ * ((Finset.univ.filter fun i ↦ σ i = 0).card : ℝ) - 1 / 2) := by
        rw [hsum_eq]; field_simp [hn_pos.ne']
      rw [hmul_eq, abs_mul, abs_of_pos hn_pos]; nlinarith
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [show ((n : ℝ) / 4) / ((n : ℝ) / 100) ^ 2 = 2500 / n by field_simp [hn_pos.ne']; ring]
  have hE_proj (r : Fin 2) : cePriorMeasure n { σ : Fin n → Fin 2 | (1 / 50 : ℝ) <
      |(n : ℝ)⁻¹ * ∑ i : Fin n, ((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i r| } ≤
      ENNReal.ofReal (1250 / n) := by
    let Z (i : Fin n) (σ : Fin n → Fin 2) : ℝ :=
      ((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i r
    have hMem i (_ : i ∈ Finset.univ) : MemLp (Z i) 2 (cePriorMeasure n) := MemLp.of_bound
      (measurable_of_finite (Z i)).aestronglyMeasurable |X i r|
      (Eventually.of_forall fun σ ↦ by
        dsimp [Z]
        change |((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i r| ≤ |X i r|
        rw [abs_mul]; split_ifs
        · norm_num; linarith [abs_nonneg (X i r)]
        · norm_num; linarith [abs_nonneg (X i r)])
    have hZ_eq (i : Fin n) :
        Z i = (fun a : Fin 2 ↦ ((if a = 0 then (1 : ℝ) else 0) - 1 / 2) * X i r) ∘
          (fun σ : Fin n → Fin 2 ↦ σ i) := rfl
    have hInd : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise fun i j ↦
        IndepFun (Z i) (Z j) (cePriorMeasure n) := by
      intro i _ j _ hij
      rw [hZ_eq i, hZ_eq j]
      exact (hInd_σ.indepFun hij).comp (measurable_of_finite _) (measurable_of_finite _)
    have hMean i : ∫ σ, Z i σ ∂(cePriorMeasure n) = 0 := by
      have hm := integral_map (μ := cePriorMeasure n) (measurable_pi_apply i).aemeasurable
        (f := fun a : Fin 2 ↦ ((if a = 0 then (1 : ℝ) else 0) - 1 / 2) * X i r)
        (measurable_of_finite _).aestronglyMeasurable
      rw [cePriorMeasure_def, (measurePreserving_eval _ i).map_eq,
        integral_fintype Integrable.of_finite] at hm
      change ∫ σ, Z i σ ∂(cePriorMeasure n) = 0
      rw [cePriorMeasure_def, ← hm, Fin.sum_univ_two]
      simp only [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        alphaPMF_apply, smul_eq_mul, ceAlpha_def,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hVar i : Var[Z i; cePriorMeasure n] ≤ (1 / 4 : ℝ) * (X i r) ^ 2 := by
      rw [variance_eq_integral (hMem i (Finset.mem_univ i)).aemeasurable, hMean i]
      simp_rw [sub_zero]
      have hsq σ : Z i σ ^ 2 = (1 / 4 : ℝ) * (X i r) ^ 2 := by
        dsimp [Z]; split_ifs <;> ring
      simp_rw [hsq, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]; exact le_rfl
    have hsum_sq : (n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2 ≤ 2 := by
      rw [ceGoodX_def] at hX
      have := hX.2.1 r
      rw [abs_le] at this; linarith
    have hm : ∑ i : Fin n, ∫ σ, Z i σ ∂(cePriorMeasure n) = 0 := by simp [hMean]
    have hv : ∑ i : Fin n, Var[Z i; cePriorMeasure n] ≤ (n : ℝ) / 2 := by
      calc ∑ i : Fin n, Var[Z i; cePriorMeasure n]
          ≤ ∑ i : Fin n, (1 / 4 : ℝ) * (X i r) ^ 2 := Finset.sum_le_sum fun i _ ↦ hVar i
        _ = (1 / 4 : ℝ) * (n * ((n : ℝ)⁻¹ * ∑ i : Fin n, (X i r) ^ 2)) := by
            rw [← Finset.mul_sum]; field_simp [hn_pos.ne']
        _ ≤ (1 / 4 : ℝ) * (n * 2) := by
            gcongr
        _ = (n : ℝ) / 2 := by ring
    have hcheb := chebyshev_pairwise_sum_le (cePriorMeasure n) Finset.univ Z hMem hInd
      (m := 0) (v := (n : ℝ) / 2) (c := (n : ℝ) / 50) (by positivity) hm hv
    have hsub : { σ : Fin n → Fin 2 | (1 / 50 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n, Z i σ| } ⊆
        { σ | (n : ℝ) / 50 ≤ |∑ i : Fin n, Z i σ - 0| } := by
      intro σ hσ; change (1 / 50 : ℝ) < |(n : ℝ)⁻¹ * ∑ i, Z i σ| at hσ
      change (n : ℝ) / 50 ≤ |∑ i, Z i σ - 0|
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul, lt_div_iff₀ hn_pos] at hσ
      rw [sub_zero]; linarith
    refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [show ((n : ℝ) / 2) / ((n : ℝ) / 50) ^ 2 = 1250 / n by field_simp [hn_pos.ne']; ring]
  have hcov : (ceGoodSigma n X)ᶜ ⊆
      { σ : Fin n → Fin 2 | (1 / 100 : ℝ) <
        |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = 0).card : ℝ) - 1 / 2| } ∪
      { σ : Fin n → Fin 2 | (1 / 50 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n,
        ((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i 0| } ∪
      { σ : Fin n → Fin 2 | (1 / 50 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n,
        ((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i 1| } := by
    intro σ hσ; rw [Set.mem_compl_iff, ceGoodSigma_def] at hσ
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    rcases hnot with ⟨⟨hsz0, hp0⟩, hp1⟩
    have hpart (σ : Fin n → Fin 2) :
        ((Finset.univ.filter fun i : Fin n ↦ σ i = 0).card : ℝ) +
          ((Finset.univ.filter fun i : Fin n ↦ σ i = 1).card : ℝ) = n := by
      have hd : Disjoint (Finset.univ.filter fun i : Fin n ↦ σ i = 0)
          (Finset.univ.filter fun i : Fin n ↦ σ i = 1) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by simp [h0] at h1
      have hu : (Finset.univ.filter fun i : Fin n ↦ σ i = 0) ∪
          (Finset.univ.filter fun i : Fin n ↦ σ i = 1) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h : σ i = 0
        · left; exact h
        · right; omega
      exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (by rw [hu, Finset.card_fin])
    have hsz1 : |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = 1).card : ℝ) - 1 / 2| ≤
        (1 / 100 : ℝ) := by
      have heq : (n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = 1).card : ℝ) - 1 / 2 =
          -((n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = 0).card : ℝ) - 1 / 2) := by
        have := hpart σ; field_simp [hn_pos.ne']; linarith
      rw [heq, abs_neg]; exact hsz0
    have hproj1 (r : Fin 2) : |(n : ℝ)⁻¹ * ∑ i : Fin n,
        ((if σ i = 1 then (1 : ℝ) else 0) - 1 / 2) * X i r| ≤ (1 / 50 : ℝ) := by
      have heq : (∑ i : Fin n, ((if σ i = 1 then (1 : ℝ) else 0) - 1 / 2) * X i r) =
          -(∑ i : Fin n, ((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i r) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : σ i = 0
        · simp [h]; norm_num
        · have h1 : σ i = 1 := by omega
          simp [h1]; norm_num
      rw [heq, mul_neg, abs_neg]; fin_cases r <;> [exact hp0; exact hp1]
    refine hσ ⟨fun k ↦ by fin_cases k <;> [exact hsz0; exact hsz1], fun k r ↦ ?_⟩
    fin_cases k
    · fin_cases r <;> [exact hp0; exact hp1]
    · exact hproj1 r
  have hcomp_le : cePriorMeasure n (ceGoodSigma n X)ᶜ ≤ ENNReal.ofReal (1 / 2) := by
    have h5000 : 2500 / (n : ℝ) + 1250 / n + 1250 / n ≤ 1 / 2 := by
      have hn3 : (300000 : ℝ) ≤ n := by exact_mod_cast hn
      have h5 : (5000 : ℝ) / n ≤ 5000 / 300000 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3
      rw [show (2500 : ℝ) / n + 1250 / n + 1250 / n = 5000 / n by ring]; linarith
    calc cePriorMeasure n (ceGoodSigma n X)ᶜ
        ≤ cePriorMeasure n _ := measure_mono hcov
      _ ≤ cePriorMeasure n { σ : Fin n → Fin 2 | (1 / 100 : ℝ) <
            |(n : ℝ)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ σ i = 0).card : ℝ) - 1 / 2| } +
          cePriorMeasure n { σ : Fin n → Fin 2 | (1 / 50 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i 0| } +
          cePriorMeasure n { σ : Fin n → Fin 2 | (1 / 50 : ℝ) < |(n : ℝ)⁻¹ * ∑ i : Fin n,
            ((if σ i = 0 then (1 : ℝ) else 0) - 1 / 2) * X i 1| } :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ ENNReal.ofReal (2500 / n) + ENNReal.ofReal (1250 / n) + ENNReal.ofReal (1250 / n) :=
          add_le_add (add_le_add hE_sz (hE_proj 0)) (hE_proj 1)
      _ = ENNReal.ofReal (2500 / (n : ℝ) + 1250 / n + 1250 / n) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h5000
  have htot : cePriorMeasure n (ceGoodSigma n X) + cePriorMeasure n (ceGoodSigma n X)ᶜ = 1 :=
    (measure_add_measure_compl (Set.toFinite (ceGoodSigma n X)).measurableSet).trans measure_univ
  have hone : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hle : cePriorMeasure n (ceGoodSigma n X) + ENNReal.ofReal (1 / 2) ≥
      ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
    calc ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := hone
      _ = cePriorMeasure n (ceGoodSigma n X) + cePriorMeasure n (ceGoodSigma n X)ᶜ :=
          htot.symm
      _ ≤ cePriorMeasure n (ceGoodSigma n X) + ENNReal.ofReal (1 / 2) :=
          add_le_add le_rfl hcomp_le
  exact ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top |>.mp hle

end Papers.arxiv_2501_11139

