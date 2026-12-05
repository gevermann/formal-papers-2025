module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Jonathan Chapman, "Large-order
   perturbation theory of linear eigenvalue problems", arXiv:2509.14763,
   https://arxiv.org/abs/2509.14763. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14763.TwoSingularitiesBranchLoc

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Singulant-Coordinate Kernels and Darboux Coefficient Bounds (`arXiv:2509.14763`, Section 5)

Constructs the `z`-plane Taylor operator `tsTaylorCoeff` and holomorphic differential-operator
kernels `tsP2`, `tsXoZ`, `tsPsi`, `tsA1`, `tsA1Tilde`, and `tsA0` on `tsShrunkPacMan b c`, and
proves their Darboux Taylor coefficient bounds at `z = 0` via `pacMan_iteratedDeriv_bound`.
-/

public section

noncomputable section

open Complex Filter Finset Function Metric MeasureTheory Set Topology
open scoped Interval NNReal Real

namespace Papers.arxiv_2509_14763

/-! ### Taylor coefficient operator at `z = 0` and algebraic calculus -/

/-- Normalized `k`-th Taylor coefficient `f^{(k)}(0) / k!` at `z = 0`. -/
def tsTaylorCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k f 0 / (k.factorial : ℂ)

theorem tsTaylorCoeff_def (f : ℂ → ℂ) (k : ℕ) :
    tsTaylorCoeff f k = iteratedDeriv k f 0 / (k.factorial : ℂ) := by
  rw [tsTaylorCoeff]

@[simp]
theorem tsTaylorCoeff_zero_idx (f : ℂ → ℂ) : tsTaylorCoeff f 0 = f 0 := by
  simp [tsTaylorCoeff]

theorem tsTaylorCoeff_const (a : ℂ) (k : ℕ) :
    tsTaylorCoeff (fun _ ↦ a) k = if k = 0 then a else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [tsTaylorCoeff, iteratedDeriv_const, hk]

theorem tsTaylorCoeff_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    tsTaylorCoeff (fun z ↦ f z + g z) k = tsTaylorCoeff f k + tsTaylorCoeff g k := by
  simp only [tsTaylorCoeff]
  have h : (fun z ↦ f z + g z) = f + g := rfl
  rw [h, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

theorem tsTaylorCoeff_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    tsTaylorCoeff (fun z ↦ f z - g z) k = tsTaylorCoeff f k - tsTaylorCoeff g k := by
  simp only [tsTaylorCoeff]
  have h : (fun z ↦ f z - g z) = f - g := rfl
  rw [h, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem tsTaylorCoeff_neg {f : ℂ → ℂ} (k : ℕ) :
    tsTaylorCoeff (fun z ↦ -f z) k = -tsTaylorCoeff f k := by
  simp only [tsTaylorCoeff]
  have h : (fun z ↦ -f z) = -f := rfl
  rw [h, iteratedDeriv_neg, neg_div]

theorem tsTaylorCoeff_const_mul {f : ℂ → ℂ} (a : ℂ) (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    tsTaylorCoeff (fun z ↦ a * f z) k = a * tsTaylorCoeff f k := by
  simp only [tsTaylorCoeff, iteratedDeriv_const_mul a hf.contDiffAt, mul_div_assoc]

theorem tsTaylorCoeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) (k : ℕ) :
    tsTaylorCoeff (fun z ↦ ∑ i ∈ s, f i z) k = ∑ i ∈ s, tsTaylorCoeff (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [tsTaylorCoeff_const]
  | @insert a s ha ih =>
    have ha_an : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hs_an : AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, f i z) 0 := by
      have h1 : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      clear ha_an hf ih ha
      induction s using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | @insert b t hb iht =>
        have hb_an := h1 b (Finset.mem_insert_self b t)
        have ht_an := iht (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
        have hsum : (fun z ↦ ∑ i ∈ insert b t, f i z) = fun z ↦ f b z + ∑ i ∈ t, f i z := by
          ext z; exact Finset.sum_insert hb
        rw [hsum]
        exact hb_an.add ht_an
    have hrew : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hrew, tsTaylorCoeff_add ha_an hs_an, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

theorem tsTaylorCoeff_deriv (f : ℂ → ℂ) (k : ℕ) :
    tsTaylorCoeff (deriv f) k = ((k + 1 : ℕ) : ℂ) * tsTaylorCoeff f (k + 1) := by
  simp only [tsTaylorCoeff, ← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hfac]

theorem tsTaylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : ℕ) :
    tsTaylorCoeff (fun z ↦ f z * g z) k =
      ∑ r ∈ Finset.range (k + 1), tsTaylorCoeff f r * tsTaylorCoeff g (k - r) := by
  simp only [tsTaylorCoeff]
  have hfg : (fun z ↦ f z * g z) = f * g := rfl
  rw [hfg, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hchoose : (k.choose r : ℂ) * (r.factorial : ℂ) * ((k - r).factorial : ℂ) =
      (k.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr_le
  have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hkrf : ((k - r).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - r))
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch_ne : (k.choose r : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hchoose
    exact hkf hchoose.symm
  rw [← hchoose]
  field_simp [hrf, hkrf, hch_ne]

theorem tsTaylorCoeff_mul_id {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    tsTaylorCoeff (fun z ↦ z * f z) (k + 1) = tsTaylorCoeff f k := by
  have hid_an : AnalyticAt ℂ (fun z : ℂ ↦ z) 0 := analyticAt_id
  rw [tsTaylorCoeff_mul hid_an hf (k + 1)]
  have hid0 : tsTaylorCoeff (fun z : ℂ ↦ z) 0 = 0 := by simp
  have hid1 : tsTaylorCoeff (fun z : ℂ ↦ z) 1 = 1 := by
    simp [tsTaylorCoeff, iteratedDeriv_succ]
  have hid_ge2 : ∀ r : ℕ, 2 ≤ r → tsTaylorCoeff (fun z : ℂ ↦ z) r = 0 := by
    intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    rw [tsTaylorCoeff, iteratedDeriv_succ', iteratedDeriv_succ']
    simp
  rw [Finset.sum_range_succ', hid0, zero_mul, add_zero]
  rw [Finset.sum_range_succ', hid1, one_mul, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
  have hzero : ∑ x ∈ Finset.range k,
      tsTaylorCoeff (fun z ↦ z) (x + 1 + 1) * tsTaylorCoeff f (k + 1 - (x + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [hid_ge2 (x + 2) (by omega), zero_mul]
  rw [hzero, zero_add]

theorem tsTaylorCoeff_dslope {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    tsTaylorCoeff (dslope f 0) k = tsTaylorCoeff f (k + 1) := by
  have hd_an : AnalyticAt ℂ (dslope f 0) 0 := by
    obtain ⟨r, hr, hball⟩ := hf.exists_ball_analyticOnNhd
    have hdiff : DifferentiableOn ℂ f (Metric.ball 0 r) :=
      fun z hz ↦ (hball z hz).differentiableAt.differentiableWithinAt
    have hd_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 r) :=
      (Complex.differentiableOn_dslope (Metric.ball_mem_nhds 0 hr)).mpr hdiff
    exact hd_diff.analyticAt (Metric.ball_mem_nhds 0 hr)
  have hrel : (fun z ↦ z * dslope f 0 z) = fun z ↦ f z - f 0 := by
    ext z
    simpa [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z
  rw [← tsTaylorCoeff_mul_id hd_an k, hrel, tsTaylorCoeff_sub hf analyticAt_const (k + 1),
    tsTaylorCoeff_const]
  simp

theorem tsTaylorCoeff_congr_nhds {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) :
    tsTaylorCoeff f k = tsTaylorCoeff g k := by
  simp only [tsTaylorCoeff, h.iteratedDeriv_eq]

theorem tsTaylorCoeff_pow_vanish {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf0 : f 0 = 0) :
    ∀ m k : ℕ, k < m → tsTaylorCoeff (fun z ↦ f z ^ m) k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    have hpow : (fun z ↦ f z ^ (m + 1)) = fun z ↦ f z * f z ^ m := by
      ext z; rw [pow_succ']
    have hfpow : AnalyticAt ℂ (fun z ↦ f z ^ m) 0 := hf.pow m
    rw [hpow, tsTaylorCoeff_mul hf hfpow k]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [tsTaylorCoeff_zero_idx, hf0, zero_mul]
    · have hr_lt : r < k + 1 := Finset.mem_range.mp hr
      have hkr : k - r < m := by omega
      rw [ih (k - r) hkr, mul_zero]

theorem tsTaylorCoeff_inv_sub_pow {χ : ℂ} (hχ : χ ≠ 0) {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    tsTaylorCoeff (fun z ↦ (χ - z) ^ (-((m : ℤ)))) k =
      ((Real.Gamma (m + k) / (Real.Gamma m * k.factorial) : ℝ) : ℂ) / χ ^ (m + k) := by
  induction k generalizing m with
  | zero =>
    simp only [tsTaylorCoeff_zero_idx, sub_zero, zpow_neg, zpow_natCast,
      Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    have hgm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr hm)).ne'
    rw [div_self hgm, Complex.ofReal_one, one_div]
  | succ k ih =>
    have hderiv_eq : ∀ᶠ z in 𝓝 (0 : ℂ),
        deriv (fun w ↦ (χ - w) ^ (-((m : ℤ)))) z =
          (m : ℂ) * (χ - z) ^ (-(((m + 1 : ℕ) : ℤ))) := by
      have hop : IsOpen {z : ℂ | χ - z ≠ 0} :=
        isOpen_ne.preimage (continuous_const.sub continuous_id)
      filter_upwards [hop.mem_nhds (by simpa using hχ)] with z hz
      have hsub : HasDerivAt (fun w : ℂ ↦ χ - w) (-1) z :=
        ((hasDerivAt_const z χ).sub (hasDerivAt_id' z)).congr_deriv (by ring)
      have hzpow := (hasDerivAt_zpow (-((m : ℤ))) (χ - z) (Or.inl hz)).comp z hsub
      refine (hzpow.congr_deriv ?_).deriv
      have hsub_exp : -((m : ℤ)) - 1 = -(((m + 1 : ℕ) : ℤ)) := by push_cast; ring
      rw [hsub_exp]
      push_cast
      ring
    have hstep := (tsTaylorCoeff_deriv (fun w ↦ (χ - w) ^ (-((m : ℤ)))) k).symm
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hdiff_an : AnalyticAt ℂ (fun w ↦ (χ - w) ^ (-(((m + 1 : ℕ) : ℤ)))) 0 :=
      (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ)
    have hlhs : tsTaylorCoeff (deriv (fun w ↦ (χ - w) ^ (-((m : ℤ))))) k =
        (m : ℂ) * tsTaylorCoeff (fun w ↦ (χ - w) ^ (-(((m + 1 : ℕ) : ℤ)))) k := by
      rw [tsTaylorCoeff_congr_nhds hderiv_eq, tsTaylorCoeff_const_mul (m : ℂ) hdiff_an]
    rw [hlhs, ih (by omega : 1 ≤ m + 1)] at hstep
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hgm : Real.Gamma ((m + 1 : ℕ) : ℝ) = (m : ℝ) * Real.Gamma m := by
      rw [Nat.cast_add, Nat.cast_one, Real.Gamma_add_one hm_pos.ne']
    have hm_add : m + 1 + k = m + (k + 1) := by omega
    have hgm_add : Real.Gamma (((m + 1 : ℕ) : ℝ) + (k : ℝ)) =
        Real.Gamma ((m : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      congr 1; push_cast; ring
    rw [hm_add, hgm_add, hgm] at hstep
    have hgm_ne : (Real.Gamma m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hm_pos).ne'
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkf_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hχp_ne : χ ^ (m + (k + 1)) ≠ 0 := pow_ne_zero _ hχ
    apply mul_left_cancel₀ hk1_ne
    rw [hstep, Nat.factorial_succ]
    push_cast
    field_simp [hk1_ne, hgm_ne, hm_ne, hkf_ne, hχp_ne]

/-- Reality of Taylor coefficients at `0` for functions commuting with complex conjugation on a
conjugation-invariant neighborhood of `0`. -/
theorem tsTaylorCoeff_im_zero_of_conj {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hconjU : ∀ z ∈ U, starRingEnd ℂ z ∈ U) (hf : DifferentiableOn ℂ f U)
    (hsym : ∀ z ∈ U, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) (k : ℕ) :
    (tsTaylorCoeff f k).im = 0 := by
  suffices hall : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n f) U ∧
      ∀ z ∈ U, iteratedDeriv n f (starRingEnd ℂ z) = starRingEnd ℂ (iteratedDeriv n f z) by
    have h0_eq := (hall k).2 0 h0
    rw [map_zero] at h0_eq
    have him0 : (iteratedDeriv k f 0).im = 0 := Complex.conj_eq_iff_im.mp h0_eq.symm
    have hcast : (k.factorial : ℂ) = ((k.factorial : ℝ) : ℂ) := by push_cast; rfl
    rw [tsTaylorCoeff, hcast, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
      Complex.im_ofReal_mul, him0, mul_zero]
  intro n
  induction n with
  | zero =>
    simpa [iteratedDeriv_zero] using ⟨hf, hsym⟩
  | succ m ih =>
    set g := iteratedDeriv m f
    have hg_diff : DifferentiableOn ℂ g U := ih.1
    have hg_sym : ∀ z ∈ U, g (starRingEnd ℂ z) = starRingEnd ℂ (g z) := ih.2
    have hdg_diff : DifferentiableOn ℂ (deriv g) U := by
      intro z hz
      exact ((hg_diff.analyticAt (hU.mem_nhds hz)).deriv).differentiableAt.differentiableWithinAt
    refine ⟨by simpa [iteratedDeriv_succ, g] using hdg_diff, fun z hz ↦ ?_⟩
    rw [iteratedDeriv_succ]
    change deriv g (starRingEnd ℂ z) = starRingEnd ℂ (deriv g z)
    have hcz : starRingEnd ℂ z ∈ U := hconjU z hz
    have hd_cz : HasDerivAt g (deriv g (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
      (hg_diff.differentiableAt (hU.mem_nhds hcz)).hasDerivAt
    have hd_z : HasDerivAt g (deriv g z) z :=
      (hg_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    -- Evaluate difference quotients along the real sequence `t_j = 1 / (j + 1) → 0`
    set tseq : ℕ → ℂ := fun j ↦ ((1 / ((j : ℝ) + 1) : ℝ) : ℂ)
    have ht_ne : ∀ j : ℕ, tseq j ≠ 0 := fun j ↦
      Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))
    have ht_zero : Tendsto tseq atTop (𝓝 0) := by
      have hreal : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa only [tseq, Function.comp_def, Complex.ofReal_zero] using hcomp
    have ht_nhdsNE : Tendsto tseq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht_zero, Filter.Eventually.of_forall ht_ne⟩
    have hsl1 : Tendsto (fun j ↦ (tseq j)⁻¹ * (g (z + tseq j) - g z)) atTop (𝓝 (deriv g z)) := by
      have hc1 := hd_z.tendsto_slope_zero.comp ht_nhdsNE
      simpa only [Function.comp_def, smul_eq_mul] using hc1
    have hsl2 : Tendsto
        (fun j ↦ starRingEnd ℂ ((tseq j)⁻¹ * (g (starRingEnd ℂ z + tseq j) - g (starRingEnd ℂ z))))
        atTop (𝓝 (starRingEnd ℂ (deriv g (starRingEnd ℂ z)))) := by
      have hraw : Tendsto
          (fun j ↦ (tseq j)⁻¹ * (g (starRingEnd ℂ z + tseq j) - g (starRingEnd ℂ z)))
          atTop (𝓝 (deriv g (starRingEnd ℂ z))) := by
        have hc2 := hd_cz.tendsto_slope_zero.comp ht_nhdsNE
        simpa only [Function.comp_def, smul_eq_mul] using hc2
      exact Complex.continuous_conj.continuousAt.tendsto.comp hraw
    have hev_eq :
        (fun j ↦ starRingEnd ℂ ((tseq j)⁻¹ * (g (starRingEnd ℂ z + tseq j) - g (starRingEnd ℂ z))))
        =ᶠ[atTop] fun j ↦ (tseq j)⁻¹ * (g (z + tseq j) - g z) := by
      have hadd_tend : Tendsto (fun j ↦ z + tseq j) atTop (𝓝 z) := by
        simpa using tendsto_const_nhds.add ht_zero
      filter_upwards [hadd_tend.eventually (hU.mem_nhds hz)] with j hj
      have ht_conj : starRingEnd ℂ (tseq j) = tseq j := by simp [tseq]
      have harg : starRingEnd ℂ z + tseq j = starRingEnd ℂ (z + tseq j) := by
        rw [map_add, ht_conj]
      rw [harg, hg_sym _ hj, hg_sym z hz, map_mul, map_inv₀, ht_conj, map_sub,
        Complex.conj_conj, Complex.conj_conj]
    have heq := tendsto_nhds_unique (hsl2.congr' hev_eq) hsl1
    have hconj_eq := congr_arg (starRingEnd ℂ) heq
    simpa using hconj_eq

/-! ### Analytic `z`-plane differential-operator kernels and Taylor coefficient sequences -/

/-- Quadratic branch-factor polynomial `P_2(z) = (1 - z / χ_0)(1 - z / \bar{χ}_0)`. -/
def tsP2 (b c : ℝ) (z : ℂ) : ℂ :=
  (1 - z / tsSingulant₀ b c) * (1 - z / starRingEnd ℂ (tsSingulant₀ b c))

theorem tsP2_def (b c : ℝ) (z : ℂ) :
    tsP2 b c z = (1 - z / tsSingulant₀ b c) * (1 - z / starRingEnd ℂ (tsSingulant₀ b c)) := by
  rw [tsP2]

/-- Holomorphic quotient `X(z) / z = dslope (tsInvSingulant b c) 0` (`tsXoZ b c 0 = -1`). -/
def tsXoZ (b c : ℝ) : ℂ → ℂ :=
  dslope (tsInvSingulant b c) 0

theorem tsXoZ_def (b c : ℝ) : tsXoZ b c = dslope (tsInvSingulant b c) 0 := by
  rw [tsXoZ]

/-- Eikonal forcing kernel `Ψ(z) = -D(X(z)) / ((X(z) / z) S(X(z)))` (`Ψ(0) = 1`). -/
def tsPsi (b c : ℝ) (z : ℂ) : ℂ :=
  -tsD b c (tsInvSingulant b c z) / (tsXoZ b c z * tsS b c (tsInvSingulant b c z))

theorem tsPsi_def (b c : ℝ) (z : ℂ) :
    tsPsi b c z =
      -tsD b c (tsInvSingulant b c z) / (tsXoZ b c z * tsS b c (tsInvSingulant b c z)) := by
  rw [tsPsi]

/-- First-order ODE coefficient `A_1(z) = (Ψ(z) - 1)/z - (4(c + X)D - c S) / S^2`. -/
def tsA1 (b c : ℝ) (z : ℂ) : ℂ :=
  dslope (tsPsi b c) 0 z -
    (4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) -
      (c : ℂ) * tsS b c (tsInvSingulant b c z)) / tsS b c (tsInvSingulant b c z) ^ 2

theorem tsA1_def (b c : ℝ) (z : ℂ) :
    tsA1 b c z =
      dslope (tsPsi b c) 0 z -
        (4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) -
          (c : ℂ) * tsS b c (tsInvSingulant b c z)) / tsS b c (tsInvSingulant b c z) ^ 2 := by
  rw [tsA1]

/-- Desingularized first-order kernel `Ã_1(z) = A_1(z) + 1/(χ_0 - z) + 1/(\bar{χ}_0 - z)`. -/
def tsA1Tilde (b c : ℝ) (z : ℂ) : ℂ :=
  tsA1 b c z + 1 / (tsSingulant₀ b c - z) + 1 / (starRingEnd ℂ (tsSingulant₀ b c) - z)

theorem tsA1Tilde_def (b c : ℝ) (z : ℂ) :
    tsA1Tilde b c z =
      tsA1 b c z + 1 / (tsSingulant₀ b c - z) +
        1 / (starRingEnd ℂ (tsSingulant₀ b c) - z) := by
  rw [tsA1Tilde]

/-- Zeroth-order ODE kernel `A_0(z) = D(X)^2 ((2 X + c) S(X) - X (c + X)^2) / ((X/z) S(X)^4)`. -/
def tsA0 (b c : ℝ) (z : ℂ) : ℂ :=
  tsD b c (tsInvSingulant b c z) ^ 2 *
    ((2 * tsInvSingulant b c z + (c : ℂ)) * tsS b c (tsInvSingulant b c z) -
      tsInvSingulant b c z * ((c : ℂ) + tsInvSingulant b c z) ^ 2) /
    (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 4)

theorem tsA0_def (b c : ℝ) (z : ℂ) :
    tsA0 b c z =
      tsD b c (tsInvSingulant b c z) ^ 2 *
        ((2 * tsInvSingulant b c z + (c : ℂ)) * tsS b c (tsInvSingulant b c z) -
          tsInvSingulant b c z * ((c : ℂ) + tsInvSingulant b c z) ^ 2) /
        (tsXoZ b c z * tsS b c (tsInvSingulant b c z) ^ 4) := by
  rw [tsA0]

/-- Taylor coefficients `p_r = [z^r] (P_2(z) Ψ(z))`. -/
def tsPCoeff (b c : ℝ) (r : ℕ) : ℂ :=
  tsTaylorCoeff (fun z ↦ tsP2 b c z * tsPsi b c z) r

/-- Taylor coefficients `ã_{1, r} = [z^r] Ã_1(z)`. -/
def tsA1TildeCoeff (b c : ℝ) (r : ℕ) : ℂ :=
  tsTaylorCoeff (tsA1Tilde b c) r

/-- Taylor coefficients `a_{0, r} = [z^r] (P_2(z) A_0(z))`. -/
def tsA0Coeff (b c : ℝ) (r : ℕ) : ℂ :=
  tsTaylorCoeff (fun z ↦ tsP2 b c z * tsA0 b c z) r

/-- Taylor coefficients `[z^r] (P_2(z)⁻¹)`. -/
def tsP2InvCoeff (b c : ℝ) (r : ℕ) : ℂ :=
  tsTaylorCoeff (fun z ↦ (tsP2 b c z)⁻¹) r

theorem tsPCoeff_def (b c : ℝ) (r : ℕ) :
    tsPCoeff b c r = tsTaylorCoeff (fun z ↦ tsP2 b c z * tsPsi b c z) r := by
  rw [tsPCoeff]

theorem tsA1TildeCoeff_def (b c : ℝ) (r : ℕ) :
    tsA1TildeCoeff b c r = tsTaylorCoeff (tsA1Tilde b c) r := by
  rw [tsA1TildeCoeff]

theorem tsA0Coeff_def (b c : ℝ) (r : ℕ) :
    tsA0Coeff b c r = tsTaylorCoeff (fun z ↦ tsP2 b c z * tsA0 b c z) r := by
  rw [tsA0Coeff]

theorem tsP2InvCoeff_def (b c : ℝ) (r : ℕ) :
    tsP2InvCoeff b c r = tsTaylorCoeff (fun z ↦ (tsP2 b c z)⁻¹) r := by
  rw [tsP2InvCoeff]

/-! ### Holomorphicity, basepoint values, and conjugation symmetry of the kernels -/

theorem tsXoZ_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    tsXoZ b c 0 = -1 := by
  rw [tsXoZ_def, dslope_same]
  have h0_mem := tsShrunkPacMan_subset hb hc (zero_mem_tsShrunkPacMan hb hc)
  have hd := (analyticAt_and_hasDerivAt_tsInvSingulant hb hc h0_mem).2
  rw [tsInvSingulant_zero hb hc] at hd
  have hD0 : tsD b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsD_def]; push_cast; ring
  have hS0 : tsS b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsS_def]; push_cast; ring
  have hbc : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hd.deriv, hD0, hS0, neg_div, div_self hbc]

theorem mul_tsXoZ_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (z : ℂ) :
    z * tsXoZ b c z = tsInvSingulant b c z := by
  have h := sub_smul_dslope (tsInvSingulant b c) 0 z
  simpa [tsXoZ_def, sub_zero, smul_eq_mul, tsInvSingulant_zero hb hc] using h

theorem exists_norm_tsXoZ_ge {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ c_Xz > 0, ∀ z ∈ tsShrunkPacMan b c, c_Xz ≤ ‖tsXoZ b c z‖ := by
  obtain ⟨c_Xz, hc_pos, hge⟩ := exists_norm_tsInvSingulant_ge_mul_norm hb hc
  refine ⟨min 1 c_Xz, lt_min zero_lt_one hc_pos, fun z hz ↦ ?_⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [tsXoZ_zero hb hc, norm_neg, norm_one]
    exact min_le_left _ _
  · have h := hge z (by rwa [← tsShrunkPacMan_def])
    rw [← mul_tsXoZ_eq hb hc z, norm_mul] at h
    have h1 : c_Xz ≤ ‖tsXoZ b c z‖ :=
      le_of_mul_le_mul_left (by rwa [mul_comm] at h) (norm_pos_iff.mpr hz0)
    exact (min_le_right _ _).trans h1

theorem tsXoZ_ne_zero {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ tsShrunkPacMan b c) :
    tsXoZ b c z ≠ 0 := by
  obtain ⟨c_Xz, hc_pos, hge⟩ := exists_norm_tsXoZ_ge hb hc
  rw [← norm_pos_iff]
  exact hc_pos.trans_le (hge z hz)

theorem differentiableOn_tsXoZ {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsXoZ b c) (tsShrunkPacMan b c) := by
  rw [tsXoZ_def]
  exact (Complex.differentiableOn_dslope
    ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))).mpr
    ((differentiableOn_tsInvSingulant hb hc).mono (tsShrunkPacMan_subset hb hc))

theorem tsS_invSingulant_ne_zero {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c)
    (hz : z ∈ tsShrunkPacMan b c) :
    tsS b c (tsInvSingulant b c z) ≠ 0 :=
  (tsInvSingulant_invariants hb hc (tsShrunkPacMan_subset hb hc hz)).1

theorem tsSub_chi0_ne_zero {b c : ℝ} {z : ℂ} (_hb : 0 < b) (_hc : 0 < c)
    (hz : z ∈ tsShrunkPacMan b c) :
    tsSingulant₀ b c - z ≠ 0 ∧ starRingEnd ℂ (tsSingulant₀ b c) - z ≠ 0 := by
  rw [tsShrunkPacMan_def, pacManDomain_def, radialSlit_def, radialSlit_def] at hz
  refine ⟨sub_ne_zero.mpr fun h ↦ hz.2 (Or.inl ⟨1, le_rfl, by simp [h]⟩),
    sub_ne_zero.mpr fun h ↦ hz.2 (Or.inr ⟨1, le_rfl, by simp [h]⟩)⟩

theorem tsP2_ne_zero {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ tsShrunkPacMan b c) :
    tsP2 b c z ≠ 0 := by
  have hχ : tsSingulant₀ b c ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb : starRingEnd ℂ (tsSingulant₀ b c) ≠ 0 := star_ne_zero.mpr hχ
  obtain ⟨h1, h2⟩ := tsSub_chi0_ne_zero hb hc hz
  rw [tsP2_def]
  refine mul_ne_zero ?_ ?_
  · intro h0
    have : tsSingulant₀ b c - z = 0 := by
      have hm := congr_arg (· * tsSingulant₀ b c) h0
      simp only [sub_mul, one_mul, div_mul_cancel₀ _ hχ, zero_mul] at hm
      exact hm
    exact h1 this
  · intro h0
    have : starRingEnd ℂ (tsSingulant₀ b c) - z = 0 := by
      have hm := congr_arg (· * starRingEnd ℂ (tsSingulant₀ b c)) h0
      simp only [sub_mul, one_mul, div_mul_cancel₀ _ hχb, zero_mul] at hm
      exact hm
    exact h2 this

theorem differentiableOn_tsD_invSingulant {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (fun z ↦ tsD b c (tsInvSingulant b c z)) (tsShrunkPacMan b c) := by
  have hX := (differentiableOn_tsInvSingulant hb hc).mono (tsShrunkPacMan_subset hb hc)
  have hrw : (fun z ↦ tsD b c (tsInvSingulant b c z)) =
      fun z ↦ (b : ℂ) ^ 2 + (c : ℂ) * ((c : ℂ) + tsInvSingulant b c z) := by
    ext z; rw [tsD_def]
  rw [hrw]
  exact differentiableOn_const _ |>.add
    (differentiableOn_const _ |>.mul (differentiableOn_const _ |>.add hX))

theorem differentiableOn_tsS_invSingulant {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (fun z ↦ tsS b c (tsInvSingulant b c z)) (tsShrunkPacMan b c) := by
  have hX := (differentiableOn_tsInvSingulant hb hc).mono (tsShrunkPacMan_subset hb hc)
  have hrw : (fun z ↦ tsS b c (tsInvSingulant b c z)) =
      fun z ↦ (b : ℂ) ^ 2 + ((c : ℂ) + tsInvSingulant b c z) ^ 2 := by
    ext z; rw [tsS_def]
  rw [hrw]
  exact differentiableOn_const _ |>.add ((differentiableOn_const _ |>.add hX).pow 2)

theorem differentiableOn_tsPsi {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsPsi b c) (tsShrunkPacMan b c) := by
  have hD := (differentiableOn_tsD_invSingulant hb hc).neg
  have hS := differentiableOn_tsS_invSingulant hb hc
  exact hD.div ((differentiableOn_tsXoZ hb hc).mul hS) fun z hz ↦
    mul_ne_zero (tsXoZ_ne_zero hb hc hz) (tsS_invSingulant_ne_zero hb hc hz)

theorem tsPsi_zero {b c : ℝ} (hb : 0 < b) (hc : 0 < c) : tsPsi b c 0 = 1 := by
  rw [tsPsi_def, tsInvSingulant_zero hb hc, tsXoZ_zero hb hc]
  have hD0 : tsD b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsD_def]; push_cast; ring
  have hS0 : tsS b c 0 = ((b ^ 2 + c ^ 2 : ℝ) : ℂ) := by rw [tsS_def]; push_cast; ring
  have hbc : ((b ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [hD0, hS0]
  field_simp [hbc]

theorem differentiableOn_tsA1 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsA1 b c) (tsShrunkPacMan b c) := by
  have hds : DifferentiableOn ℂ (dslope (tsPsi b c) 0) (tsShrunkPacMan b c) :=
    (Complex.differentiableOn_dslope
      ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))).mpr
      (differentiableOn_tsPsi hb hc)
  have hX := (differentiableOn_tsInvSingulant hb hc).mono (tsShrunkPacMan_subset hb hc)
  have hD := differentiableOn_tsD_invSingulant hb hc
  have hS := differentiableOn_tsS_invSingulant hb hc
  have hnum : DifferentiableOn ℂ
      (fun z ↦ 4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) -
        (c : ℂ) * tsS b c (tsInvSingulant b c z)) (tsShrunkPacMan b c) :=
    ((differentiableOn_const _ |>.mul (differentiableOn_const _ |>.add hX)).mul hD).sub
      ((differentiableOn_const _).mul hS)
  exact hds.sub (hnum.div (hS.pow 2) fun z hz ↦ pow_ne_zero 2 (tsS_invSingulant_ne_zero hb hc hz))

theorem differentiableOn_tsA1Tilde {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsA1Tilde b c) (tsShrunkPacMan b c) := by
  have hp1 : DifferentiableOn ℂ (fun z ↦ 1 / (tsSingulant₀ b c - z)) (tsShrunkPacMan b c) :=
    (differentiableOn_const 1).div (differentiableOn_const _ |>.sub differentiableOn_id)
      fun z hz ↦ (tsSub_chi0_ne_zero hb hc hz).1
  have hp2 : DifferentiableOn ℂ (fun z ↦ 1 / (starRingEnd ℂ (tsSingulant₀ b c) - z))
      (tsShrunkPacMan b c) :=
    (differentiableOn_const 1).div (differentiableOn_const _ |>.sub differentiableOn_id)
      fun z hz ↦ (tsSub_chi0_ne_zero hb hc hz).2
  exact ((differentiableOn_tsA1 hb hc).add hp1).add hp2

theorem differentiableOn_tsA0 {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    DifferentiableOn ℂ (tsA0 b c) (tsShrunkPacMan b c) := by
  have hX := (differentiableOn_tsInvSingulant hb hc).mono (tsShrunkPacMan_subset hb hc)
  have hD := differentiableOn_tsD_invSingulant hb hc
  have hS := differentiableOn_tsS_invSingulant hb hc
  have hbr : DifferentiableOn ℂ
      (fun z ↦ (2 * tsInvSingulant b c z + (c : ℂ)) * tsS b c (tsInvSingulant b c z) -
        tsInvSingulant b c z * ((c : ℂ) + tsInvSingulant b c z) ^ 2) (tsShrunkPacMan b c) :=
    (((differentiableOn_const _ |>.mul hX).add (differentiableOn_const _)).mul hS).sub
      (hX.mul ((differentiableOn_const _ |>.add hX).pow 2))
  exact ((hD.pow 2).mul hbr).div ((differentiableOn_tsXoZ hb hc).mul (hS.pow 4)) fun z hz ↦
    mul_ne_zero (tsXoZ_ne_zero hb hc hz) (pow_ne_zero 4 (tsS_invSingulant_ne_zero hb hc hz))

theorem differentiableOn_tsP2 (b c : ℝ) (U : Set ℂ) : DifferentiableOn ℂ (tsP2 b c) U := by
  have hrw : tsP2 b c = fun z ↦
      (1 - z * (tsSingulant₀ b c)⁻¹) * (1 - z * (starRingEnd ℂ (tsSingulant₀ b c))⁻¹) := by
    ext z; simp [tsP2_def, div_eq_mul_inv]
  rw [hrw]
  exact ((differentiableOn_const _).sub (differentiableOn_id.mul (differentiableOn_const _))).mul
    ((differentiableOn_const _).sub (differentiableOn_id.mul (differentiableOn_const _)))

/-! ### Conjugation symmetries of the kernels -/

theorem tsP2_conj (b c : ℝ) (z : ℂ) :
    tsP2 b c (starRingEnd ℂ z) = starRingEnd ℂ (tsP2 b c z) := by
  simp only [tsP2_def, map_mul, map_sub, map_one, map_div₀, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

theorem tsXoZ_conj {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ tsShrunkPacMan b c) :
    tsXoZ b c (starRingEnd ℂ z) = starRingEnd ℂ (tsXoZ b c z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [tsXoZ_zero hb hc]
  · have hcz0 : starRingEnd ℂ z ≠ 0 := star_ne_zero.mpr hz0
    apply mul_left_cancel₀ hcz0
    rw [mul_tsXoZ_eq hb hc (starRingEnd ℂ z), ← map_mul, mul_tsXoZ_eq hb hc z,
      tsInvSingulant_conj hb hc (tsShrunkPacMan_subset hb hc hz)]

theorem tsPsi_conj {b c : ℝ} {z : ℂ} (hb : 0 < b) (hc : 0 < c) (hz : z ∈ tsShrunkPacMan b c) :
    tsPsi b c (starRingEnd ℂ z) = starRingEnd ℂ (tsPsi b c z) := by
  have hX := tsInvSingulant_conj hb hc (tsShrunkPacMan_subset hb hc hz)
  have hD : tsD b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsD b c (tsInvSingulant b c z)) := by
    simp [tsD_def]
  have hS : tsS b c (starRingEnd ℂ (tsInvSingulant b c z)) =
      starRingEnd ℂ (tsS b c (tsInvSingulant b c z)) := by
    simp [tsS_def]
  rw [tsPsi_def, tsPsi_def, hX, tsXoZ_conj hb hc hz, hD, hS]
  simp

/-! ### Darboux Taylor coefficient bounds via `pacMan_iteratedDeriv_bound` -/

private lemma one_le_const_mul_rpow_neg_half {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ K₀ > 0, ∀ z ∈ tsShrunkPacMan b c,
      1 ≤ K₀ * (‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) +
        ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (-(1 / 2 : ℝ))) := by
  set R_ub : ℝ := 3 * ‖tsSingulant₀ b c‖ + 1
  have hR_pos : 0 < R_ub := by dsimp only [R_ub]; positivity
  refine ⟨Real.sqrt R_ub, Real.sqrt_pos.mpr hR_pos, fun z hz ↦ ?_⟩
  have hd_le : ‖tsSingulant₀ b c - z‖ ≤ R_ub := by
    rw [tsShrunkPacMan_def, pacManDomain_def] at hz
    have hlt := (mem_ball_zero_iff.mp hz.1).le
    have hδ8 := tsPacManDelta_le_eighth b c
    have htri := norm_sub_le (tsSingulant₀ b c) z
    dsimp only [R_ub]; nlinarith [norm_nonneg (tsSingulant₀ b c)]
  have hd_pos : 0 < ‖tsSingulant₀ b c - z‖ :=
    norm_pos_iff.mpr (tsSub_chi0_ne_zero hb hc hz).1
  have h1 : (Real.sqrt R_ub)⁻¹ ≤ ‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hd_pos.le, ← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hd_pos) (Real.sqrt_le_sqrt hd_le)
  have h2 : 0 ≤ ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    1 = Real.sqrt R_ub * (Real.sqrt R_ub)⁻¹ :=
      (mul_inv_cancel₀ (Real.sqrt_pos.mpr hR_pos).ne').symm
    _ ≤ Real.sqrt R_ub * (‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) +
          ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (-(1 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)

/-- Wrapper around `pacMan_iteratedDeriv_bound` directly on `tsShrunkPacMan b c` in terms of
`tsTaylorCoeff`. -/
theorem tsShrunkPacMan_taylorCoeff_bound {b c M : ℝ} {f : ℂ → ℂ} (hb : 0 < b) (hc : 0 < c)
    (hM : 0 ≤ M) (hf : DifferentiableOn ℂ f (tsShrunkPacMan b c))
    (hbound : ∀ z ∈ tsShrunkPacMan b c,
      ‖f z‖ ≤ M * (‖tsSingulant₀ b c - z‖ ^ (-(1 / 2 : ℝ)) +
        ‖starRingEnd ℂ (tsSingulant₀ b c) - z‖ ^ (-(1 / 2 : ℝ)))) :
    ∃ C > 0, ∀ r : ℕ,
      ‖tsTaylorCoeff f r‖ ≤ C / (Real.sqrt (r + 1) * ‖tsSingulant₀ b c‖ ^ r) := by
  rw [tsShrunkPacMan_def] at hf
  obtain ⟨C, hC_pos, hC⟩ := pacMan_iteratedDeriv_bound
    (tsSingulant₀_re_pos hb.ne' hc) (tsSingulant₀_im_bounds hb hc).2
    (half_pos (tsPacManDelta_pos hb hc)) hM hf
    (fun z hz ↦ hbound z (by rwa [tsShrunkPacMan_def]))
  refine ⟨C, hC_pos, fun r ↦ ?_⟩
  rw [tsTaylorCoeff_def]
  exact hC r

/-- Darboux bound `‖tsPCoeff b c r‖ ≤ C_P / (√(r + 1) * ‖χ_0‖^r)` for `[z^r] (P_2(z) Ψ(z))`. -/
theorem exists_tsPCoeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_P > 0, ∀ r : ℕ,
      ‖tsPCoeff b c r‖ ≤ C_P / (Real.sqrt (r + 1) * ‖tsSingulant₀ b c‖ ^ r) := by
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hbr⟩ := exists_branch_dist_equiv hb hc
  obtain ⟨c_Xz, hcXz_pos, hXoZ⟩ := exists_norm_tsXoZ_ge hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  have hMX_pos : 0 < tsMaxX b c := by rw [tsMaxX_def]; positivity
  set M_D : ℝ := b ^ 2 + c * (c + tsMaxX b c)
  have hMD_pos : 0 < M_D := by dsimp only [M_D]; positivity
  set R_ub : ℝ := 3 * ‖χ₀‖ + 1
  set M_P : ℝ := M_D * R_ub / (c_Xz * c₁ ^ 2 * ‖χ₀‖ ^ 2)
  have hMP_pos : 0 < M_P := by dsimp only [M_P, R_ub]; positivity
  have hP2Psi_ub : ∀ z ∈ tsShrunkPacMan b c, ‖tsP2 b c z * tsPsi b c z‖ ≤ M_P := by
    intro z hz
    obtain ⟨hp1, _, hm1, _⟩ := hbr z hz
    have hP2_norm : ‖tsP2 b c z‖ = ‖χ₀ - z‖ * ‖starRingEnd ℂ χ₀ - z‖ / ‖χ₀‖ ^ 2 := by
      have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
      have h1 : 1 - z / χ₀ = (χ₀ - z) / χ₀ := by field_simp [hχ_ne]
      have h2 : 1 - z / starRingEnd ℂ χ₀ = (starRingEnd ℂ χ₀ - z) / starRingEnd ℂ χ₀ := by
        field_simp [hχb_ne]
      rw [tsP2_def, h1, h2, norm_mul, norm_div, norm_div, Complex.norm_conj, div_mul_div_comm, sq]
    have hD_norm : ‖tsD b c (tsInvSingulant b c z)‖ ≤ M_D := by
      rw [tsD_def]
      have hX := norm_tsInvSingulant_le hb hc (tsShrunkPacMan_subset hb hc hz)
      have ht1 := norm_add_le ((b : ℂ) ^ 2) ((c : ℂ) * ((c : ℂ) + tsInvSingulant b c z))
      have ht2 := norm_add_le (c : ℂ) (tsInvSingulant b c z)
      rw [Complex.norm_pow, Complex.norm_of_nonneg hb.le, norm_mul,
        Complex.norm_of_nonneg hc.le] at ht1
      rw [Complex.norm_of_nonneg hc.le] at ht2
      dsimp only [M_D]
      nlinarith
    have hS_lb : c₁ ^ 2 * (Real.sqrt ‖χ₀ - z‖ * Real.sqrt ‖starRingEnd ℂ χ₀ - z‖) ≤
        ‖tsS b c (tsInvSingulant b c z)‖ := by
      rw [tsS_eq_mul_branches, norm_mul]
      rw [← Real.sqrt_eq_rpow] at hp1 hm1
      have hm := mul_le_mul hp1 hm1 (by positivity) (norm_nonneg _)
      exact hm.trans_eq' (by ring)
    obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
    have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
    have h_prod_ub : Real.sqrt ‖χ₀ - z‖ * Real.sqrt ‖starRingEnd ℂ χ₀ - z‖ ≤ R_ub := by
      have hd1_ub : ‖χ₀ - z‖ ≤ R_ub := by
        rw [tsShrunkPacMan_def, pacManDomain_def] at hz
        have hlt := (mem_ball_zero_iff.mp hz.1).le
        have hδ8 := tsPacManDelta_le_eighth b c
        have htri := norm_sub_le χ₀ z
        dsimp only [R_ub]; nlinarith
      have hd2_ub : ‖starRingEnd ℂ χ₀ - z‖ ≤ R_ub := by
        rw [tsShrunkPacMan_def, pacManDomain_def] at hz
        have hlt := (mem_ball_zero_iff.mp hz.1).le
        have hδ8 := tsPacManDelta_le_eighth b c
        have htri := norm_sub_le (starRingEnd ℂ χ₀) z
        rw [Complex.norm_conj] at htri
        dsimp only [R_ub]; nlinarith
      calc
        Real.sqrt ‖χ₀ - z‖ * Real.sqrt ‖starRingEnd ℂ χ₀ - z‖
          ≤ Real.sqrt R_ub * Real.sqrt R_ub :=
            mul_le_mul (Real.sqrt_le_sqrt hd1_ub) (Real.sqrt_le_sqrt hd2_ub)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = R_ub := Real.mul_self_sqrt (by dsimp only [R_ub]; positivity)
    rw [norm_mul, hP2_norm, tsPsi_def, norm_div, norm_neg, norm_mul]
    have hden_lb : c_Xz * (c₁ ^ 2 * (Real.sqrt ‖χ₀ - z‖ * Real.sqrt ‖starRingEnd ℂ χ₀ - z‖)) ≤
        ‖tsXoZ b c z‖ * ‖tsS b c (tsInvSingulant b c z)‖ :=
      mul_le_mul (hXoZ z hz) hS_lb (by positivity) (norm_nonneg _)
    have hden_pos : 0 < c_Xz * (c₁ ^ 2 *
        (Real.sqrt ‖χ₀ - z‖ * Real.sqrt ‖starRingEnd ℂ χ₀ - z‖)) := by positivity
    set s1 := Real.sqrt ‖χ₀ - z‖
    set s2 := Real.sqrt ‖starRingEnd ℂ χ₀ - z‖
    have hs1 : ‖χ₀ - z‖ = s1 * s1 := (Real.mul_self_sqrt hd1_pos.le).symm
    have hs2 : ‖starRingEnd ℂ χ₀ - z‖ = s2 * s2 := (Real.mul_self_sqrt hd2_pos.le).symm
    have hsq1_ne : s1 ≠ 0 := (Real.sqrt_pos.mpr hd1_pos).ne'
    have hsq2_ne : s2 ≠ 0 := (Real.sqrt_pos.mpr hd2_pos).ne'
    calc
      (‖χ₀ - z‖ * ‖starRingEnd ℂ χ₀ - z‖ / ‖χ₀‖ ^ 2) *
          (‖tsD b c (tsInvSingulant b c z)‖ /
            (‖tsXoZ b c z‖ * ‖tsS b c (tsInvSingulant b c z)‖))
        ≤ (‖χ₀ - z‖ * ‖starRingEnd ℂ χ₀ - z‖ / ‖χ₀‖ ^ 2) *
            (M_D / (c_Xz * (c₁ ^ 2 * (s1 * s2)))) := by
          gcongr
      _ = M_D * (s1 * s2) / (c_Xz * c₁ ^ 2 * ‖χ₀‖ ^ 2) := by
          rw [hs1, hs2]
          field_simp [hR₀.ne', hcXz_pos.ne', hc₁_pos.ne', hsq1_ne, hsq2_ne]
      _ ≤ M_P := by dsimp only [M_P]; gcongr
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := one_le_const_mul_rpow_neg_half hb hc
  obtain ⟨C_P, hCP_pos, hCP⟩ := tsShrunkPacMan_taylorCoeff_bound hb hc
    (mul_nonneg hMP_pos.le hK₀_pos.le)
    ((differentiableOn_tsP2 b c _).mul (differentiableOn_tsPsi hb hc))
    (fun z hz ↦ by
      calc
        ‖tsP2 b c z * tsPsi b c z‖ ≤ M_P * 1 := (hP2Psi_ub z hz).trans_eq (mul_one _).symm
        _ ≤ M_P * (K₀ * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
              ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hK₀ z hz) hMP_pos.le
        _ = (M_P * K₀) * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
              ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by ring)
  exact ⟨C_P, hCP_pos, fun r ↦ by rw [tsPCoeff_def]; exact hCP r⟩

private lemma a1_rational_pole_cancel {b c : ℝ} (_hb : 0 < b) {X : ℂ}
    (hw_ne : X - tsBranchPlus b c ≠ 0) (hm_ne : X - tsBranchMinus b c ≠ 0) :
    let w : ℂ := X - tsBranchPlus b c
    (-4 * ((c : ℂ) + X) * tsD b c X / tsS b c X ^ 2 +
        ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2) =
      (-(4 * Complex.I * (b : ℂ) * (c : ℂ)) - (3 * (c : ℂ) + Complex.I * (b : ℂ)) * w) /
        (w * (X - tsBranchMinus b c) ^ 2) := by
  intro w
  have hw_ne' : w ≠ 0 := hw_ne
  have hS_eq : tsS b c X = w * (X - tsBranchMinus b c) := tsS_eq_mul_branches b c X
  have hX_rew : X = tsBranchPlus b c + w := by dsimp only [w]; ring
  rw [hS_eq]
  field_simp [hw_ne', hm_ne]
  rw [hX_rew, tsD_def, tsBranchPlus_def, tsBranchMinus_def]
  apply Complex.ext <;>
  · simp [pow_succ, pow_zero]
    ring

/-- Darboux bound `‖tsA1TildeCoeff b c r‖ ≤ C_A1 / (√(r + 1) * ‖χ_0‖^r)` for `[z^r] Ã_1(z)`. -/
theorem exists_tsA1TildeCoeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_A1 > 0, ∀ r : ℕ,
      ‖tsA1TildeCoeff b c r‖ ≤ C_A1 / (Real.sqrt (r + 1) * ‖tsSingulant₀ b c‖ ^ r) := by
  obtain ⟨c₁, hc₁_pos, C₁, hC₁_pos, hbr⟩ := exists_branch_dist_equiv hb hc
  obtain ⟨rp, hrp_pos, C_q, hCq_pos, hquad⟩ := tsInvSingulant_quad_branchPlus hb hc
  obtain ⟨c_Xz, hcXz_pos, hXoZ⟩ := exists_norm_tsXoZ_ge hb hc
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := one_le_const_mul_rpow_neg_half hb hc
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  -- Split `tsA1Tilde z = g_reg z + g_poles z` where:
  -- 1) `dslope (tsPsi b c) 0 z`: bounded near `0` (on `Metric.closedBall 0 (‖χ₀‖/2)`), and for
  --    `‖z‖ ≥ ‖χ₀‖/2` equals `(tsPsi z - 1)/z = O(‖S‖^{-1})`!
  -- 2) `c / S(X)` is `O(‖S‖^{-1})`!
  -- 3) `-4(c + X)D / S^2 + 1/(χ₀ - z) + 1/(conj χ₀ - z)` is `O(‖χ₀ - z‖^{-1/2} + ...)`!
  -- Bound 1: `dslope (tsPsi b c) 0` on `Metric.closedBall 0 (‖χ₀‖ / 2)` by compactness
  have hcb_sub : Metric.closedBall (0 : ℂ) (‖χ₀‖ / 2) ⊆ tsShrunkPacMan b c := by
    rw [tsShrunkPacMan_def]
    exact closedBall_subset_pacManDomain (half_lt_self hR₀) (half_pos (tsPacManDelta_pos hb hc)).le
  have hds_cont : ContinuousOn (dslope (tsPsi b c) 0) (Metric.closedBall 0 (‖χ₀‖ / 2)) :=
    ((Complex.differentiableOn_dslope
      ((isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc))).mpr
      (differentiableOn_tsPsi hb hc)).continuousOn.mono hcb_sub
  obtain ⟨z_ds, _, hz_ds_max⟩ := (isCompact_closedBall (0 : ℂ) (‖χ₀‖ / 2)).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr (half_pos hR₀).le) (continuous_norm.comp_continuousOn hds_cont)
  set M_ds0 : ℝ := ‖dslope (tsPsi b c) 0 z_ds‖ + 1
  -- Global lower bound on `‖X - X_+‖ + ‖X - X_-‖ ≥ 2 b`!
  have hsum_branches : ∀ X : ℂ, 2 * b ≤ ‖X - tsBranchPlus b c‖ + ‖X - tsBranchMinus b c‖ := by
    intro X
    have hdiff : tsBranchPlus b c - tsBranchMinus b c = 2 * Complex.I * (b : ℂ) := by
      rw [tsBranchPlus_def, tsBranchMinus_def]; ring
    have htri : ‖tsBranchPlus b c - tsBranchMinus b c‖ ≤
        ‖X - tsBranchMinus b c‖ + ‖X - tsBranchPlus b c‖ := by
      have := norm_sub_le (X - tsBranchMinus b c) (X - tsBranchPlus b c)
      have hrw : (X - tsBranchMinus b c) - (X - tsBranchPlus b c) =
          tsBranchPlus b c - tsBranchMinus b c := by ring
      rwa [hrw] at this
    rw [hdiff, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one,
      Complex.norm_of_nonneg hb.le] at htri
    linarith
  -- Consequence: `1 / ‖S(X(z))‖ ≤ (1 / (b * c₁)) * (‖χ₀ - z‖^{-1/2} + ‖conj χ₀ - z‖^{-1/2})`!
  have hinv_S_bound : ∀ z ∈ tsShrunkPacMan b c,
      (‖tsS b c (tsInvSingulant b c z)‖)⁻¹ ≤
        (1 / (b * c₁)) * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
          ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
    intro z hz
    obtain ⟨hp1, _, hm1, _⟩ := hbr z hz
    obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
    have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
    set wp := ‖tsInvSingulant b c z - tsBranchPlus b c‖
    set wm := ‖tsInvSingulant b c z - tsBranchMinus b c‖
    have hS_norm : ‖tsS b c (tsInvSingulant b c z)‖ = wp * wm := by
      rw [tsS_eq_mul_branches, norm_mul]
    rw [hS_norm]
    have hmax_b := hsum_branches (tsInvSingulant b c z)
    rcases le_or_gt b wp with hbp | hbp
    · have hwm_pos : 0 < wm :=
        (mul_pos hc₁_pos (Real.rpow_pos_of_pos hd2_pos _)).trans_le hm1
      have h1 : (wp * wm)⁻¹ ≤ (b * (c₁ * ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ)))⁻¹ :=
        inv_anti₀ (mul_pos hb (mul_pos hc₁_pos (Real.rpow_pos_of_pos hd2_pos _)))
          (mul_le_mul hbp hm1 (by positivity) (by linarith))
      have hrw : (b * (c₁ * ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ)))⁻¹ =
          (1 / (b * c₁)) * ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hd2_pos.le]; field_simp [hb.ne', hc₁_pos.ne']
      have hnn : 0 ≤ (1 / (b * c₁)) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by positivity
      linarith [h1.trans_eq hrw]
    · have hbm : b ≤ wm := by dsimp only [wp, wm] at hbp hmax_b ⊢; linarith
      have h1 : (wp * wm)⁻¹ ≤ ((c₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ)) * b)⁻¹ :=
        inv_anti₀ (mul_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hd1_pos _)) hb)
          (mul_le_mul hp1 hbm hb.le (norm_nonneg _))
      have hrw : ((c₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ)) * b)⁻¹ =
          (1 / (b * c₁)) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hd1_pos.le]; field_simp [hb.ne', hc₁_pos.ne']
      have hnn : 0 ≤ (1 / (b * c₁)) * ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by positivity
      linarith [h1.trans_eq hrw]
  -- Bound 3: pole-cancelled kernel `K_pole(z) := -4(c + X)D/S^2 + 1/(χ₀ - z) + 1/(conj χ₀ - z)`
  set r_loc : ℝ := min rp b
  have hr_loc_pos : 0 < r_loc := lt_min hrp_pos hb
  have hK_pole_plus : ∃ M_kp > 0, ∀ z ∈ tsShrunkPacMan b c,
      ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r_loc →
      ‖-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
          tsS b c (tsInvSingulant b c z) ^ 2 +
        1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z)‖ ≤
        M_kp * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
    set M_kp : ℝ := (4 * b * c + (3 * c + b) * r_loc) / (b ^ 2 * c₁) +
      Real.sqrt (b ^ 2 + c ^ 2) * C_q * C₁ ^ 3 / c₁ ^ 2 +
      (2 * C₁ / b) ^ 2 / (c₁ * (b / C₁)) + 1
    -- Even simpler bound on `1 / ‖conj χ₀ - z‖` when `‖w_+‖ ≤ b`: since `‖w_+‖ + ‖w_-‖ ≥ 2 b`,
    -- `‖w_-‖ ≥ b`, so `C₁ * ‖conj χ₀ - z‖^{1/2} ≥ b`, giving `‖conj χ₀ - z‖ ≥ (b / C₁)^2`!
    set M_tot : ℝ := (4 * b * c + (3 * c + b) * r_loc) / (b ^ 2 * c₁) +
      Real.sqrt (b ^ 2 + c ^ 2) * C_q * C₁ +
      (C₁ / b) ^ 2 * Real.sqrt (3 * ‖χ₀‖ + 1) + 1
    refine ⟨M_tot, by dsimp only [M_tot]; positivity, fun z hz hw_le ↦ ?_⟩
    obtain ⟨hp1, hp2, _, hm2⟩ := hbr z hz
    obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
    have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
    set X := tsInvSingulant b c z
    set w := X - tsBranchPlus b c
    have hw_ne : w ≠ 0 := by
      rw [← norm_pos_iff]
      exact (mul_pos hc₁_pos (Real.rpow_pos_of_pos hd1_pos _)).trans_le hp1
    have hwm_ge_b : b ≤ ‖X - tsBranchMinus b c‖ := by
      have hs := hsum_branches X
      have hw_b : ‖w‖ ≤ b := hw_le.trans (min_le_right _ _)
      dsimp only [w] at hw_b; linarith
    have hm_ne : X - tsBranchMinus b c ≠ 0 := by
      rw [← norm_pos_iff]; exact hb.trans_le hwm_ge_b
    have hsplit : -4 * ((c : ℂ) + X) * tsD b c X / tsS b c X ^ 2 +
        1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z) =
      (-4 * ((c : ℂ) + X) * tsD b c X / tsS b c X ^ 2 + ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2) +
      (1 / (χ₀ - z) - ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2) +
      1 / (starRingEnd ℂ χ₀ - z) := by ring
    rw [hsplit]
    have hp_rat : ‖-4 * ((c : ℂ) + X) * tsD b c X / tsS b c X ^ 2 +
        ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2‖ ≤
        ((4 * b * c + (3 * c + b) * r_loc) / (b ^ 2 * c₁)) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
      rw [a1_rational_pole_cancel hb hw_ne hm_ne, norm_div, norm_mul, Complex.norm_pow]
      have hnum : ‖-(4 * Complex.I * (b : ℂ) * (c : ℂ)) -
          (3 * (c : ℂ) + Complex.I * (b : ℂ)) * w‖ ≤ 4 * b * c + (3 * c + b) * r_loc := by
        have ht1 := norm_sub_le (-(4 * Complex.I * (b : ℂ) * (c : ℂ)))
          ((3 * (c : ℂ) + Complex.I * (b : ℂ)) * w)
        have ha : ‖-(4 * Complex.I * (b : ℂ) * (c : ℂ))‖ = 4 * b * c := by
          rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_ofNat, norm_I, mul_one,
            Complex.norm_of_nonneg hb.le, Complex.norm_of_nonneg hc.le]
        have hb2 : ‖3 * (c : ℂ) + Complex.I * (b : ℂ)‖ ≤ 3 * c + b := by
          have := norm_add_le (3 * (c : ℂ)) (Complex.I * (b : ℂ))
          rw [norm_mul, norm_ofNat, Complex.norm_of_nonneg hc.le, norm_mul, norm_I, one_mul,
            Complex.norm_of_nonneg hb.le] at this
          exact this
        rw [norm_mul] at ht1
        have hm := mul_le_mul hb2 hw_le (norm_nonneg w) (by positivity)
        linarith
      have hden : c₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ) * b ^ 2 ≤ ‖w‖ * ‖X - tsBranchMinus b c‖ ^ 2 :=
        mul_le_mul hp1 (pow_le_pow_left₀ hb.le hwm_ge_b 2) (by positivity) (norm_nonneg w)
      calc
        ‖-(4 * Complex.I * (b : ℂ) * (c : ℂ)) - (3 * (c : ℂ) + Complex.I * (b : ℂ)) * w‖ /
            (‖w‖ * ‖X - tsBranchMinus b c‖ ^ 2)
          ≤ (4 * b * c + (3 * c + b) * r_loc) / (c₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ) * b ^ 2) :=
            div_le_div₀ (by positivity) hnum
              (mul_pos (mul_pos hc₁_pos (Real.rpow_pos_of_pos hd1_pos _)) (sq_pos_of_pos hb)) hden
        _ = ((4 * b * c + (3 * c + b) * r_loc) / (b ^ 2 * c₁)) *
              ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.rpow_neg hd1_pos.le, div_eq_mul_inv, mul_inv, mul_inv]
            ring
    have hp_quad : ‖1 / (χ₀ - z) - ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2‖ ≤
        (Real.sqrt (b ^ 2 + c ^ 2) * C_q * C₁) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
      have hcm_ne : (c : ℂ) - Complex.I * (b : ℂ) ≠ 0 := by
        intro h0; have hr := congr_arg Complex.re h0; simp at hr; linarith
      have hd1_ne' : χ₀ - z ≠ 0 := hd1_ne
      have hrw : 1 / (χ₀ - z) - ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2 =
          -((c : ℂ) - Complex.I * (b : ℂ)) *
            ((χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))) /
            ((χ₀ - z) * w ^ 2) := by
        field_simp [hd1_ne', hw_ne, hcm_ne]; ring
      rw [hrw, norm_div, norm_mul, norm_neg, norm_mul, Complex.norm_pow]
      have hcm_norm : ‖(c : ℂ) - Complex.I * (b : ℂ)‖ = Real.sqrt (b ^ 2 + c ^ 2) := by
        have heq : (c : ℂ) - Complex.I * (b : ℂ) =
            ((c : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [heq, Complex.norm_def, Complex.normSq_add_mul_I]; congr 1; ring
      rw [hcm_norm]
      have hq := hquad z (tsShrunkPacMan_subset hb hc hz) (hw_le.trans (min_le_left _ _))
      have hw3_le : ‖w‖ ^ 3 ≤ ‖w‖ ^ 2 * (C₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ)) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left hp2 (sq_nonneg _)
      calc
        Real.sqrt (b ^ 2 + c ^ 2) *
            ‖(χ₀ - z) - w ^ 2 / ((c : ℂ) - Complex.I * (b : ℂ))‖ / (‖χ₀ - z‖ * ‖w‖ ^ 2)
          ≤ Real.sqrt (b ^ 2 + c ^ 2) * (C_q * (‖w‖ ^ 2 * (C₁ * ‖χ₀ - z‖ ^ (1 / 2 : ℝ)))) /
              (‖χ₀ - z‖ * ‖w‖ ^ 2) := by
            gcongr
            exact hq.trans (mul_le_mul_of_nonneg_left hw3_le hCq_pos.le)
        _ = (Real.sqrt (b ^ 2 + c ^ 2) * C_q * C₁) *
              (‖χ₀ - z‖ ^ (1 / 2 : ℝ) / ‖χ₀ - z‖) := by
            have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_pos_iff.mpr hw_ne).ne'
            field_simp [hw2_ne, hd1_pos.ne']
        _ = (Real.sqrt (b ^ 2 + c ^ 2) * C_q * C₁) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
            congr 1
            rw [div_eq_mul_inv, ← Real.rpow_neg_one ‖χ₀ - z‖, ← Real.rpow_add hd1_pos]
            norm_num
    have hp_other : ‖1 / (starRingEnd ℂ χ₀ - z)‖ ≤
        ((C₁ / b) ^ 2 * Real.sqrt (3 * ‖χ₀‖ + 1)) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
      have hd2_lb : (b / C₁) ^ 2 ≤ ‖starRingEnd ℂ χ₀ - z‖ := by
        have h1 : b / C₁ ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ) :=
          (div_le_iff₀' hC₁_pos).mpr (hwm_ge_b.trans hm2)
        rw [← Real.sqrt_eq_rpow] at h1
        exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hd2_pos.le)
      have hd1_ub : ‖χ₀ - z‖ ≤ 3 * ‖χ₀‖ + 1 := by
        rw [tsShrunkPacMan_def, pacManDomain_def] at hz
        have hlt := (mem_ball_zero_iff.mp hz.1).le
        have hδ8 := tsPacManDelta_le_eighth b c
        have htri := norm_sub_le χ₀ z
        nlinarith
      have h1_le : 1 ≤ Real.sqrt (3 * ‖χ₀‖ + 1) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hd1_pos.le, ← Real.sqrt_eq_rpow]
        have hinv := inv_anti₀ (Real.sqrt_pos.mpr hd1_pos) (Real.sqrt_le_sqrt hd1_ub)
        calc
          1 = Real.sqrt (3 * ‖χ₀‖ + 1) * (Real.sqrt (3 * ‖χ₀‖ + 1))⁻¹ :=
            (mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne').symm
          _ ≤ Real.sqrt (3 * ‖χ₀‖ + 1) * (Real.sqrt ‖χ₀ - z‖)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
      rw [norm_div, norm_one]
      have hinv2 : 1 / ‖starRingEnd ℂ χ₀ - z‖ ≤ (C₁ / b) ^ 2 := by
        have := one_div_le_one_div_of_le (by positivity) hd2_lb
        exact this.trans_eq (by field_simp [hb.ne', hC₁_pos.ne'])
      calc
        1 / ‖starRingEnd ℂ χ₀ - z‖ ≤ (C₁ / b) ^ 2 * 1 := hinv2.trans_eq (mul_one _).symm
        _ ≤ (C₁ / b) ^ 2 * (Real.sqrt (3 * ‖χ₀‖ + 1) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = ((C₁ / b) ^ 2 * Real.sqrt (3 * ‖χ₀‖ + 1)) * ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := by ring
    have htri1 := norm_add_le
      ((-4 * ((c : ℂ) + X) * tsD b c X / tsS b c X ^ 2 + ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2) +
        (1 / (χ₀ - z) - ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2))
      (1 / (starRingEnd ℂ χ₀ - z))
    have htri2 := norm_add_le
      (-4 * ((c : ℂ) + X) * tsD b c X / tsS b c X ^ 2 + ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2)
      (1 / (χ₀ - z) - ((c : ℂ) - Complex.I * (b : ℂ)) / w ^ 2)
    have hrpow_nn : 0 ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    dsimp only [M_tot]
    nlinarith
  obtain ⟨M_kp, hMkp_pos, hkp_plus⟩ := hK_pole_plus
  -- Combine all pieces of `tsA1Tilde` across `tsShrunkPacMan b c`
  have hMX_pos : 0 < tsMaxX b c := by rw [tsMaxX_def]; positivity
  set M_D : ℝ := b ^ 2 + c * (c + tsMaxX b c)
  have hMD_pos : 0 < M_D := by dsimp only [M_D]; positivity
  -- Global bound on `dslope (tsPsi b c) 0`
  set M_ds : ℝ := M_ds0 * K₀ + (2 / ‖χ₀‖) * (M_D / (c_Xz * b * c₁) + K₀)
  have hds_bound : ∀ z ∈ tsShrunkPacMan b c,
      ‖dslope (tsPsi b c) 0 z‖ ≤ M_ds *
        (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
    intro z hz
    set R_half := ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) + ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))
    have hR_half_nn : 0 ≤ R_half := by dsimp only [R_half]; positivity
    rcases le_or_gt ‖z‖ (‖χ₀‖ / 2) with hz_sm | hz_lg
    · have hz_cb : z ∈ Metric.closedBall 0 (‖χ₀‖ / 2) := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖dslope (tsPsi b c) 0 z‖ ≤ M_ds0 := by
        have hmax : ‖dslope (tsPsi b c) 0 z‖ ≤ ‖dslope (tsPsi b c) 0 z_ds‖ := hz_ds_max hz_cb
        dsimp only [M_ds0]; linarith
      calc
        ‖dslope (tsPsi b c) 0 z‖ ≤ M_ds0 * 1 := h1.trans_eq (mul_one _).symm
        _ ≤ M_ds0 * (K₀ * R_half) :=
          mul_le_mul_of_nonneg_left (hK₀ z hz) (by dsimp only [M_ds0]; positivity)
        _ ≤ M_ds * R_half := by
          dsimp only [M_ds]
          have : 0 ≤ (2 / ‖χ₀‖) * (M_D / (c_Xz * b * c₁) + K₀) * R_half := by positivity
          linarith
    · have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_lg; linarith
      rw [dslope_of_ne _ hz_ne, slope_def_field, tsPsi_zero hb hc, sub_zero]
      rw [norm_div]
      have hPsi_ub : ‖tsPsi b c z - 1‖ ≤ (M_D / (c_Xz * b * c₁) + K₀) * R_half := by
        have htri := norm_sub_le (tsPsi b c z) 1
        rw [norm_one] at htri
        rw [tsPsi_def, norm_div, norm_neg, norm_mul] at htri
        have hD_le : ‖tsD b c (tsInvSingulant b c z)‖ ≤ M_D := by
          rw [tsD_def]
          have hX := norm_tsInvSingulant_le hb hc (tsShrunkPacMan_subset hb hc hz)
          have ht1 := norm_add_le ((b : ℂ) ^ 2) ((c : ℂ) * ((c : ℂ) + tsInvSingulant b c z))
          have ht2 := norm_add_le (c : ℂ) (tsInvSingulant b c z)
          rw [Complex.norm_pow, Complex.norm_of_nonneg hb.le, norm_mul,
            Complex.norm_of_nonneg hc.le] at ht1
          rw [Complex.norm_of_nonneg hc.le] at ht2
          dsimp only [M_D]; nlinarith
        have hPsi_n : ‖tsD b c (tsInvSingulant b c z)‖ /
            (‖tsXoZ b c z‖ * ‖tsS b c (tsInvSingulant b c z)‖) ≤
            (M_D / (c_Xz * b * c₁)) * R_half := by
          have hd_pos : 0 < c_Xz * ‖tsS b c (tsInvSingulant b c z)‖ :=
            mul_pos hcXz_pos (norm_pos_iff.mpr (tsS_invSingulant_ne_zero hb hc hz))
          have h1 : ‖tsD b c (tsInvSingulant b c z)‖ /
              (‖tsXoZ b c z‖ * ‖tsS b c (tsInvSingulant b c z)‖) ≤
              M_D / (c_Xz * ‖tsS b c (tsInvSingulant b c z)‖) :=
            div_le_div₀ hMD_pos.le hD_le hd_pos
              (mul_le_mul_of_nonneg_right (hXoZ z hz) (norm_nonneg _))
          have h2 : M_D / (c_Xz * ‖tsS b c (tsInvSingulant b c z)‖) =
              (M_D / c_Xz) * (‖tsS b c (tsInvSingulant b c z)‖)⁻¹ := by ring
          have h3 := mul_le_mul_of_nonneg_left (hinv_S_bound z hz)
            (by positivity : 0 ≤ M_D / c_Xz)
          exact (h1.trans_eq h2).trans (h3.trans_eq (by dsimp only [R_half]; ring))
        have h1_k := hK₀ z hz
        dsimp only [R_half] at hPsi_n ⊢
        rw [tsPsi_def]
        linarith
      have hdiv_z : ‖tsPsi b c z - 1‖ / ‖z‖ ≤ ‖tsPsi b c z - 1‖ / (‖χ₀‖ / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hR₀) hz_lg.le
      have hrew : ‖tsPsi b c z - 1‖ / (‖χ₀‖ / 2) = (2 / ‖χ₀‖) * ‖tsPsi b c z - 1‖ := by
        field_simp [hR₀.ne']
      calc
        ‖tsPsi b c z - 1‖ / ‖z‖ ≤ (2 / ‖χ₀‖) * ((M_D / (c_Xz * b * c₁) + K₀) * R_half) :=
          (hdiv_z.trans_eq hrew).trans (mul_le_mul_of_nonneg_left hPsi_ub (by positivity))
        _ ≤ M_ds * R_half := by
          dsimp only [M_ds]
          have : 0 ≤ M_ds0 * K₀ * R_half := by dsimp only [M_ds0]; positivity
          linarith
  -- Global bound on `K_pole` (via `X_+`, `X_-` conjugation, and interior away from both)
  set M_kp_int : ℝ := (4 * (c + tsMaxX b c) * M_D / r_loc ^ 4 + 2 * (C₁ / r_loc) ^ 2) * K₀
  set M_kp_all : ℝ := M_kp + M_kp_int
  have hK_pole_all : ∀ z ∈ tsShrunkPacMan b c,
      ‖-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
          tsS b c (tsInvSingulant b c z) ^ 2 +
        1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z)‖ ≤
        M_kp_all * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
          ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
    intro z hz
    by_cases hwp : ‖tsInvSingulant b c z - tsBranchPlus b c‖ ≤ r_loc
    · have h1 := hkp_plus z hz hwp
      have hnn1 : 0 ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_nonneg (norm_nonneg _) _
      have hnn2 : 0 ≤ M_kp_int * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
          ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
        dsimp only [M_kp_int]; positivity
      dsimp only [M_kp_all]; nlinarith [Real.rpow_nonneg (norm_nonneg (χ₀ - z)) (-(1 / 2 : ℝ))]
    · by_cases hwm : ‖tsInvSingulant b c z - tsBranchMinus b c‖ ≤ r_loc
      · -- Apply `hkp_plus` at `conj z`!
        have hcz := conj_mem_tsShrunkPacMan hz
        have hcz_big := tsShrunkPacMan_subset hb hc hz
        have hwp_cz : ‖tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c‖ ≤ r_loc := by
          have hrw : tsInvSingulant b c (starRingEnd ℂ z) - tsBranchPlus b c =
              starRingEnd ℂ (tsInvSingulant b c z - tsBranchMinus b c) := by
            rw [tsInvSingulant_conj hb hc hcz_big, tsBranchPlus_def, tsBranchMinus_def]
            simp [sub_eq_add_neg]
          rwa [hrw, Complex.norm_conj]
        have h1 := hkp_plus (starRingEnd ℂ z) hcz hwp_cz
        have hlhs_eq :
            ‖-4 * ((c : ℂ) + tsInvSingulant b c (starRingEnd ℂ z)) *
                tsD b c (tsInvSingulant b c (starRingEnd ℂ z)) /
                tsS b c (tsInvSingulant b c (starRingEnd ℂ z)) ^ 2 +
              1 / (χ₀ - starRingEnd ℂ z) + 1 / (starRingEnd ℂ χ₀ - starRingEnd ℂ z)‖ =
            ‖-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
                tsS b c (tsInvSingulant b c z) ^ 2 +
              1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z)‖ := by
          rw [tsInvSingulant_conj hb hc hcz_big]
          have hconj : -4 * ((c : ℂ) + starRingEnd ℂ (tsInvSingulant b c z)) *
              tsD b c (starRingEnd ℂ (tsInvSingulant b c z)) /
              tsS b c (starRingEnd ℂ (tsInvSingulant b c z)) ^ 2 +
              1 / (χ₀ - starRingEnd ℂ z) + 1 / (starRingEnd ℂ χ₀ - starRingEnd ℂ z) =
              starRingEnd ℂ (-4 * ((c : ℂ) + tsInvSingulant b c z) *
                tsD b c (tsInvSingulant b c z) / tsS b c (tsInvSingulant b c z) ^ 2 +
                1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z)) := by
            simp only [tsD_def, tsS_def, map_add, map_sub, map_mul, map_div₀, map_neg, map_pow,
              map_ofNat, map_one, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
              RingHom.id_apply]
            ring
          rw [hconj, Complex.norm_conj]
        have hrhs_eq : ‖χ₀ - starRingEnd ℂ z‖ = ‖starRingEnd ℂ χ₀ - z‖ := by
          have hrw : χ₀ - starRingEnd ℂ z = starRingEnd ℂ (starRingEnd ℂ χ₀ - z) := by simp
          rw [hrw, Complex.norm_conj]
        rw [hlhs_eq, hrhs_eq] at h1
        have hnn1 : 0 ≤ ‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
        have hnn2 : 0 ≤ M_kp_int * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
            ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
          dsimp only [M_kp_int]; positivity
        dsimp only [M_kp_all]
        nlinarith [Real.rpow_nonneg (norm_nonneg (starRingEnd ℂ χ₀ - z)) (-(1 / 2 : ℝ))]
      · -- Away from both `X_+` and `X_-`: both `‖w_+‖ > r_loc` and `‖w_-‖ > r_loc`
        have hwp_gt : r_loc < ‖tsInvSingulant b c z - tsBranchPlus b c‖ := lt_of_not_ge hwp
        have hwm_gt : r_loc < ‖tsInvSingulant b c z - tsBranchMinus b c‖ := lt_of_not_ge hwm
        obtain ⟨_, hp2, _, hm2⟩ := hbr z hz
        obtain ⟨hd1_ne, hd2_ne⟩ := tsSub_chi0_ne_zero hb hc hz
        have hd1_pos : 0 < ‖χ₀ - z‖ := norm_pos_iff.mpr hd1_ne
        have hd2_pos : 0 < ‖starRingEnd ℂ χ₀ - z‖ := norm_pos_iff.mpr hd2_ne
        have hd1_lb : (r_loc / C₁) ^ 2 ≤ ‖χ₀ - z‖ := by
          have h1 : r_loc / C₁ ≤ ‖χ₀ - z‖ ^ (1 / 2 : ℝ) :=
            (div_le_iff₀' hC₁_pos).mpr (hwp_gt.le.trans hp2)
          rw [← Real.sqrt_eq_rpow] at h1
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hd1_pos.le)
        have hd2_lb : (r_loc / C₁) ^ 2 ≤ ‖starRingEnd ℂ χ₀ - z‖ := by
          have h1 : r_loc / C₁ ≤ ‖starRingEnd ℂ χ₀ - z‖ ^ (1 / 2 : ℝ) :=
            (div_le_iff₀' hC₁_pos).mpr (hwm_gt.le.trans hm2)
          rw [← Real.sqrt_eq_rpow] at h1
          exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt hd2_pos.le)
        have hS2_lb : r_loc ^ 4 ≤ ‖tsS b c (tsInvSingulant b c z) ^ 2‖ := by
          rw [Complex.norm_pow, tsS_eq_mul_branches, norm_mul]
          have hm := mul_le_mul hwp_gt.le hwm_gt.le hr_loc_pos.le (norm_nonneg _)
          have hsq := pow_le_pow_left₀ (by positivity) hm 2
          exact hsq.trans_eq' (by ring)
        have hX := norm_tsInvSingulant_le hb hc (tsShrunkPacMan_subset hb hc hz)
        have hcX : ‖(c : ℂ) + tsInvSingulant b c z‖ ≤ c + tsMaxX b c := by
          have := norm_add_le (c : ℂ) (tsInvSingulant b c z)
          rw [Complex.norm_of_nonneg hc.le] at this; linarith
        have hD_le : ‖tsD b c (tsInvSingulant b c z)‖ ≤ M_D := by
          rw [tsD_def]
          have ht := norm_add_le ((b : ℂ) ^ 2) ((c : ℂ) * ((c : ℂ) + tsInvSingulant b c z))
          rw [Complex.norm_pow, Complex.norm_of_nonneg hb.le, norm_mul,
            Complex.norm_of_nonneg hc.le] at ht
          dsimp only [M_D]; nlinarith
        have ht_rat : ‖-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
            tsS b c (tsInvSingulant b c z) ^ 2‖ ≤ 4 * (c + tsMaxX b c) * M_D / r_loc ^ 4 := by
          rw [norm_div, norm_mul, norm_mul, norm_neg, norm_ofNat]
          exact div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left hcX (by norm_num)) hD_le (norm_nonneg _)
              (by positivity))
            (by positivity) hS2_lb
        have ht_p1 : ‖1 / (χ₀ - z)‖ ≤ (C₁ / r_loc) ^ 2 := by
          rw [norm_div, norm_one]
          exact (one_div_le_one_div_of_le (by positivity) hd1_lb).trans_eq
            (by field_simp [hr_loc_pos.ne', hC₁_pos.ne'])
        have ht_p2 : ‖1 / (starRingEnd ℂ χ₀ - z)‖ ≤ (C₁ / r_loc) ^ 2 := by
          rw [norm_div, norm_one]
          exact (one_div_le_one_div_of_le (by positivity) hd2_lb).trans_eq
            (by field_simp [hr_loc_pos.ne', hC₁_pos.ne'])
        have htri1 := norm_add_le
          (-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
              tsS b c (tsInvSingulant b c z) ^ 2 + 1 / (χ₀ - z))
          (1 / (starRingEnd ℂ χ₀ - z))
        have htri2 := norm_add_le
          (-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
              tsS b c (tsInvSingulant b c z) ^ 2)
          (1 / (χ₀ - z))
        have hconst : ‖-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
            tsS b c (tsInvSingulant b c z) ^ 2 +
            1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z)‖ ≤
            4 * (c + tsMaxX b c) * M_D / r_loc ^ 4 + 2 * (C₁ / r_loc) ^ 2 := by linarith
        have hm := mul_le_mul hconst (hK₀ z hz) zero_le_one
          (by positivity)
        rw [mul_one] at hm
        have hnn : 0 ≤ M_kp * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
            ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by positivity
        dsimp only [M_kp_all, M_kp_int]
        linarith
  -- Assemble total bound on `tsA1Tilde`
  set M_A1 : ℝ := M_ds + c / (b * c₁) + M_kp_all
  have hMA1_pos : 0 < M_A1 := by
    dsimp only [M_A1, M_ds, M_ds0, M_kp_all, M_kp_int]; positivity
  have hA1_ub : ∀ z ∈ tsShrunkPacMan b c,
      ‖tsA1Tilde b c z‖ ≤ M_A1 * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
        ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
    intro z hz
    have hS_ne := tsS_invSingulant_ne_zero hb hc hz
    have hrw : tsA1Tilde b c z = dslope (tsPsi b c) 0 z +
        (c : ℂ) / tsS b c (tsInvSingulant b c z) +
        (-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
          tsS b c (tsInvSingulant b c z) ^ 2 +
          1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z)) := by
      rw [tsA1Tilde_def, tsA1_def]
      field_simp [hS_ne]; ring
    rw [hrw]
    have h1 := hds_bound z hz
    have h2 : ‖(c : ℂ) / tsS b c (tsInvSingulant b c z)‖ ≤
        (c / (b * c₁)) * (‖χ₀ - z‖ ^ (-(1 / 2 : ℝ)) +
          ‖starRingEnd ℂ χ₀ - z‖ ^ (-(1 / 2 : ℝ))) := by
      rw [norm_div, Complex.norm_of_nonneg hc.le, div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (hinv_S_bound z hz) hc.le).trans_eq (by ring)
    have h3 := hK_pole_all z hz
    have htri1 := norm_add_le
      (dslope (tsPsi b c) 0 z + (c : ℂ) / tsS b c (tsInvSingulant b c z))
      (-4 * ((c : ℂ) + tsInvSingulant b c z) * tsD b c (tsInvSingulant b c z) /
        tsS b c (tsInvSingulant b c z) ^ 2 + 1 / (χ₀ - z) + 1 / (starRingEnd ℂ χ₀ - z))
    have htri2 := norm_add_le (dslope (tsPsi b c) 0 z) ((c : ℂ) / tsS b c (tsInvSingulant b c z))
    dsimp only [M_A1]; linarith
  obtain ⟨C_A1, hCA1_pos, hCA1⟩ := tsShrunkPacMan_taylorCoeff_bound hb hc hMA1_pos.le
    (differentiableOn_tsA1Tilde hb hc) hA1_ub
  exact ⟨C_A1, hCA1_pos, fun r ↦ by rw [tsA1TildeCoeff_def]; exact hCA1 r⟩

/-- Geometric bound `‖tsP2InvCoeff b c r‖ ≤ C_P2 / ‖χ_0‖^r` on `[z^r] (P_2(z)⁻¹)` via partial
fractions at `χ_0` and `conj χ_0`. -/
theorem exists_tsP2InvCoeff_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∃ C_P2 > 0, ∀ r : ℕ,
      ‖tsP2InvCoeff b c r‖ ≤ C_P2 / ‖tsSingulant₀ b c‖ ^ r := by
  set χ₀ := tsSingulant₀ b c
  have hχ_ne : χ₀ ≠ 0 := tsSingulant₀_ne_zero hb.ne' hc
  have hχb_ne : starRingEnd ℂ χ₀ ≠ 0 := star_ne_zero.mpr hχ_ne
  have hR₀ : 0 < ‖χ₀‖ := norm_pos_iff.mpr hχ_ne
  obtain ⟨_, him_lt⟩ := tsSingulant₀_im_bounds hb hc
  have hdiff_ne : starRingEnd ℂ χ₀ - χ₀ ≠ 0 := by
    intro h0
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
    linarith
  set K_pf : ℂ := χ₀ * starRingEnd ℂ χ₀ / (starRingEnd ℂ χ₀ - χ₀)
  have hpf_ev : (fun z ↦ (tsP2 b c z)⁻¹) =ᶠ[𝓝 0]
      fun z ↦ K_pf * ((χ₀ - z) ^ (-((1 : ℕ) : ℤ)) -
        (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) := by
    filter_upwards [(isOpen_tsShrunkPacMan hb hc).mem_nhds (zero_mem_tsShrunkPacMan hb hc)]
      with z hz
    obtain ⟨hd1, hd2⟩ := tsSub_chi0_ne_zero hb hc hz
    have hd1' : χ₀ - z ≠ 0 := hd1
    have hd2' : starRingEnd ℂ χ₀ - z ≠ 0 := hd2
    have hχ' : tsSingulant₀ b c = χ₀ := rfl
    dsimp only [K_pf]
    rw [tsP2_def, hχ']
    simp only [Nat.cast_one, zpow_neg_one]
    field_simp [hχ_ne, hχb_ne, hdiff_ne, hd1', hd2']
    ring
  refine ⟨2 * ‖K_pf‖ / ‖χ₀‖ + 1, by positivity, fun r ↦ ?_⟩
  rw [tsP2InvCoeff_def, tsTaylorCoeff_congr_nhds hpf_ev]
  have han1 : AnalyticAt ℂ (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχ_ne)
  have han2 : AnalyticAt ℂ (fun z ↦ (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    (analyticAt_const.sub analyticAt_id).zpow (by simpa using hχb_ne)
  have hsub_an : AnalyticAt ℂ
      (fun z ↦ (χ₀ - z) ^ (-((1 : ℕ) : ℤ)) - (starRingEnd ℂ χ₀ - z) ^ (-((1 : ℕ) : ℤ))) 0 :=
    han1.sub han2
  rw [tsTaylorCoeff_const_mul K_pf hsub_an r, tsTaylorCoeff_sub han1 han2 r,
    tsTaylorCoeff_inv_sub_pow hχ_ne le_rfl r, tsTaylorCoeff_inv_sub_pow hχb_ne le_rfl r]
  have hgam_eq : Real.Gamma ((1 : ℕ) + (r : ℝ)) / (Real.Gamma (1 : ℕ) * r.factorial) = 1 := by
    have hrw : ((1 : ℕ) : ℝ) + (r : ℝ) = (r : ℝ) + 1 := by push_cast; ring
    rw [hrw, Real.Gamma_nat_eq_factorial, Nat.cast_one, Real.Gamma_one, one_mul, div_self]
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [hgam_eq, Complex.ofReal_one, norm_mul]
  have htri := norm_sub_le ((1 : ℂ) / χ₀ ^ (1 + r)) ((1 : ℂ) / starRingEnd ℂ χ₀ ^ (1 + r))
  rw [norm_div, norm_one, Complex.norm_pow, norm_div, norm_one, Complex.norm_pow,
    Complex.norm_conj] at htri
  calc
    ‖K_pf‖ * ‖(1 : ℂ) / χ₀ ^ (1 + r) - (1 : ℂ) / starRingEnd ℂ χ₀ ^ (1 + r)‖
      ≤ ‖K_pf‖ * (1 / ‖χ₀‖ ^ (1 + r) + 1 / ‖χ₀‖ ^ (1 + r)) :=
        mul_le_mul_of_nonneg_left htri (norm_nonneg _)
    _ = (2 * ‖K_pf‖ / ‖χ₀‖) / ‖χ₀‖ ^ r := by
        rw [pow_add, pow_one]; field_simp [hR₀.ne']; ring
    _ ≤ (2 * ‖K_pf‖ / ‖χ₀‖ + 1) / ‖χ₀‖ ^ r := by gcongr; linarith

end Papers.arxiv_2509_14763
