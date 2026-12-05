module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12654.OvercrowdingCounterexample
public import Papers.arxiv_2511_12654.BulkRegions
public import Papers.arxiv_2511_12654.HardWallEdge

/-!
# Main Asymptotic Summary Results (`conditional distribution summary` and Remarks)

This module brings together the main theorems of Offer Kopelevitch, *The Ginibre Ensemble
Conditioned on an Overcrowding Event* (`arXiv:2511.12654`), bridging the quantitative subset
estimates of `BulkRegions` to the `AsymptoticallySimilar` (`o(c_N^k)`) sum-expectation formulation
of Definition `asymptotic similarity def` and Theorem `conditional distribution summary`:

* `ginibre_regions_interior_sum_isLittleO`: Region 1 (`D(0, R)`) `o((innerIntensity N c)^k)`
  asymptotic similarity for `c ∈ (1 - R^2, 1]` (including the `c = 1` hole boundary).
* `ginibre_regions_exterior_sum_isLittleO`: Region 2 (`{|z| > R + ε}`) `o((outerIntensity N)^k)`
  asymptotic similarity for `c ∈ (1 - R^2, 1]`.
* `conditional_distribution_summary`: Theorem `conditional distribution summary` (Parts 1, 2, 3),
  bundling the bulk interior, bulk exterior, and hard-wall edge scaling limits together with
  quantitative convergence rates.
* `condGinibreOuterSumExp_eq_integral_kPoint`, `condGinibreInnerSumExp_eq_integral_kPoint`:
  `k`-point correlation function integral formulas for the conditioned mixtures (Remark 1 and
  Remark following Proposition `unconditioned set probability`).
* `intensity_orders_summary`: summary of the `Θ(N)` bulk and `Θ(1)` edge intensity scales
  (Remark 2).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

open Asymptotics Filter MeasureTheory Set
open scoped BigOperators ENNReal Real Topology

namespace Papers.arxiv_2511_12654

public section

/-! ### 1. Zero-Index, Zero-Kernel, Integrability, and Intensity-Scale Bridge Helpers -/

private lemma detSumExpectation_fin_zero (K : ℂ → ℂ → ℂ) (f : (Fin 0 → ℂ) → ℂ) :
    detSumExpectation MeasureTheory.volume K f = f ![] := by
  rw [detSumExpectation_def]
  have hfun : (fun x : Fin 0 → ℂ ↦ f x * detCorrelation K x) = fun _ ↦ f ![] := by
    ext x
    have hdet : detCorrelation K x = 1 := by
      rw [detCorrelation_def]
      exact Matrix.det_isEmpty
    rw [hdet, mul_one]
    exact congrArg f (Subsingleton.elim x ![])
  have hpi : IsProbabilityMeasure (MeasureTheory.Measure.pi fun _ : Fin 0 ↦
      (MeasureTheory.volume : MeasureTheory.Measure ℂ)) := by
    refine ⟨?_⟩
    rw [MeasureTheory.Measure.pi_univ]
    simp
  rw [hfun, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private lemma detSumExpectation_zero_kernel {k : ℕ} (hk : 1 ≤ k) (f : (Fin k → ℂ) → ℂ) :
    detSumExpectation MeasureTheory.volume (fun _ _ : ℂ ↦ 0) f = 0 := by
  rw [detSumExpectation_def]
  have hfun : ∀ x : Fin k → ℂ, f x * detCorrelation (fun _ _ : ℂ ↦ 0) x = 0 := fun x ↦ by
    have hdet : detCorrelation (fun _ _ : ℂ ↦ 0) x = 0 := by
      rw [detCorrelation_def, detKernelMatrix_def]
      exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk⟩ fun _ ↦ rfl
    rw [hdet, mul_zero]
  simp_rw [hfun, integral_zero]

private lemma scaledGinibreKernel_zero_eq (α : ℝ) :
    scaledGinibreKernel 0 α = fun _ _ : ℂ ↦ 0 := by
  ext z w
  rw [scaledGinibreKernel_def, ginibreKernel_def, Finset.range_zero, Finset.sum_empty, mul_zero]

private lemma condGinibreInnerSumExp_fin_zero {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) {R : ℝ}
    (hR : 0 < R) (f : (Fin 0 → ℂ) → ℂ) :
    condGinibreInnerSumExp N m 0 R f = f ![] := by
  have hf_meas : Measurable f := measurable_of_countable f
  have hf_bd : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C :=
    ⟨‖f ![]‖, fun x ↦ by rw [Subsingleton.elim x ![]]⟩
  rw [ginibre_inner_conditioned_mixture hN hm (Nat.zero_le _) hR hf_meas hf_bd]
  simp_rw [detSumExpectation_fin_zero]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_condSubsetWeight_eq_one hm hN hR,
    Complex.ofReal_one, one_mul]

private lemma isLittleO_of_norm_le_pow_mul_log_div {g : ℕ → ℂ} {c : ℕ → ℝ} {k N₀ : ℕ}
    {C α : ℝ} (hα : 0 < α)
    (h_g : ∀ N ≥ N₀, ‖g N‖ ≤ C * (N : ℝ) ^ k * (Real.log (N : ℝ) / (N : ℝ)))
    (h_c : ∀ N ≥ N₀, α * (N : ℝ) ≤ c N) :
    g =o[atTop] fun N ↦ (c N) ^ k := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ (C / α ^ k) * (Real.log (N : ℝ) / (N : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [pow_one, one_mul, add_zero] using h0.const_mul (C / α ^ k)
  filter_upwards [eventually_ge_atTop (max N₀ 1), htend.eventually (eventually_le_nhds hε)]
    with N hN hle
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hα_pow : 0 < α ^ k := pow_pos hα k
  have hc_pow : (α * (N : ℝ)) ^ k ≤ (c N) ^ k :=
    pow_le_pow_left₀ (mul_nonneg hα.le hN_pos.le) (h_c N hN0) k
  have hnorm_c : ‖(c N) ^ k‖ = (c N) ^ k :=
    Real.norm_of_nonneg (le_trans (by positivity) hc_pow)
  calc ‖g N‖ ≤ C * (N : ℝ) ^ k * (Real.log (N : ℝ) / (N : ℝ)) := h_g N hN0
    _ = ((C / α ^ k) * (Real.log (N : ℝ) / (N : ℝ))) * (α * (N : ℝ)) ^ k := by
        rw [mul_pow]; field_simp [hα_pow.ne']
    _ ≤ ε * (α * (N : ℝ)) ^ k := mul_le_mul_of_nonneg_right hle (by positivity)
    _ ≤ ε * (c N) ^ k := mul_le_mul_of_nonneg_left hc_pow hε.le
    _ = ε * ‖(c N) ^ k‖ := by rw [hnorm_c]

private lemma integrable_f_mul_detCorrelation_subsetRegion {N k : ℕ} (hN : 0 < N)
    {R : ℝ} (hR : 0 < R) (isOuter : Bool) (W : Finset (Fin N))
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f) (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun x : Fin k → ℂ ↦
      f x * detCorrelation (subsetRegionKernel N R isOuter W) x)
      (MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume) := by
  classical
  obtain ⟨Cf, hCf⟩ := hf_bound
  let reg : ℂ → Prop := fun z ↦ if isOuter then R < ‖z‖ else ‖z‖ < R
  let S_reg : Set (Fin k → ℂ) := {x : Fin k → ℂ | ∀ a : Fin k, reg (x a)}
  have hset : MeasurableSet S_reg := by
    have heq : S_reg = Set.pi Set.univ fun _ : Fin k ↦ {z : ℂ | reg z} := by
      ext x; simp [S_reg]
    rw [heq]
    refine MeasurableSet.pi Set.countable_univ fun _ _ ↦ ?_
    cases isOuter
    · exact measurableSet_lt continuous_norm.measurable measurable_const
    · exact measurableSet_lt measurable_const continuous_norm.measurable
  let cMode : Fin N → ℝ := fun j ↦
    if isOuter then Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)
    else 1 - Real.regularizedUpperGamma (j.1 + 1) (N * R ^ 2)
  let H_W : (Fin k → ℂ) → ℂ := fun x ↦
    ∑ ρ : Equiv.Perm (Fin k), ∑ u : Fin k → W,
      ((Equiv.Perm.sign ρ : ℤ) : ℂ) *
        (∏ a : Fin k, Complex.ofReal (Real.sqrt (cMode (u a).1))⁻¹) ^ 2 *
        (f x * ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1.1 (x a) *
          starRingEnd ℂ (ginibreBasis N (u a).1.1 (x a)))
  have hdet_eq :
      (fun x : Fin k → ℂ ↦ f x * detCorrelation (subsetRegionKernel N R isOuter W) x) =
      S_reg.indicator H_W := by
    ext x
    by_cases hx : ∀ a : Fin k, reg (x a)
    · have hxS : x ∈ S_reg := hx
      rw [indicator_of_mem hxS, detCorrelation_def, detKernelMatrix_def, Matrix.det_apply,
        Finset.mul_sum]
      dsimp [H_W]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      let mode : ℕ → ℂ → ℂ := fun j z ↦
        if isOuter then ginibreOuterMode N j R z else ginibreInnerMode N j R z
      have hker_mat :
          (∏ i : Fin k, subsetRegionKernel N R isOuter W (x (ρ i)) (x i)) =
          ∏ i : Fin k, ∑ j : W, mode j.1.1 (x (ρ i)) * starRingEnd ℂ (mode j.1.1 (x i)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hxi := hx (ρ i)
        have hxj := hx i
        dsimp [reg] at hxi hxj
        cases isOuter
        · simp only [Bool.false_eq_true, ↓reduceIte] at hxi hxj
          rw [subsetRegionKernel_eq]
          simp only [Bool.false_eq_true, ↓reduceIte, hxi, hxj, and_self, mode]
          exact (Finset.sum_attach W _).symm
        · simp only [↓reduceIte] at hxi hxj
          rw [subsetRegionKernel_eq]
          simp only [↓reduceIte, hxi, hxj, and_self, mode]
          exact (Finset.sum_attach W _).symm
      rw [hker_mat, Fintype.prod_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hmode : ∀ i : Fin k,
          mode (u i).1.1 (x (ρ i)) * starRingEnd ℂ (mode (u i).1.1 (x i)) =
          (Complex.ofReal (Real.sqrt (cMode (u i).1))⁻¹) ^ 2 *
            (ginibreBasis N (u i).1.1 (x (ρ i)) *
              starRingEnd ℂ (ginibreBasis N (u i).1.1 (x i))) := fun i ↦ by
        cases isOuter
        · dsimp [mode, cMode]
          rw [ginibreInnerMode_eq_smul_ginibreBasis hN (u i).1.1 hR,
            ginibreInnerMode_eq_smul_ginibreBasis hN (u i).1.1 hR, map_mul, Complex.conj_ofReal]
          ring
        · dsimp [mode, cMode]
          rw [ginibreOuterMode_eq_smul_ginibreBasis hN (u i).1.1 hR,
            ginibreOuterMode_eq_smul_ginibreBasis hN (u i).1.1 hR, map_mul, Complex.conj_ofReal]
          ring
      simp_rw [hmode, Finset.prod_mul_distrib]
      have hperm_u :
          (∏ i : Fin k, ginibreBasis N (u i).1.1 (x (ρ i))) =
            ∏ i : Fin k, ginibreBasis N (u (ρ⁻¹ i)).1.1 (x i) := by
        have h0 := (Equiv.prod_comp ρ
          (fun i : Fin k ↦ ginibreBasis N (u (ρ⁻¹ i)).1.1 (x i))).symm
        rw [h0]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [Equiv.Perm.inv_def]
      rw [hperm_u, ← Finset.prod_pow]
      simp only [Equiv.Perm.inv_def]
      ring
    · have hxS : x ∉ S_reg := hx
      rw [indicator_of_notMem hxS]
      push Not at hx
      obtain ⟨b₀, hb₀⟩ := hx
      have hdet0 : detCorrelation (subsetRegionKernel N R isOuter W) x = 0 := by
        rw [detCorrelation_def, detKernelMatrix_def]
        refine Matrix.det_eq_zero_of_row_eq_zero b₀ fun c ↦ ?_
        cases isOuter
        · simp only [reg, Bool.false_eq_true, ↓reduceIte] at hb₀
          simp [subsetRegionKernel_eq, hb₀]
        · simp only [reg, ↓reduceIte] at hb₀
          simp [subsetRegionKernel_eq, hb₀]
      rw [hdet0, mul_zero]
  rw [hdet_eq, ← MeasureTheory.volume_pi]
  refine Integrable.indicator ?_ hset
  dsimp [H_W]
  refine integrable_finsetSum _ fun ρ _ ↦ integrable_finsetSum _ fun u _ ↦ ?_
  refine Integrable.const_mul ?_ _
  have hprod : Integrable (fun x : Fin k → ℂ ↦
      ∏ a : Fin k, ginibreBasis N (u (ρ⁻¹ a)).1.1 (x a) *
        starRingEnd ℂ (ginibreBasis N (u a).1.1 (x a))) := by
    rw [MeasureTheory.volume_pi]
    exact MeasureTheory.Integrable.fintype_prod (𝕜 := ℂ)
      (μ := fun _ : Fin k ↦ (volume : Measure ℂ))
      (f := fun (a : Fin k) (z : ℂ) ↦
        ginibreBasis N (u (ρ⁻¹ a)).1.1 z * starRingEnd ℂ (ginibreBasis N (u a).1.1 z))
      fun a ↦ integrable_ginibreBasis_mul_conj hN (u (ρ⁻¹ a)).1.1 (u a).1.1
  exact hprod.bdd_mul hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall hCf)

/-! ### 2. Asymptotic Similarity Bridges for Bulk Regions (`Theorem 1.2`, Parts 1 & 2) -/

/-- Region 1 sum-expectation asymptotic similarity (`conditional distribution summary`, Part 1):
for $0 < R < 1$, $c \in (1 - R^2, 1]$, any $k \in \mathbb{N}$, and any bounded Lipschitz function
$f : (\mathrm{Fin}\,k \to \mathbb{C}) \to \mathbb{C}$ with compact support inside $D(0, R)^k$,
the conditioned interior `k`-tuple sum expectation satisfies
$$E_{\mathrm{in}, N}(f) - E_{\sqrt{\frac{N - N_c}{N}} \mathcal{G}_{N - N_c}}(f) =
  o\bigl((\mathrm{innerIntensity}\,N\,c)^k\bigr).$$ -/
theorem ginibre_regions_interior_sum_isLittleO {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (k : ℕ) (f : (Fin k → ℂ) → ℂ)
    (hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f) (hf_lip : ∃ L : NNReal, LipschitzWith L f)
    (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, ‖x a‖ < R}) :
    (fun N ↦ condGinibreInnerSumExp N (overcrowdingCount c N) k R f -
      detSumExpectation MeasureTheory.volume
        (scaledGinibreKernel (N - overcrowdingCount c N)
          (Real.sqrt (((N : ℝ) - (overcrowdingCount c N : ℝ)) / (N : ℝ)))) f) =o[atTop]
      fun N ↦ (innerIntensity N c) ^ k := by
  have hc_pos : 0 < c := by nlinarith
  rcases hc1.eq_or_lt with rfl | hc_lt
  · have hev : ∀ N ≥ 1,
        condGinibreInnerSumExp N (overcrowdingCount 1 N) k R f -
          detSumExpectation MeasureTheory.volume
            (scaledGinibreKernel (N - overcrowdingCount 1 N)
              (Real.sqrt (((N : ℝ) - (overcrowdingCount 1 N : ℝ)) / (N : ℝ)))) f = 0 := by
      intro N hN
      have hm_eq : overcrowdingCount 1 N = N := by
        rw [overcrowdingCount_def, one_mul, Nat.floor_natCast]
      have hNm_eq : N - overcrowdingCount 1 N = 0 := by rw [hm_eq, Nat.sub_self]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [condGinibreInnerSumExp_fin_zero hN hm_eq.le hR0 f, detSumExpectation_fin_zero,
          sub_self]
      · rw [(ginibre_regions_interior_hole R N k hk_pos f).1, hNm_eq,
          scaledGinibreKernel_zero_eq, detSumExpectation_zero_kernel hk_pos f, sub_self]
    exact (Asymptotics.isLittleO_zero _ atTop).congr'
      (eventually_ge_atTop 1 |>.mono fun N hN ↦ (hev N hN).symm) EventuallyEq.rfl
  · have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
    obtain ⟨C, _hC, N₁, hreg⟩ := ginibre_regions_interior hR0 hR1 hc0 hc_lt k f hf_bound
      hf_lip hf_cs hf_supp
    have hf_meas : Measurable f := hf_lip.choose_spec.continuous.measurable
    let N₂ : ℕ := Nat.ceil (((k : ℝ) + 1) / (1 - c)) + 3
    refine isLittleO_of_norm_le_pow_mul_log_div (C := C) (half_pos h1c) (N₀ := max N₁ N₂)
      (fun N hN ↦ ?_) (fun N hN ↦ ?_)
    · have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
      have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
      have hN_pos : 0 < N := by dsimp [N₂] at hN2; omega
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      let m : ℕ := overcrowdingCount c N
      have hm_le : m ≤ N := overcrowdingCount_le_of_le_one hc_lt.le N
      have hm_fl : (m : ℝ) ≤ c * (N : ℝ) := by
        dsimp [m]; rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
      have hNm_ge : (1 - c) * (N : ℝ) ≤ ((N - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hm_le]; linarith
      have hk1_le : (k : ℝ) + 1 ≤ ((N - m : ℕ) : ℝ) := by
        have hceil : ((k : ℝ) + 1) / (1 - c) ≤ (N : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N₂] at hN2; omega))
        exact (((div_le_iff₀ h1c).mp hceil).trans_eq (mul_comm _ _)).trans hNm_ge
      have hk_Nm : k ≤ N - m := Nat.cast_le (α := ℝ).mp (by linarith)
      have hNm_pos : 0 < N - m := by
        have h1 : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by
          linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        exact Nat.cast_pos (α := ℝ).mp h1
      have hα_pos : 0 < Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ)) := by
        rw [← Nat.cast_sub hm_le]
        exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hNm_pos) hN_real)
      have hdesc_pos : (0 : ℝ) < (Nat.descFactorial (N - m) k : ℝ) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
        exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
          (Nat.cast_pos.mpr (Nat.choose_pos hk_Nm))
      have hsub_eq :
          condGinibreInnerSumExp N m k R f -
            detSumExpectation MeasureTheory.volume
              (scaledGinibreKernel (N - m)
                (Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ)))) f =
          Complex.ofReal (Nat.descFactorial (N - m) k : ℝ) *
            (condGinibreInnerSubsetExp N m k R f -
              scaledGinibreSubsetExp (N - m) k
                (Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))) f) := by
        rw [condGinibreInnerSubsetExp_def,
          scaledGinibreSubsetExp_eq_detSubsetExpectation hNm_pos hk_Nm hα_pos hf_meas hf_bound,
          detSubsetExpectation_def, mul_sub, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hdesc_pos.ne', Complex.ofReal_one, one_mul, one_mul]
      have hdesc_le : (Nat.descFactorial (N - m) k : ℝ) ≤ (N : ℝ) ^ k := by
        exact_mod_cast (Nat.descFactorial_le_pow (N - m) k).trans
          (Nat.pow_le_pow_left (Nat.sub_le N m) k)
      rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdesc_pos.le]
      calc (Nat.descFactorial (N - m) k : ℝ) *
            ‖condGinibreInnerSubsetExp N m k R f -
              scaledGinibreSubsetExp (N - m) k
                (Real.sqrt (((N : ℝ) - (m : ℝ)) / (N : ℝ))) f‖
          ≤ (N : ℝ) ^ k * (C * (Real.log (N : ℝ) / (N : ℝ))) :=
            mul_le_mul hdesc_le (hreg N hN1) (norm_nonneg _) (by positivity)
        _ = C * (N : ℝ) ^ k * (Real.log (N : ℝ) / (N : ℝ)) := by ring
    · have hN2 : N₂ ≤ N := (le_max_right _ _).trans hN
      have hN_pos : 0 < N := by dsimp [N₂] at hN2; omega
      have hceil : ((k : ℝ) + 1) / (1 - c) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [N₂] at hN2; omega))
      have hm_fl : (overcrowdingCount c N : ℝ) ≤ c * (N : ℝ) := by
        rw [overcrowdingCount_def]; exact Nat.floor_le (by positivity)
      have hm_lt : overcrowdingCount c N < N := by
        have h1 : 1 ≤ (1 - c) * (N : ℝ) := by
          have := ((div_le_iff₀ h1c).mp hceil).trans_eq (mul_comm _ _)
          linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        exact Nat.cast_lt (α := ℝ).mp (by linarith)
      exact (bulk_inner_intensity_bounds hN_pos hc_pos.le hc_lt hm_lt).1

/-- Region 2 sum-expectation asymptotic similarity (`conditional distribution summary`, Part 2):
for $0 < R < 1$, $c \in (1 - R^2, 1]$, $\varepsilon > 0$, any $k \in \mathbb{N}$, and any bounded
Lipschitz function $f : (\mathrm{Fin}\,k \to \mathbb{C}) \to \mathbb{C}$ with compact support
inside $\{|z| > R + \varepsilon\}^k$, the conditioned exterior `k`-tuple sum expectation
satisfies
$$E_{\mathrm{out}, N}(f) - E_{\mathcal{G}_N}(f) = o\bigl((\mathrm{outerIntensity}\,N)^k\bigr).$$ -/
theorem ginibre_regions_exterior_sum_isLittleO {R c ε : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) (hε : 0 < ε) (k : ℕ) (f : (Fin k → ℂ) → ℂ)
    (hf_bound : ∃ M_f, ∀ x, ‖f x‖ ≤ M_f) (hf_lip : ∃ L : NNReal, LipschitzWith L f)
    (hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, R + ε < ‖x a‖}) :
    (fun N ↦ condGinibreOuterSumExp N (overcrowdingCount c N) k R f -
      detSumExpectation MeasureTheory.volume (ginibreKernel N) f) =o[atTop]
      fun N ↦ (outerIntensity N) ^ k := by
  obtain ⟨C, _hC, N₁, hreg⟩ :=
    ginibre_regions_exterior hR0 hR1 hc0 hc1 hε k f hf_bound hf_lip hf_cs hf_supp
  have hf_meas : Measurable f := hf_lip.choose_spec.continuous.measurable
  refine isLittleO_of_norm_le_pow_mul_log_div (C := C) (by norm_num : (0 : ℝ) < 1 / 2)
    (N₀ := max N₁ (max k 1)) (fun N hN ↦ ?_) (fun N hN ↦ ?_)
  · have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hk_N : k ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN_pos : 0 < N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    have hdesc_pos : (0 : ℝ) < (Nat.descFactorial N k : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
        (Nat.cast_pos.mpr (Nat.choose_pos hk_N))
    have hsub_eq :
        condGinibreOuterSumExp N (overcrowdingCount c N) k R f -
          detSumExpectation MeasureTheory.volume (ginibreKernel N) f =
        Complex.ofReal (Nat.descFactorial N k : ℝ) *
          (Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ *
              condGinibreOuterSumExp N (overcrowdingCount c N) k R f -
            ginibreSubsetExp N k f) := by
      rw [ginibreSubsetExp_eq_detSubsetExpectation hN_pos hk_N hf_meas hf_bound,
        detSubsetExpectation_def, mul_sub, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hdesc_pos.ne', Complex.ofReal_one, one_mul, one_mul]
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdesc_pos.le]
    calc (Nat.descFactorial N k : ℝ) *
          ‖Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ *
              condGinibreOuterSumExp N (overcrowdingCount c N) k R f -
            ginibreSubsetExp N k f‖
        ≤ (N : ℝ) ^ k * (C * (Real.log (N : ℝ) / (N : ℝ))) :=
          mul_le_mul (by exact_mod_cast Nat.descFactorial_le_pow N k) (hreg N hN1)
            (norm_nonneg _) (by positivity)
      _ = C * (N : ℝ) ^ k * (Real.log (N : ℝ) / (N : ℝ)) := by ring
  · have hN1 : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    exact (bulk_outer_intensity_bounds hN1).1

/-! ### 3. Main Theorem `conditional distribution summary` and Remarks 1–2 -/

/-- Theorem `conditional distribution summary` (`GinibreOvercrowdingRMTA2.tex`, lines 117–129):
for $0 < R < 1$ and $c \in (1 - R^2, 1]$, the Ginibre ensemble conditioned on
$\#\{\lambda : |\lambda| > R\} = N_c = \lfloor c N \rfloor$ exhibits the three asymptotic regimes
as $N \to \infty$:
1. Inside $D(0, R)$, it is asymptotically similar (at intensity scale `innerIntensity N c`) to
   the scaled ensemble $\sqrt{(N - N_c)/N} \cdot \mathcal{G}_{N - N_c}$.
2. Outside $D(0, R + \varepsilon)$ for any $\varepsilon > 0$, it is asymptotically similar (at
   intensity scale `outerIntensity N`) to $\mathcal{G}_N$.
3. Near the edge $|z| = R$, after zooming around $R$ by $\alpha_N = N(R^2 - 1 + c) / R$, it is
   asymptotically similar (`AsymptoticallySimilar` at constant intensity `hardWallIntensity`) to
   the hard-wall determinantal process with kernel `hardWallKernel` on $\mathbb{C}_+$. -/
theorem conditional_distribution_summary {R c : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hc0 : 1 - R ^ 2 < c) (hc1 : c ≤ 1) :
    (∀ (k : ℕ) (f : (Fin k → ℂ) → ℂ),
      (∃ M_f, ∀ x, ‖f x‖ ≤ M_f) →
      (∃ L : NNReal, LipschitzWith L f) →
      HasCompactSupport f →
      tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, ‖x a‖ < R} →
      (fun N ↦ condGinibreInnerSumExp N (overcrowdingCount c N) k R f -
        detSumExpectation MeasureTheory.volume
          (scaledGinibreKernel (N - overcrowdingCount c N)
            (Real.sqrt (((N : ℝ) - (overcrowdingCount c N : ℝ)) / (N : ℝ)))) f) =o[atTop]
        fun N ↦ (innerIntensity N c) ^ k) ∧
    (∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ) (f : (Fin k → ℂ) → ℂ),
      (∃ M_f, ∀ x, ‖f x‖ ≤ M_f) →
      (∃ L : NNReal, LipschitzWith L f) →
      HasCompactSupport f →
      tsupport f ⊆ {x : Fin k → ℂ | ∀ a : Fin k, R + ε < ‖x a‖} →
      (fun N ↦ condGinibreOuterSumExp N (overcrowdingCount c N) k R f -
        detSumExpectation MeasureTheory.volume (ginibreKernel N) f) =o[atTop]
        fun N ↦ (outerIntensity N) ^ k) ∧
    AsymptoticallySimilar
      (fun N {_k} f ↦ condGinibreSumExp N (overcrowdingCount c N) _ R
        (fun lam ↦
          let x := fun a ↦ ((edgeRescale N R c : ℝ) : ℂ) * (lam a - (R : ℂ))
          (∏ a, if 0 < (x a).re then (1 : ℂ) else 0) * f x))
      (fun _N {_k} f ↦ detSumExpectation MeasureTheory.volume hardWallKernel f)
      (fun _ ↦ hardWallIntensity) :=
  ⟨fun k f hf_b hf_l hf_cs hf_s ↦
    ginibre_regions_interior_sum_isLittleO hR0 hR1 hc0 hc1 k f hf_b hf_l hf_cs hf_s,
   fun _ hε k f hf_b hf_l hf_cs hf_s ↦
    ginibre_regions_exterior_sum_isLittleO hR0 hR1 hc0 hc1 hε k f hf_b hf_l hf_cs hf_s,
   hardWall_asymptoticallySimilar hR0 hR1 hc0 hc1⟩

/-- Remark 1 (`GinibreOvercrowdingRMTA2.tex`, line 132 & lines 213–219): the conditioned outer
`k`-tuple sum expectation equals integration against the mixture `k`-point correlation function
$\sum_{\#S = m} P_S \det(K_{\mathrm{out}}^S(x_a, x_b))_{a,b=1}^k$. -/
theorem condGinibreOuterSumExp_eq_integral_kPoint {N m k : ℕ} (hN : 0 < N) (hm : m ≤ N)
    (hk : k ≤ m) {R : ℝ} (hR : 0 < R) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    condGinibreOuterSumExp N m k R f =
      ∫ x : Fin k → ℂ,
        f x * ∑ S : SubsetOfCard N m,
          Complex.ofReal (condSubsetWeight N m R S) *
            detCorrelation (ginibreOuterSubsetKernel N R S.1) x
        ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume) := by
  have h_int : ∀ S : SubsetOfCard N m,
      Integrable (fun x : Fin k → ℂ ↦
        Complex.ofReal (condSubsetWeight N m R S) *
          (f x * detCorrelation (ginibreOuterSubsetKernel N R S.1) x))
        (MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume) := by
    intro S
    refine Integrable.const_mul ?_ _
    have h1 := integrable_f_mul_detCorrelation_subsetRegion hN hR true S.1 hf_meas hf_bound
    simpa only [subsetRegionKernel_true] using h1
  have h_pt :
      (fun x : Fin k → ℂ ↦ ∑ S : SubsetOfCard N m,
        Complex.ofReal (condSubsetWeight N m R S) *
          (f x * detCorrelation (ginibreOuterSubsetKernel N R S.1) x)) =
      fun x : Fin k → ℂ ↦
        f x * ∑ S : SubsetOfCard N m,
          Complex.ofReal (condSubsetWeight N m R S) *
            detCorrelation (ginibreOuterSubsetKernel N R S.1) x := by
    ext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [ginibre_outer_conditioned_mixture hN hm hk hR hf_meas hf_bound]
  simp_rw [detSumExpectation_def, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun S _ ↦ h_int S, h_pt]

/-- Remark 1 (`GinibreOvercrowdingRMTA2.tex`, line 132 & lines 213–219): the conditioned inner
`k`-tuple sum expectation equals integration against the mixture `k`-point correlation function
$\sum_{\#S = m} P_S \det(K_{\mathrm{in}}^S(x_a, x_b))_{a,b=1}^k$. -/
theorem condGinibreInnerSumExp_eq_integral_kPoint {N m k : ℕ} (hN : 0 < N) (hm : m ≤ N)
    (hk : k ≤ N - m) {R : ℝ} (hR : 0 < R) {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_bound : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    condGinibreInnerSumExp N m k R f =
      ∫ x : Fin k → ℂ,
        f x * ∑ S : SubsetOfCard N m,
          Complex.ofReal (condSubsetWeight N m R S) *
            detCorrelation (ginibreInnerSubsetKernel N R S.1) x
        ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume) := by
  have h_int : ∀ S : SubsetOfCard N m,
      Integrable (fun x : Fin k → ℂ ↦
        Complex.ofReal (condSubsetWeight N m R S) *
          (f x * detCorrelation (ginibreInnerSubsetKernel N R S.1) x))
        (MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume) := by
    intro S
    refine Integrable.const_mul ?_ _
    have h1 := integrable_f_mul_detCorrelation_subsetRegion hN hR false
      (Finset.univ \ S.1) hf_meas hf_bound
    simpa only [subsetRegionKernel_false_compl] using h1
  have h_pt :
      (fun x : Fin k → ℂ ↦ ∑ S : SubsetOfCard N m,
        Complex.ofReal (condSubsetWeight N m R S) *
          (f x * detCorrelation (ginibreInnerSubsetKernel N R S.1) x)) =
      fun x : Fin k → ℂ ↦
        f x * ∑ S : SubsetOfCard N m,
          Complex.ofReal (condSubsetWeight N m R S) *
            detCorrelation (ginibreInnerSubsetKernel N R S.1) x := by
    ext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [ginibre_inner_conditioned_mixture hN hm hk hR hf_meas hf_bound]
  simp_rw [detSumExpectation_def, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ fun S _ ↦ h_int S, h_pt]

/-- Remark 2 (`GinibreOvercrowdingRMTA2.tex`, line 133): the intensity scales $c_N$ in Definition
`AsymptoticallySimilar` are of order $\Theta(N)$ in Regions 1 (when $c < 1$) and 2, and of order
$\Theta(1)$ (strictly positive) in Region 3. -/
theorem intensity_orders_summary {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {N : ℕ} (hN : 1 ≤ N)
    (hm : overcrowdingCount c N < N) :
    (((1 - c) / 2) * (N : ℝ) ≤ innerIntensity N c ∧ innerIntensity N c ≤ (N : ℝ)) ∧
    ((1 / 2 : ℝ) * (N : ℝ) ≤ outerIntensity N ∧ outerIntensity N ≤ (N : ℝ)) ∧
    (Real.exp (-2) / 32 ≤ hardWallIntensity ∧ hardWallIntensity ≤ 1 / 2) :=
  ⟨bulk_inner_intensity_bounds hN hc0 hc1 hm, bulk_outer_intensity_bounds hN,
    hardWall_intensity_bounds⟩

end

end Papers.arxiv_2511_12654
