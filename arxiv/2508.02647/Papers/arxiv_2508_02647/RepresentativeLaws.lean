module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Contador, Zheyang Wu, "Optimal
   Adjustment and Combination of Independent Discrete $p$-Values", arXiv:2508.02647 (v1),
   https://arxiv.org/abs/2508.02647. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02647.MinimumDistance
public import Papers.arxiv_2508_02647.ClassicalMoments
public import Papers.arxiv_2508_02647.PowerAndSidedTests
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Logistic.Moments
import TauCeti.Probability.Distributions.Logistic.Quantile
import TauCeti.Probability.Quantile

/-!
# Edgington Cubic-Mass Identity, Fine-Grid Consistency, Counterexamples, and Representative Laws

Section 3 and errata results from Contador and Wu (`arXiv:2508.02647v1`), under standard Lean
axioms: Edgington's cubic-mass identity, uniform `M`-atom fine-grid `W_2` and variance
consistency, genuine-carrier counterexamples to Lemma 4's unshifted Gaussian-surrogate bounds,
and the four representative discrete `p`-value distributions `P_L, P_R, P_C, P_S` (Table 4).
-/

public section

namespace Papers.arxiv_2508_02647

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology ENNReal NNReal

/-! ### Edgington cubic-mass identity and uniform `M`-atom grids -/
/-- For any discrete `p`-value sequence `F`, the cubed masses `(F (k + 1) - F k)^3` are
summable. -/
theorem summable_cube_diff_of_isDiscretePValueSeq {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    Summable (fun k : ℕ ↦ (F (k + 1) - F k) ^ 3) :=
  Summable.of_nonneg_of_le (fun k ↦ pow_nonneg (hF.diff_nonneg k) 3) (fun k ↦ by
    simpa only [pow_one] using pow_le_pow_of_le_one (hF.diff_nonneg k)
      (by linarith [hF.nonneg k, hF.le_one (k + 1)]) (by norm_num : 1 ≤ 3)) hF.summable_mass
/-- Edgington cubic-mass identity: `edgingtonNu F = (1 - ∑' k, (F (k + 1) - F k)^3) / 12`. -/
theorem edgingtonNu_eq_one_sub_tsum_cube {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    edgingtonNu F = (1 - ∑' k : ℕ, (F (k + 1) - F k) ^ 3) / 12 := by
  have hcube : HasSum (fun k : ℕ ↦ F (k + 1) ^ 3 - F k ^ 3) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k ↦
      sub_nonneg.mpr (pow_le_pow_left₀ (hF.nonneg k) (hF.monotone (Nat.le_succ k)) 3)]
    simpa [Finset.sum_range_sub (fun k ↦ F k ^ 3), hF.zero] using hF.tendsto.pow 3
  have hs_edge : Summable (fun k : ℕ ↦ F (k + 1) * F k * (F (k + 1) - F k) / 4) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hcube.summable.div_const 12)
    · have := hF.nonneg (k + 1); have := hF.nonneg k; have := hF.diff_nonneg k; positivity
    · linarith [pow_nonneg (hF.diff_nonneg k) 3, show (F (k + 1) - F k) ^ 3 +
        3 * F (k + 1) * F k * (F (k + 1) - F k) = F (k + 1) ^ 3 - F k ^ 3 by ring]
  have hsum := (summable_cube_diff_of_isDiscretePValueSeq hF).tsum_add (hs_edge.mul_left 12)
  rw [tsum_mul_left, show (fun k ↦ (F (k + 1) - F k) ^ 3 +
      12 * (F (k + 1) * F k * (F (k + 1) - F k) / 4)) = fun k ↦ F (k + 1) ^ 3 - F k ^ 3
      from funext fun k ↦ by ring, hcube.tsum_eq] at hsum
  rw [edgingtonNu_def]; linarith
/-- Complementary form: `1 / 12 - edgingtonNu F = (∑' k, (F (k + 1) - F k)^3) / 12`. -/
theorem one_twelfth_sub_edgingtonNu {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    1 / 12 - edgingtonNu F = (∑' k : ℕ, (F (k + 1) - F k) ^ 3) / 12 := by
  rw [edgingtonNu_eq_one_sub_tsum_cube hF]; ring
private lemma edgingtonNu_of_finSupport {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (m : ℕ)
    (hm : ∀ k ≥ m, F k = 1) :
    edgingtonNu F = (1 - ∑ k ∈ Finset.range m, (F (k + 1) - F k) ^ 3) / 12 := by
  rw [edgingtonNu_eq_one_sub_tsum_cube hF, tsum_eq_sum (s := Finset.range m) fun k hk ↦ by
    have hmk := not_lt.mp (mt Finset.mem_range.mpr hk)
    rw [hm k hmk, hm (k + 1) (by omega), sub_self, zero_pow (by norm_num)]]
private lemma sum_cube_diff_const (F : ℕ → ℝ) (a n : ℕ) (c : ℝ)
    (h : ∀ k < n, F (a + k + 1) - F (a + k) = c) :
    ∑ k ∈ Finset.range n, (F (a + k + 1) - F (a + k)) ^ 3 = (n : ℝ) * c ^ 3 := by
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [h k (Finset.mem_range.mp hk)],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private lemma isDiscretePValueSeq_of_finSupport {F : ℕ → ℝ} (m : ℕ) (h0 : F 0 = 0)
    (hlt : ∀ k < m, F k < F (k + 1)) (hm : ∀ k ≥ m, F k = 1) : IsDiscretePValueSeq F := by
  rw [isDiscretePValueSeq_iff]
  refine ⟨h0, monotone_nat_of_le_succ fun k ↦ if h : k < m then (hlt k h).le
      else by rw [hm k (not_lt.mp h), hm (k + 1) (by omega)],
    tendsto_atTop_of_eventually_const hm,
    fun k hk ↦ hlt k (by_contra fun hge ↦ hk.ne (hm k (not_lt.mp hge)))⟩
/-- Uniform `M`-atom discrete `p`-value cumulative sequence `F_k = min(k / M, 1)`. -/
noncomputable def uniformGridSeq (M k : ℕ) : ℝ := if k ≤ M then (k : ℝ) / (M : ℝ) else 1
theorem uniformGridSeq_def (M k : ℕ) :
    uniformGridSeq M k = if k ≤ M then (k : ℝ) / (M : ℝ) else 1 := by rfl
@[simp] theorem uniformGridSeq_zero (M : ℕ) :
    uniformGridSeq M 0 = 0 := by simp [uniformGridSeq_def]
theorem uniformGridSeq_of_le {M k : ℕ} (hk : k ≤ M) :
    uniformGridSeq M k = (k : ℝ) / (M : ℝ) := by
  rw [uniformGridSeq_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
theorem uniformGridSeq_of_ge {M k : ℕ} (hM : 1 ≤ M) (hk : M ≤ k) : uniformGridSeq M k = 1 := by
  rw [uniformGridSeq_def]; split_ifs with hle
  · simp [le_antisymm hle hk, (Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)]
  · rfl
theorem isDiscretePValueSeq_uniformGridSeq {M : ℕ} (hM : 1 ≤ M) :
    IsDiscretePValueSeq (uniformGridSeq M) :=
  isDiscretePValueSeq_of_finSupport M (uniformGridSeq_zero M) (fun k hk ↦ by
    rw [uniformGridSeq_of_le hk.le, uniformGridSeq_of_le (Nat.succ_le_of_lt hk)]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) (Nat.cast_pos.mpr hM))
    (fun _ ↦ uniformGridSeq_of_ge hM)
theorem uniformGridSeq_one_lt_one {M : ℕ} (hM : 2 ≤ M) : uniformGridSeq M 1 < 1 := by
  rw [uniformGridSeq_of_le (by omega)]
  exact (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hM)
theorem edgingtonNu_uniformGridSeq {M : ℕ} (hM : 1 ≤ M) :
    edgingtonNu (uniformGridSeq M) = (1 - (M : ℝ) ^ (-2 : ℤ)) / 12 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsum := sum_cube_diff_const (uniformGridSeq M) 0 M (1 / (M : ℝ)) fun k hk ↦ by
    rw [Nat.zero_add, uniformGridSeq_of_le hk.le, uniformGridSeq_of_le (Nat.succ_le_of_lt hk),
      ← sub_div]; simp
  simp only [Nat.zero_add] at hsum
  rw [edgingtonNu_of_finSupport (isDiscretePValueSeq_uniformGridSeq hM) M
      (fun _ ↦ uniformGridSeq_of_ge hM), hsum, zpow_neg, zpow_ofNat]
  congr 1; field_simp [hMpos.ne']
theorem one_twelfth_sub_edgingtonNu_uniformGridSeq {M : ℕ} (hM : 1 ≤ M) :
    1 / 12 - edgingtonNu (uniformGridSeq M) = 1 / (12 * (M : ℝ) ^ 2) := by
  rw [edgingtonNu_uniformGridSeq hM, zpow_neg, zpow_ofNat]; ring

/-! ### Fine-grid Wasserstein-2 and variance consistency -/
private lemma restrict_Ioo_eq_Ioc (a b : ℝ) :
    volume.restrict (Ioo a b) = volume.restrict (Ioc a b) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc
private lemma setIntegral_Ioc_sub_sq_le {q : ℝ → ℝ}
    (hq2 : MemLp q 2 (volume.restrict (Ioo (0 : ℝ) 1))) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (c : ℝ) :
    ∫ w in Ioc a b, (((∫ t in a..b, q t) / (b - a)) - q w) ^ 2 ≤
      ∫ w in Ioc a b, (c - q w) ^ 2 := by
  let ν : Measure ℝ := volume.restrict (Ioc a b); let m : ℝ := (∫ t in a..b, q t) / (b - a)
  have hqk : MemLp q 2 ν := by
    dsimp only [ν]; rw [← restrict_Ioo_eq_Ioc a b]
    exact hq2.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)
  have hqk1 := hqk.integrable one_le_two
  have hν : ν.real univ = b - a := by
    simp [ν, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  have hc2 : Integrable (fun w ↦ (c - q w) ^ 2) ν := ((memLp_const c).sub hqk).integrable_sq
  have hm2 : Integrable (fun w ↦ (m - q w) ^ 2) ν := ((memLp_const m).sub hqk).integrable_sq
  have hm_q : Integrable (fun w ↦ 2 * (c - m) * (m - q w)) ν :=
    ((integrable_const m).sub hqk1).const_mul _
  have hzero : ∫ w, (m - q w) ∂ν = 0 := by
    rw [integral_sub (integrable_const m) hqk1, integral_const, smul_eq_mul, hν,
      show ∫ w in Ioc a b, q w = (b - a) * m by
        rw [← intervalIntegral.integral_of_le hab.le,
          mul_div_cancel₀ _ (sub_ne_zero.mpr hab.ne')], sub_self]
  have hdiff : (∫ w, (c - q w) ^ 2 ∂ν) - (∫ w, (m - q w) ^ 2 ∂ν) = (b - a) * (c - m) ^ 2 := by
    rw [← integral_sub hc2 hm2, show (fun w ↦ (c - q w) ^ 2 - (m - q w) ^ 2) = fun w ↦
        (c - m) ^ 2 + 2 * (c - m) * (m - q w) from funext fun _ ↦ by ring,
      integral_add (integrable_const _) hm_q, integral_const_mul, hzero, mul_zero, add_zero,
      integral_const, smul_eq_mul, hν]
  linarith [mul_nonneg (sub_pos.mpr hab).le (sq_nonneg (c - m))]
private lemma exists_tail_cut_sq_lt {q : ℝ → ℝ}
    (hq2 : MemLp q 2 (volume.restrict (Ioo (0 : ℝ) 1))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      (∫ w in Ioo (0 : ℝ) (2 * δ), q w ^ 2) + (∫ w in Ioo (1 - 2 * δ) 1, q w ^ 2) < ε := by
  classical
  let μ₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1); have hq_sq := hq2.integrable_sq
  have htwo : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht (s : ℕ → Set ℝ) (hs : ∀ n, 1 ≤ n → s n ⊆ Ioo 0 1) (hm : ∀ n, MeasurableSet (s n))
      (hev : ∀ w ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, w ∉ s n) :
      Tendsto (fun n ↦ ∫ w in s n, q w ^ 2) atTop (𝓝 0) := by
    have hf : Tendsto (fun n ↦ ∫ w, (s n).indicator (fun x ↦ q x ^ 2) w ∂μ₀) atTop (𝓝 0) := by
      rw [← integral_zero (G := ℝ) (μ := μ₀)]
      exact tendsto_integral_of_dominated_convergence (fun w ↦ q w ^ 2)
        (fun n ↦ hq_sq.aestronglyMeasurable.indicator (hm n)) hq_sq (fun n ↦
          Filter.Eventually.of_forall fun w ↦ by by_cases hw : w ∈ s n <;> simp [hw, sq_nonneg])
        ((ae_restrict_mem measurableSet_Ioo).mono fun w hw ↦
          tendsto_const_nhds.congr' ((hev w hw).mono fun _ hn ↦ by simp [hn]))
    refine hf.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    change ∫ w in Ioo (0 : ℝ) 1, (s n).indicator (fun x ↦ q x ^ 2) w = _
    rw [setIntegral_indicator (hm n), inter_eq_self_of_subset_right (hs n hn)]
  have hle1 (n : ℕ) (hn : 1 ≤ n) : (2 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hn)
  have htL := ht (fun n ↦ Ioo (0 : ℝ) (2 / ((n : ℝ) + 1)))
    (fun n hn ↦ Ioo_subset_Ioo le_rfl (hle1 n hn)) (fun _ ↦ measurableSet_Ioo)
    fun w hw ↦ (htwo.eventually (eventually_le_nhds hw.1)).mono fun _ hn h ↦ not_lt.mpr hn h.2
  have htR := ht (fun n ↦ Ioo (1 - 2 / ((n : ℝ) + 1)) 1)
    (fun n hn ↦ Ioo_subset_Ioo (by linarith [hle1 n hn]) le_rfl) (fun _ ↦ measurableSet_Ioo)
    fun w hw ↦ (htwo.eventually (eventually_le_nhds (sub_pos.mpr hw.2))).mono
      fun _ hn h ↦ by linarith [h.1]
  obtain ⟨N₀, hN₀⟩ := ((by simpa only [add_zero] using htL.add htR : Tendsto (fun n : ℕ ↦
    (∫ w in Ioo (0 : ℝ) (2 / ((n : ℝ) + 1)), q w ^ 2) +
      ∫ w in Ioo (1 - 2 / ((n : ℝ) + 1)) 1, q w ^ 2) atTop (𝓝 0)).eventually
    (gt_mem_nhds hε)).exists_forall_of_atTop
  let N := max N₀ 4; have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N₀ 4
  refine ⟨1 / ((N : ℝ) + 1), div_pos zero_lt_one hNpos,
    (div_lt_div_iff₀ hNpos (by norm_num)).mpr (by linarith), ?_⟩
  convert hN₀ N (le_max_left N₀ 4) using 3 <;> ring
private lemma pairwise_disjoint_Ioc {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (M : ℕ) :
    Set.Pairwise (Finset.range (M + 1) : Set ℕ)
      (fun j k ↦ Disjoint (Ioc (F j) (F (j + 1))) (Ioc (F k) (F (k + 1)))) :=
  fun j _ k _ hjk ↦ Set.disjoint_left.mpr fun _ hxj hxk ↦ by
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · linarith [hxj.2, hxk.1, hF.monotone (Nat.succ_le_of_lt hlt)]
    · exact hjk rfl
    · linarith [hxk.2, hxj.1, hF.monotone (Nat.succ_le_of_lt hgt)]
private lemma wasserstein2Dist_sq_optLowerMap_uniformGridSeq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (M : ℕ) :
    let F := uniformGridSeq (M + 1)
    wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F)) μ ^ 2 =
      ∑ k ∈ Finset.range (M + 1),
        ∫ w in Ioc (F k) (F (k + 1)), (optLowerCell μ F k - μ.quantile w) ^ 2 := by
  intro F; have hF := isDiscretePValueSeq_uniformGridSeq (M := M + 1) (by omega)
  have hpm := (Measure.isProbabilityMeasure_map_iff
    (measurable_optLowerMap μ F).aemeasurable).mpr hF.isProbabilityMeasure
  have hmap2 := memLp_id_map_optLowerMap_two (F := F) hF hμ2
  have hunion : (⋃ k ∈ Finset.range (M + 1), Ioc (F k) (F (k + 1))) = Ioc (0 : ℝ) 1 := by
    ext x; simp only [mem_iUnion, Finset.mem_range, exists_prop]
    refine ⟨fun ⟨k, _, h⟩ ↦ ⟨(hF.nonneg k).trans_lt h.1, h.2.trans (hF.le_one (k + 1))⟩, ?_⟩
    rintro ⟨hx0, hx1⟩; rcases eq_or_lt_of_le hx1 with rfl | hlt
    · refine ⟨M, Nat.lt_succ_self M, ?_,
        (uniformGridSeq_of_ge (M := M + 1) (by omega) le_rfl).ge⟩
      dsimp only [F]; rw [uniformGridSeq_of_le (Nat.le_succ M)]
      exact (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self M)
    · obtain ⟨k, hxk⟩ := hF.exists_mem_Ioc hx0 hlt
      refine ⟨k, by_contra fun hge ↦ ?_, hxk⟩
      linarith [hxk.1, hxk.2, uniformGridSeq_of_ge (M := M + 1) (by omega) (not_lt.mp hge),
        uniformGridSeq_of_ge (M := M + 1) (k := k + 1) (by omega) (by omega)]
  have hint : IntegrableOn (fun w ↦ (optLowerMap μ F w - μ.quantile w) ^ 2) (Ioc 0 1) volume := by
    have hvol : MemLp (optLowerMap μ F) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [optLowerMap_def]
      refine (memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_stepFromSeq F (optLowerCell μ F)).aemeasurable).mp ?_
      rw [← hF.map_stepFromSeq_eq_volume_map, ← optLowerMap_def]; exact hmap2
    rw [IntegrableOn, ← restrict_Ioo_eq_Ioc 0 1]
    exact (hvol.sub (memLp_quantile_two_of_memLp_id hμ2)).integrable_sq
  rw [wasserstein2Dist_sq_eq_setIntegral_quantile_sub hmap2 hμ2,
    integral_congr_ae ((optLowerMap_def μ F ▸ quantile_map_stepFromSeq_ae hF
      (isMonotoneCellSeq_optLowerCell hF hμ2)).mono fun _ hw ↦ congrArg (fun z ↦ (z - _) ^ 2) hw),
    restrict_Ioo_eq_Ioc 0 1, ← hunion, integral_biUnion_finset _ (fun _ _ ↦ measurableSet_Ioc)
      (pairwise_disjoint_Ioc hF M) (fun k hk ↦ hint.mono_set
        ((subset_biUnion_of_mem (u := fun j ↦ Ioc (F j) (F (j + 1))) hk).trans hunion.le))]
  exact Finset.sum_congr rfl fun k _ ↦ setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by
    rw [optLowerMap_def, stepFromSeq_of_mem_Ioc hF.monotone _ hw]
private lemma sum_filter_tail_le {μ : Measure ℝ} {F : ℕ → ℝ}
    (hq2 : MemLp μ.quantile 2 (volume.restrict (Ioo (0 : ℝ) 1))) {M : ℕ}
    (hdisj : Set.Pairwise (Finset.range (M + 1) : Set ℕ)
      (fun j k ↦ Disjoint (Ioc (F j) (F (j + 1))) (Ioc (F k) (F (k + 1)))))
    (S : Finset ℕ) (hS : S ⊆ Finset.range (M + 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hsub_cell : ∀ k ∈ S, a ≤ F k ∧ F (k + 1) ≤ b)
    (hcell : ∀ k ∈ Finset.range (M + 1),
      ∫ w in Ioc (F k) (F (k + 1)), (optLowerCell μ F k - μ.quantile w) ^ 2 ≤
        ∫ w in Ioc (F k) (F (k + 1)), μ.quantile w ^ 2) :
    ∑ k ∈ S, ∫ w in Ioc (F k) (F (k + 1)), (optLowerCell μ F k - μ.quantile w) ^ 2 ≤
      ∫ w in Ioo a b, μ.quantile w ^ 2 := by
  refine (Finset.sum_le_sum fun k hk ↦ hcell k (hS hk)).trans ?_
  have hsub : (⋃ k ∈ S, Ioc (F k) (F (k + 1))) ⊆ Ioc a b := fun x hx ↦ by
    obtain ⟨k, hk, hxk⟩ := by simpa only [mem_iUnion, exists_prop] using hx
    exact ⟨(hsub_cell k hk).1.trans_lt hxk.1, hxk.2.trans (hsub_cell k hk).2⟩
  have hint : IntegrableOn (fun w ↦ μ.quantile w ^ 2) (Ioc a b) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_Ioc a b]
    exact IntegrableOn.mono_set hq2.integrable_sq (Ioo_subset_Ioo ha hb)
  rw [← integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc) (hdisj.mono hS)
      (fun k hk ↦ hint.mono_set
        ((subset_biUnion_of_mem (u := fun j ↦ Ioc (F j) (F (j + 1))) hk).trans hsub)),
    restrict_Ioo_eq_Ioc a b]
  exact setIntegral_mono_set hint
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset
/-- Fine-grid `2`-Wasserstein consistency of `optLowerMap` on uniform `M`-atom grids when
`μ.quantile` is continuous on `(0, 1)`. -/
theorem tendsto_wasserstein2Dist_optLowerMap_uniformGridSeq_of_continuousOn {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ) (hq : ContinuousOn μ.quantile (Ioo (0 : ℝ) 1)) :
    Tendsto (fun M : ℕ ↦ wasserstein2Dist
        ((discretePValueMeasure (uniformGridSeq (M + 1))).map
          (optLowerMap μ (uniformGridSeq (M + 1)))) μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hε2 : 0 < ε ^ 2 / 2 := by positivity
  have hq2 := memLp_quantile_two_of_memLp_id hμ2
  obtain ⟨δ, hδ0, hδ4, htail⟩ := exists_tail_cut_sq_lt hq2 hε2
  have huc : UniformContinuousOn μ.quantile (Icc δ (1 - δ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      (hq.mono fun _ hx ↦ ⟨hδ0.trans_le hx.1, hx.2.trans_lt (by linarith)⟩)
  obtain ⟨r, hr0, hr⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (√(ε ^ 2 / 2)) (Real.sqrt_pos.mpr hε2)
  obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt (lt_min hδ0 hr0); refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (wasserstein2Dist_nonneg _ _)]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  let F := uniformGridSeq (M + 1)
  have hF := isDiscretePValueSeq_uniformGridSeq (M := M + 1) (by omega)
  have hstep : (1 : ℝ) / ((M : ℝ) + 1) < min δ r :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ hM)).trans_lt hM₀
  have hstep_δ := hstep.trans_le (min_le_left _ _)
  have hstep_r := hstep.trans_le (min_le_right _ _)
  have hdiff_eq (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      F (k + 1) - F k = 1 / ((M : ℝ) + 1) := by
    have hkM := Finset.mem_range.mp hk; dsimp only [F]
    rw [uniformGridSeq_of_le hkM.le, uniformGridSeq_of_le (Nat.succ_le_of_lt hkM)]
    push_cast; field_simp; ring
  have hlt_k (k : ℕ) (hk : k ∈ Finset.range (M + 1)) : F k < F (k + 1) :=
    sub_pos.mp ((hdiff_eq k hk).symm ▸ by positivity)
  have hcell_zero (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      ∫ w in Ioc (F k) (F (k + 1)), (optLowerCell μ F k - μ.quantile w) ^ 2 ≤
        ∫ w in Ioc (F k) (F (k + 1)), μ.quantile w ^ 2 := by
    rw [optLowerCell_def]; simpa only [zero_sub, even_two.neg_pow] using
      setIntegral_Ioc_sub_sq_le hq2 (hF.nonneg k) (hlt_k k hk) (hF.le_one (k + 1)) 0
  have hdisj := pairwise_disjoint_Ioc hF M
  let S₁ := (Finset.range (M + 1)).filter (fun k ↦ F (k + 1) ≤ 2 * δ)
  let S₂ := (Finset.range (M + 1)).filter (fun k ↦ 1 - 2 * δ ≤ F k)
  let S₃ := (Finset.range (M + 1)).filter (fun k ↦ ¬ F (k + 1) ≤ 2 * δ ∧ ¬ 1 - 2 * δ ≤ F k)
  have hS₁ := sum_filter_tail_le hq2 hdisj S₁ (Finset.filter_subset _ _) le_rfl (by linarith)
    (fun k hk ↦ ⟨hF.nonneg k, (Finset.mem_filter.mp hk).2⟩) hcell_zero
  have hS₂ := sum_filter_tail_le hq2 hdisj S₂ (Finset.filter_subset _ _) (by linarith) le_rfl
    (fun k hk ↦ ⟨(Finset.mem_filter.mp hk).2, hF.le_one (k + 1)⟩) hcell_zero
  have hS₃ : ∑ k ∈ S₃, ∫ w in Ioc (F k) (F (k + 1)),
        (optLowerCell μ F k - μ.quantile w) ^ 2 ≤ ε ^ 2 / 2 := by
    refine (Finset.sum_le_sum fun k hk ↦ show ∫ w in Ioc (F k) (F (k + 1)),
        (optLowerCell μ F k - μ.quantile w) ^ 2 ≤ (F (k + 1) - F k) * (ε ^ 2 / 2) from
          ?_).trans ?_
    · obtain ⟨hkR, _, _⟩ := Finset.mem_filter.mp hk; have hd := hdiff_eq k hkR
      have hmin : ∫ w in Ioc (F k) (F (k + 1)), (optLowerCell μ F k - μ.quantile w) ^ 2 ≤
          ∫ w in Ioc (F k) (F (k + 1)), (μ.quantile (F k) - μ.quantile w) ^ 2 :=
        optLowerCell_def μ F k ▸ setIntegral_Ioc_sub_sq_le hq2 (hF.nonneg k) (hlt_k k hkR)
          (hF.le_one (k + 1)) _
      have hint_k : IntegrableOn (fun w ↦ (μ.quantile (F k) - μ.quantile w) ^ 2)
          (Ioc (F k) (F (k + 1))) volume := by
        rw [IntegrableOn, ← restrict_Ioo_eq_Ioc]
        exact IntegrableOn.mono_set ((memLp_const _).sub hq2).integrable_sq
          (Ioo_subset_Ioo (hF.nonneg k) (hF.le_one (k + 1)))
      refine hmin.trans ((setIntegral_mono_on hint_k
        (integrableOn_const (C := ε ^ 2 / 2) (hs := by simp [Real.volume_Ioc]))
        measurableSet_Ioc fun w hw ↦ ?_).trans_eq ?_)
      · have hqdist := hr (F k) ⟨by linarith, by linarith⟩ w ⟨by linarith [hw.1],
          by linarith [hw.2]⟩ (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw.1), neg_sub]; linarith [hw.2])
        rw [Real.dist_eq] at hqdist
        exact (sq_abs _).symm.trans_le
          ((pow_le_pow_left₀ (abs_nonneg _) hqdist.le 2).trans_eq (Real.sq_sqrt hε2.le))
      · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (hF.diff_nonneg k)]
    · rw [← Finset.sum_mul]
      have hlen : ∑ k ∈ S₃, (F (k + 1) - F k) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          hF.diff_nonneg _).trans_eq (by
            rw [Finset.sum_range_sub, uniformGridSeq_zero, sub_zero]
            exact uniformGridSeq_of_ge (by omega) le_rfl)
      nlinarith
  have hsplit : Finset.range (M + 1) = S₁ ∪ (S₂ ∪ S₃) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂, S₃]; tauto
  have hdisj123 : Disjoint S₁ (S₂ ∪ S₃) := Finset.disjoint_left.mpr fun k hk1 hk23 ↦ by
    rcases Finset.mem_union.mp hk23 with hk2 | hk3
    · linarith [(Finset.mem_filter.mp hk1).2, hlt_k k (Finset.mem_filter.mp hk2).1,
        (Finset.mem_filter.mp hk2).2, hδ4]
    · exact (Finset.mem_filter.mp hk3).2.1 (Finset.mem_filter.mp hk1).2
  have hdisj23 : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun k hk2 hk3 ↦
    (Finset.mem_filter.mp hk3).2.2 (Finset.mem_filter.mp hk2).2
  rw [wasserstein2Dist_sq_optLowerMap_uniformGridSeq hμ2 M, hsplit,
    Finset.sum_union hdisj123, Finset.sum_union hdisj23]; linarith
/-- Fine-grid `2`-Wasserstein consistency of `optLowerMap` on uniform `M`-atom grids under
`StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)`. -/
theorem tendsto_wasserstein2Dist_optLowerMap_uniformGridSeq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) :
    Tendsto (fun M : ℕ ↦ wasserstein2Dist
        ((discretePValueMeasure (uniformGridSeq (M + 1))).map
          (optLowerMap μ (uniformGridSeq (M + 1)))) μ) atTop (𝓝 0) :=
  tendsto_wasserstein2Dist_optLowerMap_uniformGridSeq_of_continuousOn hμ2
    (μ.continuousOn_quantile hmono)
/-- Fine-grid variance consistency of `optLowerMap` on uniform `M`-atom grids as `M → ∞`. -/
theorem tendsto_variance_optLowerMap_uniformGridSeq {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ2 : MemLp id 2 μ)
    (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1)) :
    Tendsto (fun M : ℕ ↦ variance (optLowerMap μ (uniformGridSeq (M + 1)))
        (discretePValueMeasure (uniformGridSeq (M + 1)))) atTop (𝓝 (variance id μ)) := by
  have hw := tendsto_wasserstein2Dist_optLowerMap_uniformGridSeq hμ2 hmono
  refine (by simpa only [sub_zero, zero_pow (by norm_num : 2 ≠ 0)] using
      (tendsto_const_nhds (x := variance id μ)).sub (hw.pow 2) :
    Tendsto (fun M ↦ variance id μ - wasserstein2Dist ((discretePValueMeasure
      (uniformGridSeq (M + 1))).map (optLowerMap μ (uniformGridSeq (M + 1)))) μ ^ 2)
      atTop (𝓝 (variance id μ))).congr fun M ↦ ?_
  linarith [variance_eq_variance_optLowerMap_add_wasserstein2Dist_sq
    (isDiscretePValueSeq_uniformGridSeq (M := M + 1) (by omega)) hμ2]

/-! ### Counterexamples to unshifted Gaussian-surrogate bounds in Lemma 4 -/
private lemma wasserstein2Dist_gaussianReal_same_mean (m : ℝ) (v₁ v₂ : ℝ≥0) :
    wasserstein2Dist (gaussianReal m v₁) (gaussianReal m v₂) = |√(v₁ : ℝ) - √(v₂ : ℝ)| := by
  have hq_sq : ∫ t in Ioo (0 : ℝ) 1, ((gaussianReal 0 1).quantile t) ^ 2 = 1 := by
    rw [← integral_map (gaussianReal 0 1).measurable_quantile.aemeasurable
      (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2).aestronglyMeasurable,
      (gaussianReal 0 1).map_quantile_volume_Ioo]; simp [integral_sq_gaussianReal]
  have hsq : wasserstein2Dist (gaussianReal m v₁) (gaussianReal m v₂) ^ 2 =
      (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2 := by
    rw [wasserstein2Dist_sq_eq_setIntegral_quantile_sub (memLp_id_gaussianReal 2)
      (memLp_id_gaussianReal 2), setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        show ((gaussianReal m v₁).quantile t - (gaussianReal m v₂).quantile t) ^ 2 =
          (√(v₁ : ℝ) - √(v₂ : ℝ)) ^ 2 * ((gaussianReal 0 1).quantile t) ^ 2 by
          rw [quantile_gaussianReal_eq_add_mul m v₁ ht, quantile_gaussianReal_eq_add_mul m v₂ ht]
          ring, integral_const_mul, hq_sq, mul_one]
  rw [← Real.sqrt_sq (wasserstein2Dist_nonneg _ _), hsq, Real.sqrt_sq_eq_abs]
/-- `Uniform(0, 1)` and `N(1/2, 1/12)` have strictly positive `2`-Wasserstein distance. -/
theorem wasserstein2Dist_uniform_gaussian_pos :
    0 < wasserstein2Dist (uniformMeasure 0 1)
      (gaussianReal (1 / 2) (Real.toNNReal (1 / 12))) := by
  have hmem : MemLp id 2 (uniformMeasure 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_uniformMeasure (continuous_id.pow 2).integrableOn_Ioc)
  refine lt_of_le_of_ne (wasserstein2Dist_nonneg _ _) (ne_comm.mp (mt
    (wasserstein2Dist_eq_zero_iff hmem (memLp_id_gaussianReal 2)).mp fun heq ↦ ?_))
  linarith [congrArg (fun ν ↦ cdf ν 0) heq,
    show cdf (uniformMeasure 0 1) 0 = 0 by simp [cdf_uniformMeasure zero_lt_one],
    cdf_gaussianReal_pos (1 / 2) (v := Real.toNNReal (1 / 12))
      (ne_of_gt (Real.toNNReal_pos.mpr (by norm_num))) 0]
/-- `Logistic(0, 1)` and `N(0, π² / 3)` have strictly positive `2`-Wasserstein distance. -/
theorem wasserstein2Dist_logistic_gaussian_pos :
    0 < wasserstein2Dist (logisticMeasure 0 1)
      (gaussianReal 0 (Real.toNNReal (Real.pi ^ 2 / 3))) := by
  have hprob := isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hmem : MemLp id 2 (logisticMeasure 0 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_pow_logisticMeasure 0 1 2)
  refine lt_of_le_of_ne (wasserstein2Dist_nonneg _ _) (ne_comm.mp (mt
    (wasserstein2Dist_eq_zero_iff hmem (memLp_id_gaussianReal 2)).mp fun heq ↦ ?_))
  have hint : Integrable (fun x ↦ Real.exp (2 * x)) (logisticMeasure 0 1) :=
    heq ▸ integrable_exp_mul_gaussianReal 2
  let I : ℝ := ∫ x, Real.exp (2 * x) ∂logisticMeasure 0 1
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let B : ℝ := max 1 (Real.log (2 * I + 2))
  have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
  have hIci_le : Real.exp (2 * B) * (logisticMeasure 0 1).real (Ici B) ≤ I := by
    have h1 : Real.exp (2 * B) * (logisticMeasure 0 1).real (Ici B) =
        ∫ _ in Ici B, Real.exp (2 * B) ∂logisticMeasure 0 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    linarith [setIntegral_mono_on (integrableOn_const (C := Real.exp (2 * B))
      (hs := measure_ne_top _ _)) hint.integrableOn measurableSet_Ici
      (fun x (hx : B ≤ x) ↦ Real.exp_le_exp.mpr (by linarith)), setIntegral_le_integral hint
      (s := Ici B) (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hIci_ge : (2 * Real.exp B)⁻¹ ≤ (logisticMeasure 0 1).real (Ici B) := by
    have hIoi : (logisticMeasure 0 1).real (Ioi B) = (1 + Real.exp B)⁻¹ := by
      rw [Measure.measureReal_Ioi_eq_one_sub_cdf, cdf_logisticMeasure_eq zero_lt_one 0 B,
        sub_zero, div_one, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
    exact ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (by linarith [Real.one_le_exp hB0])).trans (hIoi ▸ measureReal_mono Ioi_subset_Ici_self)
  have heqB : Real.exp B / 2 = Real.exp (2 * B) * (2 * Real.exp B)⁻¹ := by
    rw [two_mul, Real.exp_add]; field_simp [(Real.exp_pos B).ne']
  have hprod : Real.exp B / 2 ≤ I :=
    heqB.trans_le ((mul_le_mul_of_nonneg_left hIci_ge (Real.exp_pos _).le).trans hIci_le)
  linarith [(Real.exp_log (by linarith)).symm.trans_le
    (Real.exp_le_exp.mpr (le_max_right 1 (Real.log (2 * I + 2))))]
private lemma not_exists_mul_sqrt_bound_gaussian {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hmono : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1))
    {m V : ℝ} (hV0 : 0 ≤ V) (hd₀ : 0 < wasserstein2Dist μ (gaussianReal m (Real.toNNReal V)))
    (Z_map : (ℕ → ℝ) → ℝ → ℝ) (nu : (ℕ → ℝ) → ℝ) (surr : ℝ → Measure ℝ)
    (hsurr : ∀ ν, surr ν = gaussianReal m (Real.toNNReal ν))
    (hZ_eq : ∀ {F}, IsDiscretePValueSeq F → optLowerMap μ F = Z_map F)
    (hnu_nn : ∀ {F}, IsDiscretePValueSeq F → 0 ≤ nu F)
    (hS_prob : ∀ ν, IsProbabilityMeasure (surr ν)) (hS_mem : ∀ ν, MemLp id 2 (surr ν))
    (hV : Tendsto (fun M : ℕ ↦ V - nu (uniformGridSeq (M + 2))) atTop (𝓝 0)) :
    ¬ ∃ C > (0 : ℝ), ∀ F : ℕ → ℝ, IsDiscretePValueSeq F → F 1 < 1 →
      wasserstein2Dist ((discretePValueMeasure F).map (Z_map F)) (surr (nu F)) ≤
        C * √(V - nu F) := by
  rintro ⟨C, _, hbound⟩
  let σ₀ := gaussianReal m (Real.toNNReal V); let d₀ := wasserstein2Dist μ σ₀
  have hgrid (M : ℕ) : IsDiscretePValueSeq (uniformGridSeq (M + 2)) :=
    isDiscretePValueSeq_uniformGridSeq (by omega)
  have hW : Tendsto (fun M : ℕ ↦ wasserstein2Dist ((discretePValueMeasure
      (uniformGridSeq (M + 2))).map (Z_map (uniformGridSeq (M + 2)))) μ) atTop (𝓝 0) :=
    ((tendsto_wasserstein2Dist_optLowerMap_uniformGridSeq hμ2 hmono).comp
      (tendsto_add_atTop_nat 1)).congr fun M ↦ by
      dsimp only [Function.comp_def]; rw [show M + 1 + 1 = M + 2 by ring, hZ_eq (hgrid M)]
  have hS : Tendsto (fun M : ℕ ↦ wasserstein2Dist (surr (nu (uniformGridSeq (M + 2)))) σ₀)
      atTop (𝓝 0) :=
    (by rw [← abs_zero, ← sub_self (√V)]
        exact ((by simpa using (tendsto_const_nhds (x := V)).sub hV :
          Tendsto (fun M : ℕ ↦ nu (uniformGridSeq (M + 2))) atTop (𝓝 V)).sqrt.sub_const _).abs :
      Tendsto (fun M : ℕ ↦ |√(nu (uniformGridSeq (M + 2))) - √V|) atTop (𝓝 0)).congr fun M ↦ by
      rw [hsurr, wasserstein2Dist_gaussianReal_same_mean m _ _,
        Real.coe_toNNReal _ (hnu_nn (hgrid M)), Real.coe_toNNReal _ hV0]
  obtain ⟨M₁, hM₁⟩ := ((by simpa only [sub_zero] using
    ((tendsto_const_nhds (x := d₀)).sub hW).sub hS : Tendsto (fun M : ℕ ↦
      d₀ - wasserstein2Dist ((discretePValueMeasure (uniformGridSeq (M + 2))).map
        (Z_map (uniformGridSeq (M + 2)))) μ -
        wasserstein2Dist (surr (nu (uniformGridSeq (M + 2)))) σ₀) atTop (𝓝 d₀)).eventually
    (lt_mem_nhds (by linarith : d₀ / 2 < d₀))).exists_forall_of_atTop
  obtain ⟨M₂, hM₂⟩ := ((by simpa only [Real.sqrt_zero, mul_zero] using hV.sqrt.const_mul C :
    Tendsto (fun M : ℕ ↦ C * √(V - nu (uniformGridSeq (M + 2)))) atTop (𝓝 0)).eventually
    (gt_mem_nhds (by linarith : 0 < d₀ / 2))).exists_forall_of_atTop
  let M := max M₁ M₂; let F := uniformGridSeq (M + 2); have hF := hgrid M
  have hZ_mem : MemLp id 2 ((discretePValueMeasure F).map (Z_map F)) :=
    hZ_eq hF ▸ memLp_id_map_optLowerMap_two hF hμ2
  have hpm_z := (Measure.isProbabilityMeasure_map_iff
    (hZ_eq hF ▸ measurable_optLowerMap μ F).aemeasurable).mpr hF.isProbabilityMeasure
  have hpm_s := hS_prob (nu F)
  have htri1 := wasserstein2Dist_triangle hμ2 hZ_mem (hS_mem (nu F))
  have htri2 := wasserstein2Dist_triangle hμ2 (hS_mem (nu F))
    (memLp_id_gaussianReal 2 : MemLp id 2 σ₀)
  rw [wasserstein2Dist_comm μ ((discretePValueMeasure F).map (Z_map F))] at htri1
  linarith [hbound F hF (uniformGridSeq_one_lt_one (by omega)), hM₁ M (le_max_left M₁ M₂),
    hM₂ M (le_max_right M₁ M₂)]
/-- Counterexample showing that Lemma 4's unshifted Gaussian-surrogate upper bound
`W_2(Z_E, N(1/2, ν_E)) ≤ C √(1/12 - ν_E)` fails across discrete `p`-value distributions
(`IsDiscretePValueSeq F` and `F 1 < 1`). -/
theorem not_exists_mul_sqrt_bound_edgingtonNormalSurrogate :
    ¬ ∃ C > (0 : ℝ), ∀ F : ℕ → ℝ, IsDiscretePValueSeq F → F 1 < 1 →
      wasserstein2Dist ((discretePValueMeasure F).map (edgingtonZMap F))
        (edgingtonNormalSurrogate (edgingtonNu F)) ≤ C * √(1 / 12 - edgingtonNu F) := by
  let μ : Measure ℝ := uniformMeasure 0 1
  have hmem_u : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_uniformMeasure (continuous_id.pow 2).integrableOn_Ioc)
  have hmono_u : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) := fun x hx y hy hxy ↦ by
    have hb (z : ℝ) (hz : z ∈ cdf μ ⁻¹' Ioo 0 1) : 0 < z ∧ z < 1 := by
      rw [mem_preimage, cdf_uniformMeasure zero_lt_one] at hz
      split_ifs at hz <;> [exact absurd hz.1 (by norm_num); exact absurd hz.2 (by norm_num);
        exact ⟨by linarith, by linarith⟩]
    obtain ⟨_, _⟩ := hb x hx; obtain ⟨_, _⟩ := hb y hy
    rw [cdf_uniformMeasure zero_lt_one, cdf_uniformMeasure zero_lt_one]; split_ifs <;> linarith
  have hinv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine not_exists_mul_sqrt_bound_gaussian hmem_u hmono_u (by norm_num)
    wasserstein2Dist_uniform_gaussian_pos edgingtonZMap edgingtonNu edgingtonNormalSurrogate
    edgingtonNormalSurrogate_def (fun hF ↦ optLowerMap_uniform_eq_edgingtonZMap hF)
    (fun hF ↦ edgingtonNu_nonneg hF) isProbabilityMeasure_edgingtonNormalSurrogate
    memLp_id_edgingtonNormalSurrogate ?_
  refine (by simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      (hinv.pow 2).const_mul (1 / 12) :
    Tendsto (fun M : ℕ ↦ (1 / 12 : ℝ) * ((1 : ℝ) / ((M : ℝ) + 2)) ^ 2) atTop (𝓝 0)).congr
    fun M ↦ by
      rw [one_twelfth_sub_edgingtonNu_uniformGridSeq (M := M + 2) (by omega)]
      push_cast; field_simp
/-- Counterexample showing that Lemma 4's unshifted Gaussian-surrogate upper bound
`W_2(Z_G, N(0, ν_G)) ≤ C √(π²/3 - ν_G)` fails across discrete `p`-value distributions
(`IsDiscretePValueSeq F` and `F 1 < 1`). -/
theorem not_exists_mul_sqrt_bound_georgeNormalSurrogate :
    ¬ ∃ C > (0 : ℝ), ∀ F : ℕ → ℝ, IsDiscretePValueSeq F → F 1 < 1 →
      wasserstein2Dist ((discretePValueMeasure F).map (georgeZMap F))
        (centeredNormalSurrogate (georgeNu F)) ≤ C * √(Real.pi ^ 2 / 3 - georgeNu F) := by
  let μ : Measure ℝ := logisticMeasure 0 1
  have hprob_l := isProbabilityMeasure_logisticMeasure zero_lt_one 0
  have hmem_l : MemLp id 2 μ :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_pow_logisticMeasure 0 1 2)
  have hmono_l : StrictMonoOn (cdf μ) (cdf μ ⁻¹' Ioo 0 1) :=
    (strictMono_cdf_logisticMeasure zero_lt_one 0).strictMonoOn _
  refine not_exists_mul_sqrt_bound_gaussian hmem_l hmono_l (by positivity)
    wasserstein2Dist_logistic_gaussian_pos georgeZMap georgeNu centeredNormalSurrogate
    centeredNormalSurrogate_def (fun hF ↦ optLowerMap_logistic_eq_georgeZMap hF)
    (fun hF ↦ georgeNu_nonneg hF) isProbabilityMeasure_centeredNormalSurrogate
    memLp_id_centeredNormalSurrogate ?_
  have hv := (tendsto_variance_optLowerMap_uniformGridSeq hmem_l hmono_l).comp
    (tendsto_add_atTop_nat 1)
  rw [variance_id_logisticMeasure zero_lt_one 0, one_pow, mul_one] at hv
  rw [← sub_self (Real.pi ^ 2 / 3)]
  refine tendsto_const_nhds.sub (hv.congr fun M ↦ by
    have hF := isDiscretePValueSeq_uniformGridSeq (M := M + 2) (by omega)
    dsimp only [Function.comp_def]
    rw [show M + 1 + 1 = M + 2 by ring, optLowerMap_logistic_eq_georgeZMap hF,
      variance_georgeZMap hF])

/-! ### Four representative discrete `p`-value distributions `P_L, P_R, P_C, P_S` -/
/-- Representative law `P_L`: jump `0.4` at `k = 0`, then steps `0.01` on `1 ≤ k ≤ 60`. -/
noncomputable def pValLeftSeq (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ 61 then (39 + (k : ℝ)) / 100 else 1
theorem pValLeftSeq_def (k : ℕ) :
    pValLeftSeq k = if k = 0 then 0 else if k ≤ 61 then (39 + (k : ℝ)) / 100 else 1 := by rfl
/-- Representative law `P_R`: steps `0.01` on `0 ≤ k ≤ 59`, then jump `0.4` at `k = 60`. -/
noncomputable def pValRightSeq (k : ℕ) : ℝ := if k ≤ 60 then (k : ℝ) / 100 else 1
theorem pValRightSeq_def (k : ℕ) :
    pValRightSeq k = if k ≤ 60 then (k : ℝ) / 100 else 1 := by rfl
/-- Representative law `P_C`: central jump `0.4` at `k = 30`, steps `0.01` elsewhere. -/
noncomputable def pValCenterSeq (k : ℕ) : ℝ :=
  if k ≤ 30 then (k : ℝ) / 100 else if k ≤ 61 then (39 + (k : ℝ)) / 100 else 1
theorem pValCenterSeq_def (k : ℕ) : pValCenterSeq k =
    if k ≤ 30 then (k : ℝ) / 100 else if k ≤ 61 then (39 + (k : ℝ)) / 100 else 1 := by rfl
/-- Representative law `P_S`: jumps `0.3` at `k = 0` and `k = 41`, steps `0.01` between. -/
noncomputable def pValSplitSeq (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k ≤ 41 then (29 + (k : ℝ)) / 100 else 1
theorem pValSplitSeq_def (k : ℕ) :
    pValSplitSeq k = if k = 0 then 0 else if k ≤ 41 then (29 + (k : ℝ)) / 100 else 1 := by rfl
private lemma pValLeftSeq_ge_61 {k : ℕ} (hk : 61 ≤ k) : pValLeftSeq k = 1 := by
  rw [pValLeftSeq_def]; split_ifs <;> first | omega | (rw [show k = 61 by omega]; norm_num) | rfl
private lemma pValRightSeq_ge_61 {k : ℕ} (hk : 61 ≤ k) : pValRightSeq k = 1 := by
  rw [pValRightSeq_def]; split_ifs <;> [omega; rfl]
private lemma pValCenterSeq_ge_61 {k : ℕ} (hk : 61 ≤ k) : pValCenterSeq k = 1 := by
  rw [pValCenterSeq_def]
  split_ifs <;> first | omega | (rw [show k = 61 by omega]; norm_num) | rfl
private lemma pValSplitSeq_ge_42 {k : ℕ} (hk : 42 ≤ k) : pValSplitSeq k = 1 := by
  rw [pValSplitSeq_def]; split_ifs <;> first | omega | rfl
theorem isDiscretePValueSeq_pValLeftSeq : IsDiscretePValueSeq pValLeftSeq :=
  isDiscretePValueSeq_of_finSupport 61 (by simp [pValLeftSeq_def]) (fun k hk ↦ by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; rw [pValLeftSeq_def, pValLeftSeq_def]
    split_ifs <;> first | contradiction | omega | (push_cast; linarith))
    (fun _ ↦ pValLeftSeq_ge_61)
theorem isDiscretePValueSeq_pValRightSeq : IsDiscretePValueSeq pValRightSeq :=
  isDiscretePValueSeq_of_finSupport 61 (by simp [pValRightSeq_def]) (fun k hk ↦ by
    have : (k : ℝ) ≤ 60 := by exact_mod_cast (by omega : k ≤ 60)
    rw [pValRightSeq_def, pValRightSeq_def]
    split_ifs <;> first | omega | (push_cast; linarith)) (fun _ ↦ pValRightSeq_ge_61)
theorem isDiscretePValueSeq_pValCenterSeq : IsDiscretePValueSeq pValCenterSeq :=
  isDiscretePValueSeq_of_finSupport 61 (by simp [pValCenterSeq_def]) (fun k hk ↦ by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; rw [pValCenterSeq_def, pValCenterSeq_def]
    split_ifs <;> first | omega | (push_cast; linarith)) (fun _ ↦ pValCenterSeq_ge_61)
theorem isDiscretePValueSeq_pValSplitSeq : IsDiscretePValueSeq pValSplitSeq :=
  isDiscretePValueSeq_of_finSupport 42 (by simp [pValSplitSeq_def]) (fun k hk ↦ by
    have : (k : ℝ) ≤ 41 := by exact_mod_cast (by omega : k ≤ 41)
    rw [pValSplitSeq_def, pValSplitSeq_def]
    split_ifs <;> first | contradiction | omega | (push_cast; linarith))
    (fun _ ↦ pValSplitSeq_ge_42)
theorem pValRightSeq_eq_revCdfSeq : pValRightSeq = revCdfSeq 61 pValLeftSeq := by
  ext k; rw [pValRightSeq_def, revCdfSeq_def, pValLeftSeq_def]
  split_ifs <;> first | omega | (rw [Nat.cast_sub (by omega : k ≤ 61)]; ring) | ring
theorem revCdfSeq_pValRightSeq : revCdfSeq 61 pValRightSeq = pValLeftSeq := by
  ext k; rw [revCdfSeq_def, pValRightSeq_def, pValLeftSeq_def]
  split_ifs <;> first | omega | (rw [Nat.cast_sub (by omega : k ≤ 61)]; ring) | ring
theorem revCdfSeq_pValCenterSeq : revCdfSeq 61 pValCenterSeq = pValCenterSeq := by
  ext k; simp only [revCdfSeq_def, pValCenterSeq_def]
  split_ifs <;> first | omega | (rw [Nat.cast_sub (by omega : k ≤ 61)]; ring) | ring
theorem revCdfSeq_pValSplitSeq : revCdfSeq 42 pValSplitSeq = pValSplitSeq := by
  ext k; simp only [revCdfSeq_def, pValSplitSeq_def]
  split_ifs <;> first | omega | (rw [Nat.cast_sub (by omega : k ≤ 42)]; ring) | ring
/-- Reversal symmetry identities between `P_L` and `P_R` across all five combination methods
(Table 4 `\label{tab:exqoa}`). -/
theorem nu_pValRightSeq_identities :
    fisherNu pValRightSeq = pearsonNu pValLeftSeq ∧
      pearsonNu pValRightSeq = fisherNu pValLeftSeq ∧
      georgeNu pValRightSeq = georgeNu pValLeftSeq ∧
      stoufferNu pValRightSeq = stoufferNu pValLeftSeq ∧
      edgingtonNu pValRightSeq = edgingtonNu pValLeftSeq := by
  have hL := nu_revCdfSeq_identities (m := 61) (F := pValLeftSeq) (by simp [pValLeftSeq_def])
    (fun _ ↦ pValLeftSeq_ge_61)
  have hR := nu_revCdfSeq_identities (m := 61) (F := pValRightSeq) (by simp [pValRightSeq_def])
    (fun _ ↦ pValRightSeq_ge_61)
  rw [← pValRightSeq_eq_revCdfSeq] at hL; rw [revCdfSeq_pValRightSeq] at hR
  exact ⟨hL.1.symm, hR.1, hL.2.1, hL.2.2.1, hL.2.2.2⟩
/-- Self-duality of `P_C` and `P_S` gives `fisherNu = pearsonNu` for both laws. -/
theorem fisherNu_eq_pearsonNu_center_split :
    fisherNu pValCenterSeq = pearsonNu pValCenterSeq ∧
      fisherNu pValSplitSeq = pearsonNu pValSplitSeq := by
  have hC := nu_revCdfSeq_identities (m := 61) (F := pValCenterSeq)
    (by simp [pValCenterSeq_def]) (fun _ ↦ pValCenterSeq_ge_61)
  have hS := nu_revCdfSeq_identities (m := 42) (F := pValSplitSeq) (by simp [pValSplitSeq_def])
    (fun _ ↦ pValSplitSeq_ge_42)
  rw [revCdfSeq_pValCenterSeq] at hC; rw [revCdfSeq_pValSplitSeq] at hS
  exact ⟨hC.1.symm, hS.1.symm⟩
theorem edgingtonNu_pValLeftSeq : edgingtonNu pValLeftSeq = 93594 / 1200000 := by
  rw [edgingtonNu_of_finSupport isDiscretePValueSeq_pValLeftSeq 61 (fun _ ↦ pValLeftSeq_ge_61),
    show (61 : ℕ) = 1 + 60 by norm_num, Finset.sum_range_add, Finset.sum_range_one,
    sum_cube_diff_const pValLeftSeq 1 60 (1 / 100) fun k hk ↦ by
      simp only [pValLeftSeq_def]
      split_ifs <;> first | contradiction | omega | (push_cast; ring),
    show (pValLeftSeq (0 + 1) - pValLeftSeq 0) ^ 3 = (4 / 10 : ℝ) ^ 3 by
      simp [pValLeftSeq_def]; norm_num]; norm_num
theorem edgingtonNu_pValCenterSeq : edgingtonNu pValCenterSeq = 93594 / 1200000 := by
  have h1 := sum_cube_diff_const pValCenterSeq 0 30 (1 / 100) fun k hk ↦ by
    simp only [pValCenterSeq_def, Nat.zero_add]; split_ifs <;> first | omega | (push_cast; ring)
  simp only [Nat.zero_add] at h1
  rw [edgingtonNu_of_finSupport isDiscretePValueSeq_pValCenterSeq 61
      (fun _ ↦ pValCenterSeq_ge_61),
    show (61 : ℕ) = 31 + 30 by norm_num, Finset.sum_range_add, Finset.sum_range_succ, h1,
    sum_cube_diff_const pValCenterSeq 31 30 (1 / 100) fun k hk ↦ by
      simp only [pValCenterSeq_def]; split_ifs <;> first | omega | (push_cast; ring),
    show (pValCenterSeq 31 - pValCenterSeq 30) ^ 3 = (4 / 10 : ℝ) ^ 3 by
      simp [pValCenterSeq_def]; norm_num]; norm_num
theorem edgingtonNu_pValSplitSeq : edgingtonNu pValSplitSeq = 94596 / 1200000 := by
  rw [edgingtonNu_of_finSupport isDiscretePValueSeq_pValSplitSeq 42
      (fun _ ↦ pValSplitSeq_ge_42),
    Finset.sum_range_succ, show (41 : ℕ) = 1 + 40 by norm_num, Finset.sum_range_add,
    Finset.sum_range_one, sum_cube_diff_const pValSplitSeq 1 40 (1 / 100) fun k hk ↦ by
      simp only [pValSplitSeq_def]
      split_ifs <;> first | contradiction | omega | (push_cast; ring),
    show (pValSplitSeq (0 + 1) - pValSplitSeq 0) ^ 3 = (3 / 10 : ℝ) ^ 3 by
      simp [pValSplitSeq_def]; norm_num,
    show (pValSplitSeq 42 - pValSplitSeq 41) ^ 3 = (3 / 10 : ℝ) ^ 3 by
      simp [pValSplitSeq_def]; norm_num]; norm_num
/-- Structural comparisons (`Table 4`): Edgington's variances (and variance ratios) coincide
across `P_L`, `P_R`, and `P_C`, and are strictly smaller than for `P_S`. -/
theorem edgingtonNu_pVal_comparisons :
    edgingtonNu pValLeftSeq = edgingtonNu pValRightSeq ∧
      edgingtonNu pValRightSeq = edgingtonNu pValCenterSeq ∧
      edgingtonNu pValCenterSeq < edgingtonNu pValSplitSeq :=
  ⟨nu_pValRightSeq_identities.2.2.2.2.symm, by
    rw [nu_pValRightSeq_identities.2.2.2.2, edgingtonNu_pValLeftSeq, edgingtonNu_pValCenterSeq],
    by rw [edgingtonNu_pValCenterSeq, edgingtonNu_pValSplitSeq]; norm_num⟩
end Papers.arxiv_2508_02647
