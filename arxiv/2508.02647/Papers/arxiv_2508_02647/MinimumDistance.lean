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

public import Papers.arxiv_2508_02647.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Minimum-Distance Discrete `p`-Value Adjustments and Variance Reduction

Proofs of `2`-Wasserstein optimality, strict monotonicity (`main.tex:244-246, 250-253,
854-862`), unbiasedness, and strict variance reduction (`main.tex:276-280, 865-877`) for
Contador and Wu (`arXiv:2508.02647v1`), under standard Lean
axioms. Source discrepancies: none in this module. -/

public section
namespace Papers.arxiv_2508_02647
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

/-! ### Order-preserving modifications and quantile step representations -/
/-- Monotone cell sequence on active support cells (`j ≤ k` and `F k < 1` imply `z j ≤ z k`). -/
def IsMonotoneCellSeq (F z : ℕ → ℝ) : Prop := ∀ ⦃j k : ℕ⦄, j ≤ k → F k < 1 → z j ≤ z k
theorem isMonotoneCellSeq_def (F z : ℕ → ℝ) :
    IsMonotoneCellSeq F z = ∀ ⦃j k : ℕ⦄, j ≤ k → F k < 1 → z j ≤ z k := by rfl
theorem isMonotoneCellSeq_iff {F z : ℕ → ℝ} :
    IsMonotoneCellSeq F z ↔ ∀ ⦃j k : ℕ⦄, j ≤ k → F k < 1 → z j ≤ z k := by rfl
/-- Antitone cell sequence on active support cells (`j ≤ k` and `F k < 1` imply `z k ≤ z j`). -/
def IsAntitoneCellSeq (F z : ℕ → ℝ) : Prop := ∀ ⦃j k : ℕ⦄, j ≤ k → F k < 1 → z k ≤ z j
theorem isAntitoneCellSeq_def (F z : ℕ → ℝ) :
    IsAntitoneCellSeq F z = ∀ ⦃j k : ℕ⦄, j ≤ k → F k < 1 → z k ≤ z j := by rfl
theorem isAntitoneCellSeq_iff {F z : ℕ → ℝ} :
    IsAntitoneCellSeq F z ↔ ∀ ⦃j k : ℕ⦄, j ≤ k → F k < 1 → z k ≤ z j := by rfl
private lemma cell_index_le_of_mem_Ioc {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {j k : ℕ} {x y : ℝ}
    (hx : x ∈ Ioc (F j) (F (j + 1))) (hy : y ∈ Ioc (F k) (F (k + 1))) (hxy : x ≤ y) : j ≤ k := by
  by_contra hlt; linarith [hx.1, hy.2, hF.monotone (Nat.succ_le_of_lt (lt_of_not_ge hlt))]
theorem monotoneOn_stepFromSeq {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsMonotoneCellSeq F z) : MonotoneOn (stepFromSeq F z) (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  obtain ⟨j, hxj⟩ := hF.exists_mem_Ioc hx.1 hx.2; obtain ⟨k, hyk⟩ := hF.exists_mem_Ioc hy.1 hy.2
  rw [stepFromSeq_of_mem_Ioc hF.monotone z hxj, stepFromSeq_of_mem_Ioc hF.monotone z hyk]
  exact hz (cell_index_le_of_mem_Ioc hF hxj hyk hxy) (hyk.1.trans hy.2)
theorem quantile_map_stepFromSeq_ae {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsMonotoneCellSeq F z) : ((discretePValueMeasure F).map (stepFromSeq F z)).quantile
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] stepFromSeq F z := by
  rw [hF.map_stepFromSeq_eq_volume_map z]
  exact Measure.quantile_map_volume_Ioo_ae (monotoneOn_stepFromSeq hF hz)
theorem monotoneOn_stepFromSeq_one_sub {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsAntitoneCellSeq F z) :
    MonotoneOn (fun u ↦ stepFromSeq F z (1 - u)) (Ioo (0 : ℝ) 1) := by
  intro u hu v hv huv
  obtain ⟨j, hxj⟩ := hF.exists_mem_Ioc (by linarith [hv.2] : 0 < 1 - v) (by linarith [hv.1])
  obtain ⟨k, hyk⟩ := hF.exists_mem_Ioc (by linarith [hu.2] : 0 < 1 - u) (by linarith [hu.1])
  dsimp only; rw [stepFromSeq_of_mem_Ioc hF.monotone z hyk,
    stepFromSeq_of_mem_Ioc hF.monotone z hxj]
  exact hz (cell_index_le_of_mem_Ioc hF hxj hyk (by linarith)) (hyk.1.trans (by linarith [hu.1]))
theorem measurePreserving_one_sub_Ioo : MeasurePreserving (fun u : ℝ ↦ 1 - u)
    (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine ⟨by fun_prop, Measure.ext fun s hs ↦ ?_⟩
  have hset : (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Ioo (0 : ℝ) 1 =
      (fun u : ℝ ↦ 1 - u) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨h, h0, h1⟩ <;> exact ⟨h, by linarith, by linarith⟩
  rw [Measure.map_apply (by fun_prop) hs, Measure.restrict_apply (hs.preimage (by fun_prop)),
    Measure.restrict_apply hs, hset, ← Measure.map_apply (by fun_prop) (hs.inter measurableSet_Ioo),
    Measure.map_sub_left_eq_self]
theorem map_one_sub_volume_Ioo : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
    volume.restrict (Ioo (0 : ℝ) 1) := measurePreserving_one_sub_Ioo.map_eq
theorem IsDiscretePValueSeq.map_stepFromSeq_eq_volume_map_one_sub {F : ℕ → ℝ}
    (hF : IsDiscretePValueSeq F) (z : ℕ → ℝ) : (discretePValueMeasure F).map (stepFromSeq F z) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ stepFromSeq F z (1 - u)) := by
  conv_lhs => rw [hF.map_stepFromSeq_eq_volume_map z, ← map_one_sub_volume_Ioo]
  rw [Measure.map_map (measurable_stepFromSeq F z) (by fun_prop)]; rfl
theorem quantile_map_stepFromSeq_one_sub_ae {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : IsAntitoneCellSeq F z) : ((discretePValueMeasure F).map (stepFromSeq F z)).quantile
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u ↦ stepFromSeq F z (1 - u) := by
  rw [hF.map_stepFromSeq_eq_volume_map_one_sub z]
  exact Measure.quantile_map_volume_Ioo_ae (monotoneOn_stepFromSeq_one_sub hF hz)
theorem measurable_optLowerMap (μ : Measure ℝ) (F : ℕ → ℝ) : Measurable (optLowerMap μ F) := by
  rw [optLowerMap_def]; exact measurable_stepFromSeq _ _
theorem measurable_optUpperMap (μ : Measure ℝ) (F : ℕ → ℝ) : Measurable (optUpperMap μ F) := by
  rw [optUpperMap_def]; exact measurable_stepFromSeq _ _

/-! ### General cell-average `L²` projection machinery -/
private noncomputable def cellAvg (F : ℕ → ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (∫ w in F k..F (k + 1), f w) / (F (k + 1) - F k)
private lemma optLower_eq (μ : Measure ℝ) (F : ℕ → ℝ) : optLowerCell μ F = cellAvg F μ.quantile ∧
    optLowerMap μ F = stepFromSeq F (cellAvg F μ.quantile) :=
  ⟨funext (optLowerCell_def μ F), by rw [optLowerMap_def, funext (optLowerCell_def μ F)]; rfl⟩
private lemma optUpper_eq (μ : Measure ℝ) (F : ℕ → ℝ) :
    optUpperCell μ F = cellAvg F (fun w ↦ μ.quantile (1 - w)) ∧
      optUpperMap μ F = stepFromSeq F (cellAvg F fun w ↦ μ.quantile (1 - w)) :=
  ⟨funext (optUpperCell_def μ F), by rw [optUpperMap_def, funext (optUpperCell_def μ F)]; rfl⟩
private lemma neg_optUpperCell (μ : Measure ℝ) (F : ℕ → ℝ) (k : ℕ) :
    -optUpperCell μ F k = cellAvg F (fun w ↦ -μ.quantile (1 - w)) k := by
  simp [optUpperCell_def, cellAvg, intervalIntegral.integral_neg, neg_div]
private lemma isProb_map_step {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) (g : ℝ → ℝ)
    (hg : Measurable g) : IsProbabilityMeasure ((discretePValueMeasure F).map g) :=
  (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hF.isProbabilityMeasure
private lemma stepFromSeq_zero (F : ℕ → ℝ) : stepFromSeq F 0 = 0 := by
  ext x; rw [stepFromSeq_def]; simp
private lemma one_sub_mem_Ioo {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 1 - u ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hu.2], by linarith [hu.1]⟩
private lemma restrict_Ioo_eq_iUnion_Ioc {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (⋃ k : ℕ, Ioc (F k) (F (k + 1))) := by
  refine Measure.restrict_congr_set ?_
  have hs1 : Ioo (0 : ℝ) 1 ⊆ ⋃ k : ℕ, Ioc (F k) (F (k + 1)) := fun x hx ↦
    let ⟨k, hk⟩ := hF.exists_mem_Ioc hx.1 hx.2; mem_iUnion.mpr ⟨k, hk⟩
  have hs2 : (⋃ k : ℕ, Ioc (F k) (F (k + 1))) ⊆ Ioc (0 : ℝ) 1 := fun x hx ↦
    let ⟨k, hk⟩ := mem_iUnion.mp hx; ⟨(hF.nonneg k).trans_lt hk.1, hk.2.trans (hF.le_one (k + 1))⟩
  exact ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hs1],
    measure_mono_null (Set.sdiff_subset_sdiff_left hs2) (ae_eq_set.mp Ioo_ae_eq_Ioc).2⟩
private lemma hasSum_setIntegral_Ioc {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (0 : ℝ) 1) volume) :
    HasSum (fun k : ℕ ↦ ∫ w in Ioc (F k) (F (k + 1)), g w) (∫ w in Ioo (0 : ℝ) 1, g w) := by
  have hd : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ Ioc (F k) (F (k + 1))) := fun j k hjk ↦
    Set.disjoint_left.mpr fun x hxj hxk ↦ (lt_trichotomy j k).elim
      (fun h ↦ by linarith [hxj.2, hxk.1, hF.monotone (Nat.succ_le_of_lt h)]) fun h ↦
      h.elim hjk fun h ↦ by linarith [hxk.2, hxj.1, hF.monotone (Nat.succ_le_of_lt h)]
  have hgU : IntegrableOn g (⋃ k : ℕ, Ioc (F k) (F (k + 1))) volume := by
    simpa only [IntegrableOn, ← restrict_Ioo_eq_iUnion_Ioc hF] using hg
  simpa only [← restrict_Ioo_eq_iUnion_Ioc hF] using
    hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hd hgU
private lemma setIntegral_Ioc_sub_sq_eq {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) (k : ℕ) (c : ℝ) :
    ∫ w in Ioc (F k) (F (k + 1)), (c - f w) ^ 2 =
      (∫ w in Ioc (F k) (F (k + 1)), (cellAvg F f k - f w) ^ 2) +
        (F (k + 1) - F k) * (c - cellAvg F f k) ^ 2 := by
  let ν := volume.restrict (Ioc (F k) (F (k + 1))); have hfk : MemLp f 2 ν := by
    have hr := hf.restrict (Ioo (F k) (F (k + 1)))
    rwa [Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left (Ioo_subset_Ioo (hF.nonneg k) (hF.le_one (k + 1))),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hr
  have hab := hF.monotone (Nat.le_succ k); have hf1 := hfk.integrable one_le_two
  have hm : (F (k + 1) - F k) * cellAvg F f k = ∫ w in Ioc (F k) (F (k + 1)), f w := by
    rcases eq_or_lt_of_le hab with heq | hlt; · simp [heq]
    rw [cellAvg, intervalIntegral.integral_of_le hab, mul_div_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
  have hsq : Integrable (fun w ↦ (cellAvg F f k - f w) ^ 2) ν :=
    ((memLp_const (cellAvg F f k)).sub hfk).integrable_sq
  have hcr : Integrable (fun w ↦ 2 * (c - cellAvg F f k) * (cellAvg F f k - f w)) ν :=
    ((integrable_const _).sub hf1).const_mul _
  have hrem : Integrable (fun w ↦ (c - cellAvg F f k) ^ 2 +
      2 * (c - cellAvg F f k) * (cellAvg F f k - f w)) ν := (integrable_const _).add hcr
  rw [show (fun w ↦ (c - f w) ^ 2) = fun w ↦ (cellAvg F f k - f w) ^ 2 +
        ((c - cellAvg F f k) ^ 2 + 2 * (c - cellAvg F f k) * (cellAvg F f k - f w))
      by ext w; ring, integral_add hsq hrem, integral_add (integrable_const _) hcr,
    integral_const_mul, integral_sub (integrable_const _) hf1]
  simp [ν, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (hF.diff_nonneg k), hm]
private lemma mul_cellAvg_sq_le_setIntegral {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) (k : ℕ) :
    (F (k + 1) - F k) * (cellAvg F f k) ^ 2 ≤ ∫ w in Ioc (F k) (F (k + 1)), (f w) ^ 2 := by
  have hid := setIntegral_Ioc_sub_sq_eq hF hf k 0; simp only [zero_sub, even_two.neg_pow] at hid
  linarith [integral_nonneg (μ := volume.restrict (Ioc (F k) (F (k + 1))))
    fun w ↦ sq_nonneg (cellAvg F f k - f w)]
private lemma intervalIntegral_le_mul {a b c : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (hle : ∀ w ∈ Ioo a b, f w ≤ c) :
    (∫ w in a..b, f w) ≤ (b - a) * c := by
  rw [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine (setIntegral_mono_on (hf.mono_set fun x (hx : x ∈ Ioo a b) ↦
      ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩)
    (integrableOn_const (by simp [Real.volume_Ioo])) measurableSet_Ioo hle).trans_eq ?_
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
private lemma left_le_cellAvg {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (hmono : MonotoneOn f (Ioo (0 : ℝ) 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {k : ℕ} (huk : u ≤ F k) (hFk : F k < 1) :
    f u ≤ cellAvg F f k := by
  rw [cellAvg, le_div_iff₀ (hF.diff_pos_iff k |>.mpr hFk), mul_comm]
  have h := intervalIntegral_le_mul (hF.monotone (Nat.le_succ k)) (hF.nonneg k) (hF.le_one (k + 1))
    (f := fun w ↦ -f w) hf.neg (c := -f u) fun w hw ↦ neg_le_neg (hmono hu
      ⟨(hF.nonneg k).trans_lt hw.1, hw.2.trans_le (hF.le_one (k + 1))⟩ (huk.trans hw.1.le))
  rw [intervalIntegral.integral_neg] at h; linarith
private lemma cellAvg_monotone {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (hmono : MonotoneOn f (Ioo (0 : ℝ) 1)) :
    IsMonotoneCellSeq F (cellAvg F f) := by
  intro j k hjk hFk; rcases eq_or_lt_of_le hjk with rfl | hlt; · exact le_rfl
  have hc : F (j + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨hF.pos_of_succ j, (hF.monotone (Nat.succ_le_of_lt hlt)).trans_lt hFk⟩
  refine (?_ : cellAvg F f j ≤ f (F (j + 1))).trans
    (left_le_cellAvg hF hf hmono hc (hF.monotone (Nat.succ_le_of_lt hlt)) hFk)
  rw [cellAvg, div_le_iff₀ (hF.diff_pos_iff j |>.mpr ((hF.monotone hlt.le).trans_lt hFk)), mul_comm]
  exact intervalIntegral_le_mul (hF.monotone (Nat.le_succ j)) (hF.nonneg j) hc.2.le hf
    fun w hw ↦ hmono ⟨(hF.nonneg j).trans_lt hw.1, hw.2.trans hc.2⟩ hc hw.2.le
private lemma cellAvg_strictMono {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo (0 : ℝ) 1) volume) (hstrict : StrictMonoOn f (Ioo (0 : ℝ) 1))
    {j k : ℕ} (hjk : j < k) (hFk : F k < 1) : cellAvg F f j < cellAvg F f k := by
  have hmono := hstrict.monotoneOn
  let mid := (F j + F (j + 1)) / 2; have hmid : mid = (F j + F (j + 1)) / 2 := rfl
  have hlt_j : F j < F (j + 1) := hF.lt_succ_of_lt_one ((hF.monotone hjk.le).trans_lt hFk)
  have hc : F (j + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨hF.pos_of_succ j, (hF.monotone (Nat.succ_le_of_lt hjk)).trans_lt hFk⟩
  have hm : mid ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hF.nonneg j], by linarith [hc.2]⟩
  have hb1 := intervalIntegral_le_mul (by linarith) (hF.nonneg j) hm.2.le hf fun w hw ↦
    hmono ⟨(hF.nonneg j).trans_lt hw.1, hw.2.trans hm.2⟩ hm hw.2.le
  have hb2 := intervalIntegral_le_mul (by linarith) hm.1.le hc.2.le hf fun w hw ↦
    hmono ⟨hm.1.trans hw.1, hw.2.trans hc.2⟩ hc hw.2.le
  have hi {a b : ℝ} (h : a ≤ b) (h0 : 0 ≤ a) (h1 : b < 1) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h).mpr
      (hf.mono_set fun x hx ↦ ⟨h0.trans_lt hx.1, hx.2.trans_lt h1⟩)
  refine (?_ : cellAvg F f j < f (F (j + 1))).trans_le
    (left_le_cellAvg hF hf hmono hc (hF.monotone (Nat.succ_le_of_lt hjk)) hFk)
  rw [cellAvg, ← intervalIntegral.integral_add_adjacent_intervals
    (hi (by linarith) (hF.nonneg j) hm.2) (hi (by linarith) hm.1.le hc.2),
    div_lt_iff₀ (sub_pos.mpr hlt_j)]
  linarith [mul_lt_mul_of_pos_left (hstrict hm hc (by linarith)) (by linarith : 0 < mid - F j)]
private lemma memLp_stepFromSeq_iff_volume {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F) :
    MemLp (stepFromSeq F z) 2 (discretePValueMeasure F) ↔
      MemLp (stepFromSeq F z) 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h1 := memLp_map_measure_iff (p := 2) (g := id) (μ := discretePValueMeasure F)
    aestronglyMeasurable_id (measurable_stepFromSeq F z).aemeasurable
  have h2 := memLp_map_measure_iff (p := 2) (g := id) (μ := volume.restrict (Ioo (0 : ℝ) 1))
    aestronglyMeasurable_id (measurable_stepFromSeq F z).aemeasurable
  rw [hF.map_stepFromSeq_eq_volume_map z] at h1; exact h1.symm.trans h2
private lemma integral_stepFromSeq_comp_eq_Ioo {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {g : ℝ → ℝ} (hg : Measurable g) : ∫ x, g (stepFromSeq F z x) ∂discretePValueMeasure F =
      ∫ w in Ioo (0 : ℝ) 1, g (stepFromSeq F z w) := by
  rw [← integral_map (measurable_stepFromSeq F z).aemeasurable hg.aestronglyMeasurable,
    hF.map_stepFromSeq_eq_volume_map,
    integral_map (measurable_stepFromSeq F z).aemeasurable hg.aestronglyMeasurable]
private lemma setIntegral_Ioc_stepFromSeq_comp {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (g : ℝ → ℝ) (k : ℕ) :
    (∫ w in Ioc (F k) (F (k + 1)), g (stepFromSeq F z w)) = (F (k + 1) - F k) * g (z k) := by
  have hc : EqOn (fun w ↦ g (stepFromSeq F z w)) (fun _ ↦ g (z k)) (Ioc (F k) (F (k + 1))) :=
    fun w hw ↦ by dsimp only; rw [stepFromSeq_of_mem_Ioc hF.monotone z hw]
  rw [setIntegral_congr_fun measurableSet_Ioc hc, setIntegral_const, smul_eq_mul]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (hF.diff_nonneg k)]
private lemma memLp_stepFromSeq_cellAvg_two {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    MemLp (stepFromSeq F (cellAvg F f)) 2 (discretePValueMeasure F) := by
  rw [memLp_stepFromSeq_iff_volume hF,
    memLp_two_iff_integrable_sq (measurable_stepFromSeq F (cellAvg F f)).aestronglyMeasurable,
    restrict_Ioo_eq_iUnion_Ioc hF]
  refine integrableOn_iUnion_of_summable_integral_norm (fun k ↦
    (integrableOn_const (C := (cellAvg F f k) ^ 2) (hs := by simp [Real.volume_Ioc])).congr_fun
      (fun w hw ↦ by dsimp only; rw [stepFromSeq_of_mem_Ioc hF.monotone _ hw]) measurableSet_Ioc) ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (hasSum_setIntegral_Ioc hF hf.integrable_sq).summable
  rw [setIntegral_Ioc_stepFromSeq_comp (z := cellAvg F f) hF (fun y ↦ ‖y ^ 2‖) k,
    Real.norm_of_nonneg (sq_nonneg _)]; exact mul_cellAvg_sq_le_setIntegral hF hf k
private lemma hasSum_stepFromSeq_sq {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    HasSum (fun k : ℕ ↦ (F (k + 1) - F k) * (z k) ^ 2)
      (∫ x, (stepFromSeq F z x) ^ 2 ∂discretePValueMeasure F) := by
  rw [integral_stepFromSeq_comp_eq_Ioo hF (g := fun y ↦ y ^ 2) (by fun_prop)]
  simpa only [setIntegral_Ioc_stepFromSeq_comp hF (fun y ↦ y ^ 2)] using
    hasSum_setIntegral_Ioc hF (g := fun w ↦ (stepFromSeq F z w) ^ 2)
      ((memLp_stepFromSeq_iff_volume hF).mp hz2).integrable_sq
private lemma integral_stepFromSeq_cellAvg {F : ℕ → ℝ} (hF : IsDiscretePValueSeq F) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∫ x, stepFromSeq F (cellAvg F f) x ∂discretePValueMeasure F = ∫ w in Ioo (0 : ℝ) 1, f w := by
  have hc := (memLp_stepFromSeq_iff_volume hF).mp (memLp_stepFromSeq_cellAvg_two hF hf)
  have h1 := hasSum_setIntegral_Ioc hF (hc.integrable one_le_two)
  have hcell (k : ℕ) : (∫ w in Ioc (F k) (F (k + 1)), stepFromSeq F (cellAvg F f) w) =
      ∫ w in Ioc (F k) (F (k + 1)), f w := by
    simpa only [id_eq] using (setIntegral_Ioc_stepFromSeq_comp hF id k).trans (by
      dsimp [cellAvg]; by_cases hk : F k < 1
      · rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (hF.lt_succ_of_lt_one hk).ne'),
          intervalIntegral.integral_of_le (hF.monotone (Nat.le_succ k))]
      · simp [hF.eq_succ_of_eq_one (le_antisymm (hF.le_one k) (not_lt.mp hk))])
  simpa only [id_eq] using (integral_stepFromSeq_comp_eq_Ioo (z := cellAvg F f) hF measurable_id
    |>.trans (h1.unique (by simpa only [hcell] using
      hasSum_setIntegral_Ioc hF (hf.integrable one_le_two))))
private lemma summable_diff_sq_of_memLp {F z z' : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F))
    (hz' : MemLp (stepFromSeq F z') 2 (discretePValueMeasure F)) :
    Summable (fun k : ℕ ↦ (F (k + 1) - F k) * (z k - z' k) ^ 2) := by
  have hsub := ((memLp_stepFromSeq_iff_volume hF).mp hz).sub
    ((memLp_stepFromSeq_iff_volume hF).mp hz')
  refine (hasSum_stepFromSeq_sq hF ((memLp_stepFromSeq_iff_volume hF).mpr (hsub.ae_eq ?_))).summable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw; obtain ⟨k, hwk⟩ :=
    hF.exists_mem_Ioc hw.1 hw.2; simp [stepFromSeq_of_mem_Ioc hF.monotone _ hwk]
private lemma setIntegral_Ioo_stepFromSeq_sub_sq_eq {F z : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    ∫ w in Ioo (0 : ℝ) 1, (stepFromSeq F z w - f w) ^ 2 =
      (∫ w in Ioo (0 : ℝ) 1, (stepFromSeq F (cellAvg F f) w - f w) ^ 2) +
        ∑' k : ℕ, (F (k + 1) - F k) * (z k - cellAvg F f k) ^ 2 := by
  have hc2 := memLp_stepFromSeq_cellAvg_two hF hf
  have hsum_z := hasSum_setIntegral_Ioc hF (g := fun w ↦ (stepFromSeq F z w - f w) ^ 2)
    (((memLp_stepFromSeq_iff_volume hF).mp hz2).sub hf).integrable_sq
  have hsum_c := hasSum_setIntegral_Ioc hF (g := fun w ↦ (stepFromSeq F (cellAvg F f) w - f w) ^ 2)
    (((memLp_stepFromSeq_iff_volume hF).mp hc2).sub hf).integrable_sq
  rw [← hsum_z.tsum_eq, ← hsum_c.tsum_eq,
    ← hsum_c.summable.tsum_add (summable_diff_sq_of_memLp hF hz2 hc2)]
  refine tsum_congr fun k ↦ ?_; have hcg (s : ℕ → ℝ) :
      (∫ w in Ioc (F k) (F (k + 1)), (stepFromSeq F s w - f w) ^ 2) =
        ∫ w in Ioc (F k) (F (k + 1)), (s k - f w) ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioc fun w hw ↦ by
      rw [stepFromSeq_of_mem_Ioc hF.monotone s hw]
  rw [hcg z, hcg (cellAvg F f)]; exact setIntegral_Ioc_sub_sq_eq hF hf k (z k)
private lemma map_stepFromSeq_eq_of_eq_on_active {F z z' : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (heq : ∀ k, F k < 1 → z k = z' k) : (discretePValueMeasure F).map (stepFromSeq F z) =
      (discretePValueMeasure F).map (stepFromSeq F z') := by
  rw [hF.map_stepFromSeq_eq_volume_map z, hF.map_stepFromSeq_eq_volume_map z']
  refine Measure.map_congr ?_; filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
  obtain ⟨k, hwk⟩ := hF.exists_mem_Ioc hw.1 hw.2; rw [stepFromSeq_of_mem_Ioc hF.monotone z hwk,
    stepFromSeq_of_mem_Ioc hF.monotone z' hwk, heq k (hwk.1.trans hw.2)]
private lemma w2_eq_iff_of_pyth {μ : Measure ℝ} {F z c : ℕ → ℝ} (hF : IsDiscretePValueSeq F)
    (hz : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F))
    (hc : MemLp (stepFromSeq F c) 2 (discretePValueMeasure F))
    (hp : wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ ^ 2 =
      wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F c)) μ ^ 2 +
        ∑' k : ℕ, (F (k + 1) - F k) * (z k - c k) ^ 2) :
    wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ =
      wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F c)) μ ↔
        ∀ k, F k < 1 → z k = c k := ⟨fun heq k hk ↦ by
    have hle := (summable_diff_sq_of_memLp hF hz hc).le_tsum k
      fun j _ ↦ mul_nonneg (hF.diff_nonneg j) (sq_nonneg _)
    have ht : (F (k + 1) - F k) * (z k - c k) ^ 2 = 0 :=
      le_antisymm (by linarith [congrArg (· ^ 2) heq]) (mul_nonneg (hF.diff_nonneg k) (sq_nonneg _))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp ht).resolve_left (hF.diff_pos_iff k |>.mpr hk).ne')),
  fun h ↦ by rw [map_stepFromSeq_eq_of_eq_on_active hF h]⟩
private noncomputable def twoAtomSeq : ℕ → ℝ :=
  fun k ↦ if k = 0 then 0 else if k = 1 then 1 / 2 else 1
private lemma isDiscretePValueSeq_twoAtomSeq :
    IsDiscretePValueSeq twoAtomSeq ∧ twoAtomSeq 1 < 1 := by
  refine ⟨?_, by norm_num [twoAtomSeq]⟩
  rw [isDiscretePValueSeq_iff]; refine ⟨rfl, fun j k hjk ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · dsimp [twoAtomSeq]; split_ifs <;> first | omega | norm_num
  · exact tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ by
      dsimp [twoAtomSeq]; split_ifs <;> first | omega | norm_num
  · dsimp [twoAtomSeq] at hk ⊢; split_ifs at hk ⊢ <;> first | omega | norm_num
private lemma memLp_quantile_one_sub_two_of_memLp_id {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) :
    MemLp (fun w ↦ μ.quantile (1 - w)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (memLp_quantile_two_of_memLp_id hμ2).comp_measurePreserving measurePreserving_one_sub_Ioo

section WithMeasure
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {F z : ℕ → ℝ}
/-! ### Monotonicity, integrability, and unbiasedness of `optLowerCell` and `optUpperCell` -/
theorem isMonotoneCellSeq_optLowerCell (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    IsMonotoneCellSeq F (optLowerCell μ F) := (optLower_eq μ F).1 ▸ cellAvg_monotone hF
  ((memLp_quantile_two_of_memLp_id hμ2).integrable one_le_two) μ.monotoneOn_quantile
theorem isAntitoneCellSeq_optUpperCell (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    IsAntitoneCellSeq F (optUpperCell μ F) := fun _ _ hjk hFk ↦ neg_le_neg_iff.mp <| by
  rw [neg_optUpperCell, neg_optUpperCell]; exact cellAvg_monotone hF
    ((memLp_quantile_one_sub_two_of_memLp_id hμ2).integrable one_le_two).neg
    (fun _ hu _ hv _ ↦ neg_le_neg (μ.monotoneOn_quantile (one_sub_mem_Ioo hv)
      (one_sub_mem_Ioo hu) (by linarith))) hjk hFk
/-- Strict monotonicity of `optLowerCell` and strict antitonicity of `optUpperCell`. -/
theorem optLowerCell_strictMono (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) ⦃j k : ℕ⦄ (hjk : j < k) (hFk : F k < 1) :
    optLowerCell μ F j < optLowerCell μ F k := (optLower_eq μ F).1 ▸ cellAvg_strictMono hF
  ((memLp_quantile_two_of_memLp_id hμ2).integrable one_le_two) (μ.strictMonoOn_quantile hcont)
  hjk hFk
theorem optUpperCell_strictAnti (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) ⦃j k : ℕ⦄ (hjk : j < k) (hFk : F k < 1) :
    optUpperCell μ F k < optUpperCell μ F j := neg_lt_neg_iff.mp <| by
  rw [neg_optUpperCell, neg_optUpperCell]; exact cellAvg_strictMono hF
    ((memLp_quantile_one_sub_two_of_memLp_id hμ2).integrable one_le_two).neg
    (fun _ hu _ hv _ ↦ neg_lt_neg (μ.strictMonoOn_quantile hcont (one_sub_mem_Ioo hv)
      (one_sub_mem_Ioo hu) (by linarith))) hjk hFk
theorem mul_optLowerCell_sq_le_setIntegral (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ)
    (k : ℕ) : (F (k + 1) - F k) * (optLowerCell μ F k) ^ 2 ≤
      ∫ w in Ioc (F k) (F (k + 1)), (μ.quantile w) ^ 2 :=
  (optLower_eq μ F).1 ▸ mul_cellAvg_sq_le_setIntegral hF (memLp_quantile_two_of_memLp_id hμ2) k
theorem mul_optUpperCell_sq_le_setIntegral (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ)
    (k : ℕ) : (F (k + 1) - F k) * (optUpperCell μ F k) ^ 2 ≤
      ∫ w in Ioc (F k) (F (k + 1)), (μ.quantile (1 - w)) ^ 2 := (optUpper_eq μ F).1 ▸
  mul_cellAvg_sq_le_setIntegral hF (memLp_quantile_one_sub_two_of_memLp_id hμ2) k
theorem memLp_optLowerMap_two (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    MemLp (optLowerMap μ F) 2 (discretePValueMeasure F) :=
  (optLower_eq μ F).2 ▸ memLp_stepFromSeq_cellAvg_two hF (memLp_quantile_two_of_memLp_id hμ2)
theorem memLp_optUpperMap_two (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    MemLp (optUpperMap μ F) 2 (discretePValueMeasure F) := (optUpper_eq μ F).2 ▸
  memLp_stepFromSeq_cellAvg_two hF (memLp_quantile_one_sub_two_of_memLp_id hμ2)
theorem memLp_id_map_optLowerMap_two (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    MemLp id 2 ((discretePValueMeasure F).map (optLowerMap μ F)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_optLowerMap μ F).aemeasurable).mpr
    (memLp_optLowerMap_two hF hμ2)
theorem memLp_id_map_optUpperMap_two (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    MemLp id 2 ((discretePValueMeasure F).map (optUpperMap μ F)) :=
  (memLp_map_measure_iff aestronglyMeasurable_id (measurable_optUpperMap μ F).aemeasurable).mpr
    (memLp_optUpperMap_two hF hμ2)
theorem integral_optLowerMap_eq_setIntegral_quantile (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) :
    ∫ x, optLowerMap μ F x ∂discretePValueMeasure F = ∫ w in Ioo (0 : ℝ) 1, μ.quantile w :=
  (optLower_eq μ F).2 ▸ integral_stepFromSeq_cellAvg hF (memLp_quantile_two_of_memLp_id hμ2)
/-- Unbiasedness of `optLowerMap μ F` and `optUpperMap μ F` relative to the mean of `μ`. -/
theorem integral_optLowerMap (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    ∫ x, optLowerMap μ F x ∂discretePValueMeasure F = ∫ y, y ∂μ :=
  (integral_optLowerMap_eq_setIntegral_quantile hF hμ2).trans μ.setIntegral_quantile_eq_integral
theorem integral_optUpperMap_eq_setIntegral_quantile (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) :
    ∫ x, optUpperMap μ F x ∂discretePValueMeasure F = ∫ w in Ioo (0 : ℝ) 1, μ.quantile w := by
  rw [(optUpper_eq μ F).2]; exact (integral_stepFromSeq_cellAvg hF
    (memLp_quantile_one_sub_two_of_memLp_id hμ2)).trans (measurePreserving_one_sub_Ioo.integral_comp
      (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding μ.quantile)
theorem integral_optUpperMap (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    ∫ x, optUpperMap μ F x ∂discretePValueMeasure F = ∫ y, y ∂μ :=
  (integral_optUpperMap_eq_setIntegral_quantile hF hμ2).trans μ.setIntegral_quantile_eq_integral
theorem summable_mul_optLowerCell_sq (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    Summable (fun k : ℕ ↦ (F (k + 1) - F k) * (optLowerCell μ F k) ^ 2) :=
  (hasSum_stepFromSeq_sq hF (optLowerMap_def μ F ▸ memLp_optLowerMap_two hF hμ2)).summable
theorem integral_optLowerMap_sq_eq_tsum (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    ∫ x, (optLowerMap μ F x) ^ 2 ∂discretePValueMeasure F =
      ∑' k : ℕ, (F (k + 1) - F k) * (optLowerCell μ F k) ^ 2 := by
  have h := optLowerMap_def μ F ▸ memLp_optLowerMap_two hF hμ2
  rw [optLowerMap_def]; exact (hasSum_stepFromSeq_sq hF h).tsum_eq.symm
theorem summable_mul_optUpperCell_sq (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    Summable (fun k : ℕ ↦ (F (k + 1) - F k) * (optUpperCell μ F k) ^ 2) :=
  (hasSum_stepFromSeq_sq hF (optUpperMap_def μ F ▸ memLp_optUpperMap_two hF hμ2)).summable
theorem integral_optUpperMap_sq_eq_tsum (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ) :
    ∫ x, (optUpperMap μ F x) ^ 2 ∂discretePValueMeasure F =
      ∑' k : ℕ, (F (k + 1) - F k) * (optUpperCell μ F k) ^ 2 := by
  have h := optUpperMap_def μ F ▸ memLp_optUpperMap_two hF hμ2
  rw [optUpperMap_def]; exact (hasSum_stepFromSeq_sq hF h).tsum_eq.symm

/-! ### Pythagorean optimality and uniqueness of minimum-distance adjustments -/
private lemma wasserstein2Dist_sq_monotone_eq_setIntegral (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) (hz : IsMonotoneCellSeq F z)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ ^ 2 =
      ∫ w in Ioo (0 : ℝ) 1, (stepFromSeq F z w - μ.quantile w) ^ 2 := by
  have hp := isProb_map_step hF _ (measurable_stepFromSeq F z)
  have hz_map := (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_stepFromSeq F z).aemeasurable).mpr hz2
  rw [wasserstein2Dist_sq_eq_setIntegral_quantile_sub hz_map hμ2]; exact integral_congr_ae
    ((quantile_map_stepFromSeq_ae hF hz).mono fun _ hw ↦ by dsimp only; rw [hw])
private lemma wasserstein2Dist_sq_antitone_eq_setIntegral (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) (hz : IsAntitoneCellSeq F z)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ ^ 2 =
      ∫ w in Ioo (0 : ℝ) 1, (stepFromSeq F z w - μ.quantile (1 - w)) ^ 2 := by
  have hp := isProb_map_step hF _ (measurable_stepFromSeq F z)
  have hz_map := (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_stepFromSeq F z).aemeasurable).mpr hz2
  rw [wasserstein2Dist_sq_eq_setIntegral_quantile_sub hz_map hμ2,
    integral_congr_ae ((quantile_map_stepFromSeq_one_sub_ae hF hz).mono fun u hu ↦
      show (((discretePValueMeasure F).map (stepFromSeq F z)).quantile u - μ.quantile u) ^ 2 =
        (stepFromSeq F z (1 - u) - μ.quantile u) ^ 2 by rw [hu]),
    ← measurePreserving_one_sub_Ioo.integral_comp (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
      (fun u ↦ (stepFromSeq F z (1 - u) - μ.quantile u) ^ 2)]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp
/-- Exact `L²` Pythagorean optimality identities for monotone and antitone adjustments. -/
theorem wasserstein2Dist_sq_stepFromSeq_eq_optLowerMap_add (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) (hz : IsMonotoneCellSeq F z)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ ^ 2 =
      wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F)) μ ^ 2 +
        ∑' k : ℕ, (F (k + 1) - F k) * (z k - optLowerCell μ F k) ^ 2 := by
  have hopt2 := optLowerMap_def μ F ▸ memLp_optLowerMap_two hF hμ2
  have hm := isMonotoneCellSeq_optLowerCell hF hμ2
  rw [optLowerMap_def, wasserstein2Dist_sq_monotone_eq_setIntegral hF hμ2 hz hz2,
    wasserstein2Dist_sq_monotone_eq_setIntegral hF hμ2 hm hopt2, (optLower_eq μ F).1]
  exact setIntegral_Ioo_stepFromSeq_sub_sq_eq hF (memLp_quantile_two_of_memLp_id hμ2) hz2
theorem wasserstein2Dist_sq_stepFromSeq_eq_optUpperMap_add (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) (hz : IsAntitoneCellSeq F z)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ ^ 2 =
      wasserstein2Dist ((discretePValueMeasure F).map (optUpperMap μ F)) μ ^ 2 +
        ∑' k : ℕ, (F (k + 1) - F k) * (z k - optUpperCell μ F k) ^ 2 := by
  have hopt2 := optUpperMap_def μ F ▸ memLp_optUpperMap_two hF hμ2
  have ha := isAntitoneCellSeq_optUpperCell hF hμ2
  rw [optUpperMap_def, wasserstein2Dist_sq_antitone_eq_setIntegral hF hμ2 hz hz2,
    wasserstein2Dist_sq_antitone_eq_setIntegral hF hμ2 ha hopt2, (optUpper_eq μ F).1]
  exact setIntegral_Ioo_stepFromSeq_sub_sq_eq hF (memLp_quantile_one_sub_two_of_memLp_id hμ2) hz2
/-- Minimum-distance optimality and active-atom uniqueness of `optLowerMap` and `optUpperMap`. -/
theorem wasserstein2Dist_optLowerMap_le (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ)
    (hz : IsMonotoneCellSeq F z) (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F)) μ ≤
      wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ :=
  have hnn : 0 ≤ ∑' k : ℕ, (F (k + 1) - F k) * (z k - optLowerCell μ F k) ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (hF.diff_nonneg k) (sq_nonneg _)
  le_of_sq_le_sq (by linarith [wasserstein2Dist_sq_stepFromSeq_eq_optLowerMap_add hF hμ2 hz hz2])
    (wasserstein2Dist_nonneg _ _)
theorem wasserstein2Dist_stepFromSeq_eq_optLowerMap_iff (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) (hz : IsMonotoneCellSeq F z)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ =
      wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F)) μ ↔
        ∀ k, F k < 1 → z k = optLowerCell μ F k := by
  have hp := wasserstein2Dist_sq_stepFromSeq_eq_optLowerMap_add hF hμ2 hz hz2
  have hc := memLp_optLowerMap_two hF hμ2; rw [optLowerMap_def] at hp hc ⊢
  exact w2_eq_iff_of_pyth hF hz2 hc hp
theorem wasserstein2Dist_optUpperMap_le (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ)
    (hz : IsAntitoneCellSeq F z) (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (optUpperMap μ F)) μ ≤
      wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ :=
  have hnn : 0 ≤ ∑' k : ℕ, (F (k + 1) - F k) * (z k - optUpperCell μ F k) ^ 2 :=
    tsum_nonneg fun k ↦ mul_nonneg (hF.diff_nonneg k) (sq_nonneg _)
  le_of_sq_le_sq (by linarith [wasserstein2Dist_sq_stepFromSeq_eq_optUpperMap_add hF hμ2 hz hz2])
    (wasserstein2Dist_nonneg _ _)
theorem wasserstein2Dist_stepFromSeq_eq_optUpperMap_iff (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) (hz : IsAntitoneCellSeq F z)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) :
    wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ =
      wasserstein2Dist ((discretePValueMeasure F).map (optUpperMap μ F)) μ ↔
        ∀ k, F k < 1 → z k = optUpperCell μ F k := by
  have hp := wasserstein2Dist_sq_stepFromSeq_eq_optUpperMap_add hF hμ2 hz hz2
  have hc := memLp_optUpperMap_two hF hμ2; rw [optUpperMap_def] at hp hc ⊢
  exact w2_eq_iff_of_pyth hF hz2 hc hp
private lemma wassersteinEDist_le_of_wasserstein2Dist_le {g : ℝ → ℝ} (hF : IsDiscretePValueSeq F)
    (hg : Measurable g) (hμ2 : MemLp id 2 μ) (hg2 : MemLp id 2 ((discretePValueMeasure F).map g))
    (hle : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F) →
      wasserstein2Dist ((discretePValueMeasure F).map g) μ ≤
        wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F z)) μ) :
    TauCeti.wassersteinEDist 2 ((discretePValueMeasure F).map g) μ ≤
      TauCeti.wassersteinEDist 2 ((discretePValueMeasure F).map (stepFromSeq F z)) μ := by
  let ν := (discretePValueMeasure F).map (stepFromSeq F z)
  by_cases hfin : TauCeti.wassersteinEDist 2 ν μ = ∞; · rw [hfin]; exact le_top
  have hpν : IsProbabilityMeasure ν := isProb_map_step hF _ (measurable_stepFromSeq F z)
  have hfin' := TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub one_le_two ν μ ▸ hfin
  have hqν : MemLp ν.quantile 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((memLp_iff.mpr (lt_top_iff_ne_top.mpr hfin')).add (memLp_quantile_two_of_memLp_id hμ2)).ae_eq
      (Filter.Eventually.of_forall fun t ↦ sub_add_cancel (ν.quantile t) (μ.quantile t))
  have hid_ν : MemLp id 2 ν := by
    rw [← ν.map_quantile_volume_Ioo]
    exact (memLp_map_measure_iff aestronglyMeasurable_id ν.measurable_quantile.aemeasurable).mpr hqν
  have hp' := isProb_map_step hF _ hg
  rw [← ENNReal.ofReal_toReal (wassersteinEDist_two_ne_top hg2 hμ2),
    ← ENNReal.ofReal_toReal hfin, ← wasserstein2Dist_def, ← wasserstein2Dist_def]
  exact ENNReal.ofReal_le_ofReal (hle ((memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_stepFromSeq F z).aemeasurable).mp hid_ν))
theorem wassersteinEDist_optLowerMap_le (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ)
    (hz : IsMonotoneCellSeq F z) :
    TauCeti.wassersteinEDist 2 ((discretePValueMeasure F).map (optLowerMap μ F)) μ ≤
      TauCeti.wassersteinEDist 2 ((discretePValueMeasure F).map (stepFromSeq F z)) μ :=
  wassersteinEDist_le_of_wasserstein2Dist_le hF (measurable_optLowerMap μ F) hμ2
    (memLp_id_map_optLowerMap_two hF hμ2) (wasserstein2Dist_optLowerMap_le hF hμ2 hz)
theorem wassersteinEDist_optUpperMap_le (hF : IsDiscretePValueSeq F) (hμ2 : MemLp id 2 μ)
    (hz : IsAntitoneCellSeq F z) :
    TauCeti.wassersteinEDist 2 ((discretePValueMeasure F).map (optUpperMap μ F)) μ ≤
      TauCeti.wassersteinEDist 2 ((discretePValueMeasure F).map (stepFromSeq F z)) μ :=
  wassersteinEDist_le_of_wasserstein2Dist_le hF (measurable_optUpperMap μ F) hμ2
    (memLp_id_map_optUpperMap_two hF hμ2) (wasserstein2Dist_optUpperMap_le hF hμ2 hz)

/-! ### Variance-Wasserstein orthogonal decomposition and strict variance reduction -/
private lemma variance_eq_add_sq_of_zero {g : ℝ → ℝ} (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) (hg2 : MemLp g 2 (discretePValueMeasure F))
    (hm : ∫ x, g x ∂discretePValueMeasure F = ∫ y, y ∂μ)
    (h0 : wasserstein2Dist ((discretePValueMeasure F).map (stepFromSeq F 0)) μ ^ 2 =
      wasserstein2Dist ((discretePValueMeasure F).map g) μ ^ 2 +
        ∫ x, (g x) ^ 2 ∂discretePValueMeasure F) : variance id μ =
      variance g (discretePValueMeasure F) +
        wasserstein2Dist ((discretePValueMeasure F).map g) μ ^ 2 := by
  have hz0 : MemLp (stepFromSeq F 0) 2 (discretePValueMeasure F) := stepFromSeq_zero F ▸ MemLp.zero
  rw [wasserstein2Dist_sq_monotone_eq_setIntegral hF hμ2 (fun _ _ _ _ ↦ le_rfl) hz0,
    stepFromSeq_zero] at h0; simp only [Pi.zero_apply, zero_sub, even_two.neg_pow] at h0
  have hq : (∫ w in Ioo (0 : ℝ) 1, μ.quantile w ^ 2) = ∫ y, y ^ 2 ∂μ := by
    conv_rhs => rw [← μ.map_quantile_volume_Ioo]
    exact (integral_map μ.measurable_quantile.aemeasurable
      (by fun_prop : Measurable fun y : ℝ ↦ y ^ 2).aestronglyMeasurable).symm
  have hprob := hF.isProbabilityMeasure; rw [variance_eq_sub hμ2, variance_eq_sub hg2]
  simp only [Pi.pow_apply, id_eq, hm]; linarith
/-- Variance-Wasserstein orthogonal decomposition `Var(Y) = Var(Z) + W_2(Z, Y)^2`. -/
theorem variance_eq_variance_optLowerMap_add_wasserstein2Dist_sq (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) : variance id μ = variance (optLowerMap μ F) (discretePValueMeasure F) +
      wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F)) μ ^ 2 := by
  refine variance_eq_add_sq_of_zero hF hμ2 (memLp_optLowerMap_two hF hμ2)
    (integral_optLowerMap hF hμ2) ?_
  have hz0 : MemLp (stepFromSeq F 0) 2 (discretePValueMeasure F) := stepFromSeq_zero F ▸ MemLp.zero
  simpa only [Pi.zero_apply, zero_sub, even_two.neg_pow, ← integral_optLowerMap_sq_eq_tsum hF hμ2]
    using wasserstein2Dist_sq_stepFromSeq_eq_optLowerMap_add hF hμ2 (fun _ _ _ _ ↦ le_rfl) hz0
theorem variance_eq_variance_optUpperMap_add_wasserstein2Dist_sq (hF : IsDiscretePValueSeq F)
    (hμ2 : MemLp id 2 μ) : variance id μ = variance (optUpperMap μ F) (discretePValueMeasure F) +
      wasserstein2Dist ((discretePValueMeasure F).map (optUpperMap μ F)) μ ^ 2 := by
  refine variance_eq_add_sq_of_zero hF hμ2 (memLp_optUpperMap_two hF hμ2)
    (integral_optUpperMap hF hμ2) ?_
  have hz0 : MemLp (stepFromSeq F 0) 2 (discretePValueMeasure F) := stepFromSeq_zero F ▸ MemLp.zero
  simpa only [Pi.zero_apply, zero_sub, even_two.neg_pow, ← integral_optUpperMap_sq_eq_tsum hF hμ2]
    using wasserstein2Dist_sq_stepFromSeq_eq_optUpperMap_add hF hμ2 (fun _ _ _ _ ↦ le_rfl) hz0
theorem map_stepFromSeq_ne_of_continuous_cdf (hF : IsDiscretePValueSeq F)
    (hcont : Continuous (cdf μ)) (z : ℕ → ℝ) :
    (discretePValueMeasure F).map (stepFromSeq F z) ≠ μ := fun heq ↦ by
  have hF0 : F 0 < 1 := by simp [hF.zero]
  have hpos : 0 < ((discretePValueMeasure F).map (stepFromSeq F z)) {z 0} := by
    rw [Measure.map_apply (measurable_stepFromSeq F z) (measurableSet_singleton _)]
    exact (ENNReal.ofReal_pos.mpr (hF.diff_pos_iff 0 |>.mpr hF0)).trans_le
      ((hF.measure_singleton hF0).symm.le.trans (measure_mono fun x hx ↦ by
        simp [mem_singleton_iff.mp hx, stepFromSeq_atom hF z hF0]))
  exact hpos.ne' (heq ▸ (μ.continuousAt_cdf_iff (z 0)).mp hcont.continuousAt)
theorem map_optLowerMap_ne_of_continuous_cdf (hF : IsDiscretePValueSeq F)
    (hcont : Continuous (cdf μ)) : (discretePValueMeasure F).map (optLowerMap μ F) ≠ μ :=
  optLowerMap_def μ F ▸ map_stepFromSeq_ne_of_continuous_cdf hF hcont _
theorem map_optUpperMap_ne_of_continuous_cdf (hF : IsDiscretePValueSeq F)
    (hcont : Continuous (cdf μ)) : (discretePValueMeasure F).map (optUpperMap μ F) ≠ μ :=
  optUpperMap_def μ F ▸ map_stepFromSeq_ne_of_continuous_cdf hF hcont _
private lemma wasserstein2Dist_pos_of_ne {g : ℝ → ℝ} (hF : IsDiscretePValueSeq F)
    (hg : Measurable g) (hg2 : MemLp id 2 ((discretePValueMeasure F).map g))
    (hne : (discretePValueMeasure F).map g ≠ μ) (hμ2 : MemLp id 2 μ) :
    0 < wasserstein2Dist ((discretePValueMeasure F).map g) μ := by
  have hp := isProb_map_step hF g hg; exact lt_of_le_of_ne (wasserstein2Dist_nonneg _ _)
    (ne_comm.mp (mt (wasserstein2Dist_eq_zero_iff hg2 hμ2).mp hne))
theorem wasserstein2Dist_optLowerMap_pos (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) :
    0 < wasserstein2Dist ((discretePValueMeasure F).map (optLowerMap μ F)) μ :=
  wasserstein2Dist_pos_of_ne hF (measurable_optLowerMap μ F) (memLp_id_map_optLowerMap_two hF hμ2)
    (map_optLowerMap_ne_of_continuous_cdf hF hcont) hμ2
theorem wasserstein2Dist_optUpperMap_pos (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) :
    0 < wasserstein2Dist ((discretePValueMeasure F).map (optUpperMap μ F)) μ :=
  wasserstein2Dist_pos_of_ne hF (measurable_optUpperMap μ F) (memLp_id_map_optUpperMap_two hF hμ2)
    (map_optUpperMap_ne_of_continuous_cdf hF hcont) hμ2
/-- Strict variance reduction for `optLowerMap` and `optUpperMap` when `cdf μ` is continuous. -/
theorem variance_optLowerMap_lt (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) :
    variance (optLowerMap μ F) (discretePValueMeasure F) < variance id μ := by
  linarith [variance_eq_variance_optLowerMap_add_wasserstein2Dist_sq hF hμ2,
    sq_pos_of_pos (wasserstein2Dist_optLowerMap_pos hF hcont hμ2)]
theorem variance_optUpperMap_lt (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) :
    variance (optUpperMap μ F) (discretePValueMeasure F) < variance id μ := by
  linarith [variance_eq_variance_optUpperMap_add_wasserstein2Dist_sq hF hμ2,
    sq_pos_of_pos (wasserstein2Dist_optUpperMap_pos hF hcont hμ2)]
theorem variance_id_pos_of_continuous_cdf (hcont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ) :
    0 < variance id μ := (variance_nonneg _ _).trans_lt
  (variance_optLowerMap_lt isDiscretePValueSeq_twoAtomSeq.1 hcont hμ2)
private lemma variance_stepFromSeq_pos_of_ne (hF : IsDiscretePValueSeq F)
    (hz2 : MemLp (stepFromSeq F z) 2 (discretePValueMeasure F)) (hF1 : F 1 < 1) (hne : z 0 ≠ z 1) :
    0 < variance (stepFromSeq F z) (discretePValueMeasure F) := by
  have hprob := hF.isProbabilityMeasure; let m := ∫ x, stepFromSeq F z x ∂discretePValueMeasure F
  obtain ⟨k, hk, hzm⟩ : ∃ k : ℕ, F k < 1 ∧ z k ≠ m :=
    if h0 : z 0 = m then ⟨1, hF1, fun h1 ↦ hne (h0.trans h1.symm)⟩ else ⟨0, by simp [hF.zero], h0⟩
  rw [variance_eq_integral (measurable_stepFromSeq F z).aemeasurable]
  have hint : Integrable (fun x ↦ (stepFromSeq F z x - m) ^ 2) (discretePValueMeasure F) :=
    (hz2.sub (memLp_const m)).integrable_sq
  have hle := setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (s := {F (k + 1)}); rw [setIntegral_congr_fun (measurableSet_singleton _) (fun x hx ↦ show
      (stepFromSeq F z x - m) ^ 2 = (z k - m) ^ 2 by
      rw [mem_singleton_iff.mp hx, stepFromSeq_atom hF z hk]),
    setIntegral_const, smul_eq_mul, hF.measureReal_singleton hk] at hle
  exact (mul_pos (hF.diff_pos_iff k |>.mpr hk)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hzm))).trans_le hle
theorem variance_optLowerMap_pos (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) (hF1 : F 1 < 1) :
    0 < variance (optLowerMap μ F) (discretePValueMeasure F) := optLowerMap_def μ F ▸
  variance_stepFromSeq_pos_of_ne hF (optLowerMap_def μ F ▸ memLp_optLowerMap_two hF hμ2) hF1
    (optLowerCell_strictMono hF hcont hμ2 Nat.zero_lt_one hF1).ne
theorem variance_optUpperMap_pos (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) (hF1 : F 1 < 1) :
    0 < variance (optUpperMap μ F) (discretePValueMeasure F) := optUpperMap_def μ F ▸
  variance_stepFromSeq_pos_of_ne hF (optUpperMap_def μ F ▸ memLp_optUpperMap_two hF hμ2) hF1
    (optUpperCell_strictAnti hF hcont hμ2 Nat.zero_lt_one hF1).ne'
theorem variance_ratio_optMap_mem_Ico (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) :
    variance (optLowerMap μ F) (discretePValueMeasure F) / variance id μ ∈ Ico (0 : ℝ) 1 ∧
      variance (optUpperMap μ F) (discretePValueMeasure F) / variance id μ ∈ Ico (0 : ℝ) 1 :=
  have hv := variance_id_pos_of_continuous_cdf hcont hμ2
  ⟨⟨div_nonneg (variance_nonneg _ _) hv.le,
      (div_lt_one hv).mpr (variance_optLowerMap_lt hF hcont hμ2)⟩,
    ⟨div_nonneg (variance_nonneg _ _) hv.le,
      (div_lt_one hv).mpr (variance_optUpperMap_lt hF hcont hμ2)⟩⟩
theorem variance_ratio_optMap_mem_Ioo (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ))
    (hμ2 : MemLp id 2 μ) (hF1 : F 1 < 1) :
    variance (optLowerMap μ F) (discretePValueMeasure F) / variance id μ ∈ Ioo (0 : ℝ) 1 ∧
      variance (optUpperMap μ F) (discretePValueMeasure F) / variance id μ ∈ Ioo (0 : ℝ) 1 :=
  have hv := variance_id_pos_of_continuous_cdf hcont hμ2
  ⟨⟨div_pos (variance_optLowerMap_pos hF hcont hμ2 hF1) hv,
      (div_lt_one hv).mpr (variance_optLowerMap_lt hF hcont hμ2)⟩,
    ⟨div_pos (variance_optUpperMap_pos hF hcont hμ2 hF1) hv,
      (div_lt_one hv).mpr (variance_optUpperMap_lt hF hcont hμ2)⟩⟩
end WithMeasure

/-! ### Random-variable corollaries and concrete non-vacuity witness -/
section RandomVariables
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P₀ : Measure Ω}
  {P₀' : Measure Ω'} {P : Ω → ℝ} {Y : Ω' → ℝ} {μ : Measure ℝ} {F z : ℕ → ℝ}
private lemma hasLaw_stepFromSeq_comp_and_eval (hF : IsDiscretePValueSeq F)
    (hP : HasLaw P (discretePValueMeasure F) P₀) :
    HasLaw (fun ω ↦ stepFromSeq F z (P ω)) ((discretePValueMeasure F).map (stepFromSeq F z)) P₀ ∧
      ∀ {k : ℕ} {ω : Ω}, F k < 1 → P ω = F (k + 1) → stepFromSeq F z (P ω) = z k :=
  ⟨⟨(measurable_stepFromSeq F z).aemeasurable.comp_aemeasurable hP.aemeasurable,
      (AEMeasurable.map_map_of_aemeasurable (measurable_stepFromSeq F z).aemeasurable
        hP.aemeasurable).symm.trans (by rw [hP.map_eq])⟩,
    fun hk hPω ↦ by rw [hPω, stepFromSeq_atom hF z hk]⟩
theorem hasLaw_optLowerMap_comp_and_eval (hF : IsDiscretePValueSeq F)
    (hP : HasLaw P (discretePValueMeasure F) P₀) :
    HasLaw (fun ω ↦ optLowerMap μ F (P ω)) ((discretePValueMeasure F).map (optLowerMap μ F)) P₀ ∧
      ∀ {k : ℕ} {ω : Ω}, F k < 1 → P ω = F (k + 1) →
        optLowerMap μ F (P ω) = optLowerCell μ F k :=
  optLowerMap_def μ F ▸ hasLaw_stepFromSeq_comp_and_eval (z := optLowerCell μ F) hF hP
theorem hasLaw_optUpperMap_comp_and_eval (hF : IsDiscretePValueSeq F)
    (hP : HasLaw P (discretePValueMeasure F) P₀) :
    HasLaw (fun ω ↦ optUpperMap μ F (P ω)) ((discretePValueMeasure F).map (optUpperMap μ F)) P₀ ∧
      ∀ {k : ℕ} {ω : Ω}, F k < 1 → P ω = F (k + 1) →
        optUpperMap μ F (P ω) = optUpperCell μ F k :=
  optUpperMap_def μ F ▸ hasLaw_stepFromSeq_comp_and_eval (z := optUpperCell μ F) hF hP
private lemma hasLaw_map_moment_and_variance {g : ℝ → ℝ} (hg : Measurable g)
    (hP : HasLaw P (discretePValueMeasure F) P₀) (hY : HasLaw Y μ P₀')
    (hint : ∫ x, g x ∂discretePValueMeasure F = ∫ y, y ∂μ)
    (hvd : variance id μ = variance g (discretePValueMeasure F) +
      wasserstein2Dist ((discretePValueMeasure F).map g) μ ^ 2)
    (hvlt : variance g (discretePValueMeasure F) < variance id μ) :
    (∫ ω, g (P ω) ∂P₀ = ∫ ω', Y ω' ∂P₀') ∧ variance Y P₀' = variance (fun ω ↦ g (P ω)) P₀ +
      wasserstein2Dist (P₀.map (fun ω ↦ g (P ω))) (P₀'.map Y) ^ 2 ∧
      variance (fun ω ↦ g (P ω)) P₀ < variance Y P₀' := by
  have hmap : P₀.map (fun ω ↦ g (P ω)) = (discretePValueMeasure F).map g := by
    rw [← Function.comp_def, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hP.aemeasurable,
      hP.map_eq]
  have hvZ : variance (fun ω ↦ g (P ω)) P₀ = variance g (discretePValueMeasure F) := by
    rw [← hP.map_eq, variance_map hg.aemeasurable hP.aemeasurable]; rfl
  have hiZ : ∫ ω, g (P ω) ∂P₀ = ∫ ω', Y ω' ∂P₀' := by
    rw [← hP.map_eq, integral_map hP.aemeasurable hg.aestronglyMeasurable] at hint
    exact hint.trans hY.integral_eq.symm
  exact ⟨hiZ, by rw [hY.variance_eq, hvZ, hmap, hY.map_eq]; exact hvd,
    by rw [hY.variance_eq, hvZ]; exact hvlt⟩
theorem hasLaw_optLowerMap_moment_and_variance [IsProbabilityMeasure μ]
    (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ)
    (hP : HasLaw P (discretePValueMeasure F) P₀) (hY : HasLaw Y μ P₀') :
    (∫ ω, optLowerMap μ F (P ω) ∂P₀ = ∫ ω', Y ω' ∂P₀') ∧
      variance Y P₀' = variance (fun ω ↦ optLowerMap μ F (P ω)) P₀ +
        wasserstein2Dist (P₀.map (fun ω ↦ optLowerMap μ F (P ω))) (P₀'.map Y) ^ 2 ∧
      variance (fun ω ↦ optLowerMap μ F (P ω)) P₀ < variance Y P₀' :=
  hasLaw_map_moment_and_variance (measurable_optLowerMap μ F) hP hY (integral_optLowerMap hF hμ2)
    (variance_eq_variance_optLowerMap_add_wasserstein2Dist_sq hF hμ2)
    (variance_optLowerMap_lt hF hcont hμ2)
theorem hasLaw_optUpperMap_moment_and_variance [IsProbabilityMeasure μ]
    (hF : IsDiscretePValueSeq F) (hcont : Continuous (cdf μ)) (hμ2 : MemLp id 2 μ)
    (hP : HasLaw P (discretePValueMeasure F) P₀) (hY : HasLaw Y μ P₀') :
    (∫ ω, optUpperMap μ F (P ω) ∂P₀ = ∫ ω', Y ω' ∂P₀') ∧
      variance Y P₀' = variance (fun ω ↦ optUpperMap μ F (P ω)) P₀ +
        wasserstein2Dist (P₀.map (fun ω ↦ optUpperMap μ F (P ω))) (P₀'.map Y) ^ 2 ∧
      variance (fun ω ↦ optUpperMap μ F (P ω)) P₀ < variance Y P₀' :=
  hasLaw_map_moment_and_variance (measurable_optUpperMap μ F) hP hY (integral_optUpperMap hF hμ2)
    (variance_eq_variance_optUpperMap_add_wasserstein2Dist_sq hF hμ2)
    (variance_optUpperMap_lt hF hcont hμ2)
end RandomVariables

/-- Concrete non-vacuity witness for two-atom discrete `p`-values and `Uniform(0, 1)`. -/
theorem nonvacuity_twoAtom_uniformMeasure :
    let F : ℕ → ℝ := fun k ↦ if k = 0 then 0 else if k = 1 then 1 / 2 else 1
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    IsDiscretePValueSeq F ∧ F 1 < 1 ∧ Continuous (cdf μ) ∧ MemLp id 2 μ ∧
      optLowerCell μ F 0 < optLowerCell μ F 1 ∧ optUpperCell μ F 1 < optUpperCell μ F 0 ∧
      variance (optLowerMap μ F) (discretePValueMeasure F) / variance id μ ∈ Ioo (0 : ℝ) 1 ∧
      variance (optUpperMap μ F) (discretePValueMeasure F) / variance id μ ∈ Ioo (0 : ℝ) 1 := by
  intro F μ; obtain ⟨hF, hF1⟩ : IsDiscretePValueSeq F ∧ F 1 < 1 := isDiscretePValueSeq_twoAtomSeq
  have hnoAtoms : NullSingletonClass μ := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    simp [measure_mono_null Set.inter_subset_left (measure_singleton x)]⟩
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hμ2 : MemLp id 2 μ := MemLp.of_bound aestronglyMeasurable_id 1
    (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
      rw [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
  have hr := variance_ratio_optMap_mem_Ioo hF hcont hμ2 hF1
  exact ⟨hF, hF1, hcont, hμ2, optLowerCell_strictMono hF hcont hμ2 Nat.zero_lt_one hF1,
    optUpperCell_strictAnti hF hcont hμ2 Nat.zero_lt_one hF1, hr.1, hr.2⟩
end Papers.arxiv_2508_02647
