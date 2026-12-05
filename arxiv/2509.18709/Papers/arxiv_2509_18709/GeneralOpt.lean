module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xin Chen, Jiameng Lyu, Shilin Yuan, Yuan Zhou, "Learning When to Restart: Nonstationary Newsvendor
from Uncensored to Censored Demand", arXiv:2509.18709 (v1), https://arxiv.org/abs/2509.18709.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_18709.Defs
public import Papers.arxiv_2509_18709.Partition
public import PaperLib.Statistics.Nonparametric.DKW
public import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General Nonstationary Stochastic Optimization via Adaptive Restarts

Formalization of `lem:good-event`, Algorithm 3 (`alg:saageneral`), `le:uncensoredlemmaS`, and
high-probability/expected dynamic regret bounds (`thm:general-ub`) for `arXiv:2509.18709v1`.
Source discrepancies: None.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2509_18709

/-! ### 1. Good Event Concentration Bridge (`lem:good-event`) -/
section GoodEvent
private lemma sum_Icc_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) {s t : ℕ}
    (hst : s ≤ t) : ∑ k ∈ Finset.Icc s t, f k = ∑ k : Fin (t - s + 1), f (s + k.val) := by
  rw [show Finset.Icc s t = Finset.Ico s (t + 1) by ext; simp, Finset.sum_Ico_eq_sum_range,
    show t + 1 - s = t - s + 1 by omega, ← Fin.sum_univ_eq_sum_range (fun k ↦ f (s + k))]
/-- For `s ≤ t`, `empMeasureInterval D s t` coincides with `empiricalMeasureOfFintype`. -/
theorem empMeasureInterval_eq_empiricalMeasureOfFintype (D : ℕ → ℝ) {s t : ℕ} (hst : s ≤ t) :
    empMeasureInterval D s t = (TauCeti.Probability.empiricalMeasureOfFintype
      (fun k : Fin (t - s + 1) ↦ D (s + k.val)) : Measure ℝ) := by
  rw [← avgLaw_dirac, avgLaw_def, empMeasureInterval_def, Fintype.card_fin,
    sum_Icc_eq_sum_fin (fun k ↦ Measure.dirac (D k)) hst]
/-- For `s ≤ t`, `avgMeasureInterval G s t` coincides with `ProbabilityTheory.avgLaw`. -/
theorem avgMeasureInterval_eq_avgLaw (G : ℕ → Measure ℝ) {s t : ℕ} (hst : s ≤ t) :
    avgMeasureInterval G s t = avgLaw (fun k : Fin (t - s + 1) ↦ G (s + k.val)) := by
  rw [avgLaw_def, avgMeasureInterval_def, Fintype.card_fin, sum_Icc_eq_sum_fin G hst]
private lemma ksSupInterval_eq_emp_avgMeasure {Ω : Type*} {T : ℕ} {G : ℕ → Measure ℝ}
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) (D : ℕ → Ω → ℝ) (ω : Ω) {s t : ℕ}
    (hst : s ≤ t) (ht : t < T) : ksSupInterval (fun k ↦ D k ω) G s t = kolmogorovSmirnovDist
      (TauCeti.Probability.empiricalMeasureOfFintype (fun k : Fin (t - s + 1) ↦ D (s + k.val) ω)
        : Measure ℝ) (avgMeasureInterval G s t) := by
  rw [ksSupInterval_eq_kolmogorovSmirnovDist _ hst (fun k hk ↦ hG k ((Finset.mem_Icc.mp
    hk).2.trans_lt ht)), empMeasureInterval_eq_empiricalMeasureOfFintype _ hst]

/-- Measurability of `goodEvent T δ G D` for measurable `D t` and probability laws `G t`. -/
theorem measurableSet_goodEvent {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {δ : ℝ} {G : ℕ → Measure ℝ}
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t)) :
    MeasurableSet (goodEvent T δ G D) := by
  have heq : goodEvent T δ G D = ⋂ p : Fin T × Fin T, ⋂ (_ : p.1 ≤ p.2), {ω |
      kolmogorovSmirnovDist (TauCeti.Probability.empiricalMeasureOfFintype
        (fun k : Fin (p.2.val - p.1.val + 1) ↦ D (p.1.val + k.val) ω) : Measure ℝ)
        (avgMeasureInterval G p.1.val p.2.val) ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((p.2.val - p.1.val + 1 : ℕ) : ℝ))} := by
    ext ω; simp only [mem_goodEvent_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h p hp ↦ (ksSupInterval_eq_emp_avgMeasure hG D ω hp p.2.isLt).symm.trans_le
      (h _ _ hp p.2.isLt), fun h s t hst ht ↦ (ksSupInterval_eq_emp_avgMeasure hG D ω hst ht
      ).trans_le (h (⟨s, by omega⟩, ⟨t, ht⟩) hst)⟩
  exact heq ▸ MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
    (measurable_kolmogorovSmirnovDist_emp_avgLaw (X := fun k : Fin (p.2.val - p.1.val + 1) ↦
      D (p.1.val + k.val)) (fun k ↦ hD _ (by omega)) _) measurableSet_Iic

/-- High-probability concentration on `goodEvent T δ G D` (`\label{lem:good-event}`). -/
theorem goodEvent_measureReal_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {G : ℕ → Measure ℝ} {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real (goodEvent T δ G D) := by
  have hG : ∀ t < T, IsProbabilityMeasure (G t) := fun t ht ↦
    (hmap t ht) ▸ (Measure.isProbabilityMeasure_map_iff (hD t ht).aemeasurable).mpr inferInstance
  refine (measureReal_forall_ksSup_le_ge hT hδ0 hδ1 hD hindep).trans_eq (congrArg μ.real ?_)
  ext ω; simp only [Set.mem_ofPred_eq, mem_goodEvent_iff]; refine forall₄_congr fun s t hst ht ↦ ?_
  rw [show avgLaw (fun k : Fin (t - s + 1) ↦ μ.map (D (s + k.val))) = avgMeasureInterval G s t by
      rw [avgMeasureInterval_eq_avgLaw G hst]; congr 2; ext1 k; exact hmap _ (by omega),
    ksSupInterval_eq_emp_avgMeasure hG D ω hst ht]

private lemma supportEvent_compl_measure_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {G : ℕ → Measure ℝ} {D : ℕ → Ω → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hD : ∀ t < T, Measurable (D t)) (hmap : ∀ t < T, μ.map (D t) = G t)
    (hsupp : ∀ t < T, G t Sᶜ = 0) : μ {ω | ∀ t < T, D t ω ∈ S}ᶜ = 0 := by
  rw [show {ω | ∀ t < T, D t ω ∈ S}ᶜ = ⋃ t : Fin T, D t.val ⁻¹' Sᶜ by ext ω; simp [Fin.exists_iff],
    measure_iUnion_null_iff]
  intro t; rw [← Measure.map_apply (hD t.val t.isLt) hS.compl, hmap _ t.isLt, hsupp _ t.isLt]

/-- Joint high-probability concentration on `goodEvent T δ G D` and sample-support membership. -/
theorem goodEvent_inter_support_measureReal_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {G : ℕ → Measure ℝ} {D : ℕ → Ω → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hD : ∀ t < T, Measurable (D t)) (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hmap : ∀ t < T, μ.map (D t) = G t) (hsupp : ∀ t < T, G t Sᶜ = 0) :
    1 - δ ≤ μ.real (goodEvent T δ G D ∩ {ω | ∀ t < T, D t ω ∈ S}) := by
  classical
  have hsub : goodEvent T δ G D ⊆
      (goodEvent T δ G D ∩ {ω | ∀ t < T, D t ω ∈ S}) ∪ {ω | ∀ t < T, D t ω ∈ S}ᶜ :=
    fun ω hω ↦ if h : ω ∈ {ω | ∀ t < T, D t ω ∈ S} then Or.inl ⟨hω, h⟩ else Or.inr h
  exact (goodEvent_measureReal_ge hT hδ0 hδ1 hD hindep hmap).trans ((measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans_eq
      (by simp [measureReal_def, supportEvent_compl_measure_eq_zero hS hD hmap hsupp])))

end GoodEvent

/-! ### 2. General Nonstationary SAA with Adaptive Restarts (`alg:saageneral`) -/
section Algorithm

/-- Epoch start index `l_t ≤ t` maintained by Algorithm 3 (`\label{alg:saageneral}`). -/
def nsaaEpochStart (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => by
    classical
    let l := nsaaEpochStart T δ D t
    exact if l < t ∧ ∃ s ∈ Finset.Icc l t,
        detectThreshold T δ (t - l) (t - s + 1) < empKsDiff D l (t - 1) s t then t + 1 else l

/-- Nonstationarity restart trigger at period `t` (`l_t < t` ensures `[l_t, t - 1]` nonempty). -/
def nsaaDetectAt (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : Prop :=
  nsaaEpochStart T δ D t < t ∧ ∃ s ∈ Finset.Icc (nsaaEpochStart T δ D t) t,
    detectThreshold T δ (t - nsaaEpochStart T δ D t) (t - s + 1) <
      empKsDiff D (nsaaEpochStart T δ D t) (t - 1) s t

@[simp, grind =] theorem nsaaEpochStart_zero (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) :
    nsaaEpochStart T δ D 0 = 0 := rfl
@[simp, grind =] theorem nsaaDetectAt_iff (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    nsaaDetectAt T δ D t ↔ nsaaEpochStart T δ D t < t ∧ ∃ s ∈ Finset.Icc (nsaaEpochStart T δ D t) t,
      detectThreshold T δ (t - nsaaEpochStart T δ D t) (t - s + 1) <
        empKsDiff D (nsaaEpochStart T δ D t) (t - 1) s t := Iff.rfl
/-- Stepping rule when detection triggers at period `t`. -/
theorem nsaaEpochStart_succ_of_detect {T : ℕ} {δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (h : nsaaDetectAt T δ D t) : nsaaEpochStart T δ D (t + 1) = t + 1 := by
  rw [nsaaEpochStart]; split <;> first | rfl | exact absurd ((nsaaDetectAt_iff T δ D t).mp h) ‹_›
/-- Stepping rule when detection does not trigger at period `t`. -/
theorem nsaaEpochStart_succ_of_not_detect {T : ℕ} {δ : ℝ} {D : ℕ → ℝ} {t : ℕ}
    (h : ¬ nsaaDetectAt T δ D t) : nsaaEpochStart T δ D (t + 1) = nsaaEpochStart T δ D t := by
  rw [nsaaEpochStart]; split <;> first | exact absurd ((nsaaDetectAt_iff T δ D t).mpr ‹_›) h | rfl
/-- The epoch start `nsaaEpochStart T δ D t` never exceeds `t`. -/
theorem nsaaEpochStart_le (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) (t : ℕ) : nsaaEpochStart T δ D t ≤ t := by
  induction t with | zero => simp | succ t _ => by_cases h : nsaaDetectAt T δ D t <;>
    [rw [nsaaEpochStart_succ_of_detect h]; (rw [nsaaEpochStart_succ_of_not_detect h]; omega)]
/-- `nsaaEpochStart T δ D` is monotone nondecreasing in time `t`. -/
theorem monotone_nsaaEpochStart (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) :
    Monotone (nsaaEpochStart T δ D) := monotone_nat_of_le_succ fun t ↦ by
  by_cases h : nsaaDetectAt T δ D t <;> [exact (nsaaEpochStart_succ_of_detect h).symm ▸
    (nsaaEpochStart_le T δ D t).trans t.le_succ; rw [nsaaEpochStart_succ_of_not_detect h]]
/-- Idempotence of `nsaaEpochStart` at epoch boundaries. -/
theorem nsaaEpochStart_idemp (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) (t : ℕ) :
    nsaaEpochStart T δ D (nsaaEpochStart T δ D t) = nsaaEpochStart T δ D t := by
  induction t with | zero => simp | succ t _ => by_cases h : nsaaDetectAt T δ D t <;>
    [rw [nsaaEpochStart_succ_of_detect h, nsaaEpochStart_succ_of_detect h];
     rwa [nsaaEpochStart_succ_of_not_detect h]]

/-- Decision `x_t` produced by Algorithm 3 (`\label{alg:saageneral}`). -/
def nsaaDecision {E : Type*} (T : ℕ) (δ : ℝ) (O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E)
    (x₀ : E) (eps : ℕ → ℝ) (D : ℕ → ℝ) (t : ℕ) : E :=
  let l := nsaaEpochStart T δ D t; if t = l then x₀ else O D l (t - 1) (eps t)
theorem nsaaDecision_def {E : Type*} (T : ℕ) (δ : ℝ) (O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E)
    (x₀ : E) (eps : ℕ → ℝ) (D : ℕ → ℝ) (t : ℕ) : nsaaDecision T δ O x₀ eps D t =
      if t = nsaaEpochStart T δ D t then x₀ else O D (nsaaEpochStart T δ D t) (t - 1) (eps t) := rfl
/-- At the start of an epoch (`t = nsaaEpochStart T δ D t`), `nsaaDecision` returns `x₀`. -/
theorem nsaaDecision_eq_of_eq {E : Type*} (T : ℕ) (δ : ℝ) (O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E)
    (x₀ : E) (eps : ℕ → ℝ) (D : ℕ → ℝ) {t : ℕ} (ht : t = nsaaEpochStart T δ D t) :
    nsaaDecision T δ O x₀ eps D t = x₀ := by simp [nsaaDecision_def, ← ht]
/-- Strictly inside an epoch (`nsaaEpochStart T δ D t < t`), `nsaaDecision` invokes the oracle. -/
theorem nsaaDecision_eq_of_lt {E : Type*} (T : ℕ) (δ : ℝ) (O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E)
    (x₀ : E) (eps : ℕ → ℝ) (D : ℕ → ℝ) {t : ℕ} (ht : nsaaEpochStart T δ D t < t) :
    nsaaDecision T δ O x₀ eps D t = O D (nsaaEpochStart T δ D t) (t - 1) (eps t) := by
  simp [nsaaDecision_def, ht.ne']
/-- Under `IsOptOracle`, `nsaaDecision T δ O x₀ eps D t` remains feasible in `X`. -/
theorem nsaaDecision_mem {E : Type*} {X : Set E} {S : Set ℝ} {F : E → ℝ → ℝ}
    {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} (hO : IsOptOracle X S F O) {T : ℕ} {δ : ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ X) {eps D : ℕ → ℝ} (hD : ∀ k < T, D k ∈ S) {t : ℕ} (ht : t < T)
    (heps : 0 < eps t) : nsaaDecision T δ O x₀ eps D t ∈ X := by
  rcases eq_or_lt_of_le (nsaaEpochStart_le T δ D t) with heq | hlt
  · rwa [nsaaDecision_eq_of_eq T δ O x₀ eps D heq.symm]
  · exact (nsaaDecision_eq_of_lt T δ O x₀ eps D hlt) ▸ (hO D _ (t - 1) (eps t) (by omega)
      (fun k hk ↦ hD k ((Finset.mem_Icc.mp hk).2.trans_lt (by omega))) heps).1

/-- Contiguous interval partition of `[0, T)` induced by Algorithm 3 (`\label{alg:saageneral}`). -/
def nsaaEpochPartition (T : ℕ) (δ : ℝ) (D : ℕ → ℝ) : IntervalPartition T :=
  let B : Finset ℕ := insert 0 (insert T ((Finset.range T).image (nsaaEpochStart T δ D)))
  have hpos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨0, Finset.mem_insert_self 0 _⟩
  { numParts := B.card - 1
    bounds := fun i ↦ B.orderEmbOfFin rfl (i.cast (Nat.sub_add_cancel hpos))
    bounds_zero := by
      obtain ⟨j, hj⟩ : (0 : ℕ) ∈ Set.range (B.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; simp [B]
      exact Nat.eq_zero_of_le_zero (((B.orderEmbOfFin rfl).monotone (Nat.zero_le j)).trans hj.le)
    bounds_last := by
      have hBle : ∀ b ∈ B, b ≤ T := fun b hb ↦ by
        simp only [B, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hb
        rcases hb with rfl | rfl | ⟨t, ht, rfl⟩ <;> [exact Nat.zero_le T; exact le_rfl;
          exact (nsaaEpochStart_le T δ D t).trans ht.le]
      obtain ⟨j, hj⟩ : T ∈ Set.range (B.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; simp [B]
      exact le_antisymm (hBle _ (Finset.orderEmbOfFin_mem B rfl _)) (hj ▸ (B.orderEmbOfFin rfl
        ).monotone (show j ≤ (Fin.last (B.card - 1)).cast _ from Nat.le_sub_one_of_lt j.isLt))
    strictMono_bounds := fun _ _ hij ↦ (B.orderEmbOfFin rfl).strictMono (by simpa using hij) }
private lemma mem_range_nsaaEpochPartition_iff {T : ℕ} {δ : ℝ} {D : ℕ → ℝ} {x : ℕ} :
    x ∈ Set.range (nsaaEpochPartition T δ D).bounds ↔
      x = 0 ∨ x = T ∨ ∃ t < T, nsaaEpochStart T δ D t = x := by
  let B : Finset ℕ := insert 0 (insert T ((Finset.range T).image (nsaaEpochStart T δ D)))
  suffices Set.range (nsaaEpochPartition T δ D).bounds = (B : Set ℕ) by rw [this]; simp [B]
  ext y; refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Finset.orderEmbOfFin_mem B rfl _, fun hy ↦ ?_⟩
  rw [← Finset.range_orderEmbOfFin (s := B) rfl] at hy; obtain ⟨j, rfl⟩ := hy
  exact ⟨j.cast (Nat.sub_add_cancel (Finset.one_le_card.mpr
    ⟨0, Finset.mem_insert_self 0 _⟩)).symm, congrArg (B.orderEmbOfFin rfl) (by ext; rfl)⟩
private lemma notMem_range_nsaaEpochPartition_of_between {T : ℕ} {δ : ℝ} {D : ℕ → ℝ}
    (k : Fin (nsaaEpochPartition T δ D).numParts) {x : ℕ}
    (h1 : (nsaaEpochPartition T δ D).partStart k < x)
    (h2 : x < (nsaaEpochPartition T δ D).partEnd k) :
    x ∉ Set.range (nsaaEpochPartition T δ D).bounds := fun ⟨j, hj⟩ ↦ by
  have hm := (nsaaEpochPartition T δ D).strictMono_bounds.monotone
  have hlt : k.castSucc < j ∧ j < k.succ := ⟨lt_of_not_ge fun h ↦ not_le_of_gt h1 (hj ▸ hm h),
    lt_of_not_ge fun h ↦ not_le_of_gt h2 (hj ▸ hm h)⟩
  change k.val < j.val ∧ j.val < k.val + 1 at hlt; omega
private lemma nsaaEpochStart_eq_self_of_mem_range {T : ℕ} {δ : ℝ} {D : ℕ → ℝ} {b : ℕ}
    (hb : b ∈ Set.range (nsaaEpochPartition T δ D).bounds) (hbT : b < T) :
    nsaaEpochStart T δ D b = b := by
  rcases mem_range_nsaaEpochPartition_iff.mp hb with rfl | rfl | ⟨u, _, rfl⟩ <;>
    first | simp | exact absurd hbT (lt_irrefl _) | exact nsaaEpochStart_idemp T δ D u
/-- Throughout epoch `k`, `nsaaEpochStart` equals `partStart k`. -/
theorem nsaaEpochStart_eq_partStart {T : ℕ} {δ : ℝ} {D : ℕ → ℝ}
    (k : Fin (nsaaEpochPartition T δ D).numParts) {t : ℕ}
    (ht1 : (nsaaEpochPartition T δ D).partStart k ≤ t)
    (ht2 : t < (nsaaEpochPartition T δ D).partEnd k) :
    nsaaEpochStart T δ D t = (nsaaEpochPartition T δ D).partStart k := by
  have hpart : nsaaEpochStart T δ D ((nsaaEpochPartition T δ D).partStart k) =
      (nsaaEpochPartition T δ D).partStart k := nsaaEpochStart_eq_self_of_mem_range
    (T := T) (δ := δ) (D := D) ⟨k.castSucc, rfl⟩ ((nsaaEpochPartition T δ D).partStart_lt k)
  exact (eq_or_lt_of_le (hpart ▸ monotone_nsaaEpochStart T δ D ht1)).elim Eq.symm fun hlt ↦
    False.elim (notMem_range_nsaaEpochPartition_of_between k hlt
      ((nsaaEpochStart_le T δ D t).trans_lt ht2) (mem_range_nsaaEpochPartition_iff.mpr
        (Or.inr (Or.inr ⟨t, ht2.trans_le ((nsaaEpochPartition T δ D).partEnd_le k), rfl⟩))))
/-- At every strictly interior step `t`, `nsaaDetectAt` does not fire. -/
theorem not_nsaaDetectAt_of_interior {T : ℕ} {δ : ℝ} {D : ℕ → ℝ}
    (k : Fin (nsaaEpochPartition T δ D).numParts) {t : ℕ}
    (ht1 : (nsaaEpochPartition T δ D).partStart k ≤ t)
    (ht2 : t + 1 < (nsaaEpochPartition T δ D).partEnd k) : ¬ nsaaDetectAt T δ D t := fun hdet ↦
  notMem_range_nsaaEpochPartition_of_between k (by omega) ht2 (mem_range_nsaaEpochPartition_iff.mpr
    (Or.inr (Or.inr ⟨t + 1, ht2.trans_le ((nsaaEpochPartition T δ D).partEnd_le k),
      nsaaEpochStart_succ_of_detect hdet⟩)))
/-- Every non-final epoch `k` triggers detection at `P.partEnd k - 1`. -/
theorem nsaaDetectAt_pred_partEnd {T : ℕ} {δ : ℝ} {D : ℕ → ℝ}
    (k : Fin (nsaaEpochPartition T δ D).numParts)
    (hk : k.val + 1 < (nsaaEpochPartition T δ D).numParts) :
    nsaaDetectAt T δ D ((nsaaEpochPartition T δ D).partEnd k - 1) := by
  have hr_pos := (Nat.zero_le _).trans_lt ((nsaaEpochPartition T δ D).partStart_lt_partEnd k)
  have hr_lt : (nsaaEpochPartition T δ D).partEnd k < T := by
    simpa [IntervalPartition.partEnd_def, (nsaaEpochPartition T δ D).bounds_last] using
      (nsaaEpochPartition T δ D).strictMono_bounds
        (show k.succ < Fin.last (nsaaEpochPartition T δ D).numParts from hk)
  have hr_eq : nsaaEpochStart T δ D ((nsaaEpochPartition T δ D).partEnd k) =
      (nsaaEpochPartition T δ D).partEnd k :=
    nsaaEpochStart_eq_self_of_mem_range ⟨k.succ, rfl⟩ hr_lt
  by_contra hnot; have hsucc := nsaaEpochStart_succ_of_not_detect hnot
  rw [Nat.sub_add_cancel hr_pos, hr_eq] at hsucc
  have hle := nsaaEpochStart_le T δ D ((nsaaEpochPartition T δ D).partEnd k - 1); omega

/-- Measurability of `ω ↦ empKsDiff (fun k ↦ D k ω) s₁ t₁ s₂ t₂`. -/
theorem measurable_empKsDiff {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} {D : ℕ → Ω → ℝ}
    (hD : ∀ t < T, Measurable (D t)) {s₁ t₁ s₂ t₂ : ℕ}
    (h₁ : s₁ ≤ t₁) (ht₁ : t₁ < T) (h₂ : s₂ ≤ t₂) (ht₂ : t₂ < T) :
    Measurable (fun ω ↦ empKsDiff (fun k ↦ D k ω) s₁ t₁ s₂ t₂) := by
  have hcdf : ∀ {s t : ℕ} (ht : t < T) (q : ℚ),
      Measurable (fun ω ↦ empCdfInterval (fun k ↦ D k ω) s t (q : ℝ)) := fun {s t} ht q ↦
    (Finset.measurable_sum (Finset.Icc s t) fun k hk ↦ Measurable.ite
      (hD k ((Finset.mem_Icc.mp hk).2.trans_lt ht) measurableSet_Iic)
      measurable_const measurable_const).const_mul _
  exact (show (fun ω ↦ empKsDiff (fun k ↦ D k ω) s₁ t₁ s₂ t₂) = fun ω ↦ ⨆ q : ℚ,
      |empCdfInterval (fun k ↦ D k ω) s₁ t₁ q - empCdfInterval (fun k ↦ D k ω) s₂ t₂ q| by
    ext ω; rw [empKsDiff_eq_kolmogorovSmirnovDist _ h₁ h₂, kolmogorovSmirnovDist_eq_sSup_rat,
      sSup_range]; simp_rw [cdf_empMeasureInterval _ h₁, cdf_empMeasureInterval _ h₂]) ▸
    Measurable.iSup fun q : ℚ ↦ continuous_abs.measurable.comp ((hcdf ht₁ q).sub (hcdf ht₂ q))

/-- Measurability of `ω ↦ nsaaEpochStart T δ (fun k ↦ D k ω) t` for every `t < T`. -/
theorem measurable_nsaaEpochStart {Ω : Type*} [MeasurableSpace Ω] {T : ℕ} (δ : ℝ)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k)) :
    ∀ t < T, Measurable (fun ω ↦ nsaaEpochStart T δ (fun k ↦ D k ω) t) := by
  classical
  intro t ht; induction t with | zero => simp [measurable_const] | succ t ih =>
    have ih' := ih (Nat.lt_of_succ_lt ht)
    have hdet : MeasurableSet {ω | nsaaDetectAt T δ (fun k ↦ D k ω) t} := by
      have heq : {ω | nsaaDetectAt T δ (fun k ↦ D k ω) t} =
          ⋃ l : Fin t, ({ω | nsaaEpochStart T δ (fun k ↦ D k ω) t = l.val} ∩ ⋃ s : Fin (t + 1),
            ⋃ (_ : l.val ≤ s.val), {ω | detectThreshold T δ (t - l.val) (t - s.val + 1) <
              empKsDiff (fun k ↦ D k ω) l.val (t - 1) s.val t}) := by
        ext ω; simp only [Set.mem_ofPred_eq, nsaaDetectAt_iff, Set.mem_iUnion, Set.mem_inter_iff,
          Finset.mem_Icc]
        exact ⟨fun ⟨hlt, s, hs, hks⟩ ↦ ⟨⟨_, hlt⟩, rfl, ⟨s, Nat.lt_succ_of_le hs.2⟩, hs.1, hks⟩,
          fun ⟨l, hl_eq, s, hls, hks⟩ ↦ hl_eq ▸ ⟨l.isLt, s.val, ⟨hls, by omega⟩, hks⟩⟩
      exact heq ▸ MeasurableSet.iUnion fun l ↦ (ih' (measurableSet_singleton l.val)).inter
        (MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_lt measurable_const
          (measurable_empKsDiff hD (by omega) (by omega) (by omega) (by omega)))
    have hstep : (fun ω ↦ nsaaEpochStart T δ (fun k ↦ D k ω) (t + 1)) = fun ω ↦
        if nsaaDetectAt T δ (fun k ↦ D k ω) t then t + 1
        else nsaaEpochStart T δ (fun k ↦ D k ω) t := funext fun ω ↦ by
      split_ifs with h <;> [exact nsaaEpochStart_succ_of_detect h;
        exact nsaaEpochStart_succ_of_not_detect h]
    exact hstep ▸ Measurable.ite hdet measurable_const ih'

/-- Measurability of `ω ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t` for every `t < T`. -/
theorem measurable_nsaaDecision {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {T : ℕ} (δ : ℝ) {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} (x₀ : E) {eps : ℕ → ℝ}
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k)) (heps : ∀ k < T, 0 < eps k)
    (hO : ∀ s t, s ≤ t → t < T → ∀ ε, 0 < ε → Measurable (fun ω ↦ O (fun k ↦ D k ω) s t ε))
    {t : ℕ} (ht : t < T) : Measurable (fun ω ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) := by
  let b : ℕ → Ω → E := fun l ω ↦ if t = l then x₀ else O (fun k ↦ D k ω) l (t - 1) (eps t)
  have hb : ∀ l : Fin (t + 1), Measurable (b l.val) := fun l ↦ by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp l.isLt) with heq | hlt
    · simp [b, heq, measurable_const]
    · simp only [b, hlt.ne', ↓reduceIte]; exact hO l.val (t - 1) (by omega) (by omega) _ (heps t ht)
  intro U hU
  have heq : (fun ω ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) ⁻¹' U =
      ⋃ l : Fin (t + 1), ({ω | nsaaEpochStart T δ (fun k ↦ D k ω) t = l.val} ∩ b l.val ⁻¹' U) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨⟨_, Nat.lt_succ_of_le (nsaaEpochStart_le T δ (fun k ↦ D k ω) t)⟩, rfl, h⟩,
      fun ⟨l, hgl, hl⟩ ↦ by change b (nsaaEpochStart T δ _ t) ω ∈ U; rwa [hgl]⟩
  exact heq ▸ MeasurableSet.iUnion fun l ↦ ((measurable_nsaaEpochStart δ hD t ht)
    (measurableSet_singleton l.val)).inter (hb l hU)

end Algorithm

/-! ### 3. Epoch Counting Lemma (`le:uncensoredlemmaS`) -/
section EpochCount
private lemma log_two_mul_sq_div_nonneg {T : ℕ} (hT : 1 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 0 ≤ Real.log (2 * (T : ℝ) ^ 2 / δ) :=
  (Real.log_pos ((lt_div_iff₀ hδ0).mpr
    (by have : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT; nlinarith))).le
private lemma one_le_sqrt_log_two_mul_sq_div {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : 1 ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) := by
  have hT2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Real.log_exp 1 ▸
    (Real.log_lt_log (Real.exp_pos 1) (lt_trans (b := (3 : ℝ))
      (Real.exp_one_lt_d9.trans (by norm_num)) ((lt_div_iff₀ hδ0).mpr (by nlinarith)))).le)
private lemma switchCount_ge_sum_ite {T : ℕ} (G : ℕ → Measure ℝ) [DecidableEq (Measure ℝ)] :
    (∑ t ∈ Finset.Ioc 0 (T - 1), if G t = G (t - 1) then 0 else 1) ≤ switchCount G 0 (T - 1) := by
  rw [switchCount_def]
  exact le_of_eq (Finset.sum_congr rfl fun t _ ↦ by by_cases h : G t = G (t - 1) <;> simp [h])
private lemma tvVariation_sub_le_sqrt_log {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) {G : ℕ → Measure ℝ} {Q : IntervalPartition T}
    (hQ_var : ∀ k : Fin Q.numParts, ∑ t ∈ Finset.Ioc (Q.partStart k) (Q.partEnd k - 1),
      probTvDist (G t) (G (t - 1)) ≤ 1 / Real.sqrt (Q.partLen k : ℝ))
    (k : Fin Q.numParts) {a b s : ℕ} (ha : Q.partStart k ≤ a) (has : a ≤ s) (hsb : s ≤ b)
    (hb : b < Q.partEnd k) :
    tvVariation G a b ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((b - s + 1 : ℕ) : ℝ)) := by
  have h1 : 1 / Real.sqrt ((b - s + 1 : ℕ) : ℝ) ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((b - s + 1 : ℕ) : ℝ)) := by
    rw [Real.sqrt_div (log_two_mul_sq_div_nonneg (by omega) hδ0 hδ1), one_div, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (one_le_sqrt_log_two_mul_sq_div hT hδ0 hδ1)
      (Real.sqrt_nonneg _)
  exact ((tvVariation_mono ha (by omega : b ≤ Q.partEnd k - 1)).trans (by
    simpa [tvVariation_def] using hQ_var k)).trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr
      (by positivity)) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by
        rw [Q.partLen_def]; omega : b - s + 1 ≤ Q.partLen k)))).trans h1)
private lemma no_contained_epoch_of_detect {T : ℕ} {δ : ℝ} {G : ℕ → Measure ℝ}
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) {d : ℕ → ℝ} (hgood : ∀ s t, s ≤ t → t < T →
      ksSupInterval d G s t ≤ Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    (τ : Fin (nsaaEpochPartition T δ d).numParts)
    (hτ : τ.val + 1 < (nsaaEpochPartition T δ d).numParts)
    (htv : ∀ s, (nsaaEpochPartition T δ d).partStart τ ≤ s →
      s ≤ (nsaaEpochPartition T δ d).partEnd τ - 1 → tvVariation G
        ((nsaaEpochPartition T δ d).partStart τ) ((nsaaEpochPartition T δ d).partEnd τ - 1) ≤
        Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) /
          (((nsaaEpochPartition T δ d).partEnd τ - 1 - s + 1 : ℕ) : ℝ))) : False := by
  let l := (nsaaEpochPartition T δ d).partStart τ; let r := (nsaaEpochPartition T δ d).partEnd τ
  have hst_lt := (nsaaEpochPartition T δ d).partStart_lt_partEnd τ
  have ht_T : r - 1 < T := lt_of_lt_of_le (by omega) ((nsaaEpochPartition T δ d).partEnd_le τ)
  have hdet := nsaaDetectAt_pred_partEnd τ hτ
  rw [nsaaDetectAt_iff, nsaaEpochStart_eq_partStart τ (by omega) (by omega)] at hdet
  obtain ⟨_, s, hs, hks⟩ := hdet; have hm := Finset.mem_Icc.mp hs
  have htri := empKsDiff_le_ksSup_add_ksSup_add_tvVariation (D := d) (G := G) (a := l) (b := r - 1)
    (s₁ := l) (t₁ := r - 1 - 1) (s₂ := s) (t₂ := r - 1) (fun k hk ↦ hG k ((Finset.mem_Icc.mp
      hk).2.trans_lt ht_T)) le_rfl (by omega) (by omega) hm.1 hm.2 le_rfl
  have hg₁ := hgood l (r - 1 - 1) (by omega) (by omega)
  rw [show r - 1 - 1 - l + 1 = r - 1 - l by omega] at hg₁; rw [detectThreshold_def] at hks
  linarith [hgood s (r - 1) hm.2 ht_T, htv s hm.1 hm.2,
    Real.sqrt_nonneg (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((r - 1 - l : ℕ) : ℝ))]
/-- Switch-count epoch bound (`\label{le:uncensoredlemmaS}`). -/
theorem nsaaEpochPartition_numParts_le_switch {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) {δ : ℝ}
    {G : ℕ → Measure ℝ} (hG : ∀ t < T, IsProbabilityMeasure (G t)) {D : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : ω ∈ goodEvent T δ G D) :
    (nsaaEpochPartition T δ (fun k ↦ D k ω)).numParts ≤ switchCount G 0 (T - 1) + 1 := by
  classical
  obtain ⟨Q, hQ_num, hQ_const⟩ := exists_switch_partition hT G (switchCount_ge_sum_ite G)
  refine (numParts_le_of_no_contained_epoch (nsaaEpochPartition T δ (fun k ↦ D k ω)) Q
    fun τ hτ k ⟨_, _⟩ ↦ no_contained_epoch_of_detect hG (mem_goodEvent_iff.mp hgood) τ hτ
      fun s _ _ ↦ ?_).trans hQ_num
  rw [tvVariation_def, Finset.sum_eq_zero fun u hu ↦ by
    have hu' := Finset.mem_Ioc.mp hu
    have hr_pos := (nsaaEpochPartition T δ (fun k ↦ D k ω)).partStart_lt_partEnd τ
    rw [hQ_const k u (u - 1) (by omega) (by omega) (by omega) (by omega), probTvDist_self]]
  exact Real.sqrt_nonneg _

/-- Total-variation epoch bound (`\label{le:uncensoredlemmaS}`). -/
theorem nsaaEpochPartition_numParts_le_tv {Ω : Type*} {T : ℕ} (hT : 1 ≤ T) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {G : ℕ → Measure ℝ}
    (hG : ∀ t < T, IsProbabilityMeasure (G t)) {D : ℕ → Ω → ℝ} {ω : Ω}
    (hgood : ω ∈ goodEvent T δ G D) :
    ((nsaaEpochPartition T δ (fun k ↦ D k ω)).numParts : ℝ) ≤
      2 * (tvVariation G 0 (T - 1)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1 := by
  rcases eq_or_lt_of_le hT with rfl | hT2
  · exact ((Nat.cast_le.mpr (nsaaEpochPartition 1 δ (fun k ↦ D k ω)).numParts_le).trans_eq
      Nat.cast_one).trans (le_add_of_nonneg_left (by have := tvVariation_nonneg G 0 0; positivity))
  · obtain ⟨Q, hQ_var, hQ_num⟩ := exists_variation_partition hT (v := fun t ↦
      probTvDist (G t) (G (t - 1))) (fun _ ↦ probTvDist_nonneg _ _) (tvVariation_nonneg G 0 (T - 1))
      (by simp [tvVariation_def])
    refine (Nat.cast_le.mpr (numParts_le_of_no_contained_epoch _ Q fun τ hτ k ⟨hk1, hk2⟩ ↦
      no_contained_epoch_of_detect hG (mem_goodEvent_iff.mp hgood) τ hτ fun s hs1 hs2 ↦ ?_)).trans
      hQ_num
    have hst_lt := (nsaaEpochPartition T δ (fun k ↦ D k ω)).partStart_lt_partEnd τ
    exact tvVariation_sub_le_sqrt_log hT2 hδ0 hδ1 hQ_var k hk1 hs1 hs2 (by omega)

end EpochCount

/-! ### 4. General Dynamic Regret Upper Bounds (`thm:general-ub`) -/
section RegretBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {S : Set ℝ}
  {F : E → ℝ → ℝ} {G : ℕ → Measure ℝ} {T : ℕ} {δ diamX Cf LF : ℝ}
  {O : (ℕ → ℝ) → ℕ → ℕ → ℝ → E} {x₀ : E} {xStar : ℕ → E} {eps : ℕ → ℝ}

private lemma nsaa_regret_of_ks_avg_bound {d : ℕ → ℝ} (hB : IsBoundedProblem X F G T diamX Cf)
    (hO : IsOptOracle X S F O) (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S)
    (hsupp : ∀ t < T, G t Sᶜ = 0) (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X)
    (heps : ∀ t < T, 0 < eps t) (hDsupp : ∀ t < T, d t ∈ S) {s t : ℕ} (hs2 : s ≤ t)
    (ht : t < T) (hl_lt : nsaaEpochStart T δ d t < t) (ksBd avgBd : ℝ)
    (hks : empKsDiff d (nsaaEpochStart T δ d t) (t - 1) s t ≤ ksBd)
    (havg : ∀ x ∈ X, |avgObjInterval F G s t x - ∫ d', F x d' ∂(G t)| ≤ avgBd) :
    (∫ d', F (nsaaDecision T δ O x₀ eps d t) d' ∂(G t)) - (∫ d', F (xStar t) d' ∂(G t)) ≤
      eps t + 2 * (LF * ksBd + LF * ksSupInterval d G s t + avgBd) := by
  let l := nsaaEpochStart T δ d t
  have hS₁ : ∀ k ∈ Finset.Icc l (t - 1), d k ∈ S :=
    fun k hk ↦ hDsupp k ((Finset.mem_Icc.mp hk).2.trans_lt (by omega))
  have hS₂ : ∀ k ∈ Finset.Icc s t, d k ∈ S :=
    fun k hk ↦ hDsupp k ((Finset.mem_Icc.mp hk).2.trans_lt ht)
  have herr : ∀ x ∈ X, |empObjInterval F d l (t - 1) x - ∫ d', F x d' ∂(G t)| ≤
      LF * ksBd + LF * ksSupInterval d G s t + avgBd := fun x hx ↦
    (abs_sub_le _ (empObjInterval F d s t x) _).trans ((add_le_add
      ((hL.abs_empObjInterval_sub_empObjInterval_le hS (by omega) hs2 hS₁ hS₂ hx).trans
        (mul_le_mul_of_nonneg_left hks (hasCdfLipObj_iff.mp hL).1))
      ((abs_sub_le _ (avgObjInterval F G s t x) _).trans (add_le_add
        (hL.abs_empObjInterval_sub_avgObjInterval_le hS hs2 hS₂
          (fun k hk ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 k
            ((Finset.mem_Icc.mp hk).2.trans_lt ht)).1)
          (fun k hk ↦ hsupp k ((Finset.mem_Icc.mp hk).2.trans_lt ht)) hx)
        (havg x hx)))).trans_eq (by ring))
  linarith [(nsaaDecision_eq_of_lt T δ O x₀ eps d hl_lt).symm ▸
      (hO d _ _ _ (by omega) hS₁ (heps t ht)).2 _ (hxStar t ht),
    (abs_le.mp (herr _ (nsaaDecision_mem (δ := δ) hO hx₀ hDsupp ht (heps t ht)))).1,
    (abs_le.mp (herr _ (hxStar t ht))).2]
private lemma sum_partition_sqrt_div_le (P : IntervalPartition T) (a b : Fin P.numParts → ℕ)
    (ha : ∀ k, P.partStart k ≤ a k) (hb : ∀ k, b k ≤ P.partEnd k) {L : ℝ} (hL : 0 ≤ L) :
    ∑ k : Fin P.numParts, ∑ t ∈ Finset.Ico (a k) (b k), Real.sqrt (L / ((t - a k + 1 : ℕ) : ℝ))
      ≤ 2 * Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) := by
  have hpart : ∀ k : Fin P.numParts, ∑ t ∈ Finset.Ico (a k) (b k),
      Real.sqrt (L / ((t - a k + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt L * Real.sqrt (P.partLen k : ℝ) :=
    fun k ↦ by
      have hfac : ∑ t ∈ Finset.Ico (a k) (b k), Real.sqrt (L / ((t - a k + 1 : ℕ) : ℝ)) =
          Real.sqrt L * ∑ t ∈ Finset.Ico (a k) (b k), (Real.sqrt ((t - a k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [Finset.mul_sum]; simp_rw [Real.sqrt_div hL, div_eq_mul_inv]
      exact hfac ▸ (mul_le_mul_of_nonneg_left ((sum_Ico_inv_sqrt_le (a k) (b k)).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr
          (show b k - a k ≤ P.partLen k by
            have := ha k; have := hb k; rw [P.partLen_def]; omega))) zero_le_two))
        (Real.sqrt_nonneg L)).trans_eq (by ring)
  have hcs := sum_sqrt_le_sqrt_mul_sum Finset.univ (fun k : Fin P.numParts ↦ (P.partLen k : ℝ))
    fun _ _ ↦ Nat.cast_nonneg _
  rw [Finset.card_univ, Fintype.card_fin,
    (by exact_mod_cast P.sum_partLen : ∑ k : Fin P.numParts, (P.partLen k : ℝ) = T)] at hcs
  exact ((Finset.sum_le_sum fun k _ ↦ hpart k).trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq
      (by rw [mul_assoc 2, mul_comm (Real.sqrt L), ← Real.sqrt_mul (by positivity)]))
private lemma numParts_mul_sqrt_le (P : IntervalPartition T) {L : ℝ} (hL : 0 ≤ L) :
    (P.numParts : ℝ) * Real.sqrt L ≤ Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) := by
  have h2 : (P.numParts : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr P.numParts_le
  exact (by rw [Real.sqrt_mul (sq_nonneg _) L, Real.sqrt_sq (Nat.cast_nonneg _)] :
    (P.numParts : ℝ) * Real.sqrt L = Real.sqrt (((P.numParts : ℝ) ^ 2) * L)) ▸
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by nlinarith) hL)
private lemma sum_nsaa_regret_of_avg_bound {d : ℕ → ℝ} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : IsBoundedProblem X F G T diamX Cf) (hO : IsOptOracle X S F O)
    (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    (hgood : ∀ s t, s ≤ t → t < T → ksSupInterval d G s t ≤
      Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((t - s + 1 : ℕ) : ℝ)))
    (hDsupp : ∀ t < T, d t ∈ S) (Q : IntervalPartition T) {cAvg : ℝ} (hc_nn : 0 ≤ cAvg)
    (hAvg : 2 ≤ T → ∀ (k : Fin Q.numParts) {a b : ℕ}, Q.partStart k ≤ a → a ≤ b →
      b < Q.partEnd k → ∀ x ∈ X, |avgObjInterval F G a b x - ∫ d', F x d' ∂(G b)| ≤
        cAvg * LF * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ) / ((b - a + 1 : ℕ) : ℝ))) :
    dynamicRegret (fun t x ↦ ∫ d', F x d' ∂(G t)) (nsaaDecision T δ O x₀ eps d) xStar T ≤
      2 * Cf * ((nsaaEpochPartition T δ d).numParts : ℝ) + ∑ t ∈ Finset.range T, eps t +
        12 * LF * Real.sqrt (((nsaaEpochPartition T δ d).numParts : ℝ) * (T : ℝ) *
          Real.log (2 * (T : ℝ) ^ 2 / δ)) + 2 * (6 + 2 * cAvg) * LF * Real.sqrt
          (((refinePartitions (nsaaEpochPartition T δ d) Q).numParts : ℝ) * (T : ℝ) *
            Real.log (2 * (T : ℝ) ^ 2 / δ)) := by
  let P := nsaaEpochPartition T δ d; let R := refinePartitions P Q
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ)
  have hL_nn := log_two_mul_sq_div_nonneg hT hδ0 hδ1; have hLF := (hasCdfLipObj_iff.mp hL).1
  let dreg : ℕ → ℝ := fun t ↦
    (∫ d', F (nsaaDecision T δ O x₀ eps d t) d' ∂(G t)) - (∫ d', F (xStar t) d' ∂(G t)) - eps t
  let tail : ℕ → ℝ := fun t ↦
    if ht : t < T then Real.sqrt (L / ((t - R.partStart (R.partIndex ht) + 1 : ℕ) : ℝ)) else 0
  have hint_step : ∀ τ : Fin P.numParts, ∀ t ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ - 1),
      ∀ ht_T : t < T, dreg t ≤ 4 * LF * Real.sqrt (L / ((t - (P.partStart τ + 1) + 1 : ℕ) : ℝ))
        + (6 + 2 * cAvg) * LF * tail t := fun τ t ht ht_T ↦ by
    let m := R.partIndex ht_T; have hm := Finset.mem_Ico.mp ht; have hidx := R.partIndex_spec ht_T
    obtain ⟨τ', hτ1, hτ2⟩ := refinePartitions_sub_left P Q m
    obtain ⟨k, hk1, hk2⟩ := refinePartitions_sub_right P Q m
    have hτ_eq := P.part_unique_of_mem ⟨hτ1.trans hidx.1, lt_of_lt_of_le hidx.2 hτ2⟩
      ⟨Nat.le_of_lt hm.1, lt_of_lt_of_le hm.2 (Nat.sub_le _ 1)⟩
    rw [hτ_eq] at hτ1 hτ2
    have hl_eq := nsaaEpochStart_eq_partStart τ (Nat.le_of_lt hm.1)
      (lt_of_lt_of_le hm.2 (Nat.sub_le _ 1))
    have hks_le : empKsDiff d (nsaaEpochStart T δ d t) (t - 1) (R.partStart m) t ≤
        detectThreshold T δ (t - P.partStart τ) (t - R.partStart m + 1) := by
      rw [hl_eq]; by_contra! hgt; exact not_nsaaDetectAt_of_interior τ (Nat.le_of_lt hm.1)
        (Nat.add_lt_of_lt_sub hm.2) ((nsaaDetectAt_iff _ _ _ _).mpr ⟨hl_eq ▸ hm.1, _,
          Finset.mem_Icc.mpr ⟨hl_eq ▸ hτ1, hidx.1⟩, hl_eq ▸ hgt⟩)
    have hbase := nsaa_regret_of_ks_avg_bound hB hO hL hS hsupp hx₀ hxStar heps hDsupp hidx.1 ht_T
      (hl_eq ▸ hm.1) _ _ hks_le fun x hx ↦ hAvg (by have := P.partEnd_le τ; omega) k hk1 hidx.1
      (lt_of_lt_of_le hidx.2 hk2) x hx
    rw [detectThreshold_def] at hbase; simp only [dreg, tail, ht_T, ↓reduceDIte,
      show t - (P.partStart τ + 1) + 1 = t - P.partStart τ by omega]
    linarith [mul_le_mul_of_nonneg_left (hgood _ t hidx.1 ht_T) hLF]
  have hepoch : ∀ τ : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart τ) (P.partEnd τ), dreg t ≤
      2 * Cf + 4 * LF * Real.sqrt L + 4 * LF * ∑ t ∈ Finset.Ico (P.partStart τ + 1)
        (P.partEnd τ - 1), Real.sqrt (L / ((t - (P.partStart τ + 1) + 1 : ℕ) : ℝ)) +
        (6 + 2 * cAvg) * LF * ∑ t ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ - 1),
          tail t := fun τ ↦ by
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (P.partStart_lt_partEnd τ) dreg
    have hreg_l : dreg (P.partStart τ) ≤ 2 * Cf := by
      have hb := ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 _ (P.partStart_lt τ)).2
      dsimp only [dreg]; linarith [(abs_le.mp (hb _ (nsaaDecision_mem (δ := δ) hO hx₀ hDsupp
        (P.partStart_lt τ) (heps _ (P.partStart_lt τ)))).2).2,
        (abs_le.mp (hb _ (hxStar _ (P.partStart_lt τ))).2).1, heps _ (P.partStart_lt τ)]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (P.partStart_lt_partEnd τ)) with hr_eq | hr_lt
    · simp only [hbot, Finset.Ico_eq_empty_of_le hr_eq.symm.le, Finset.Ico_eq_empty_of_le
        (by omega : P.partEnd τ - 1 ≤ P.partStart τ + 1), Finset.sum_empty, add_zero, mul_zero]
      linarith [(by positivity : 0 ≤ 4 * LF * Real.sqrt L)]
    · have htop := Finset.sum_Ico_succ_top (by omega : P.partStart τ + 1 ≤ P.partEnd τ - 1) dreg
      rw [Nat.sub_add_cancel (by omega : 1 ≤ P.partEnd τ)] at htop
      let r1 := P.partEnd τ - 1
      have hr1_T : r1 < T := (Nat.sub_lt (by omega) Nat.one_pos).trans_le (P.partEnd_le τ)
      have hl_r1 : nsaaEpochStart T δ d r1 = P.partStart τ := nsaaEpochStart_eq_partStart τ
        (Nat.le_sub_one_of_lt (P.partStart_lt_partEnd τ)) (Nat.sub_lt (by omega) Nat.one_pos)
      have hreg_r1 : dreg r1 ≤ 4 * LF * Real.sqrt L := by
        have := nsaa_regret_of_ks_avg_bound hB hO hL hS hsupp hx₀ hxStar heps hDsupp le_rfl hr1_T
          (hl_r1 ▸ (by omega : P.partStart τ < r1)) (Real.sqrt L) 0
          ((by rw [hl_r1, empKsDiff_eq_kolmogorovSmirnovDist d (by omega) le_rfl]
               exact kolmogorovSmirnovDist_le_one _ _ : empKsDiff d _ _ _ _ ≤ 1).trans
            (one_le_sqrt_log_two_mul_sq_div (by have := P.partEnd_le τ; omega : 2 ≤ T) hδ0 hδ1))
          fun _ _ ↦ by simp [avgObjInterval_self]
        dsimp only [dreg]
        linarith [mul_le_mul_of_nonneg_left (by simpa using hgood _ _ le_rfl hr1_T) hLF]
      have hint_sum := Finset.sum_le_sum fun t ht ↦ hint_step τ t ht
        ((Finset.mem_Ico.mp ht).2.trans_le (by omega))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hint_sum
      dsimp only [r1] at hreg_r1; linarith [hbot, htop, hreg_l, hreg_r1, hint_sum]
  have hsum_epoch := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) ↦ hepoch τ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_epoch
  have hP_bd := sum_partition_sqrt_div_le P (fun τ ↦ P.partStart τ + 1)
    (fun τ ↦ P.partEnd τ - 1) (fun _ ↦ Nat.le_succ _) (fun _ ↦ Nat.sub_le _ 1) hL_nn
  have hR_bd : ∑ τ : Fin P.numParts, ∑ t ∈ Finset.Ico (P.partStart τ + 1) (P.partEnd τ - 1),
      tail t ≤ 2 * Real.sqrt ((R.numParts : ℝ) * (T : ℝ) * L) := by
    refine ((P.sum_range_eq_sum_Ico tail).symm ▸ Finset.sum_le_sum fun τ _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.le_succ _)
        (Nat.sub_le _ 1)) fun t _ _ ↦ by dsimp [tail]; split_ifs <;> positivity).trans ?_
    rw [show ∑ t ∈ Finset.range T, tail t = ∑ m : Fin R.numParts, ∑ t ∈ Finset.Ico
        (R.partStart m) (R.partEnd m), Real.sqrt (L / ((t - R.partStart m + 1 : ℕ) : ℝ)) from by
      rw [R.sum_range_eq_sum_Ico]; refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl
        fun t ht ↦ ?_; have hm := Finset.mem_Ico.mp ht; have htT := hm.2.trans_le (R.partEnd_le m)
      simp [tail, htT, (R.partIndex_eq_iff htT m).mpr hm]]
    exact sum_partition_sqrt_div_le R R.partStart R.partEnd (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hL_nn
  rw [show dynamicRegret (fun t x ↦ ∫ d', F x d' ∂(G t)) (nsaaDecision T δ O x₀ eps d) xStar T =
      (∑ t ∈ Finset.range T, dreg t) + ∑ t ∈ Finset.range T, eps t by
    rw [dynamicRegret_def, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by dsimp [dreg]; ring, P.sum_range_eq_sum_Ico dreg]
  linarith [mul_le_mul_of_nonneg_left (numParts_mul_sqrt_le P hL_nn) (by positivity : 0 ≤ 4 * LF),
    mul_le_mul_of_nonneg_left hP_bd (by positivity : 0 ≤ 4 * LF),
    mul_le_mul_of_nonneg_left hR_bd (by positivity : 0 ≤ (6 + 2 * cAvg) * LF)]

/-- Pathwise switch-count regret bound on `goodEvent T δ G D` (`\label{thm:general-ub}` (1)). -/
theorem thm_general_ub_switch_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : IsBoundedProblem X F G T diamX Cf) (hO : IsOptOracle X S F O)
    (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D) (hDsupp : ∀ t < T, D t ω ∈ S) :
    dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
      40 * LF * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * (T : ℝ) ^ 2 / δ)) +
        ∑ t ∈ Finset.range T, eps t + 2 * Cf * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) := by
  classical
  let d : ℕ → ℝ := fun k ↦ D k ω; let P := nsaaEpochPartition T δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ); have hL_nn := log_two_mul_sq_div_nonneg hT hδ0 hδ1
  have hG := fun k hk ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 k hk).1
  have hLF := (hasCdfLipObj_iff.mp hL).1; have hCf := (isBoundedProblem_iff.mp hB).2.2.2.2.2.1
  obtain ⟨Q, hQ_num, hQ_const⟩ := exists_switch_partition hT G (switchCount_ge_sum_ite G)
  have hdec := sum_nsaa_regret_of_avg_bound hT hδ0 hδ1 hB hO hL hS hsupp hx₀ hxStar heps
    (mem_goodEvent_iff.mp hgood) hDsupp Q le_rfl fun _ k {a b} ha hab hb x _ ↦ by
      rw [avgObjInterval_def, Finset.sum_congr rfl fun u hu ↦ by rw [hQ_const k u b
          (ha.trans (Finset.mem_Icc.mp hu).1) ((Finset.mem_Icc.mp hu).2.trans_lt hb)
          (ha.trans hab) hb], Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show b + 1 - a = b - a + 1 by omega, ← mul_assoc, inv_mul_cancel₀
          (by positivity : ((b - a + 1 : ℕ) : ℝ) ≠ 0), one_mul, sub_self, abs_zero]; positivity
  rw [show (2 : ℝ) * (6 + 2 * 0) = 12 by norm_num] at hdec
  let M : ℝ := ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ)
  have hP_le_S : P.numParts ≤ switchCount G 0 (T - 1) + 1 :=
    nsaaEpochPartition_numParts_le_switch hT hG hgood
  have hP_real : (P.numParts : ℝ) ≤ M := Nat.cast_le.mpr hP_le_S
  have hP_sqrt : Real.sqrt ((P.numParts : ℝ) * (T : ℝ) * L) ≤ Real.sqrt (M * (T : ℝ) * L) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hP_real (Nat.cast_nonneg T)) hL_nn)
  have hR_sqrt : Real.sqrt (((refinePartitions P Q).numParts : ℝ) * (T : ℝ) * L) ≤
      2 * Real.sqrt (M * (T : ℝ) * L) := by
    rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
    have hR_le : ((refinePartitions P Q).numParts : ℝ) ≤ 4 * M := by
      dsimp [M]; exact_mod_cast (numParts_refinePartitions_le P Q).trans (by omega)
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hR_le (Nat.cast_nonneg T)) hL_nn).trans_eq (by ring))
  have hrem : 0 ≤ LF * Real.sqrt (M * (T : ℝ) * L) := by positivity
  dsimp only [d, P, L, M] at hdec hP_real hP_sqrt hR_sqrt hrem; nlinarith

/-- Pathwise total-variation regret bound on `goodEvent T δ G D` (`\label{thm:general-ub}` (2)). -/
theorem thm_general_ub_tv_of_goodEvent {Ω : Type*} (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hB : IsBoundedProblem X F G T diamX Cf) (hO : IsOptOracle X S F O)
    (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    {D : ℕ → Ω → ℝ} {ω : Ω} (hgood : ω ∈ goodEvent T δ G D) (hDsupp : ∀ t < T, D t ω ∈ S) :
    dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
      4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        ∑ t ∈ Finset.range T, eps t + 96 * LF * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ)) := by
  let d : ℕ → ℝ := fun k ↦ D k ω; let P := nsaaEpochPartition T δ d
  let L := Real.log (2 * (T : ℝ) ^ 2 / δ); let V := tvVariation G 0 (T - 1)
  have hG := fun k hk ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 k hk).1
  have hV_nn := tvVariation_nonneg G 0 (T - 1); have hL_nn := log_two_mul_sq_div_nonneg hT hδ0 hδ1
  have hLF := (hasCdfLipObj_iff.mp hL).1; have hCf := (isBoundedProblem_iff.mp hB).2.2.2.2.2.1
  obtain ⟨Q, hQ_var, hQ_num⟩ := exists_variation_partition hT (v := fun t ↦
    probTvDist (G t) (G (t - 1))) (fun _ ↦ probTvDist_nonneg _ _) hV_nn (by simp [tvVariation_def])
  have hdec := sum_nsaa_regret_of_avg_bound hT hδ0 hδ1 hB hO hL hS hsupp hx₀ hxStar heps
    (mem_goodEvent_iff.mp hgood) hDsupp Q zero_le_one fun hT2 k {a b} ha hab hb x hx ↦ by
      have hsub := hL.abs_avgObjInterval_sub_avgObjInterval_le (G := G)
        (fun j hj ↦ hG j ((Finset.mem_Icc.mp hj).2.trans_lt (hb.trans_le (Q.partEnd_le k))))
        (fun j hj ↦ hsupp j ((Finset.mem_Icc.mp hj).2.trans_lt (hb.trans_le (Q.partEnd_le k))))
        le_rfl hab le_rfl hab le_rfl le_rfl hx
      simpa only [avgObjInterval_self, one_mul] using hsub.trans (mul_le_mul_of_nonneg_left
        (tvVariation_sub_le_sqrt_log hT2 hδ0 hδ1 hQ_var k ha le_rfl hab hb) hLF)
  rw [show (2 : ℝ) * (6 + 2 * 1) = 16 by norm_num] at hdec
  have hP_le_V := nsaaEpochPartition_numParts_le_tv hT hδ0 hδ1 hG hgood
  have hsqrt_bd : ∀ {m : ℕ}, (m : ℝ) ≤ 4 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 3 →
      Real.sqrt ((m : ℝ) * (T : ℝ) * L) ≤
        2 * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L := fun hm ↦
    (mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm
      (Nat.cast_nonneg T))).trans (sqrt_four_mul_v_add_three_mul_T_le hV_nn hT))
      (Real.sqrt_nonneg L)).trans_eq' (Real.sqrt_mul (by positivity) L).symm
  have hVT : 0 ≤ V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  have h1 : 2 * Cf * (P.numParts : ℝ) ≤
      4 * Cf * (V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) := by nlinarith
  have h2a := hsqrt_bd (by linarith :
    (P.numParts : ℝ) ≤ 4 * V ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 3)
  have h2b := hsqrt_bd (m := (refinePartitions P Q).numParts) (by linarith
    [(by exact_mod_cast (numParts_refinePartitions_le P Q).trans (Nat.sub_le _ _) :
      ((refinePartitions P Q).numParts : ℝ) ≤ (P.numParts : ℝ) + (Q.numParts : ℝ))])
  have hrem : 0 ≤ LF * (V ^ ((1 : ℝ) / 3) + 1) * (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt L := by
    positivity
  dsimp only [d, P, L, V] at hdec h1 h2a h2b hrem; nlinarith

/-- High-probability switch-number and total-variation dynamic regret upper bounds for Algorithm 3
(`\label{thm:general-ub}`). -/
theorem thm_general_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hT : 1 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hB : IsBoundedProblem X F G T diamX Cf)
    (hO : IsOptOracle X S F O) (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S)
    (hsupp : ∀ t < T, G t Sᶜ = 0) (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X)
    (heps : ∀ t < T, 0 < eps t) {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t))
    (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ) (hmap : ∀ t < T, μ.map (D t) = G t) :
    1 - δ ≤ μ.real {ω |
      dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
          (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
        40 * LF * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) *
            Real.log (2 * (T : ℝ) ^ 2 / δ)) +
          ∑ t ∈ Finset.range T, eps t + 2 * Cf * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) ∧
      dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
          (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T ≤
        4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
          ∑ t ∈ Finset.range T, eps t + 96 * LF * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
            (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 2 / δ))} :=
  (goodEvent_inter_support_measureReal_ge hT hδ0 hδ1 hS hD hindep hmap hsupp).trans
    (measureReal_mono fun _ ⟨hgood, hDsupp⟩ ↦
      ⟨thm_general_ub_switch_of_goodEvent hT hδ0 hδ1 hB hO hL hS hsupp hx₀ hxStar heps hgood hDsupp,
       thm_general_ub_tv_of_goodEvent hT hδ0 hδ1 hB hO hL hS hsupp hx₀ hxStar heps hgood hDsupp⟩)
private lemma abs_dynamicRegret_nsaaDecision_le {d : ℕ → ℝ}
    (hB : IsBoundedProblem X F G T diamX Cf) (hO : IsOptOracle X S F O) (hx₀ : x₀ ∈ X)
    (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t) (hd : ∀ t < T, d t ∈ S) :
    |dynamicRegret (fun t x ↦ ∫ d', F x d' ∂(G t)) (nsaaDecision T δ O x₀ eps d) xStar T| ≤
      2 * Cf * (T : ℝ) := by
  rw [dynamicRegret_def]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    fun t ht ↦ ?_).trans_eq (by simp; ring : ∑ _t ∈ Finset.range T, (2 * Cf) = 2 * Cf * (T : ℝ)))
  have ht_T := Finset.mem_range.mp ht
  have hb := ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 t ht_T).2
  exact (abs_sub _ _).trans ((add_le_add (hb _ (nsaaDecision_mem (δ := δ) hO hx₀ hd ht_T
    (heps t ht_T))).2 (hb _ (hxStar t ht_T)).2).trans_eq (two_mul Cf).symm)

/-- Integrability of the cumulative dynamic regret incurred by Algorithm 3. -/
theorem integrable_dynamicRegret_nsaaDecision {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace E] (hB : IsBoundedProblem X F G T diamX Cf)
    (hO : IsOptOracle X S F O) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    {D : ℕ → Ω → ℝ} (hD : ∀ t < T, Measurable (D t)) (hmap : ∀ t < T, μ.map (D t) = G t)
    (hf_meas : ∀ t < T, Measurable (fun x : E ↦ ∫ d, F x d ∂(G t)))
    (hO_meas : ∀ s t, s ≤ t → t < T → ∀ ε, 0 < ε → Measurable (fun ω ↦ O (fun k ↦ D k ω) s t ε)) :
    Integrable (fun ω ↦ dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
      (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T) μ := by
  have hmeas : Measurable (fun ω ↦ dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
      (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T) := by
    simp_rw [dynamicRegret_def]; exact Finset.measurable_sum (Finset.range T) fun t ht ↦
      ((hf_meas t (Finset.mem_range.mp ht)).comp (measurable_nsaaDecision δ x₀ hD heps hO_meas
        (Finset.mem_range.mp ht))).sub measurable_const
  exact Integrable.of_bound hmeas.aestronglyMeasurable (2 * Cf * (T : ℝ))
    ((ae_iff.mpr (supportEvent_compl_measure_eq_zero hS hD hmap hsupp)).mono fun ω hω ↦
      (Real.norm_eq_abs _).trans_le (abs_dynamicRegret_nsaaDecision_le hB hO hx₀ hxStar heps hω))

/-- Expected dynamic regret corollary (`\label{thm:general-ub}`) at confidence level `δ = 1 / T`. -/
theorem expected_regret_general_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace E] (hT : 2 ≤ T) {c_eps : ℝ}
    (hB : IsBoundedProblem X F G T diamX Cf) (hO : IsOptOracle X S F O)
    (hL : HasCdfLipObj X S F LF) (hS : MeasurableSet S) (hsupp : ∀ t < T, G t Sᶜ = 0)
    (hx₀ : x₀ ∈ X) (hxStar : ∀ t < T, xStar t ∈ X) (heps : ∀ t < T, 0 < eps t)
    (heps_ub : ∀ t < T, eps t ≤ c_eps / Real.sqrt ((t + 1 : ℕ) : ℝ)) {D : ℕ → Ω → ℝ}
    (hD : ∀ t < T, Measurable (D t)) (hindep : iIndepFun (fun i : Fin T ↦ D i.val) μ)
    (hmap : ∀ t < T, μ.map (D t) = G t)
    (hf_meas : ∀ t < T, Measurable (fun x : E ↦ ∫ d, F x d ∂(G t)))
    (hO_meas : ∀ s t, s ≤ t → t < T → ∀ ε, 0 < ε → Measurable (fun ω ↦ O (fun k ↦ D k ω) s t ε)) :
    (∫ ω, dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T (1 / (T : ℝ)) O x₀ eps (fun k ↦ D k ω) t) xStar T ∂μ ≤
      40 * LF * Real.sqrt (((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) * (T : ℝ) *
          Real.log (2 * (T : ℝ) ^ 3)) + 2 * c_eps * Real.sqrt (T : ℝ) +
        2 * Cf * ((switchCount G 0 (T - 1) + 1 : ℕ) : ℝ) + 2 * Cf) ∧
    (∫ ω, dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
        (fun t ↦ nsaaDecision T (1 / (T : ℝ)) O x₀ eps (fun k ↦ D k ω) t) xStar T ∂μ ≤
      4 * Cf * (tvVariation G 0 (T - 1) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) + 1) +
        2 * c_eps * Real.sqrt (T : ℝ) + 96 * LF * (tvVariation G 0 (T - 1) ^ ((1 : ℝ) / 3) + 1) *
          (T : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt (Real.log (2 * (T : ℝ) ^ 3)) + 2 * Cf) := by
  let δ : ℝ := 1 / (T : ℝ); have hT1 : 1 ≤ T := by omega
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT1; have hδ0 : 0 < δ := one_div_pos.mpr hTpos
  have hδ1 : δ < 1 := (div_lt_one hTpos).mpr (by exact_mod_cast hT)
  have h2T3 : 2 * (T : ℝ) ^ 2 / δ = 2 * (T : ℝ) ^ 3 := by dsimp [δ]; field_simp [hTpos.ne']
  have hG := fun t ht ↦ ((isBoundedProblem_iff.mp hB).2.2.2.2.2.2 t ht).1
  have hCf := (isBoundedProblem_iff.mp hB).2.2.2.2.2.1; have hLF := (hasCdfLipObj_iff.mp hL).1
  have hc_nn : 0 ≤ c_eps := by have h0 := heps 0 hT1; have h1 := heps_ub 0 hT1; simp at h1; linarith
  have heps_sum : ∑ t ∈ Finset.range T, eps t ≤ 2 * c_eps * Real.sqrt (T : ℝ) :=
    ((Finset.sum_le_sum fun t ht ↦ by simpa [div_eq_mul_inv] using (heps_ub t
      (Finset.mem_range.mp ht))).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_two_sqrt T) hc_nn).trans_eq (by ring))
  let E_good : Set Ω := goodEvent T δ G D ∩ {ω | ∀ t < T, D t ω ∈ S}
  have hE_meas : MeasurableSet E_good := (measurableSet_goodEvent hG hD).inter
    ((show {ω | ∀ t < T, D t ω ∈ S} = ⋂ t : Fin T, D t.val ⁻¹' S by ext ω; simp [Fin.forall_iff])
      ▸ MeasurableSet.iInter fun t ↦ hD t.val t.isLt hS)
  have hEc_prob : μ.real E_goodᶜ ≤ δ := (probReal_compl_eq_one_sub hE_meas).trans_le
    (sub_le_comm.mp (goodEvent_inter_support_measureReal_ge hT1 hδ0 hδ1 hS hD hindep hmap hsupp))
  let reg : Ω → ℝ := fun ω ↦ dynamicRegret (fun t x ↦ ∫ d, F x d ∂(G t))
    (fun t ↦ nsaaDecision T δ O x₀ eps (fun k ↦ D k ω) t) xStar T
  have hint := integrable_dynamicRegret_nsaaDecision (δ := δ) hB hO hS hsupp hx₀ hxStar heps hD
    hmap hf_meas hO_meas
  have hbad_int : ∫ ω in E_goodᶜ, reg ω ∂μ ≤ 2 * Cf := by
    have hmono : ∫ ω in E_goodᶜ, reg ω ∂μ ≤ ∫ _ in E_goodᶜ, (2 * Cf * (T : ℝ)) ∂μ :=
      integral_mono_ae hint.integrableOn (integrable_const _).integrableOn
        ((ae_restrict_of_ae (ae_iff.mpr (supportEvent_compl_measure_eq_zero hS hD hmap
          hsupp))).mono fun ω hω ↦ (le_abs_self _).trans
            (abs_dynamicRegret_nsaaDecision_le hB hO hx₀ hxStar heps hω))
    rw [setIntegral_const, smul_eq_mul] at hmono
    linarith [mul_le_mul_of_nonneg_right hEc_prob (by positivity : 0 ≤ 2 * Cf * (T : ℝ)),
      (by dsimp [δ]; field_simp [hTpos.ne'] : δ * (2 * Cf * (T : ℝ)) = 2 * Cf)]
  have hgood_bd : ∀ {R : ℝ}, 0 ≤ R → (∀ ω ∈ E_good, reg ω ≤ R) → ∫ ω, reg ω ∂μ ≤ R + 2 * Cf :=
    fun {R} hR hbd ↦ by
      have hm := integral_mono_ae hint.integrableOn (integrable_const R).integrableOn
        (ae_restrict_of_forall_mem hE_meas hbd); rw [setIntegral_const, smul_eq_mul] at hm
      linarith [integral_add_compl hE_meas hint,
        mul_le_mul_of_nonneg_right (measureReal_le_one : μ.real E_good ≤ 1) hR]
  refine ⟨hgood_bd (by positivity) fun ω ⟨hg, hd⟩ ↦ (h2T3 ▸
      thm_general_ub_switch_of_goodEvent hT1 hδ0 hδ1 hB hO hL hS hsupp hx₀ hxStar heps hg hd).trans
      (by linarith),
    hgood_bd (by have := tvVariation_nonneg G 0 (T - 1); positivity) fun ω ⟨hg, hd⟩ ↦ (h2T3 ▸
      thm_general_ub_tv_of_goodEvent hT1 hδ0 hδ1 hB hO hL hS hsupp hx₀ hxStar heps hg hd).trans
      (by linarith)⟩
end RegretBounds
end Papers.arxiv_2509_18709
end
