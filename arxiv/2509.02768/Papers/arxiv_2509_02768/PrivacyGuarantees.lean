module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Ruizhi Zhang, "Sequential Change
   Detection With Differential Privacy", arXiv:2509.02768, https://arxiv.org/abs/2509.02768,
   DOI: https://doi.org/10.1109/tit.2025.3644744. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02768.Defs

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Papers.arxiv_2509_02768.AppendixLemmas
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sequential Differential Privacy Guarantees for DP-CUSUM (`arXiv:2509.02768`)

Pure $\epsilon$-differential privacy and relaxed $(\epsilon, \delta)$-differential privacy
guarantees for DP-CUSUM and warm-start relaxed DP-CUSUM from Liyan Xie and Ruizhi Zhang,
*Sequential Change Detection with Differential Privacy*
(`TIT_final.tex`, `arXiv:2509.02768`).

## Main declarations

- **Tail quantile level**:
  `Papers.arxiv_2509_02768.tailQuantileLevel_set_nonempty`,
  `Papers.arxiv_2509_02768.measure_two_mul_abs_gt_tailQuantileLevel_le`,
  `Papers.arxiv_2509_02768.measure_prod_tailEvent_compl_le`.
- **Sequential Laplace sensitivity and core inequality**:
  `Papers.arxiv_2509_02768.abs_cusumStat_sub_le_of_prefixNeighbors`,
  `Papers.arxiv_2509_02768.dpNoiseLaw_relaxedDpCusumStop_eq_le`.
- **Pure sequential $\epsilon$-DP**:
  `Papers.arxiv_2509_02768.relaxedDpCusumStop_isSeqPureDPFrom`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqPureDP`.
- **Approximate sequential $(\epsilon, \delta)$-DP**:
  `Papers.arxiv_2509_02768.IsSeqApproxDP`,
  `Papers.arxiv_2509_02768.IsSeqApproxDP_def`,
  `Papers.arxiv_2509_02768.isSeqApproxDP_iff`,
  `Papers.arxiv_2509_02768.IsSeqApproxDPFrom`,
  `Papers.arxiv_2509_02768.IsSeqApproxDPFrom_def`,
  `Papers.arxiv_2509_02768.isSeqApproxDPFrom_iff`,
  `Papers.arxiv_2509_02768.isSeqApproxDP_iff_isSeqApproxDPFrom_zero`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStop_isSeqApproxDPFrom`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqApproxDP`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqApproxDP_left`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqApproxDP_right`.

## Source correspondence

From `TIT_final.tex`:

- `\label{eq:Adelta}`:
  `Papers.arxiv_2509_02768.tailQuantileLevel_set_nonempty`,
  `Papers.arxiv_2509_02768.measure_two_mul_abs_gt_tailQuantileLevel_le`,
  `Papers.arxiv_2509_02768.measure_prod_tailEvent_compl_le`.
- `\label{thm:dp}` and `\label{eq:dp_def}`:
  `Papers.arxiv_2509_02768.dpNoiseLaw_relaxedDpCusumStop_eq_le`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqPureDP`.
- Warm-start relaxed-DP remark ($n > n_0$):
  `Papers.arxiv_2509_02768.relaxedDpCusumStop_isSeqPureDPFrom`,
  `Papers.arxiv_2509_02768.IsSeqApproxDPFrom`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStop_isSeqApproxDPFrom`.
- `\label{eq:dp_def_delta}` and `\label{thm4}`:
  `Papers.arxiv_2509_02768.IsSeqApproxDP`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqApproxDP`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqApproxDP_left`,
  `Papers.arxiv_2509_02768.dpCusumStop_isSeqApproxDP_right`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_02768

/-! ### Tail quantile threshold properties -/

section TailQuantileLevel

/-- For probability measures `μ₀, μ₁`, measurable `ℓ`, and `0 < δ`, the threshold set defining
`tailQuantileLevel μ₀ μ₁ ℓ δ` is nonempty. -/
lemma tailQuantileLevel_set_nonempty {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {δ : ℝ} (hδ : 0 < δ) :
    {t : ℝ | 0 ≤ t ∧ μ₀ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) ∧
      μ₁ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2)}.Nonempty := by
  let S : ℕ → Set E := fun n ↦ {x | (n : ℝ) ≤ 2 * |ℓ x|}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    measurableSet_le measurable_const (measurable_const.mul (continuous_abs.measurable.comp hℓ))
  have hS_anti : Antitone S := fun m n hmn x (hx : (n : ℝ) ≤ 2 * |ℓ x|) ↦
    le_trans (Nat.cast_le.mpr hmn) hx
  have hS_iInter : (⋂ n : ℕ, S n) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * |ℓ x|)
    exact hn.not_ge (Set.mem_iInter.mp hx n)
  have hlim₀ : Tendsto (fun n : ℕ ↦ μ₀ (S n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ₀) (fun n ↦ (hS_meas n).nullMeasurableSet)
      hS_anti ⟨0, measure_ne_top μ₀ (S 0)⟩
    rwa [hS_iInter, measure_empty] at h
  have hlim₁ : Tendsto (fun n : ℕ ↦ μ₁ (S n)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ₁) (fun n ↦ (hS_meas n).nullMeasurableSet)
      hS_anti ⟨0, measure_ne_top μ₁ (S 0)⟩
    rwa [hS_iInter, measure_empty] at h
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (half_pos hδ)
  have hev₀ : ∀ᶠ n in atTop, μ₀ (S n) ≤ ENNReal.ofReal (δ / 2) :=
    ((tendsto_order.1 hlim₀).2 (ENNReal.ofReal (δ / 2)) hpos).mono fun _ h ↦ h.le
  have hev₁ : ∀ᶠ n in atTop, μ₁ (S n) ≤ ENNReal.ofReal (δ / 2) :=
    ((tendsto_order.1 hlim₁).2 (ENNReal.ofReal (δ / 2)) hpos).mono fun _ h ↦ h.le
  obtain ⟨n, hn₀, hn₁⟩ := (hev₀.and hev₁).exists
  exact ⟨(n : ℝ), Nat.cast_nonneg n, hn₀, hn₁⟩

private lemma measure_two_mul_abs_gt_sInf_le {E : Type*} [MeasurableSpace E] (μ : Measure E)
    {ℓ : E → ℝ} {T : Set ℝ} (hne : T.Nonempty) (hbdd : BddBelow T) {b : ℝ≥0∞}
    (hT : ∀ t ∈ T, μ {x | t ≤ 2 * |ℓ x|} ≤ b) :
    μ {x | sInf T < 2 * |ℓ x|} ≤ b := by
  let Eseq : ℕ → Set E := fun n ↦ {x | sInf T + 1 / ((n : ℝ) + 1) ≤ 2 * |ℓ x|}
  have hmono : Monotone Eseq := fun m n hmn x (hx : sInf T + 1 / ((m : ℝ) + 1) ≤ 2 * |ℓ x|) ↦ by
    have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    exact le_trans (add_le_add le_rfl hinv) hx
  have hUnion : (⋃ n : ℕ, Eseq n) = {x | sInf T < 2 * |ℓ x|} := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Eseq]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
  have hle : ∀ n : ℕ, μ (Eseq n) ≤ b := fun n ↦ by
    have hlt : sInf T < sInf T + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨t, ht, hts⟩ := (csInf_lt_iff hbdd hne).mp hlt
    exact (measure_mono fun x hx ↦ hts.le.trans hx).trans (hT t ht)
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hUnion] at hlim
  exact le_of_tendsto hlim (Eventually.of_forall hle)

/-- For probability measures `μ₀, μ₁`, measurable `ℓ`, and `0 < δ`, the strict tail event
`{x | tailQuantileLevel μ₀ μ₁ ℓ δ < 2 * |ℓ x|}` has probability at most `ENNReal.ofReal (δ / 2)`
under both `μ₀` and `μ₁`. -/
theorem measure_two_mul_abs_gt_tailQuantileLevel_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {δ : ℝ} (hδ : 0 < δ) :
    μ₀ {x | tailQuantileLevel μ₀ μ₁ ℓ δ < 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) ∧
      μ₁ {x | tailQuantileLevel μ₀ μ₁ ℓ δ < 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) := by
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ μ₀ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2) ∧
    μ₁ {x | t ≤ 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2)}
  have hne : T.Nonempty := tailQuantileLevel_set_nonempty μ₀ μ₁ hℓ hδ
  have hbdd : BddBelow T := ⟨0, fun _ ht ↦ ht.1⟩
  rw [tailQuantileLevel_def]
  exact ⟨measure_two_mul_abs_gt_sInf_le μ₀ hne hbdd fun _ ht ↦ ht.2.1,
    measure_two_mul_abs_gt_sInf_le μ₁ hne hbdd fun _ ht ↦ ht.2.2⟩

/-- Union bound on the complement of the bounded-LLR event under a product of two probability
measures each having strict tail probability at most `ENNReal.ofReal (δ / 2)` (`0 ≤ δ`). -/
theorem measure_prod_tailEvent_compl_le {E : Type*} [MeasurableSpace E]
    (μ μ' : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (ℓ : E → ℝ) (A : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hμ : μ {x | A < 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2))
    (hμ' : μ' {x | A < 2 * |ℓ x|} ≤ ENNReal.ofReal (δ / 2)) :
    (μ.prod μ') {p : E × E | A < 2 * |ℓ p.1| ∨ A < 2 * |ℓ p.2|} ≤ ENNReal.ofReal δ := by
  let S : Set E := {x | A < 2 * |ℓ x|}
  have hset : {p : E × E | A < 2 * |ℓ p.1| ∨ A < 2 * |ℓ p.2|} =
      (S ×ˢ Set.univ) ∪ (Set.univ ×ˢ S) := by
    ext ⟨u, v⟩
    simp [S]
  rw [hset]
  calc
    (μ.prod μ') ((S ×ˢ Set.univ) ∪ (Set.univ ×ˢ S))
        ≤ (μ.prod μ') (S ×ˢ Set.univ) + (μ.prod μ') (Set.univ ×ˢ S) := measure_union_le _ _
    _ = μ S * μ' Set.univ + μ Set.univ * μ' S := by
        rw [Measure.prod_prod, Measure.prod_prod]
    _ = μ S + μ' S := by simp
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hμ hμ'
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (div_nonneg hδ (by norm_num)) (div_nonneg hδ (by norm_num))]
        congr 1
        ring

end TailQuantileLevel

/-! ### Localized CUSUM sensitivity and core sequential Laplace DP inequality -/

section CoreSequentialDP

private lemma cusumStat_eq_of_lt {E : Type*} (ℓ : E → ℝ) {m : ℕ} {x x' : ℕ → E}
    (h : ∀ j < m, x j = x' j) : cusumStat ℓ m x = cusumStat ℓ m x' := by
  induction m with
  | zero => simp [cusumStat_zero]
  | succ k ih =>
    rw [cusumStat_succ, cusumStat_succ,
      ih (fun j hj ↦ h j (hj.trans (Nat.lt_succ_self k))), h k (Nat.lt_succ_self k)]

/-- Localized prefix-neighbor sensitivity bound: if `x` and `x'` agree at all indices `j < n`
except `k < n` and `|ℓ (x k) - ℓ (x' k)| ≤ Δ`, then `|cusumStat ℓ j x - cusumStat ℓ j x'| ≤ Δ`
for every `j ≤ n`. -/
theorem abs_cusumStat_sub_le_of_prefixNeighbors {E : Type*} {ℓ : E → ℝ} {k n : ℕ}
    {x x' : ℕ → E} {Δ : ℝ} (hk : k < n) (hkj : ∀ j < n, j ≠ k → x j = x' j)
    (h_diff : |ℓ (x k) - ℓ (x' k)| ≤ Δ) :
    ∀ j ≤ n, |cusumStat ℓ j x - cusumStat ℓ j x'| ≤ Δ := by
  have hmax : ∀ a b : ℝ, max 0 a - max 0 b ≤ |a - b| := fun a b ↦ sub_le_iff_le_add.mpr <|
    max_le (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
      (by linarith [le_max_right 0 b, le_abs_self (a - b)])
  intro j hjn
  induction j with
  | zero => simpa [cusumStat_zero] using (abs_nonneg _).trans h_diff
  | succ m ih =>
    have hm : m < n := hjn
    rw [cusumStat_succ, cusumStat_succ]
    by_cases hmk : m = k
    · subst hmk
      rw [cusumStat_eq_of_lt ℓ fun i hi ↦ hkj i (hi.trans hk) hi.ne, add_sub_add_left_eq_sub]
      exact h_diff
    · rw [hkj m hm hmk, add_sub_add_right_eq_sub]
      refine (abs_le.mpr ⟨?_, hmax _ _⟩).trans (ih hm.le)
      linarith [hmax (cusumStat ℓ m x') (cusumStat ℓ m x),
        abs_sub_comm (cusumStat ℓ m x) (cusumStat ℓ m x')]

private lemma relaxedDpCusumStop_eq_nat_slice_iff {E : Type*} {ℓ : E → ℝ} {n₀ n : ℕ}
    (hn : 0 < n) (hn₀ : n₀ < n) (y : ℕ → E) (b : ℝ) (z : ℕ → ℝ) (w : ℝ) :
    relaxedDpCusumStop ℓ n₀ b (y, z, w) = (n : WithTop ℕ) ↔
      (∀ i : Fin (n - 1), cusumStat ℓ (i.1 + 1) y +
          (if n₀ < i.1 + 1 then z i.1 else 0) < b + w) ∧
        b + w ≤ cusumStat ℓ n y + z (n - 1) := by
  rw [relaxedDpCusumStop_eq_nat_iff hn, relaxedDpCusumStat_of_lt ℓ hn₀ y z]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    have hi_lt : i.1 + 1 < n := Nat.add_lt_of_lt_sub i.isLt
    simpa only [relaxedDpCusumStat_succ] using h (i.1 + 1) (Nat.succ_pos i.1) hi_lt
  · intro h j hj0 hjn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
    have hm : m < n - 1 := Nat.lt_sub_of_add_lt hjn
    simpa only [relaxedDpCusumStat_succ] using h ⟨m, hm⟩

private lemma dpNoiseLaw_map_split (n : ℕ) {scale : ℝ} (hs : 0 < scale) :
    (dpNoiseLaw scale).map
        (fun p : (ℕ → ℝ) × ℝ ↦ (fun i : Fin (n - 1) ↦ p.1 i.1, (p.1 (n - 1), p.2))) =
      ((Measure.infinitePi fun _ : ℕ ↦ dpNoiseMeasure scale).map
          (fun z (i : Fin (n - 1)) ↦ z i.1)).prod
        ((TauCeti.Probability.laplaceMeasure 0 scale).prod
          (TauCeti.Probability.laplaceMeasure 0 scale)) := by
  let P : ℕ → Measure ℝ := fun _ ↦ dpNoiseMeasure scale
  let e : Fin (n - 1) → ℕ := Fin.val
  let g : Unit → ℕ := fun _ ↦ n - 1
  have hg : Function.Injective g := fun _ _ _ ↦ rfl
  have heg : Disjoint (Set.range e) (Set.range g) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨_, h⟩
    have hi := i.isLt
    change n - 1 = i.1 at h
    omega
  have hsplit := TauCeti.Probability.infinitePi_map_pair_comp P hg heg
  have hpi_eval :
      (Measure.infinitePi fun _ : Unit ↦ dpNoiseMeasure scale).map (fun f : Unit → ℝ ↦ f ()) =
        dpNoiseMeasure scale :=
    Measure.infinitePi_map_eval (fun _ : Unit ↦ dpNoiseMeasure scale) ()
  let φ₁ : (ℕ → ℝ) → (Fin (n - 1) → ℝ) × (Unit → ℝ) := fun z ↦ (fun i ↦ z i.1, fun _ ↦ z (n - 1))
  let φ₂ : (Fin (n - 1) → ℝ) × (Unit → ℝ) → (Fin (n - 1) → ℝ) × ℝ := Prod.map id (fun f ↦ f ())
  have hφ₁ : Measurable φ₁ :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply (n - 1))
  have hφ₂ : Measurable φ₂ := measurable_id.prodMap (measurable_pi_apply ())
  have hleft :
      (Measure.infinitePi P).map (fun z ↦ (fun i : Fin (n - 1) ↦ z i.1, z (n - 1))) =
        ((Measure.infinitePi P).map (fun z (i : Fin (n - 1)) ↦ z i.1)).prod
          (dpNoiseMeasure scale) := by
    change (Measure.infinitePi P).map (φ₂ ∘ φ₁) = _
    rw [← Measure.map_map hφ₂ hφ₁, hsplit, ← Measure.map_prod_map _ _ measurable_id
      (measurable_pi_apply ()), Measure.map_id, hpi_eval]
  have hφ_pair : Measurable (fun z : ℕ → ℝ ↦ (fun i : Fin (n - 1) ↦ z i.1, z (n - 1))) :=
    hφ₂.comp hφ₁
  have hmap_all :
      (fun p : (ℕ → ℝ) × ℝ ↦ (fun i : Fin (n - 1) ↦ p.1 i.1, (p.1 (n - 1), p.2))) =
        (MeasurableEquiv.prodAssoc : ((Fin (n - 1) → ℝ) × ℝ) × ℝ → _) ∘
          Prod.map (fun z : ℕ → ℝ ↦ (fun i : Fin (n - 1) ↦ z i.1, z (n - 1))) id := rfl
  rw [dpNoiseLaw_def, hmap_all, ← Measure.map_map MeasurableEquiv.prodAssoc.measurable
    (hφ_pair.prodMap measurable_id), ← Measure.map_prod_map _ _ hφ_pair measurable_id,
    Measure.map_id, hleft, Measure.prodAssoc_prod]
  simp only [P, dpNoiseMeasure_of_pos hs]

private lemma exists_shift_slice_relaxedDpCusumStop {E : Type*} {ℓ : E → ℝ} {n₀ n : ℕ}
    (hn : 0 < n) {x x' : ℕ → E} (h_nbr : PrefixNeighbors n x x') {Δ : ℝ}
    (h_bound : ∀ j ≤ n, |cusumStat ℓ j x - cusumStat ℓ j x'| ≤ Δ) (b : ℝ)
    (z_pre : Fin (n - 1) → ℝ) :
    ∃ δz δw : ℝ, |δz| ≤ Δ ∧ |δw| ≤ Δ ∧
      ∀ p : ℝ × ℝ,
        ((∀ i : Fin (n - 1), cusumStat ℓ (i.1 + 1) x +
            (if n₀ < i.1 + 1 then z_pre i else 0) < b + p.2) ∧
          b + p.2 ≤ cusumStat ℓ n x + p.1) ↔
        ((∀ i : Fin (n - 1), cusumStat ℓ (i.1 + 1) x' +
            (if n₀ < i.1 + 1 then z_pre i else 0) < b + (p.2 + δw)) ∧
          b + (p.2 + δw) ≤ cusumStat ℓ n x' + (p.1 + δz)) := by
  let d : ℝ := cusumStat ℓ n x - cusumStat ℓ n x'
  have hd_abs : |d| ≤ Δ := h_bound n le_rfl
  have hΔ_nn : 0 ≤ Δ := (abs_nonneg d).trans hd_abs
  by_cases hn1 : 1 < n
  · have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty :=
      ⟨⟨0, Nat.sub_pos_of_lt hn1⟩, Finset.mem_univ _⟩
    let fx : Fin (n - 1) → ℝ := fun i ↦
      cusumStat ℓ (i.1 + 1) x + if n₀ < i.1 + 1 then z_pre i else 0
    let fx' : Fin (n - 1) → ℝ := fun i ↦
      cusumStat ℓ (i.1 + 1) x' + if n₀ < i.1 + 1 then z_pre i else 0
    let Mx : ℝ := Finset.univ.sup' hne fx
    let Mx' : ℝ := Finset.univ.sup' hne fx'
    let δw : ℝ := Mx' - Mx
    let δz : ℝ := δw + d
    have hδ_pair : |δw| ≤ Δ ∧ |δz| ≤ Δ := by
      rcases cusumStat_mono_of_prefixNeighbors ℓ h_nbr with h_le | h_ge
      · have hd_nonpos : d ≤ 0 := sub_nonpos.mpr (h_le n le_rfl)
        have hd_low : -Δ ≤ d := (abs_le.mp hd_abs).1
        have hMx_le : Mx ≤ Mx' := Finset.sup'_le hne _ fun i hi ↦
          (add_le_add (h_le (i.1 + 1) (by omega)) le_rfl).trans (Finset.le_sup' fx' hi)
        have hMx'_le : Mx' ≤ Mx + Δ := Finset.sup'_le hne _ fun i hi ↦ by
          have hi_abs := (abs_le.mp (h_bound (i.1 + 1) (by omega))).1
          have hfx_le : fx' i ≤ fx i + Δ := by dsimp only [fx, fx']; linarith
          exact hfx_le.trans (add_le_add (Finset.le_sup' fx hi) le_rfl)
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · have hd_nonneg : 0 ≤ d := sub_nonneg.mpr (h_ge n le_rfl)
        have hd_high : d ≤ Δ := (abs_le.mp hd_abs).2
        have hMx'_le : Mx' ≤ Mx := Finset.sup'_le hne _ fun i hi ↦
          (add_le_add (h_ge (i.1 + 1) (by omega)) le_rfl).trans (Finset.le_sup' fx hi)
        have hMx_le : Mx ≤ Mx' + Δ := Finset.sup'_le hne _ fun i hi ↦ by
          have hi_abs := (abs_le.mp (h_bound (i.1 + 1) (by omega))).2
          have hfx_le : fx i ≤ fx' i + Δ := by dsimp only [fx, fx']; linarith
          exact hfx_le.trans (add_le_add (Finset.le_sup' fx' hi) le_rfl)
        exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    refine ⟨δz, δw, hδ_pair.2, hδ_pair.1, fun p ↦ ?_⟩
    have h1 : (∀ i : Fin (n - 1), fx i < b + p.2) ↔ Mx < b + p.2 := by
      simpa only [Finset.mem_univ, forall_true_left] using (Finset.sup'_lt_iff hne).symm
    have h2 : (∀ i : Fin (n - 1), fx' i < b + (p.2 + δw)) ↔ Mx' < b + (p.2 + δw) := by
      simpa only [Finset.mem_univ, forall_true_left] using (Finset.sup'_lt_iff hne).symm
    change ((∀ i : Fin (n - 1), fx i < b + p.2) ∧ b + p.2 ≤ cusumStat ℓ n x + p.1) ↔
      ((∀ i : Fin (n - 1), fx' i < b + (p.2 + δw)) ∧
        b + (p.2 + δw) ≤ cusumStat ℓ n x' + (p.1 + δz))
    rw [h1, h2]
    refine and_congr ⟨fun h ↦ by dsimp [δw] at *; linarith,
        fun h ↦ by dsimp [δw] at *; linarith⟩
      ⟨fun h ↦ by dsimp [δz, d] at *; linarith, fun h ↦ by dsimp [δz, d] at *; linarith⟩
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    refine ⟨d, 0, hd_abs, by simpa using hΔ_nn, fun p ↦ ?_⟩
    refine and_congr ⟨fun _ i ↦ Fin.elim0 i, fun _ i ↦ Fin.elim0 i⟩
      ⟨fun h ↦ by dsimp [d] at *; linarith, fun h ↦ by dsimp [d] at *; linarith⟩

private lemma slice_measure_le_of_shift {scale ε Δ : ℝ} (hs : 0 < scale) (hε : 0 < ε)
    (hscale : scale = 2 * Δ / ε) {δz δw : ℝ} (hδz : |δz| ≤ Δ)
    (hδw : |δw| ≤ Δ) {S₁ S₂ : Set (ℝ × ℝ)} (hS₂ : MeasurableSet S₂)
    (hiff : ∀ p : ℝ × ℝ, p ∈ S₁ ↔ (p.1 + δz, p.2 + δw) ∈ S₂) :
    ((TauCeti.Probability.laplaceMeasure 0 scale).prod
        (TauCeti.Probability.laplaceMeasure 0 scale)) S₁ ≤
      ENNReal.ofReal (Real.exp ε) *
        ((TauCeti.Probability.laplaceMeasure 0 scale).prod
          (TauCeti.Probability.laplaceMeasure 0 scale)) S₂ := by
  let μ_sc := TauCeti.Probability.laplaceMeasure 0 scale
  have _ : IsProbabilityMeasure μ_sc := TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hs 0
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1 + δz, p.2 + δw)
  have hT_meas : Measurable T := (measurable_fst.add_const δz).prodMk (measurable_snd.add_const δw)
  have hpre : S₁ = T ⁻¹' S₂ := Set.ext hiff
  have hmap : (μ_sc.prod μ_sc).map T =
      (TauCeti.Probability.laplaceMeasure δz scale).prod
        (TauCeti.Probability.laplaceMeasure δw scale) := by
    change (μ_sc.prod μ_sc).map (Prod.map (· + δz) (· + δw)) = _
    rw [← Measure.map_prod_map μ_sc μ_sc (measurable_add_const δz) (measurable_add_const δw)]
    simp [μ_sc, TauCeti.Probability.laplaceMeasure_map_add_const]
  have hrate : ∀ {u : ℝ}, |u| ≤ Δ → |u - 0| / scale ≤ ε / 2 := fun {u} hu ↦ by
    rw [sub_zero, div_le_iff₀ hs, hscale]
    calc |u| ≤ Δ := hu
      _ = (ε / 2) * (2 * Δ / ε) := by
          have hε0 : ε ≠ 0 := hε.ne'
          field_simp
  have hz_ind : InformationTheory.IsApproxIndistinguishable (ε / 2) 0
      (TauCeti.Probability.laplaceMeasure δz scale) μ_sc :=
    (InformationTheory.isApproxIndistinguishable_laplaceMeasure hs δz 0).mono
      (hrate hδz) le_rfl
  have hw_ind : InformationTheory.IsApproxIndistinguishable (ε / 2) 0
      (TauCeti.Probability.laplaceMeasure δw scale) μ_sc :=
    (InformationTheory.isApproxIndistinguishable_laplaceMeasure hs δw 0).mono
      (hrate hδw) le_rfl
  have hprod_ind : InformationTheory.IsApproxIndistinguishable ε 0
      ((μ_sc.prod μ_sc).map T) (μ_sc.prod μ_sc) := by
    rw [hmap, show ε = ε / 2 + ε / 2 by ring]
    exact hz_ind.prod hw_ind
  rw [hpre, ← Measure.map_apply hT_meas hS₂]
  simpa [smul_apply, smul_eq_mul] using hprod_ind.le_smul S₂

/-- Core sequential Laplace differential privacy inequality: under prefix
neighbors `x, x'` up to `n > n₀` whose CUSUM statistics stay within `Δ ≥ 0` through time `n`,
the noise-law probability that `relaxedDpCusumStop ℓ n₀ b (x, ·) = n` is at most
`ENNReal.ofReal (Real.exp ε)` times that for `x'` under `dpNoiseLaw (2 * Δ / ε)` (`ε > 0`). -/
theorem dpNoiseLaw_relaxedDpCusumStop_eq_le {E : Type*} {ℓ : E → ℝ} {n₀ n : ℕ}
    (hn : n₀ < n) {x x' : ℕ → E} (h_nbr : PrefixNeighbors n x x') {Δ ε : ℝ}
    (hΔ : 0 ≤ Δ) (hε : 0 < ε)
    (h_bound : ∀ j ≤ n, |cusumStat ℓ j x - cusumStat ℓ j x'| ≤ Δ) (b : ℝ) :
    dpNoiseLaw (2 * Δ / ε) {ωₙ | relaxedDpCusumStop ℓ n₀ b (x, ωₙ) = (n : WithTop ℕ)} ≤
      ENNReal.ofReal (Real.exp ε) *
        dpNoiseLaw (2 * Δ / ε) {ωₙ | relaxedDpCusumStop ℓ n₀ b (x', ωₙ) = (n : WithTop ℕ)} := by
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le n₀) hn
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · have h_eq_stat : ∀ j ≤ n, cusumStat ℓ j x = cusumStat ℓ j x' := fun j hj ↦
      sub_eq_zero.mp (abs_nonpos_iff.mp (h_bound j hj))
    have hset : {ωₙ : (ℕ → ℝ) × ℝ | relaxedDpCusumStop ℓ n₀ b (x, ωₙ) = (n : WithTop ℕ)} =
        {ωₙ : (ℕ → ℝ) × ℝ | relaxedDpCusumStop ℓ n₀ b (x', ωₙ) = (n : WithTop ℕ)} := by
      ext ⟨z, w⟩
      simp only [Set.mem_ofPred_eq, relaxedDpCusumStop_eq_nat_slice_iff hn_pos hn]
      refine and_congr (forall_congr' fun i ↦ ?_) ?_
      · rw [h_eq_stat (i.1 + 1) (by omega)]
      · rw [h_eq_stat n le_rfl]
    rw [hset]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε.le)
    calc
      dpNoiseLaw (2 * 0 / ε)
          {ωₙ | relaxedDpCusumStop ℓ n₀ b (x', ωₙ) = (n : WithTop ℕ)}
          = 1 * dpNoiseLaw (2 * 0 / ε)
              {ωₙ | relaxedDpCusumStop ℓ n₀ b (x', ωₙ) = (n : WithTop ℕ)} := (one_mul _).symm
      _ ≤ ENNReal.ofReal (Real.exp ε) * dpNoiseLaw (2 * 0 / ε)
            {ωₙ | relaxedDpCusumStop ℓ n₀ b (x', ωₙ) = (n : WithTop ℕ)} := by gcongr
  · let scale : ℝ := 2 * Δ / ε
    have hs : 0 < scale := div_pos (mul_pos two_pos hΔ_pos) hε
    let Good : (ℕ → E) → Set ((Fin (n - 1) → ℝ) × (ℝ × ℝ)) := fun y ↦
      {q | (∀ i : Fin (n - 1), cusumStat ℓ (i.1 + 1) y +
          (if n₀ < i.1 + 1 then q.1 i else 0) < b + q.2.2) ∧
        b + q.2.2 ≤ cusumStat ℓ n y + q.2.1}
    have hGood_meas : ∀ y : ℕ → E, MeasurableSet (Good y) := fun y ↦ by
      have h1 : MeasurableSet {q : (Fin (n - 1) → ℝ) × (ℝ × ℝ) |
          ∀ i : Fin (n - 1), cusumStat ℓ (i.1 + 1) y +
            (if n₀ < i.1 + 1 then q.1 i else 0) < b + q.2.2} := by
        rw [show {q : (Fin (n - 1) → ℝ) × (ℝ × ℝ) |
            ∀ i : Fin (n - 1), cusumStat ℓ (i.1 + 1) y +
              (if n₀ < i.1 + 1 then q.1 i else 0) < b + q.2.2} =
            ⋂ i : Fin (n - 1), {q : (Fin (n - 1) → ℝ) × (ℝ × ℝ) |
              cusumStat ℓ (i.1 + 1) y + (if n₀ < i.1 + 1 then q.1 i else 0) < b + q.2.2} by
          ext; simp]
        refine MeasurableSet.iInter fun i ↦ measurableSet_lt ?_ ?_
        · refine measurable_const.add ?_
          split_ifs
          · exact (measurable_pi_apply i).comp measurable_fst
          · exact measurable_const
        · exact measurable_const.add (measurable_snd.comp measurable_snd)
      have h2 : MeasurableSet {q : (Fin (n - 1) → ℝ) × (ℝ × ℝ) |
          b + q.2.2 ≤ cusumStat ℓ n y + q.2.1} :=
        measurableSet_le (measurable_const.add (measurable_snd.comp measurable_snd))
          (measurable_const.add (measurable_fst.comp measurable_snd))
      exact h1.inter h2
    let Φ : (ℕ → ℝ) × ℝ → (Fin (n - 1) → ℝ) × (ℝ × ℝ) :=
      fun p ↦ (fun i : Fin (n - 1) ↦ p.1 i.1, (p.1 (n - 1), p.2))
    have hΦ_meas : Measurable Φ :=
      (Measurable.of_eval fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk
        (((measurable_pi_apply (n - 1)).comp measurable_fst).prodMk measurable_snd)
    have hpre : ∀ y : ℕ → E,
        {ωₙ : (ℕ → ℝ) × ℝ | relaxedDpCusumStop ℓ n₀ b (y, ωₙ) = (n : WithTop ℕ)} =
          Φ ⁻¹' Good y := fun y ↦ by
      ext ⟨z, w⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Good, Φ]
      exact relaxedDpCusumStop_eq_nat_slice_iff hn_pos hn y b z w
    have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 scale) :=
      TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hs 0
    change dpNoiseLaw scale {ωₙ | relaxedDpCusumStop ℓ n₀ b (x, ωₙ) = (n : WithTop ℕ)} ≤
      ENNReal.ofReal (Real.exp ε) *
        dpNoiseLaw scale {ωₙ | relaxedDpCusumStop ℓ n₀ b (x', ωₙ) = (n : WithTop ℕ)}
    rw [hpre x, hpre x', ← Measure.map_apply hΦ_meas (hGood_meas x),
      ← Measure.map_apply hΦ_meas (hGood_meas x'), dpNoiseLaw_map_split n hs,
      Measure.prod_apply (hGood_meas x), Measure.prod_apply (hGood_meas x'),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z_pre ↦ ?_
    obtain ⟨δz, δw, hδz, hδw, hiff⟩ :=
      exists_shift_slice_relaxedDpCusumStop hn_pos h_nbr h_bound b z_pre
    have hS₂_meas : MeasurableSet (Prod.mk z_pre ⁻¹' Good x') :=
      (hGood_meas x').preimage (measurable_const.prodMk measurable_id)
    exact slice_measure_le_of_shift hs hε rfl hδz hδw hS₂_meas hiff

end CoreSequentialDP

/-! ### Pure sequential $\epsilon$-DP guarantees -/

section PureDP

/-- Warm-start relaxed DP-CUSUM (`n > n₀`) satisfies pure sequential `ε`-differential privacy
with Laplace noise scale `2 * llrSensitivity ℓ / ε` whenever `ℓ` has bounded sensitivity and
`ε > 0`. -/
theorem relaxedDpCusumStop_isSeqPureDPFrom {E : Type*} {ℓ : E → ℝ}
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    {ε : ℝ} (hε : 0 < ε) (n₀ : ℕ) (b : ℝ) :
    IsSeqPureDPFrom (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
      (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) ε n₀ := by
  rw [IsSeqPureDPFrom_def]
  intro n hn x x' h_nbr
  exact dpNoiseLaw_relaxedDpCusumStop_eq_le hn h_nbr (llrSensitivity_nonneg ℓ) hε
    (abs_cusumStat_sub_le_llrSensitivity h_nbr hbdd) b

/-- Pure differential privacy guarantee for DP-CUSUM:
when `ℓ` has bounded sensitivity and `ε > 0`, `dpCusumStop ℓ b` with Laplace noise scale
`2 * llrSensitivity ℓ / ε` satisfies sequential `ε`-differential privacy for all `n > 0`. -/
theorem dpCusumStop_isSeqPureDP {E : Type*} {ℓ : E → ℝ}
    (hbdd : BddAbove (Set.range fun p : E × E ↦ |ℓ p.1 - ℓ p.2|))
    {ε : ℝ} (hε : 0 < ε) (b : ℝ) :
    IsSeqPureDP (dpNoiseLaw (2 * llrSensitivity ℓ / ε))
      (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ε := by
  rw [isSeqPureDP_iff_isSeqPureDPFrom_zero]
  simpa only [dpCusumStop_def] using relaxedDpCusumStop_isSeqPureDPFrom hbdd hε 0 b

end PureDP

/-! ### Approximate $(\epsilon, \delta)$-DP -/

section ApproxDP

/-- Relaxed sequential $(\epsilon, \delta)$-differential privacy:
for every $t > 0$, index $k < t$, and streams $x, x'$ agreeing on all indices $j < t$ with
$j \ne k$, the event $\{T = t\}$ under $(X_k \sim \mu, \omega_n \sim \nu)$ has probability at most
$e^\epsilon \mathbf{P}_{\mu' \otimes \nu}(T = t) + \delta$ when the $k$-th entry is drawn from
$\mu$ vs $\mu'$. -/
def IsSeqApproxDP {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ μ' : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε δ : ℝ) : Prop :=
  ∀ t : ℕ, 0 < t → ∀ k < t, ∀ x x' : ℕ → E, (∀ j < t, j ≠ k → x j = x' j) →
    (μ.prod ν) {p : E × Ωₙ | T (Function.update x k p.1) p.2 = (t : WithTop ℕ)} ≤
      ENNReal.ofReal (Real.exp ε) *
        (μ'.prod ν) {p : E × Ωₙ | T (Function.update x' k p.1) p.2 = (t : WithTop ℕ)} +
        ENNReal.ofReal δ

/-- Unfolding formula for `Papers.arxiv_2509_02768.IsSeqApproxDP`. -/
lemma IsSeqApproxDP_def {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ μ' : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε δ : ℝ) :
    IsSeqApproxDP μ μ' ν T ε δ =
      (∀ t : ℕ, 0 < t → ∀ k < t, ∀ x x' : ℕ → E, (∀ j < t, j ≠ k → x j = x' j) →
        (μ.prod ν) {p : E × Ωₙ | T (Function.update x k p.1) p.2 = (t : WithTop ℕ)} ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ'.prod ν) {p : E × Ωₙ | T (Function.update x' k p.1) p.2 = (t : WithTop ℕ)} +
            ENNReal.ofReal δ) := rfl

/-- Characterization of `Papers.arxiv_2509_02768.IsSeqApproxDP`. -/
@[grind =]
lemma isSeqApproxDP_iff {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ μ' : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε δ : ℝ) :
    IsSeqApproxDP μ μ' ν T ε δ ↔
      ∀ t : ℕ, 0 < t → ∀ k < t, ∀ x x' : ℕ → E, (∀ j < t, j ≠ k → x j = x' j) →
        (μ.prod ν) {p : E × Ωₙ | T (Function.update x k p.1) p.2 = (t : WithTop ℕ)} ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ'.prod ν) {p : E × Ωₙ | T (Function.update x' k p.1) p.2 = (t : WithTop ℕ)} +
            ENNReal.ofReal δ := Iff.rfl

/-- Warm-start relaxed sequential $(\epsilon, \delta)$-differential privacy starting after index
$n_0$: the relaxed $(\epsilon, \delta)$-DP bound holds for every $t > n_0$. -/
def IsSeqApproxDPFrom {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ μ' : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ)
    (ε δ : ℝ) (n₀ : ℕ) : Prop :=
  ∀ t : ℕ, n₀ < t → ∀ k < t, ∀ x x' : ℕ → E, (∀ j < t, j ≠ k → x j = x' j) →
    (μ.prod ν) {p : E × Ωₙ | T (Function.update x k p.1) p.2 = (t : WithTop ℕ)} ≤
      ENNReal.ofReal (Real.exp ε) *
        (μ'.prod ν) {p : E × Ωₙ | T (Function.update x' k p.1) p.2 = (t : WithTop ℕ)} +
        ENNReal.ofReal δ

/-- Unfolding formula for `Papers.arxiv_2509_02768.IsSeqApproxDPFrom`. -/
lemma IsSeqApproxDPFrom_def {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ μ' : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ)
    (ε δ : ℝ) (n₀ : ℕ) :
    IsSeqApproxDPFrom μ μ' ν T ε δ n₀ =
      (∀ t : ℕ, n₀ < t → ∀ k < t, ∀ x x' : ℕ → E, (∀ j < t, j ≠ k → x j = x' j) →
        (μ.prod ν) {p : E × Ωₙ | T (Function.update x k p.1) p.2 = (t : WithTop ℕ)} ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ'.prod ν) {p : E × Ωₙ | T (Function.update x' k p.1) p.2 = (t : WithTop ℕ)} +
            ENNReal.ofReal δ) := rfl

/-- Characterization of `Papers.arxiv_2509_02768.IsSeqApproxDPFrom`. -/
@[grind =]
lemma isSeqApproxDPFrom_iff {E Ωₙ : Type*} [MeasurableSpace E] [MeasurableSpace Ωₙ]
    (μ μ' : Measure E) (ν : Measure Ωₙ) (T : (ℕ → E) → Ωₙ → WithTop ℕ)
    (ε δ : ℝ) (n₀ : ℕ) :
    IsSeqApproxDPFrom μ μ' ν T ε δ n₀ ↔
      ∀ t : ℕ, n₀ < t → ∀ k < t, ∀ x x' : ℕ → E, (∀ j < t, j ≠ k → x j = x' j) →
        (μ.prod ν) {p : E × Ωₙ | T (Function.update x k p.1) p.2 = (t : WithTop ℕ)} ≤
          ENNReal.ofReal (Real.exp ε) *
            (μ'.prod ν) {p : E × Ωₙ | T (Function.update x' k p.1) p.2 = (t : WithTop ℕ)} +
            ENNReal.ofReal δ := Iff.rfl

/-- `IsSeqApproxDP` coincides with `IsSeqApproxDPFrom` at warm-up index `0`. -/
lemma isSeqApproxDP_iff_isSeqApproxDPFrom_zero {E Ωₙ : Type*} [MeasurableSpace E]
    [MeasurableSpace Ωₙ] (μ μ' : Measure E) (ν : Measure Ωₙ)
    (T : (ℕ → E) → Ωₙ → WithTop ℕ) (ε δ : ℝ) :
    IsSeqApproxDP μ μ' ν T ε δ ↔ IsSeqApproxDPFrom μ μ' ν T ε δ 0 := Iff.rfl

private lemma measurable_cusumStat_update {E : Type*} [MeasurableSpace E] {ℓ : E → ℝ}
    (hℓ : Measurable ℓ) (x : ℕ → E) (k j : ℕ) :
    Measurable (fun u : E ↦ cusumStat ℓ j (Function.update x k u)) := by
  classical
  induction j with
  | zero => simpa only [cusumStat_zero] using measurable_const
  | succ m ih =>
    simp only [cusumStat_succ]
    refine (measurable_const.max ih).add ?_
    by_cases hmk : m = k
    · subst hmk
      simpa only [Function.update_self] using hℓ
    · simpa only [Function.update_of_ne hmk] using measurable_const

private lemma measurableSet_relaxedDpCusumStop_update_eq {E : Type*} [MeasurableSpace E]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (n₀ : ℕ) {t : ℕ} (ht : 0 < t) (b : ℝ)
    (x : ℕ → E) (k : ℕ) :
    MeasurableSet {p : E × ((ℕ → ℝ) × ℝ) |
      relaxedDpCusumStop ℓ n₀ b (Function.update x k p.1, p.2) = (t : WithTop ℕ)} := by
  have hstat : ∀ j : ℕ, Measurable (fun p : E × ((ℕ → ℝ) × ℝ) ↦
      relaxedDpCusumStat ℓ n₀ j (Function.update x k p.1, p.2.1)) := fun j ↦ by
    cases j with
    | zero => simpa only [relaxedDpCusumStat_zero] using measurable_const
    | succ m =>
      simp only [relaxedDpCusumStat_succ]
      refine (measurable_cusumStat_update hℓ x k (m + 1)).comp measurable_fst |>.add ?_
      split_ifs
      · exact (measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)
      · exact measurable_const
  have hset : {p : E × ((ℕ → ℝ) × ℝ) |
      relaxedDpCusumStop ℓ n₀ b (Function.update x k p.1, p.2) = (t : WithTop ℕ)} =
      (⋂ (j : ℕ) (_ : 0 < j) (_ : j < t), {p : E × ((ℕ → ℝ) × ℝ) |
        relaxedDpCusumStat ℓ n₀ j (Function.update x k p.1, p.2.1) < b + p.2.2}) ∩
      {p : E × ((ℕ → ℝ) × ℝ) |
        b + p.2.2 ≤ relaxedDpCusumStat ℓ n₀ t (Function.update x k p.1, p.2.1)} := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact relaxedDpCusumStop_eq_nat_iff ht
  rw [hset]
  refine (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (hstat j) ?_).inter
    (measurableSet_le ?_ (hstat t))
  · exact measurable_const.add (measurable_snd.comp measurable_snd)
  · exact measurable_const.add (measurable_snd.comp measurable_snd)

/-- Warm-start relaxed DP-CUSUM (`t > n₀`) satisfies relaxed `(ε, δ)`-differential privacy
(`IsSeqApproxDPFrom`) with distribution-dependent Laplace scale
`2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε` for any differing-entry laws `μ, μ' ∈ {μ₀, μ₁}`. -/
theorem relaxedDpCusumStop_isSeqApproxDPFrom {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (n₀ : ℕ) (b : ℝ) {μ μ' : Measure E} (hμ : μ = μ₀ ∨ μ = μ₁) (hμ' : μ' = μ₀ ∨ μ' = μ₁) :
    IsSeqApproxDPFrom μ μ' (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
      (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) ε δ n₀ := by
  classical
  have _ : IsProbabilityMeasure μ := by rcases hμ with rfl | rfl <;> infer_instance
  have _ : IsProbabilityMeasure μ' := by rcases hμ' with rfl | rfl <;> infer_instance
  let A : ℝ := tailQuantileLevel μ₀ μ₁ ℓ δ
  let ν : Measure ((ℕ → ℝ) × ℝ) := dpNoiseLaw (2 * A / ε)
  have hA_nn : 0 ≤ A := tailQuantileLevel_nonneg μ₀ μ₁ ℓ δ
  have htail := measure_two_mul_abs_gt_tailQuantileLevel_le μ₀ μ₁ hℓ hδ
  have htail_μ : μ {u | A < 2 * |ℓ u|} ≤ ENNReal.ofReal (δ / 2) := by
    rcases hμ with rfl | rfl
    · exact htail.1
    · exact htail.2
  have htail_μ' : μ' {u | A < 2 * |ℓ u|} ≤ ENNReal.ofReal (δ / 2) := by
    rcases hμ' with rfl | rfl
    · exact htail.1
    · exact htail.2
  have hGc_bound : (μ.prod μ') {p : E × E | A < 2 * |ℓ p.1| ∨ A < 2 * |ℓ p.2|} ≤
      ENNReal.ofReal δ :=
    measure_prod_tailEvent_compl_le μ μ' ℓ A hδ.le htail_μ htail_μ'
  have hGc_meas : MeasurableSet {p : E × E | A < 2 * |ℓ p.1| ∨ A < 2 * |ℓ p.2|} := by
    rw [show {p : E × E | A < 2 * |ℓ p.1| ∨ A < 2 * |ℓ p.2|} =
        {p : E × E | A < 2 * |ℓ p.1|} ∪ {p : E × E | A < 2 * |ℓ p.2|} by ext; simp]
    exact (measurableSet_lt measurable_const
        (measurable_const.mul ((continuous_abs.measurable.comp hℓ).comp measurable_fst))).union
      (measurableSet_lt measurable_const
        (measurable_const.mul ((continuous_abs.measurable.comp hℓ).comp measurable_snd)))
  rw [isSeqApproxDPFrom_iff]
  intro t ht k hk x x' hx_eq
  have ht_pos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le n₀) ht
  let L : Set (E × ((ℕ → ℝ) × ℝ)) := {p |
    relaxedDpCusumStop ℓ n₀ b (Function.update x k p.1, p.2) = (t : WithTop ℕ)}
  let R : Set (E × ((ℕ → ℝ) × ℝ)) := {p |
    relaxedDpCusumStop ℓ n₀ b (Function.update x' k p.1, p.2) = (t : WithTop ℕ)}
  have hL_meas : MeasurableSet L := measurableSet_relaxedDpCusumStop_update_eq hℓ n₀ ht_pos b x k
  have hR_meas : MeasurableSet R := measurableSet_relaxedDpCusumStop_update_eq hℓ n₀ ht_pos b x' k
  let L_data : E → ℝ≥0∞ := fun u ↦ ν (Prod.mk u ⁻¹' L)
  let R_data : E → ℝ≥0∞ := fun v ↦ ν (Prod.mk v ⁻¹' R)
  have hL_data_meas : Measurable L_data := measurable_measure_prodMk_left hL_meas
  have hR_data_meas : Measurable R_data := measurable_measure_prodMk_left hR_meas
  have hL_eq : (μ.prod ν) L = ∫⁻ p : E × E, L_data p.1 ∂(μ.prod μ') := by
    rw [Measure.prod_apply hL_meas]
    change ∫⁻ u : E, L_data u ∂μ = _
    rw [← lintegral_map hL_data_meas measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hR_eq : (μ'.prod ν) R = ∫⁻ p : E × E, R_data p.2 ∂(μ.prod μ') := by
    rw [Measure.prod_apply hR_meas]
    change ∫⁻ v : E, R_data v ∂μ' = _
    rw [← lintegral_map hR_data_meas measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  let Gc : Set (E × E) := {p : E × E | A < 2 * |ℓ p.1| ∨ A < 2 * |ℓ p.2|}
  have hpt : ∀ p : E × E, L_data p.1 ≤
      ENNReal.ofReal (Real.exp ε) * R_data p.2 + Gc.indicator (fun _ ↦ (1 : ℝ≥0∞)) p := by
    intro p
    by_cases hp : p ∈ Gc
    · simp only [Set.indicator_of_mem hp]
      exact (prob_le_one (μ := ν)).trans le_add_self
    · simp only [Set.indicator_of_notMem hp, add_zero]
      have hp_not : ¬ (A < 2 * |ℓ p.1| ∨ A < 2 * |ℓ p.2|) := hp
      rw [not_or, not_lt, not_lt] at hp_not
      have h_diff : |ℓ (Function.update x k p.1 k) - ℓ (Function.update x' k p.2 k)| ≤ A := by
        simp only [Function.update_self]
        calc |ℓ p.1 - ℓ p.2| ≤ |ℓ p.1| + |ℓ p.2| := abs_sub (ℓ p.1) (ℓ p.2)
          _ ≤ A / 2 + A / 2 := add_le_add (by linarith) (by linarith)
          _ = A := add_halves A
      have hkj : ∀ j < t, j ≠ k → Function.update x k p.1 j = Function.update x' k p.2 j :=
        fun j hj hjk ↦ by
          rw [Function.update_of_ne hjk, Function.update_of_ne hjk]
          exact hx_eq j hj hjk
      have h_nbr : PrefixNeighbors t (Function.update x k p.1) (Function.update x' k p.2) :=
        ⟨k, hk, hkj⟩
      have h_bound := abs_cusumStat_sub_le_of_prefixNeighbors hk hkj h_diff
      exact dpNoiseLaw_relaxedDpCusumStop_eq_le ht h_nbr hA_nn hε h_bound b
  rw [hL_eq, hR_eq]
  calc
    ∫⁻ p : E × E, L_data p.1 ∂(μ.prod μ')
        ≤ ∫⁻ p : E × E,
            (ENNReal.ofReal (Real.exp ε) * R_data p.2 +
              Gc.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) ∂(μ.prod μ') := lintegral_mono hpt
    _ = ∫⁻ p : E × E, ENNReal.ofReal (Real.exp ε) * R_data p.2 ∂(μ.prod μ') +
          ∫⁻ p : E × E, Gc.indicator (fun _ ↦ (1 : ℝ≥0∞)) p ∂(μ.prod μ') :=
        lintegral_add_right _ (measurable_const.indicator hGc_meas)
    _ = ENNReal.ofReal (Real.exp ε) * ∫⁻ p : E × E, R_data p.2 ∂(μ.prod μ') +
          (μ.prod μ') Gc := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator hGc_meas,
          setLIntegral_one]
    _ ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ p : E × E, R_data p.2 ∂(μ.prod μ') +
          ENNReal.ofReal δ := add_le_add le_rfl hGc_bound

/-- Relaxed `(ε, δ)`-differential privacy guarantee for DP-CUSUM: for any `ε > 0`, `δ > 0`,
measurable `ℓ`, threshold `b`, and
differing-entry laws `μ, μ' ∈ {μ₀, μ₁}`, `dpCusumStop ℓ b` with noise scale
`2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε` satisfies `IsSeqApproxDP μ μ' ... ε δ`. -/
theorem dpCusumStop_isSeqApproxDP {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (b : ℝ) {μ μ' : Measure E} (hμ : μ = μ₀ ∨ μ = μ₁) (hμ' : μ' = μ₀ ∨ μ' = μ₁) :
    IsSeqApproxDP μ μ' (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
      (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ε δ := by
  rw [isSeqApproxDP_iff_isSeqApproxDPFrom_zero]
  simpa only [dpCusumStop_def] using
    relaxedDpCusumStop_isSeqApproxDPFrom μ₀ μ₁ hℓ hε hδ 0 b hμ hμ'

/-- Pre-change specialization of the relaxed `(ε, δ)`-DP guarantee for DP-CUSUM (`μ = μ' = μ₀`). -/
theorem dpCusumStop_isSeqApproxDP_left {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (b : ℝ) :
    IsSeqApproxDP μ₀ μ₀ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
      (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ε δ :=
  dpCusumStop_isSeqApproxDP μ₀ μ₁ hℓ hε hδ b (Or.inl rfl) (Or.inl rfl)

/-- Post-change specialization of the relaxed `(ε, δ)`-DP guarantee for DP-CUSUM
(`μ = μ' = μ₁`). -/
theorem dpCusumStop_isSeqApproxDP_right {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (b : ℝ) :
    IsSeqApproxDP μ₁ μ₁ (dpNoiseLaw (2 * tailQuantileLevel μ₀ μ₁ ℓ δ / ε))
      (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ε δ :=
  dpCusumStop_isSeqApproxDP μ₀ μ₁ hℓ hε hδ b (Or.inr rfl) (Or.inr rfl)

end ApproxDP

end Papers.arxiv_2509_02768
