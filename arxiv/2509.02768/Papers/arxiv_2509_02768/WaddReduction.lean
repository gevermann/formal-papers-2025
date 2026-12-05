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

import Mathlib.Probability.Independence.Integration

/-!
# Worst-Case Average Detection Delay Reduction for DP-CUSUM (`arXiv:2509.02768`)

Pathwise shift-and-restart inequalities, shift invariance and prefix independence under the
changepoint ambient measure, and the worst-case average detection delay (WADD) reduction
$\mathrm{WADD}(\tilde{T}(b)) = \mathbf{E}_0[\tilde{T}(b)]$ for DP-CUSUM and warm-start relaxed
DP-CUSUM (`TIT_final.tex`, `arXiv:2509.02768`).

## Main declarations

- **Pathwise shift inequalities**:
  `Papers.arxiv_2509_02768.cusumStat_shift_le`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStat_shift_le`,
  `Papers.arxiv_2509_02768.dpCusumStat_shift_le`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStop_sub_le_shift`,
  `Papers.arxiv_2509_02768.dpCusumStop_sub_le_shift`.
- **Shift pushforward, prefix independence, and set-integral factorization**:
  `Papers.arxiv_2509_02768.dataStreamLaw_map_shift`,
  `Papers.arxiv_2509_02768.dpNoiseLaw_map_shift`,
  `Papers.arxiv_2509_02768.ambientLaw_map_shift`,
  `Papers.arxiv_2509_02768.indep_prefixFiltration_ambientLaw_shift`,
  `Papers.arxiv_2509_02768.setLIntegral_shift_ambientLaw`.
- **WADD reduction to post-change ARL**:
  `Papers.arxiv_2509_02768.condEssSup_relaxedDpCusumStop_le`,
  `Papers.arxiv_2509_02768.wadd_dpCusumStop_le`,
  `Papers.arxiv_2509_02768.wadd_dpCusumStop_eq`,
  `Papers.arxiv_2509_02768.wadd_relaxedDpCusumStop_le_fin`,
  `Papers.arxiv_2509_02768.wadd_relaxedDpCusumStop_le`.

## Source correspondence

From `TIT_final.tex`:

- `\label{lem:wadd0}` and `\label{eq:bd}`:
  `Papers.arxiv_2509_02768.wadd_dpCusumStop_le`,
  `Papers.arxiv_2509_02768.wadd_dpCusumStop_eq`.
- Warm-start relaxed-DP remark ($n > n_0$):
  `Papers.arxiv_2509_02768.relaxedDpCusumStat_shift_le`,
  `Papers.arxiv_2509_02768.relaxedDpCusumStop_sub_le_shift`,
  `Papers.arxiv_2509_02768.condEssSup_relaxedDpCusumStop_le`,
  `Papers.arxiv_2509_02768.wadd_relaxedDpCusumStop_le_fin`,
  `Papers.arxiv_2509_02768.wadd_relaxedDpCusumStop_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2509_02768

private lemma natCast_eq_some_withTop (m : ℕ) : (m : WithTop ℕ) = WithTop.some m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [Nat.cast_succ, ih]; rfl

private lemma toENNReal_top_withTop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ :=
  ENat.toENNReal_top

private lemma toENNReal_coe_withTop (n : ℕ) :
    ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) :=
  ENat.toENNReal_coe n

/-! ### Pathwise shift comparisons for CUSUM and DP-CUSUM -/

section ShiftComparisons

/-- Shifting a data stream forward by `τ` cannot increase the CUSUM statistic at any positive
index `k > 0`: starting from `0` at time `τ` is pointwise below starting from `max 0 S_τ`. -/
lemma cusumStat_shift_le {E : Type*} (ℓ : E → ℝ) (τ : ℕ) {k : ℕ} (hk : 0 < k) (x : ℕ → E) :
    cusumStat ℓ k (fun j ↦ x (τ + j)) ≤ cusumStat ℓ (τ + k) x := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [cusumStat_succ, cusumStat_zero, max_self, zero_add, add_zero, cusumStat_succ]
    exact le_add_of_nonneg_left (le_max_left 0 (cusumStat ℓ τ x))
  | succ m _ ih =>
    rw [cusumStat_succ, ← add_assoc, cusumStat_succ]
    exact add_le_add (max_le_max_left 0 ih) le_rfl

/-- Shifting both the data stream and Laplace noise forward by `τ` cannot increase the warm-start
relaxed DP-CUSUM statistic with shifted warm-up threshold `n₀ - τ` at any positive index
`k > 0`. -/
lemma relaxedDpCusumStat_shift_le {E : Type*} (ℓ : E → ℝ) (n₀ τ : ℕ) {k : ℕ} (hk : 0 < k)
    (x : ℕ → E) (z : ℕ → ℝ) :
    relaxedDpCusumStat ℓ (n₀ - τ) k (fun j ↦ x (τ + j), fun j ↦ z (τ + j)) ≤
      relaxedDpCusumStat ℓ n₀ (τ + k) (x, z) := by
  cases k with
  | zero => exact absurd hk (Nat.not_lt_zero 0)
  | succ m =>
    rw [relaxedDpCusumStat_succ, ← add_assoc, relaxedDpCusumStat_succ]
    have hcond : (n₀ - τ < m + 1) ↔ (n₀ < τ + m + 1) := by omega
    simp only [hcond]
    exact add_le_add (cusumStat_shift_le ℓ τ hk x) le_rfl

/-- Shifting both the data stream and Laplace noise forward by `τ` cannot increase the DP-CUSUM
statistic at any positive index `k > 0`. -/
lemma dpCusumStat_shift_le {E : Type*} (ℓ : E → ℝ) (τ : ℕ) {k : ℕ} (hk : 0 < k)
    (x : ℕ → E) (z : ℕ → ℝ) :
    dpCusumStat ℓ k (fun j ↦ x (τ + j), fun j ↦ z (τ + j)) ≤
      dpCusumStat ℓ (τ + k) (x, z) := by
  simpa only [dpCusumStat_def, Nat.zero_sub] using relaxedDpCusumStat_shift_le ℓ 0 τ hk x z

/-- Pathwise post-changepoint delay bound for the relaxed DP-CUSUM stopping time: the excess over
`τ` is bounded by the shifted stopping time with warm-up parameter `n₀ - τ`. -/
lemma relaxedDpCusumStop_sub_le_shift {E : Type*} (ℓ : E → ℝ) (n₀ τ : ℕ) (b : ℝ)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b ω) - (τ : ℝ≥0∞) ≤
      ENat.toENNReal (relaxedDpCusumStop ℓ (n₀ - τ) b
        ((fun j ↦ ω.1 (τ + j)), (fun j ↦ ω.2.1 (τ + j)), ω.2.2)) := by
  by_cases htop : relaxedDpCusumStop ℓ (n₀ - τ) b
      ((fun j ↦ ω.1 (τ + j)), (fun j ↦ ω.2.1 (τ + j)), ω.2.2) = ⊤
  · rw [htop, toENNReal_top_withTop]
    exact le_top
  · obtain ⟨k, hk_some⟩ := WithTop.ne_top_iff_exists.mp htop
    have hk : relaxedDpCusumStop ℓ (n₀ - τ) b
        ((fun j ↦ ω.1 (τ + j)), (fun j ↦ ω.2.1 (τ + j)), ω.2.2) = (k : WithTop ℕ) := by
      rw [natCast_eq_some_withTop, hk_some]
    have hk1 : (1 : WithTop ℕ) ≤ (k : WithTop ℕ) := by
      rw [← hk]
      exact one_le_relaxedDpCusumStop ℓ (n₀ - τ) b _
    have hk0 : 0 < k := WithTop.coe_le_coe.mp hk1
    have hge : b + ω.2.2 ≤
        relaxedDpCusumStat ℓ (n₀ - τ) k ((fun j ↦ ω.1 (τ + j)), (fun j ↦ ω.2.1 (τ + j))) :=
      ((relaxedDpCusumStop_eq_nat_iff hk0).mp hk).2
    have hstop : relaxedDpCusumStop ℓ n₀ b ω ≤ ((τ + k : ℕ) : WithTop ℕ) :=
      relaxedDpCusumStop_le_iff.mpr
        ⟨τ + k, by omega, le_rfl, hge.trans (relaxedDpCusumStat_shift_le ℓ n₀ τ hk0 ω.1 ω.2.1)⟩
    have henn : ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b ω) ≤ (τ : ℝ≥0∞) + (k : ℝ≥0∞) := by
      calc ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b ω)
          ≤ ENat.toENNReal ((τ + k : ℕ) : WithTop ℕ) := ENat.toENNReal_mono hstop
        _ = (τ : ℝ≥0∞) + (k : ℝ≥0∞) := by rw [toENNReal_coe_withTop, Nat.cast_add]
    rw [hk, toENNReal_coe_withTop]
    exact tsub_le_iff_left.mpr henn

/-- Pathwise post-changepoint delay bound for the DP-CUSUM stopping time: the excess over `τ` is
pointwise bounded by the DP-CUSUM stopping time evaluated on the `τ`-shifted trajectory. -/
lemma dpCusumStop_sub_le_shift {E : Type*} (ℓ : E → ℝ) (τ : ℕ) (b : ℝ)
    (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) :
    ENat.toENNReal (dpCusumStop ℓ b ω) - (τ : ℝ≥0∞) ≤
      ENat.toENNReal (dpCusumStop ℓ b
        ((fun j ↦ ω.1 (τ + j)), (fun j ↦ ω.2.1 (τ + j)), ω.2.2)) := by
  simpa only [dpCusumStop_def, Nat.zero_sub] using relaxedDpCusumStop_sub_le_shift ℓ 0 τ b ω

end ShiftComparisons

/-! ### Shift pushforward and prefix independence under the changepoint ambient law -/

section ShiftLawAndIndependence

private lemma indepFun_prod_snd_of_indepFun {α β γ₁ γ₂ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ₁]
    [MeasurableSpace γ₂] [MeasurableSpace δ]
    {P₁ : Measure α} {P₂ : Measure β} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {g₁ : α → γ₁} {g₂ : α → γ₂} {h : β → δ}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hh : Measurable h)
    (hind : g₁ ⟂ᵢ[P₁] g₂) :
    (fun ω : α × β ↦ g₁ ω.1) ⟂ᵢ[P₁.prod P₂] (fun ω : α × β ↦ (g₂ ω.1, h ω.2)) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hf₁ : Measurable (fun ω : α × β ↦ g₁ ω.1) := hg₁.comp measurable_fst
  have hf₂ : Measurable (fun ω : α × β ↦ (g₂ ω.1, h ω.2)) :=
    (hg₂.comp measurable_fst).prodMk (hh.comp measurable_snd)
  have hpre₁ : (fun ω : α × β ↦ g₁ ω.1) ⁻¹' s = (g₁ ⁻¹' s) ×ˢ (Set.univ : Set β) := by
    ext ⟨a, b⟩; simp
  have hL : (P₁.prod P₂)
      ((fun ω : α × β ↦ g₁ ω.1) ⁻¹' s ∩ (fun ω : α × β ↦ (g₂ ω.1, h ω.2)) ⁻¹' t) =
      ∫⁻ y : β, P₁ (g₁ ⁻¹' s ∩ g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) ∂P₂ := by
    rw [Measure.prod_apply_symm ((hf₁ hs).inter (hf₂ ht))]
    refine lintegral_congr fun y ↦ congrArg P₁ ?_
    ext x
    simp
  have hR : (P₁.prod P₂) ((fun ω : α × β ↦ (g₂ ω.1, h ω.2)) ⁻¹' t) =
      ∫⁻ y : β, P₁ (g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) ∂P₂ := by
    rw [Measure.prod_apply_symm (hf₂ ht)]
    refine lintegral_congr fun y ↦ congrArg P₁ ?_
    ext x
    simp
  rw [hL, hR, hpre₁, Measure.prod_prod, measure_univ, mul_one]
  have hslice : ∀ y : β,
      P₁ (g₁ ⁻¹' s ∩ g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) =
        P₁ (g₁ ⁻¹' s) * P₁ (g₂ ⁻¹' ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t)) := fun y ↦
    hind.measure_inter_preimage_eq_mul s ((fun z : γ₂ ↦ (z, h y)) ⁻¹' t) hs
      (ht.preimage (measurable_id.prodMk measurable_const))
  simp_rw [hslice]
  exact lintegral_const_mul' (P₁ (g₁ ⁻¹' s)) _ (measure_ne_top P₁ _)

/-- Shifting the changepoint stream `dataStreamLaw μ₀ μ₁ τ` forward by `τ` yields the stationary
post-change i.i.d. stream `preChangeStreamLaw μ₁`. -/
lemma dataStreamLaw_map_shift {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (τ : ℕ) :
    (dataStreamLaw μ₀ μ₁ τ).map (fun x : ℕ → E ↦ fun j ↦ x (τ + j)) = preChangeStreamLaw μ₁ := by
  have hprob : ∀ t : ℕ, IsProbabilityMeasure (if t < τ then μ₀ else μ₁) := fun t ↦ by
    split_ifs <;> infer_instance
  rw [dataStreamLaw_def, preChangeStreamLaw_def,
    Measure.map_infinitePi_infinitePi_of_inj (add_right_injective τ)]
  refine congrArg Measure.infinitePi (funext fun j ↦ ?_)
  exact ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right τ j))

/-- Shifting the Laplace noise sequence forward by `τ` preserves `dpNoiseLaw scale`. -/
lemma dpNoiseLaw_map_shift (τ : ℕ) (scale : ℝ) :
    (dpNoiseLaw scale).map (fun p : (ℕ → ℝ) × ℝ ↦ (fun j ↦ p.1 (τ + j), p.2)) =
      dpNoiseLaw scale := by
  have hm₁ : Measurable (fun z : ℕ → ℝ ↦ fun j ↦ z (τ + j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (τ + j)
  rw [dpNoiseLaw_def]
  change ((Measure.infinitePi fun _ ↦ dpNoiseMeasure scale).prod (dpNoiseMeasure scale)).map
      (Prod.map (fun z : ℕ → ℝ ↦ fun j ↦ z (τ + j)) id) = _
  rw [← Measure.map_prod_map _ _ hm₁ measurable_id,
    Measure.map_infinitePi_infinitePi_of_inj (add_right_injective τ), Measure.map_id]

/-- Pushing `ambientLaw μ₀ μ₁ τ scale` forward along the `τ`-shift yields the post-change
ambient law `preChangeAmbientLaw μ₁ scale`. -/
theorem ambientLaw_map_shift {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (τ : ℕ) (scale : ℝ) :
    (ambientLaw μ₀ μ₁ τ scale).map
        (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦
          (fun j ↦ ω.1 (τ + j), fun j ↦ ω.2.1 (τ + j), ω.2.2)) =
      preChangeAmbientLaw μ₁ scale := by
  have hm₁ : Measurable (fun x : ℕ → E ↦ fun j ↦ x (τ + j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (τ + j)
  have hm₂ : Measurable (fun p : (ℕ → ℝ) × ℝ ↦ (fun j ↦ p.1 (τ + j), p.2)) :=
    (Measurable.of_eval fun j ↦ (measurable_pi_apply (τ + j)).comp measurable_fst).prodMk
      measurable_snd
  rw [ambientLaw_def, preChangeAmbientLaw_def]
  change ((dataStreamLaw μ₀ μ₁ τ).prod (dpNoiseLaw scale)).map
      (Prod.map (fun x : ℕ → E ↦ fun j ↦ x (τ + j))
        (fun p : (ℕ → ℝ) × ℝ ↦ (fun j ↦ p.1 (τ + j), p.2))) = _
  rw [← Measure.map_prod_map _ _ hm₁ hm₂, dataStreamLaw_map_shift, dpNoiseLaw_map_shift]

/-- Under `ambientLaw μ₀ μ₁ τ scale`, the `τ`-shifted data-and-noise triple is independent of the
data prefix σ-algebra up to time `τ`. -/
theorem indep_prefixFiltration_ambientLaw_shift {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (τ : ℕ) (scale : ℝ) :
    Indep
      (prefixFiltration (mΩ := Prod.instMeasurableSpace)
        (fun k (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ ω.1 k)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst) τ)
      (MeasurableSpace.comap
        (fun ω : (ℕ → E) × (ℕ → ℝ) × ℝ ↦
          (fun j ↦ ω.1 (τ + j), fun j ↦ ω.2.1 (τ + j), ω.2.2))
        inferInstance)
      (ambientLaw μ₀ μ₁ τ scale) := by
  have hprob : ∀ t : ℕ, IsProbabilityMeasure (if t < τ then μ₀ else μ₁) := fun t ↦ by
    split_ifs <;> infer_instance
  have hind_pi : iIndepFun (fun t (x : ℕ → E) ↦ x t) (dataStreamLaw μ₀ μ₁ τ) := by
    rw [dataStreamLaw_def]
    exact iIndepFun_infinitePi (X := fun _ (y : E) ↦ y) fun _ ↦ measurable_id
  have hind_blocks :
      IndepFun (fun (x : ℕ → E) (i : Set.Iio τ) ↦ x i)
        (fun (x : ℕ → E) (j : Set.Ici τ) ↦ x j) (dataStreamLaw μ₀ μ₁ τ) :=
    hind_pi.indepFun_set (Set.Iio τ) (Set.Ici τ) (Set.Iio_disjoint_Ici le_rfl) fun k ↦
      measurable_pi_apply k
  have hψ : Measurable (fun (y : Set.Ici τ → E) (j : ℕ) ↦ y ⟨τ + j, Nat.le_add_right τ j⟩) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hind_stream :
      IndepFun (fun (x : ℕ → E) (i : Set.Iio τ) ↦ x i) (fun x j ↦ x (τ + j))
        (dataStreamLaw μ₀ μ₁ τ) :=
    hind_blocks.comp measurable_id hψ
  have hg₁ : Measurable (fun (x : ℕ → E) (i : Set.Iio τ) ↦ x i) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hg₂ : Measurable (fun (x : ℕ → E) j ↦ x (τ + j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (τ + j)
  have hh : Measurable (fun p : (ℕ → ℝ) × ℝ ↦ (fun j ↦ p.1 (τ + j), p.2)) :=
    (Measurable.of_eval fun j ↦ (measurable_pi_apply (τ + j)).comp measurable_fst).prodMk
      measurable_snd
  have hind_amb :
      IndepFun (fun (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) (i : Set.Iio τ) ↦ ω.1 i)
        (fun ω ↦ (fun j ↦ ω.1 (τ + j), fun j ↦ ω.2.1 (τ + j), ω.2.2))
        (ambientLaw μ₀ μ₁ τ scale) := by
    rw [ambientLaw_def]
    exact indepFun_prod_snd_of_indepFun hg₁ hg₂ hh hind_stream
  have hle :
      prefixFiltration (mΩ := Prod.instMeasurableSpace)
        (fun k (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ ω.1 k)
        (fun k ↦ (measurable_pi_apply k).comp measurable_fst) τ ≤
      MeasurableSpace.comap (fun (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) (i : Set.Iio τ) ↦ ω.1 i)
        inferInstance := by
    rw [prefixFiltration_def]
    refine iSup₂_le fun k hk ↦ Measurable.comap_le ?_
    change Measurable[MeasurableSpace.comap
        (fun (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) (i : Set.Iio τ) ↦ ω.1 i) inferInstance]
      ((fun y : Set.Iio τ → E ↦ y ⟨k, hk⟩) ∘
        (fun (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) (i : Set.Iio τ) ↦ ω.1 i))
    exact (measurable_pi_apply (⟨k, hk⟩ : Set.Iio τ)).comp (comap_measurable _)
  exact indep_of_indep_of_le_left (IndepFun_iff_Indep _ _ _ |>.mp hind_amb) hle

/-- Set Lebesgue integral of any measurable `ℝ≥0∞` observable of the `τ`-shifted triple over an
event in the `τ`-prefix filtration factors as the post-change expectation times the event
probability. -/
theorem setLIntegral_shift_ambientLaw {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (τ : ℕ) (scale : ℝ) {f : ((ℕ → E) × (ℕ → ℝ) × ℝ) → ℝ≥0∞} (hf : Measurable f)
    {s : Set ((ℕ → E) × (ℕ → ℝ) × ℝ)}
    (hs : MeasurableSet[prefixFiltration (mΩ := Prod.instMeasurableSpace)
      (fun k (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ ω.1 k)
      (fun k ↦ (measurable_pi_apply k).comp measurable_fst) τ] s) :
    ∫⁻ ω in s, f (fun j ↦ ω.1 (τ + j), fun j ↦ ω.2.1 (τ + j), ω.2.2)
        ∂(ambientLaw μ₀ μ₁ τ scale) =
      (∫⁻ ω', f ω' ∂(preChangeAmbientLaw μ₁ scale)) * (ambientLaw μ₀ μ₁ τ scale) s := by
  let ℱ := prefixFiltration (mΩ := Prod.instMeasurableSpace)
    (fun k (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ ω.1 k)
    (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
  let S : ((ℕ → E) × (ℕ → ℝ) × ℝ) → ((ℕ → E) × (ℕ → ℝ) × ℝ) :=
    fun ω ↦ (fun j ↦ ω.1 (τ + j), fun j ↦ ω.2.1 (τ + j), ω.2.2)
  have hS : Measurable S :=
    (Measurable.of_eval fun j ↦ (measurable_pi_apply (τ + j)).comp measurable_fst).prodMk
      ((Measurable.of_eval fun j ↦
        (measurable_pi_apply (τ + j)).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  have hs_amb : MeasurableSet s := (ℱ.le τ) s hs
  have h_ind : Indep (ℱ τ) (MeasurableSpace.comap S inferInstance) (ambientLaw μ₀ μ₁ τ scale) :=
    indep_prefixFiltration_ambientLaw_shift μ₀ μ₁ τ scale
  have h_ind_eq := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (ℱ.le τ) hS.comap_le h_ind ((measurable_const (a := (1 : ℝ≥0∞))).indicator hs)
    (hf.comp (comap_measurable S))
  simp only [Function.comp_def] at h_ind_eq
  have hind_mul :
      (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * f (S ω)) =
        s.indicator (fun ω ↦ f (S ω)) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  rw [← lintegral_indicator hs_amb, ← hind_mul, h_ind_eq, lintegral_indicator hs_amb,
    setLIntegral_const, one_mul, mul_comm]
  congr 1
  rw [← lintegral_map hf hS, ambientLaw_map_shift]

end ShiftLawAndIndependence

/-! ### WADD reduction to post-change ARL (`\label{lem:wadd0}` and warm-start generalization) -/

section WaddReduction

/-- Conditional essential supremum bound at changepoint `τ` for the warm-start relaxed DP-CUSUM
stopping time with threshold `n₀`, bounded by the post-change ARL of the `τ`-shifted warm-start
stopping time with parameter `n₀ - τ`. -/
theorem condEssSup_relaxedDpCusumStop_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (n₀ τ : ℕ) (b scale : ℝ) :
    condEssSup
        (prefixFiltration (mΩ := Prod.instMeasurableSpace)
          (fun k (ω : (ℕ → E) × (ℕ → ℝ) × ℝ) ↦ ω.1 k)
          (fun k ↦ (measurable_pi_apply k).comp measurable_fst) τ)
        (ambientLaw μ₀ μ₁ τ scale)
        (fun ω ↦ ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (ω.1, ω.2)) - (τ : ℝ≥0∞)) ≤
      arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ (n₀ - τ) b (x, ωₙ)) := by
  refine condEssSup_le_of_forall fun s hs ↦ ?_
  have hf_meas : Measurable (fun ω' : (ℕ → E) × (ℕ → ℝ) × ℝ ↦
      ENat.toENNReal (relaxedDpCusumStop ℓ (n₀ - τ) b ω')) :=
    (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
      (isStoppingTime_relaxedDpCusumStop hℓ (n₀ - τ) b).measurable'
  calc ∫⁻ ω in s, (ENat.toENNReal (relaxedDpCusumStop ℓ n₀ b (ω.1, ω.2)) - (τ : ℝ≥0∞))
        ∂(ambientLaw μ₀ μ₁ τ scale)
      ≤ ∫⁻ ω in s, ENat.toENNReal (relaxedDpCusumStop ℓ (n₀ - τ) b
          ((fun j ↦ ω.1 (τ + j)), (fun j ↦ ω.2.1 (τ + j)), ω.2.2))
          ∂(ambientLaw μ₀ μ₁ τ scale) :=
        lintegral_mono fun ω ↦ relaxedDpCusumStop_sub_le_shift ℓ n₀ τ b ω
    _ = (∫⁻ ω', ENat.toENNReal (relaxedDpCusumStop ℓ (n₀ - τ) b ω')
          ∂(preChangeAmbientLaw μ₁ scale)) * (ambientLaw μ₀ μ₁ τ scale) s :=
        setLIntegral_shift_ambientLaw μ₀ μ₁ τ scale hf_meas hs
    _ = arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ (n₀ - τ) b (x, ωₙ)) *
          (ambientLaw μ₀ μ₁ τ scale) s := by
        rw [arl_def, preChangeAmbientLaw_def]

/-- **WADD reduction for DP-CUSUM**: for all thresholds `b`, Laplace noise
scales `scale`, and measurable LLR functions `ℓ`, the worst-case average detection delay is bounded
above by the zero-changepoint post-change average run length $\mathbf{E}_0[\tilde{T}(b)]$. -/
theorem wadd_dpCusumStop_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (b scale : ℝ) :
    wadd μ₀ μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) ≤
      arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) := by
  rw [wadd_def]
  refine iSup_le fun τ ↦ ?_
  rw [← ambientLaw_def]
  simpa only [dpCusumStop_def, Nat.zero_sub] using
    condEssSup_relaxedDpCusumStop_le μ₀ μ₁ hℓ 0 τ b scale

/-- Exact WADD identity for DP-CUSUM: the worst-case average detection delay equals the
zero-changepoint post-change average run length $\mathbf{E}_0[\tilde{T}(b)]$. -/
theorem wadd_dpCusumStop_eq {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (b scale : ℝ) :
    wadd μ₀ μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) =
      arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ dpCusumStop ℓ b (x, ωₙ)) := by
  refine le_antisymm (wadd_dpCusumStop_le μ₀ μ₁ hℓ b scale) ?_
  rw [wadd_def]
  refine le_trans ?_ (le_iSup _ 0)
  rw [prefixFiltration_zero, dataStreamLaw_zero, condEssSup_bot]
  simp_rw [Nat.cast_zero, tsub_zero]
  rw [arl_def]

/-- Finite-horizon warm-start WADD reduction for relaxed DP-CUSUM (`n > n₀`): the WADD is bounded
above by the maximum post-change ARL over warm-up parameters `m₀ ≤ n₀`. -/
theorem wadd_relaxedDpCusumStop_le_fin {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (n₀ : ℕ) (b scale : ℝ) :
    wadd μ₀ μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) ≤
      ⨆ m₀ : Fin (n₀ + 1),
        arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ b (x, ωₙ)) := by
  rw [wadd_def]
  refine iSup_le fun τ ↦ ?_
  rw [← ambientLaw_def]
  exact (condEssSup_relaxedDpCusumStop_le μ₀ μ₁ hℓ n₀ τ b scale).trans
    (le_iSup (fun m₀ : Fin (n₀ + 1) ↦
      arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ b (x, ωₙ)))
      ⟨n₀ - τ, Nat.lt_succ_of_le (Nat.sub_le n₀ τ)⟩)

/-- Warm-start WADD reduction for relaxed DP-CUSUM (`n > n₀`): the WADD is bounded above by the
supremum of post-change ARLs over all warm-up parameters `m₀ : ℕ`. -/
theorem wadd_relaxedDpCusumStop_le {E : Type*} [MeasurableSpace E]
    (μ₀ μ₁ : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {ℓ : E → ℝ} (hℓ : Measurable ℓ) (n₀ : ℕ) (b scale : ℝ) :
    wadd μ₀ μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ n₀ b (x, ωₙ)) ≤
      ⨆ m₀ : ℕ,
        arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ m₀ b (x, ωₙ)) :=
  (wadd_relaxedDpCusumStop_le_fin μ₀ μ₁ hℓ n₀ b scale).trans
    (iSup_le fun m₀ ↦ le_iSup (fun k : ℕ ↦
      arl μ₁ (dpNoiseLaw scale) (fun x ωₙ ↦ relaxedDpCusumStop ℓ k b (x, ωₙ))) m₀)

end WaddReduction

end Papers.arxiv_2509_02768
