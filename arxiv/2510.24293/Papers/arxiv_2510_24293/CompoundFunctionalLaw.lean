module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2510_24293.FunctionalLaw

import PaperLib.Probability.PointProcess.ClarkOcone.ItoIsometry
import Papers.arxiv_2510_24293.HawkesThinningMeasurability
import Papers.arxiv_2510_24293.MartingaleDoob

/-!
# Functional Laws of Large Numbers for Compound Marked Hawkes Processes

Formalizes Sections 4.2 and 4.3 of `arXiv:2510.24293v1`:
- **Theorem 4.3**: functional law of large numbers in probability for the
  compound marked Hawkes process $C^A_t = \sum_{n=1}^{N(t, A)} Z^A_n$.
- **Example 4.4 & Remark 4.5**:
  insurance risk / Cramér–Lundberg surplus process $\mathcal{R}_t$ with $K$ claim types and its
  mark-independent specialization.
- **Theorem 4.6 (`(4.10)`)**: functional law of large numbers in probability for
  the mark-weighted counting process $D^\varphi_t = \int_{(0, t]} \int_{\mathcal{X}} \varphi(x)\,
  N(ds, dx)$ under the stability, first-moment, and resolvent-kernel square-integrability
  conditions.

## Main declarations

- `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_compoundMarkedCount`: Theorem 4.3.
- `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_compoundHawkesSurplus`: Example 4.4.
- `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_compoundHawkesSurplus_markIndependent`:
  Remark 4.5.
- `IsMarkedHawkesThinning.tendstoInMeasure_inv_mul_markWeightedCount`: Theorem 4.6 (`(4.10)`).

## Source correspondence

`arXiv:2510.24293v1`, Section 4:
- Theorem 4.3: `tendstoInMeasure_inv_mul_compoundMarkedCount`.
- Example 4.4: `tendstoInMeasure_inv_mul_compoundHawkesSurplus`.
- Remark 4.5:
  `tendstoInMeasure_inv_mul_compoundHawkesSurplus_markIndependent`.
- Theorem 4.6 (`(4.10)`): `tendstoInMeasure_inv_mul_markWeightedCount`.

## Formalization Notes

In the proof of Theorem 4.6 (display `(4.18)`), the source
preprint writes $\int_0^{Tv} s R(Tv - s)\,ds \to \psi(v)$ without the $T^{-1}$ scaling factor
present in Lemma 3.2 (`(3.13)`); the true limit is $T^{-1}\int_0^{Tv} s R(Tv - s)\,ds \to
v \|R\|_{L^1}$, which is already established in `HawkesFirstMoment.lean` (`Lemma 3.2`) and used
here to prove Theorem 4.6 unconditionally.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section CompoundFunctionalLaw

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

private lemma tendstoInMeasure_of_tendsto_integral_sq {f : ℝ → Ω → ℝ} {c : ℝ}
    (hL2 : Tendsto (fun T : ℝ ↦ ∫ ω, (f T ω - c) ^ 2 ∂P) atTop (𝓝 0))
    (hint : ∀ T > 0, Integrable (fun ω ↦ (f T ω - c) ^ 2) P) :
    TendstoInMeasure P f atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨r, _, hr_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε2).ne' hδ.ne')
  have hr0 : 0 < r := ENNReal.ofReal_pos.mp hr_lt.1
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp hL2) r hr0] with T hT hT_ball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hT_ball
  have hsub : {ω | ε ≤ ‖f T ω - c‖} ⊆ {ω | ENNReal.ofReal (ε ^ 2) ≤ ‖(f T ω - c) ^ 2‖ₑ} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs (f T ω - c)))
  have hmarkov := mul_meas_ge_le_lintegral₀
    ((hint T hT).aestronglyMeasurable.eNorm) (ENNReal.ofReal (ε ^ 2))
  have hlint : (∫⁻ ω, ‖(f T ω - c) ^ 2‖ₑ ∂P) = ENNReal.ofReal (∫ ω, (f T ω - c) ^ 2 ∂P) := by
    have hnn : ∀ ω, 0 ≤ (f T ω - c) ^ 2 := fun _ ↦ sq_nonneg _
    simp_rw [Real.eNorm_eq_ofReal (hnn _)]
    exact (ofReal_integral_eq_lintegral_ofReal (hint T hT) (Eventually.of_forall hnn)).symm
  have hle1 : ENNReal.ofReal (ε ^ 2) * P {ω | ε ≤ ‖f T ω - c‖} ≤
      ENNReal.ofReal (∫ ω, (f T ω - c) ^ 2 ∂P) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans_eq hlint)
  have hle2 : ENNReal.ofReal (∫ ω, (f T ω - c) ^ 2 ∂P) < ENNReal.ofReal (ε ^ 2) * δ :=
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)).mpr
      hT_ball).trans hr_lt.2
  exact (lt_of_mul_lt_mul_left (hle1.trans_lt hle2) zero_le).le

private lemma tendstoInMeasure_const_fun {a : ℝ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) :
    TendstoInMeasure P (fun T _ ↦ a T) atTop (fun _ ↦ c) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ _
  filter_upwards [(Metric.tendsto_nhds.mp ha) ε hε] with T hT
  have hemp : {ω : Ω | ε ≤ ‖a T - c‖} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    simpa [Real.dist_eq] using hT
  rw [hemp, measure_empty]
  exact zero_le

private lemma tendstoInMeasure_add {f1 f2 : ℝ → Ω → ℝ} {c1 c2 : ℝ}
    (h1 : TendstoInMeasure P f1 atTop (fun _ ↦ c1))
    (h2 : TendstoInMeasure P f2 atTop (fun _ ↦ c2)) :
    TendstoInMeasure P (fun T ω ↦ f1 T ω + f2 T ω) atTop (fun _ ↦ c1 + c2) := by
  rw [tendstoInMeasure_iff_norm] at h1 h2 ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' ENNReal.ofNat_ne_top
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h1 (ε / 2) (half_pos hε)) (δ / 2) hδ2,
    ENNReal.tendsto_nhds_zero.mp (h2 (ε / 2) (half_pos hε)) (δ / 2) hδ2] with T hT1 hT2
  have hsub : {ω | ε ≤ ‖(f1 T ω + f2 T ω) - (c1 + c2)‖} ⊆
      {ω | ε / 2 ≤ ‖f1 T ω - c1‖} ∪ {ω | ε / 2 ≤ ‖f2 T ω - c2‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hnot
    have htri : ‖(f1 T ω + f2 T ω) - (c1 + c2)‖ ≤ ‖f1 T ω - c1‖ + ‖f2 T ω - c2‖ := by
      have hid : (f1 T ω + f2 T ω) - (c1 + c2) = (f1 T ω - c1) + (f2 T ω - c2) := by ring
      rw [hid]; exact norm_add_le _ _
    linarith [hnot.1, hnot.2]
  calc
    P {ω | ε ≤ ‖(f1 T ω + f2 T ω) - (c1 + c2)‖}
        ≤ P ({ω | ε / 2 ≤ ‖f1 T ω - c1‖} ∪ {ω | ε / 2 ≤ ‖f2 T ω - c2‖}) := measure_mono hsub
    _ ≤ P {ω | ε / 2 ≤ ‖f1 T ω - c1‖} + P {ω | ε / 2 ≤ ‖f2 T ω - c2‖} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hT1 hT2
    _ = δ := ENNReal.add_halves δ

private lemma tendstoInMeasure_sub {f1 f2 : ℝ → Ω → ℝ} {c1 c2 : ℝ}
    (h1 : TendstoInMeasure P f1 atTop (fun _ ↦ c1))
    (h2 : TendstoInMeasure P f2 atTop (fun _ ↦ c2)) :
    TendstoInMeasure P (fun T ω ↦ f1 T ω - f2 T ω) atTop (fun _ ↦ c1 - c2) := by
  have hneg : TendstoInMeasure P (fun T ω ↦ -f2 T ω) atTop (fun _ ↦ -c2) := by
    rw [tendstoInMeasure_iff_norm] at h2 ⊢
    intro ε hε
    convert h2 ε hε using 3 with T
    congr 1; ext ω
    have hid : -f2 T ω - -c2 = -(f2 T ω - c2) := by ring
    rw [hid, norm_neg]
  simpa only [sub_eq_add_neg] using tendstoInMeasure_add h1 hneg

private lemma tendstoInMeasure_sum {ι : Type*} (s : Finset ι)
    {g : ι → ℝ → Ω → ℝ} {c : ι → ℝ}
    (hg : ∀ k ∈ s, TendstoInMeasure P (g k) atTop (fun _ ↦ c k)) :
    TendstoInMeasure P (fun T ω ↦ ∑ k ∈ s, g k T ω) atTop (fun _ ↦ ∑ k ∈ s, c k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using tendstoInMeasure_const_fun tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact tendstoInMeasure_add (hg a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk))

namespace IsMarkedHawkesThinning

/-- **Theorem 4.3**: for any $A \in \mathcal{X}$, $v \ge 0$, and an i.i.d.
integrable sequence $(Z^A_n)_{n \ge 0}$ (without requiring independence from $N$, strictly
generalizing the paper's independence hypothesis),
$$T^{-1} C^A_{Tv} \longrightarrow v m \mathbb{Q}(A)(\|R\|_{L^1} + 1)\mathbb{E}[Z^A_0]
  \quad \text{in } \mathbb{P} \text{ as } T \to \infty.$$ -/
theorem tendstoInMeasure_inv_mul_compoundMarkedCount [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {Z : ℕ → Ω → ℝ} (hZ_indep : Pairwise ((· ⟂ᵢ[P] ·) on Z))
    (hZ_ident : ∀ n, IdentDistrib (Z n) (Z 0) P P) (hZ_int : Integrable (Z 0) P)
    {v : ℝ} (hv : 0 ≤ v) :
    TendstoInMeasure P (fun T ω ↦ T⁻¹ * compoundMarkedCount N Z (T * v) A ω) atTop
      (fun _ ↦ v * m * Q.real A * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1) * ∫ ω, Z 0 ω ∂P) := by
  let R1 := ∫ r in Ici 0, hawkesResolvent Q f r
  let ν_v := v * m * Q.real A * (R1 + 1)
  have hν_nn : 0 ≤ ν_v :=
    mul_nonneg (mul_nonneg (mul_nonneg hv hm) measureReal_nonneg)
      (add_nonneg (setIntegral_nonneg measurableSet_Ici fun r _ ↦ hawkesResolvent_nonneg Q f r)
        zero_le_one)
  have hSLLN : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, Z k ω) / (n : ℝ)) atTop
        (𝓝 (∫ ω', Z 0 ω' ∂P)) := by
    filter_upwards [strong_law_ae Z hZ_int hZ_indep hZ_ident] with ω hω
    simpa only [div_eq_inv_mul, smul_eq_mul] using hω
  have hZ_aem (k : ℕ) : AEMeasurable (Z k) P :=
    ((hZ_ident k).aestronglyMeasurable_iff.mpr hZ_int.aestronglyMeasurable).aemeasurable
  have hfloor_m : Measurable (fun x : ℝ ↦ ⌊x⌋₊) :=
    Monotone.measurable fun _ _ hxy ↦ Nat.floor_mono hxy
  have hτ_aem (T : ℝ) (hT : 0 < T) : AEMeasurable (fun ω ↦ N.countNat (T * v) A ω) P := by
    have hcnt_eq : (fun ω ↦ N.countNat (T * v) A ω) = fun ω ↦ ⌊N.count (T * v) A ω⌋₊ :=
      funext fun ω ↦ by rw [MarkedPointProcess.countNat_def, MarkedPointProcess.count_def]
    rw [hcnt_eq]
    exact hfloor_m.comp_aemeasurable
      (h.integrable_count hm hf hf₀ hbdd hFi hFlt hA (mul_nonneg hT.le hv)).aemeasurable
  have hτ_lim : TendstoInMeasure P
      (fun T ω ↦ (N.countNat (T * v) A ω : ℝ) / T) atTop (fun _ ↦ ν_v) := by
    have hcnt_lim := h.tendstoInMeasure_inv_mul_count_sub hm hf hf₀ hbdd hf_int hFi hFlt htF
      hH_int hA hv
    rw [tendstoInMeasure_iff_norm] at hcnt_lim ⊢
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      ENNReal.tendsto_nhds_zero.mp (hcnt_lim ε hε) δ hδ] with T _ hT_prob
    have hae_eq : {ω | ε ≤ ‖(N.countNat (T * v) A ω : ℝ) / T - ν_v‖} =ᵐ[P]
        {ω | ε ≤ ‖T⁻¹ * N.count (T * v) A ω - ν_v‖} := by
      filter_upwards [h.ae_explosionTime_eq_top] with ω hexp
      simp only [N.natCast_countNat_eq_count (T * v) A hexp, div_eq_inv_mul]
    rwa [measure_congr hae_eq]
  have hstop := tendstoInMeasure_inv_mul_stopped_sum_of_strong_law hZ_aem hτ_aem hν_nn hSLLN hτ_lim
  refine hstop.congr' (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [compoundMarkedCount_def, div_eq_inv_mul]

/-- **Example 4.4 (`(4.5)`)**: Cramér–Lundberg compound marked Hawkes surplus
process with $K$ claim types $\{x_1, \dots, x_K\}$ (without requiring independence of claim sizes
from $N$):
$$T^{-1} \mathcal{R}_{Tv} \longrightarrow
  v \left(c - m(\|R\|_{L^1} + 1)\sum_{k=1}^K \mathbb{E}[Z^{(k)}_0]\,\mathbb{Q}(\{x_k\})\right)
  \quad \text{in } \mathbb{P} \text{ as } T \to \infty.$$ -/
theorem tendstoInMeasure_inv_mul_compoundHawkesSurplus [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    [MeasurableSingletonClass 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {K : ℕ} (x : Fin K → 𝒳)
    {Z : Fin K → ℕ → Ω → ℝ}
    (hZ_indep : ∀ k, Pairwise ((· ⟂ᵢ[P] ·) on Z k))
    (hZ_ident : ∀ k n, IdentDistrib (Z k n) (Z k 0) P P)
    (hZ_int : ∀ k, Integrable (Z k 0) P)
    (r c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    TendstoInMeasure P (fun T ω ↦ T⁻¹ * compoundHawkesSurplus N x Z r c (T * v) ω) atTop
      (fun _ ↦ v * (c - m * ((∫ s in Ici 0, hawkesResolvent Q f s) + 1) *
        ∑ k : Fin K, (∫ ω, Z k 0 ω ∂P) * Q.real {x k})) := by
  let R1 := ∫ s in Ici 0, hawkesResolvent Q f s
  have hdet : TendstoInMeasure P (fun T : ℝ ↦ fun _ : Ω ↦ T⁻¹ * r + c * v) atTop
      (fun _ ↦ c * v) := by
    refine tendstoInMeasure_const_fun ?_
    have h0 : Tendsto (fun T : ℝ ↦ T⁻¹ * r) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul tendsto_const_nhds
    simpa using h0.add tendsto_const_nhds
  have hsum : TendstoInMeasure P
      (fun T ω ↦ ∑ k : Fin K, T⁻¹ * compoundMarkedCount N (Z k) (T * v) {x k} ω) atTop
      (fun _ ↦ ∑ k : Fin K,
        v * m * Q.real {x k} * (R1 + 1) * ∫ ω, Z k 0 ω ∂P) :=
    tendstoInMeasure_sum (Finset.univ : Finset (Fin K)) fun k _ ↦
      h.tendstoInMeasure_inv_mul_compoundMarkedCount hm hf hf₀ hbdd hf_int hFi hFlt htF
        hH_int (measurableSet_singleton (x k)) (hZ_indep k) (hZ_ident k) (hZ_int k) hv
  have hsub := tendstoInMeasure_sub hdet hsum
  have hlim_eq : (fun _ : Ω ↦ c * v - ∑ k : Fin K,
      v * m * Q.real {x k} * (R1 + 1) * ∫ ω, Z k 0 ω ∂P) =
      fun _ ↦ v * (c - m * ((∫ s in Ici 0, hawkesResolvent Q f s) + 1) *
        ∑ k : Fin K, (∫ ω, Z k 0 ω ∂P) * Q.real {x k}) := by
    ext _
    dsimp only [R1]
    have hfactor : (∑ k : Fin K, v * m * Q.real {x k} *
        ((∫ s in Ici 0, hawkesResolvent Q f s) + 1) * ∫ ω, Z k 0 ω ∂P) =
        v * (m * ((∫ s in Ici 0, hawkesResolvent Q f s) + 1) *
          ∑ k : Fin K, (∫ ω, Z k 0 ω ∂P) * Q.real {x k}) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfactor]; ring
  rw [hlim_eq] at hsub
  refine hsub.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ Eventually.of_forall fun ω ↦ ?_)
    (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [compoundHawkesSurplus_def, mul_sub, mul_add, Finset.mul_sum]
  have hTv : T⁻¹ * (c * (T * v)) = c * v := by field_simp [hT.ne']
  rw [hTv]

/-- **Remark 4.5 (`(4.7)`–`(4.8)`)**: mark-independent specialization of
Example 4.4 when $x : \mathrm{Fin}\,K \to \mathcal{X}$ enumerates $\mathcal{X}$ bijectively and
$Z^{(k)}_n = Z_{0, n}$ for all $k$ (without requiring independence of claim sizes from $N$):
$$T^{-1} \mathcal{R}_{Tv} \longrightarrow
  v \left(c - \frac{\mathbb{E}[Z_{0, 0}] m}{1 - \mathbb{E}[H(X_1)]}\right)
  \quad \text{in } \mathbb{P} \text{ as } T \to \infty.$$ -/
theorem tendstoInMeasure_inv_mul_compoundHawkesSurplus_markIndependent [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    [MeasurableSingletonClass 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {K : ℕ} {x : Fin K → 𝒳}
    (hx : Function.Bijective x) {Z₀ : ℕ → Ω → ℝ}
    (hZ_indep : Pairwise ((· ⟂ᵢ[P] ·) on Z₀))
    (hZ_ident : ∀ n, IdentDistrib (Z₀ n) (Z₀ 0) P P) (hZ_int : Integrable (Z₀ 0) P)
    (r c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    TendstoInMeasure P
      (fun T ω ↦ T⁻¹ * compoundHawkesSurplus N x (fun _ ↦ Z₀) r c (T * v) ω) atTop
      (fun _ ↦ v * (c - (∫ ω, Z₀ 0 ω ∂P) * m / (1 - ∫ y, hawkesMarkL1Norm f y ∂Q))) := by
  have hex := h.tendstoInMeasure_inv_mul_compoundHawkesSurplus hm hf hf₀ hbdd hf_int hFi hFlt htF
    hH_int x (fun _ ↦ hZ_indep) (fun _ ↦ hZ_ident) (fun _ ↦ hZ_int) r c hv
  have hQ_sum : (∑ k : Fin K, Q.real {x k}) = 1 := by
    have huniv : (univ : Set 𝒳) = ⋃ k : Fin K, {x k} := by
      ext y; simp only [mem_univ, mem_iUnion, mem_singleton_iff, true_iff]
      obtain ⟨k, hk⟩ := hx.2 y; exact ⟨k, hk.symm⟩
    have hdisj : Pairwise (Disjoint on fun k : Fin K ↦ ({x k} : Set 𝒳)) := by
      intro i j hij; rw [Function.onFun, Set.disjoint_singleton]
      exact fun h_eq ↦ hij (hx.1 h_eq)
    rw [← probReal_univ (μ := Q), huniv, measureReal_def,
      measure_iUnion hdisj fun k ↦ measurableSet_singleton _,
      tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top Q _]
    rfl
  have hH_eq : (∫ y, hawkesMarkL1Norm f y ∂Q) = ∫ t in Ici 0, hawkesMeanKernel Q f t :=
    integral_hawkesMarkL1Norm_eq_setIntegral_Ici_hawkesMeanKernel hf hf₀ hf_int hH_int
  have hR_eq : (∫ s in Ici 0, hawkesResolvent Q f s) + 1 =
      (1 - ∫ y, hawkesMarkL1Norm f y ∂Q)⁻¹ := by
    rw [hH_eq, add_comm, ← one_div]
    exact one_add_setIntegral_Ici_hawkesResolvent hf hf₀ hFi hFlt
  have hlim_eq : (fun _ : Ω ↦ v * (c - m * ((∫ s in Ici 0, hawkesResolvent Q f s) + 1) *
      ∑ k : Fin K, (∫ ω, Z₀ 0 ω ∂P) * Q.real {x k})) =
      fun _ ↦ v * (c - (∫ ω, Z₀ 0 ω ∂P) * m / (1 - ∫ y, hawkesMarkL1Norm f y ∂Q)) := by
    ext _
    rw [← Finset.mul_sum, hQ_sum, mul_one, hR_eq, div_eq_mul_inv]
    ring
  rwa [hlim_eq] at hex

/-- **Theorem 4.6 (`(4.10)`)**: functional law of large numbers in probability
for the mark-weighted counting process $D^\varphi_t = \int_{(0, t]} \int_{\mathcal{X}} \varphi(x)\,
N(ds, dx)$: for any bounded measurable $\varphi : \mathcal{X} → \mathbb{R}$ and $v \ge 0$, under
$$\int_{\mathcal{X}} \left[\int_0^\infty \left(f(u, x) + \int_0^u R(u - r) f(r, x)\,dr\right)
  du\right]^2 \mathbb{Q}(dx) < \infty,$$
we have
$$T^{-1} D^\varphi_{Tv} \longrightarrow \varphi_{\mathbb{Q}} v m (\|R\|_{L^1} + 1)
  \quad \text{in } \mathbb{P} \text{ as } T \to \infty.$$ -/
theorem tendstoInMeasure_inv_mul_markWeightedCount [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hf_int : ∀ᵐ x ∂Q, IntegrableOn (fun t ↦ f (t, x)) (Ici 0))
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (htF : IntegrableOn (fun t ↦ t * hawkesMeanKernel Q f t) (Ici 0))
    (h : IsMarkedHawkesThinning P Q m f N 𝒩)
    {φ : 𝒳 → ℝ} (hφ : Measurable φ) (hφ_bdd : ∃ Cφ, ∀ x, |φ x| ≤ Cφ)
    (hassume : Integrable (fun x ↦
      (∫ u in Ici 0, (f (u, x) +
        halfLineConv (hawkesResolvent Q f) (fun r ↦ f (r, x)) u)) ^ 2) Q)
    {v : ℝ} (hv : 0 ≤ v) :
    TendstoInMeasure P (fun T ω ↦ T⁻¹ * markWeightedCount N φ (T * v) ω) atTop
      (fun _ ↦ (∫ x, φ x ∂Q) * v * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1)) := by
  let R := hawkesResolvent Q f
  let R1 := ∫ r in Ici 0, R r
  let φQ := ∫ x, φ x ∂Q
  let ψ_v := φQ * v * m * (R1 + 1)
  have hR₀ : ∀ r ≥ 0, 0 ≤ R r := fun r _ ↦ hawkesResolvent_nonneg Q f r
  have hRi : IntegrableOn R (Ici 0) := integrableOn_hawkesResolvent_Ici hf hf₀ hFi hFlt
  have hR1_nn : 0 ≤ R1 := setIntegral_nonneg measurableSet_Ici hR₀
  have hQ_univ : Q.real univ = 1 := by simp [Measure.real]
  rcases hφ_bdd with ⟨Cφ, hCφ⟩
  let Cφ₀ : ℝ := max Cφ 0
  have hCφ₀ : 0 ≤ Cφ₀ := le_max_right Cφ 0
  have hCφ' : ∀ x, |φ x| ≤ Cφ₀ := fun x ↦ (hCφ x).trans (le_max_left Cφ 0)
  have hH_int : Integrable (fun x ↦ (hawkesMarkL1Norm f x) ^ 2) Q := by
    refine hassume.mono' ((measurable_hawkesMarkL1Norm hf).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hf_int] with x hfx
    have hconv_nn (u : ℝ) : 0 ≤ halfLineConv R (fun r ↦ f (r, x)) u :=
      halfLineConv_nonneg hR₀ (fun r _ ↦ hf₀ r x) u
    have hconv_m : Measurable (halfLineConv R (fun r ↦ f (r, x))) := by
      have heq : halfLineConv R (fun r ↦ f (r, x)) =
          fun u ↦ ∫ r, (if 0 ≤ r ∧ r ≤ u then R r * f (u - r, x) else 0) ∂volume := by
        ext u; rw [halfLineConv_apply, ← integral_indicator measurableSet_Icc]
        congr 1; ext r; simp [indicator_apply, mem_Icc]
      have hind : Measurable (fun q : ℝ × ℝ ↦
          if 0 ≤ q.1 ∧ q.1 ≤ q.2 then R q.1 * f (q.2 - q.1, x) else 0) :=
        Measurable.ite
          ((measurableSet_Ici.preimage measurable_fst).inter
            (measurableSet_le measurable_fst measurable_snd))
          (((measurable_hawkesResolvent hf).comp measurable_fst).mul
            (hf.comp ((measurable_snd.sub measurable_fst).prodMk measurable_const)))
          measurable_const
      rw [heq]; exact hind.stronglyMeasurable.integral_prod_left'.measurable
    have hconv_int : IntegrableOn (halfLineConv R (fun r ↦ f (r, x))) (Ici 0) := by
      refine ⟨hconv_m.aestronglyMeasurable.restrict, ?_⟩
      rw [HasFiniteIntegral]
      simp_rw [Real.eNorm_eq_ofReal (hconv_nn _)]
      have hle_ton : (∫⁻ u in Ici 0, ENNReal.ofReal (halfLineConv R (fun r ↦ f (r, x)) u)) ≤
          (∫⁻ r in Ici 0, ENNReal.ofReal (f (r, x))) *
            ∫⁻ w in Ici 0, ENNReal.ofReal (R w) := by
        let G : ℝ × ℝ → ℝ≥0∞ := fun q ↦
          if q.1 ≤ q.2 then ENNReal.ofReal (R (q.2 - q.1)) * ENNReal.ofReal (f (q.1, x)) else 0
        have hG_m : Measurable G :=
          Measurable.ite (measurableSet_le measurable_fst measurable_snd)
            ((ENNReal.measurable_ofReal.comp
              ((measurable_hawkesResolvent hf).comp (measurable_snd.sub measurable_fst))).mul
              (ENNReal.measurable_ofReal.comp (hf.comp (measurable_fst.prodMk measurable_const))))
            measurable_const
        have hstep1 : (∫⁻ u in Ici 0, ENNReal.ofReal (halfLineConv R (fun r ↦ f (r, x)) u)) ≤
            ∫⁻ u in Ici 0, ∫⁻ r in Ici 0, G (r, u) := by
          refine setLIntegral_mono' measurableSet_Ici fun u _ ↦ ?_
          have hint_prod : IntegrableOn (fun r ↦ f (r, x) * R (u - r)) (Icc 0 u) := by
            obtain ⟨B, hB⟩ := hbdd
            have hB' : ∀ t y, f (t, y) ≤ max B 0 := fun t y ↦ (hB t y).trans (le_max_left B 0)
            let M_R : ℝ := max B 0 / (1 - ∫ w in Ici 0, hawkesMeanKernel Q f w)
            refine ((hfx.mono_set Icc_subset_Ici_self).bdd_mul (c := M_R)
              ((measurable_hawkesResolvent hf).comp
                (measurable_const.sub measurable_id)).aestronglyMeasurable.restrict
              (Eventually.of_forall fun r ↦ ?_)).congr (Eventually.of_forall fun r ↦ mul_comm _ _)
            rw [Function.comp_apply, Pi.sub_apply, Real.norm_eq_abs,
              abs_of_nonneg (hawkesResolvent_nonneg Q f _)]
            exact hawkesResolvent_le_of_bdd hf hf₀ hFi hFlt hB' _
          rw [halfLineConv_comm, halfLineConv_apply, ofReal_integral_eq_lintegral_ofReal hint_prod
            (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦
              mul_nonneg (hf₀ r x) (hR₀ (u - r) (sub_nonneg.mpr hr.2))),
            ← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Ici]
          refine lintegral_mono fun r ↦ ?_
          by_cases hru : r ≤ u
          · by_cases hr0 : 0 ≤ r
            · simp only [indicator_of_mem (mem_Icc.mpr ⟨hr0, hru⟩),
                indicator_of_mem (mem_Ici.mpr hr0), G, hru, ↓reduceIte,
                ENNReal.ofReal_mul (hf₀ r x), mul_comm, le_rfl]
            · rw [indicator_of_notMem (fun (h : r ∈ Icc 0 u) ↦ hr0 h.1)]; exact zero_le
          · rw [indicator_of_notMem (fun (h : r ∈ Icc 0 u) ↦ hru h.2)]; exact zero_le
        have hton : (∫⁻ u in Ici 0, ∫⁻ r in Ici 0, G (r, u)) =
            ∫⁻ r in Ici 0, ∫⁻ u in Ici 0, G (r, u) :=
          lintegral_lintegral_swap (μ := volume.restrict (Ici 0)) (ν := volume.restrict (Ici 0))
            (f := fun u r ↦ G (r, u)) (hG_m.comp measurable_swap).aemeasurable
        have hinner_r (r : ℝ) (hr : r ∈ Ici 0) :
            (∫⁻ u in Ici 0, G (r, u)) =
              ENNReal.ofReal (f (r, x)) * ∫⁻ w in Ici 0, ENNReal.ofReal (R w) := by
          have hsub_eq : (∫⁻ u in Ici 0, G (r, u)) = ∫⁻ u in Ici r, ENNReal.ofReal (R (u - r)) *
              ENNReal.ofReal (f (r, x)) := by
            rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici]
            refine lintegral_congr fun u ↦ ?_
            dsimp only [G]
            by_cases hr0 : 0 ≤ u
            · by_cases hru : r ≤ u
              · simp [mem_Ici.mpr hr0, mem_Ici.mpr hru, hru]
              · simp [mem_Ici.mpr hr0, show ¬ r ≤ u from hru]
            · have hru : ¬ r ≤ u := fun h ↦ hr0 (hr.trans h)
              simp [show ¬ 0 ≤ u from hr0, show ¬ r ≤ u from hru]
          rw [hsub_eq, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]
          congr 1
          rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ici,
            ← lintegral_add_right_eq_self
              (fun u ↦ (Ici r).indicator (fun w ↦ ENNReal.ofReal (R (w - r))) u) r]
          refine lintegral_congr fun u ↦ ?_
          by_cases hu0 : 0 ≤ u
          · have hru : r ≤ u + r := le_add_of_nonneg_left hu0
            simp only [Set.indicator_apply, mem_Ici, hru, hu0, ↓reduceIte, add_sub_cancel_right]
          · have hru : ¬ r ≤ u + r := fun h ↦ hu0 (by linarith)
            simp only [Set.indicator_apply, mem_Ici, hru, hu0, ↓reduceIte]
        have hRi_lt : (∫⁻ w in Ici 0, ENNReal.ofReal (R w)) < ⊤ := by
          have h1 : (∫⁻ w in Ici 0, ‖R w‖ₑ) < ⊤ := hRi.2
          refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun w hw ↦ ?_) h1
          rw [Real.eNorm_eq_ofReal (hR₀ w hw)]
        calc
          ∫⁻ u in Ici 0, ENNReal.ofReal (halfLineConv R (fun r ↦ f (r, x)) u)
              ≤ ∫⁻ u in Ici 0, ∫⁻ r in Ici 0, G (r, u) := hstep1
          _ = ∫⁻ r in Ici 0, ∫⁻ u in Ici 0, G (r, u) := hton
          _ = ∫⁻ r in Ici 0, ENNReal.ofReal (f (r, x)) *
                ∫⁻ w in Ici 0, ENNReal.ofReal (R w) :=
              setLIntegral_congr_fun measurableSet_Ici hinner_r
          _ = (∫⁻ r in Ici 0, ENNReal.ofReal (f (r, x))) *
                ∫⁻ w in Ici 0, ENNReal.ofReal (R w) :=
              lintegral_mul_const' _ _ hRi_lt.ne
      have hfx_lt : (∫⁻ r in Ici 0, ENNReal.ofReal (f (r, x))) < ⊤ := by
        have h1 : (∫⁻ r in Ici 0, ‖f (r, x)‖ₑ) < ⊤ := hfx.2
        simpa only [Real.eNorm_eq_ofReal (hf₀ _ x)] using h1
      have hRi_lt : (∫⁻ w in Ici 0, ENNReal.ofReal (R w)) < ⊤ := by
        have h1 : (∫⁻ w in Ici 0, ‖R w‖ₑ) < ⊤ := hRi.2
        refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ici fun w hw ↦ ?_) h1
        rw [Real.eNorm_eq_ofReal (hR₀ w hw)]
      exact hle_ton.trans_lt (ENNReal.mul_lt_top hfx_lt hRi_lt)
    have hH_le : hawkesMarkL1Norm f x ≤
        ∫ u in Ici 0, (f (u, x) + halfLineConv R (fun r ↦ f (r, x)) u) := by
      rw [hawkesMarkL1Norm_apply]
      exact setIntegral_mono_on hfx (hfx.add hconv_int) measurableSet_Ici fun u _ ↦
        le_add_of_nonneg_right (hconv_nn u)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (hawkesMarkL1Norm f x))]
    exact pow_le_pow_left₀ (hawkesMarkL1Norm_nonneg hf₀ x) hH_le 2
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hz : (fun T ω ↦ T⁻¹ * markWeightedCount N φ (T * 0) ω) = fun _ _ ↦ 0 := by
      ext T ω; simp [markWeightedCount_def]
    have hψ0 : (∫ x, φ x ∂Q) * 0 * m * ((∫ r in Ici 0, hawkesResolvent Q f r) + 1) = 0 := by
      ring
    rw [hz, hψ0]
    exact tendstoInMeasure_const_fun tendsto_const_nhds
  · let gφ : ℝ × 𝒳 → ℝ := fun p ↦ φ p.2
    have hgφ : Measurable gφ := hφ.comp measurable_snd
    have hCgφ : ∀ t x, |gφ (t, x)| ≤ Cφ₀ := fun _ x ↦ hCφ' x
    let E1 : ℝ → Ω → ℝ := fun T ω ↦
      T⁻¹ * (markWeightedCount N φ (T * v) ω -
        ∫ s in Ioc 0 (T * v), (∫ x, φ x ∂Q) * hawkesIntensityOfMeasure m f (N.pointMeasure ω) s)
    let E2 : ℝ → Ω → ℝ := fun T ω ↦
      φQ * (T⁻¹ * ((∫ s in Ioc 0 (T * v), hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) -
        ∫ ω', (∫ s in Ioc 0 (T * v), hawkesIntensityOfMeasure m f (N.pointMeasure ω') s) ∂P))
    let E3 : ℝ → ℝ := fun T ↦
      φQ * (T⁻¹ * (∫ ω', (∫ s in Ioc 0 (T * v),
        hawkesIntensityOfMeasure m f (N.pointMeasure ω') s) ∂P) -
        v * m * (R1 + 1))
    have hE1_lim : TendstoInMeasure P E1 atTop (fun _ ↦ 0) := by
      refine tendstoInMeasure_of_tendsto_integral_sq ?_ (fun T hT ↦ ?_)
      · have h_up : Tendsto (fun T : ℝ ↦ (Cφ₀ ^ 2 * m * (1 + R1) * v) * T⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
          ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
        have hiso := h.integral_sq_compensated_eq hm hf hf₀ hbdd (mul_nonneg hT.le hv_pos.le)
          (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
          (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s) hgφ hCgφ
        have heq_sq : (fun ω ↦ (E1 T ω - 0) ^ 2) = fun ω ↦ (T⁻¹) ^ 2 *
            ((∫ p in Ioc 0 (T * v) ×ˢ univ, gφ p ∂(N.pointMeasure ω)) -
              ∫ s in Ioc 0 (T * v), (∫ x, gφ (s, x) ∂Q) *
                hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ^ 2 := by
          ext ω; dsimp only [E1, gφ]; rw [markWeightedCount_def, sub_zero, mul_pow]
        rw [heq_sq, integral_const_mul, hiso]
        have hφ2_le : ∫ x, (φ x) ^ 2 ∂Q ≤ Cφ₀ ^ 2 := by
          have hi : Integrable (fun x ↦ (φ x) ^ 2) Q :=
            (integrable_const (Cφ₀ ^ 2)).mono' (hφ.pow_const 2).aestronglyMeasurable
              (Eventually.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (φ x)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hCφ' x) 2)
          calc
            ∫ x, (φ x) ^ 2 ∂Q ≤ ∫ _ : 𝒳, Cφ₀ ^ 2 ∂Q :=
                  integral_mono hi (integrable_const _) fun x ↦ by
                    rw [← sq_abs (φ x)]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hCφ' x) 2
            _ = Cφ₀ ^ 2 := by simp
        have hlam_aesm : AEStronglyMeasurable
            (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P)
            (volume.restrict (Ioc 0 (T * v))) := by
          have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
            @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
              inferInstance inferInstance inferInstance
              (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun q ↦ (𝒩 q.1, q.2))
              (measurable_hawkesIntensityCfg m hf hf₀)
              (Measurable.prodMk (h.isPoissonRandomMeasure.measurable.comp measurable_fst)
                measurable_snd)
          exact (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
            |>.restrict.congr
            (Eventually.of_forall fun s ↦ integral_congr_ae
              (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω s).symm))
        have hlam_int : IntegrableOn
            (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P)
            (Ioc 0 (T * v)) :=
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m * (1 + R1))).mono'
            hlam_aesm ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦
                hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
              exact h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
        have hinner_le : (∫ s in Ioc 0 (T * v), (∫ x, (gφ (s, x)) ^ 2 ∂Q) *
            ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) ≤
            Cφ₀ ^ 2 * (m * (1 + R1) * (T * v)) := by
          calc
            ∫ s in Ioc 0 (T * v), (∫ x, (φ x) ^ 2 ∂Q) *
                ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P
                ≤ ∫ _ in Ioc 0 (T * v), Cφ₀ ^ 2 * (m * (1 + R1)) :=
                  setIntegral_mono_on (hlam_int.const_mul (∫ x, (φ x) ^ 2 ∂Q))
                    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                    fun s _ ↦ mul_le_mul hφ2_le
                      (h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
                      (integral_nonneg fun _ ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)
                      (sq_nonneg _)
            _ = Cφ₀ ^ 2 * (m * (1 + R1) * (T * v)) := by
                  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                    ENNReal.toReal_ofReal (mul_nonneg hT.le hv_pos.le), smul_eq_mul]; ring
        calc
          (T⁻¹) ^ 2 * ∫ s in Ioc 0 (T * v), (∫ x, (gφ (s, x)) ^ 2 ∂Q) *
              ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P
              ≤ (T⁻¹) ^ 2 * (Cφ₀ ^ 2 * (m * (1 + R1) * (T * v))) :=
                mul_le_mul_of_nonneg_left hinner_le (sq_nonneg _)
          _ = (Cφ₀ ^ 2 * m * (1 + R1) * v) * T⁻¹ := by field_simp [hT.ne']
      · have hae := h.ae_compensated_integral_eq_poissonKabanovInt hm hf hf₀ hbdd hgφ hCgφ (T * v)
        let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
        let U := hawkesLiftedIntegrand m f gφ (T * v)
        have hU_pred := isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hgφ (T * v)
        obtain ⟨hL1, hL2⟩ := h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀
          (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
          (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s) hgφ hCgφ
        have hmem := (h.isPoissonRandomMeasure.memLp_poissonKabanovInt_two
          hU_pred hL1 hL2).integrable_sq
        have heq_sq : (fun ω ↦ (E1 T ω - 0) ^ 2) =ᵐ[P]
            fun ω ↦ (T⁻¹) ^ 2 * (poissonKabanovInt Λ U (𝒩 ω)) ^ 2 :=
          hae.mono fun ω hω ↦ by
            dsimp only [E1, gφ, Λ, U] at hω ⊢
            rw [markWeightedCount_def, sub_zero, mul_pow, hω]
        exact (hmem.const_mul ((T⁻¹) ^ 2)).congr heq_sq.symm
    have h_swap {T u : ℝ} (hT : 0 < T) (hu0 : 0 ≤ u) :
        (∫ ω', (∫ s in Ioc 0 (T * u),
          hawkesIntensityOfMeasure m f (N.pointMeasure ω') s) ∂P) =
          ∫ s in Ioc 0 (T * u),
            ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P := by
      have h1 := h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt
        MeasurableSet.univ (mul_nonneg hT.le hu0)
      rw [hQ_univ, one_mul] at h1
      have h2 := h.integral_compensatedCount_eq_zero hm hf hf₀ hbdd hFi hFlt
        MeasurableSet.univ (mul_nonneg hT.le hu0)
      simp_rw [compensatedCount_def, hQ_univ, one_mul] at h2
      rw [integral_sub (h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ
        (mul_nonneg hT.le hu0)) (by
          have hae_i : (fun ω' ↦ ∫ s in Ioc 0 (T * u),
              hawkesIntensityOfMeasure m f (N.pointMeasure ω') s) =ᵐ[P]
              fun ω' ↦ ∫ s in Ioc 0 (T * u), hawkesIntensityCfg m f (𝒩 ω') s :=
            h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω' hω' ↦
              setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hω' s
          have hcfg_m : Measurable (fun ω' ↦ ∫ s in Ioc 0 (T * u),
              hawkesIntensityCfg m f (𝒩 ω') s) := by
            have heq : (fun ω' ↦ ∫ s in Ioc 0 (T * u), hawkesIntensityCfg m f (𝒩 ω') s) =
                fun ω' ↦ ∫ s, (if 0 < s ∧ s ≤ T * u then
                  hawkesIntensityCfg m f (𝒩 ω') s else 0) ∂volume := by
              ext ω'; rw [← integral_indicator measurableSet_Ioc]; congr 1; ext s
              simp [indicator_apply, mem_Ioc]
            have hind : Measurable (fun q : ℝ × Ω ↦ if 0 < q.1 ∧ q.1 ≤ T * u then
                hawkesIntensityCfg m f (𝒩 q.2) q.1 else 0) :=
              Measurable.ite
                ((measurableSet_Ioi.preimage measurable_fst).inter
                  (measurableSet_le measurable_fst measurable_const))
                (@Measurable.comp (ℝ × Ω) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
                  inferInstance inferInstance inferInstance
                  (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun q ↦ (𝒩 q.2, q.1))
                  (measurable_hawkesIntensityCfg m hf hf₀)
                  ((h.isPoissonRandomMeasure.measurable.comp measurable_snd).prodMk
                    measurable_fst))
                measurable_const
            rw [heq]; exact hind.stronglyMeasurable.integral_prod_left'.measurable
          have hint_M1 := (h.integrable_and_memLp_compensatedCount hm hf hf₀ hbdd hFi hFlt
            MeasurableSet.univ (mul_nonneg hT.le hu0)).1
          refine ((h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ
            (mul_nonneg hT.le hu0)).add hint_M1.norm).mono'
            (hcfg_m.aestronglyMeasurable.congr hae_i.symm) (Eventually.of_forall fun ω' ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
            hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
          have hM_def : compensatedCount Q m f N (T * u) univ ω' =
              N.count (T * u) univ ω' -
                ∫ s in Ioc 0 (T * u), hawkesIntensityOfMeasure m f (N.pointMeasure ω') s := by
            rw [compensatedCount_def, hQ_univ, one_mul]
          dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
          linarith [neg_abs_le (compensatedCount Q m f N (T * u) univ ω')])
        ] at h2
      linarith [sub_eq_zero.mp h2]
    have h_diff {T : ℝ} (hT : 0 < T) (ω : Ω) : (∫ s in Ioc 0 (T * v),
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) -
        (∫ ω', (∫ s in Ioc 0 (T * v),
          hawkesIntensityOfMeasure m f (N.pointMeasure ω') s) ∂P) =
        centeredCount P N (T * v) univ ω - compensatedCount Q m f N (T * v) univ ω := by
      have hTv_nn : 0 ≤ T * v := mul_nonneg hT.le hv_pos.le
      have h_mean_eq : (∫ s in Ioc 0 (T * v),
          ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P) =
          ∫ ω', N.count (T * v) univ ω' ∂P := by
        have h1 := h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt
          MeasurableSet.univ hTv_nn
        rw [hQ_univ, one_mul] at h1
        exact h1.symm
      rw [h_swap hT hv_pos.le, h_mean_eq, centeredCount_def, compensatedCount_def, hQ_univ, one_mul]
      ring
    have h_E2_int {T : ℝ} (hT : 0 < T) : Integrable (fun ω ↦ (E2 T ω - 0) ^ 2) P := by
      have hTv_nn : 0 ≤ T * v := mul_nonneg hT.le hv_pos.le
      have h_n_int := h.integrable_sq_centeredCount hm hf hf₀ hbdd hf_int hFi hFlt hH_int
        MeasurableSet.univ hTv_nn
      have h_M_int : Integrable (fun ω ↦ (compensatedCount Q m f N (T * v) univ ω) ^ 2) P :=
        (h.integrable_and_memLp_compensatedCount hm hf hf₀ hbdd hFi hFlt
          MeasurableSet.univ hTv_nn).2.integrable_sq
      have h_c_aesm : AEStronglyMeasurable (fun ω ↦ centeredCount P N (T * v) univ ω) P := by
        have heq_c : (fun ω ↦ centeredCount P N (T * v) univ ω) =
            fun ω ↦ N.count (T * v) univ ω - ∫ ω', N.count (T * v) univ ω' ∂P :=
          funext (centeredCount_def P N (T * v) univ)
        rw [heq_c]
        exact ((h.integrable_count hm hf hf₀ hbdd hFi hFlt MeasurableSet.univ hTv_nn).sub
          (integrable_const _)).aestronglyMeasurable
      have hcross : Integrable (fun ω ↦
          centeredCount P N (T * v) univ ω * compensatedCount Q m f N (T * v) univ ω) P :=
        ((h_n_int.add h_M_int).const_mul (1 / 2 : ℝ)).mono'
          (h_c_aesm.mul
            (h.integrable_and_memLp_compensatedCount hm hf hf₀ hbdd hFi hFlt
              MeasurableSet.univ hTv_nn).1.aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]
            dsimp only [Pi.add_apply]
            have h2 := two_mul_le_add_sq (|centeredCount P N (T * v) univ ω|)
              (|compensatedCount Q m f N (T * v) univ ω|)
            rw [abs_mul]
            rw [sq_abs, sq_abs] at h2
            linarith)
      have heq : (fun ω ↦ (E2 T ω - 0) ^ 2) = fun ω ↦ (φQ * T⁻¹) ^ 2 *
          ((centeredCount P N (T * v) univ ω) ^ 2 -
            2 * centeredCount P N (T * v) univ ω * compensatedCount Q m f N (T * v) univ ω +
            (compensatedCount Q m f N (T * v) univ ω) ^ 2) := by
        ext ω; dsimp only [E2]; rw [sub_zero, h_diff hT]; ring
      rw [heq]
      refine (((h_n_int.sub (hcross.const_mul 2)).add h_M_int).const_mul
        ((φQ * T⁻¹) ^ 2)).congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.sub_apply, Pi.add_apply]
      ring
    have hE2_lim : TendstoInMeasure P E2 atTop (fun _ ↦ 0) := by
      refine tendstoInMeasure_of_tendsto_integral_sq ?_ (fun _ hT ↦ h_E2_int hT)
      let K_u : ℝ := 2 * (1 + R1 ^ 2) *
        (3 * (Q.real univ + Q.real univ ^ 2 * ∫ x, (hawkesMarkL1Norm f x) ^ 2 ∂Q +
          Q.real univ * (∫ w in Ici 0, hawkesMeanKernel Q f w) ^ 2) * m * (1 + R1))
      let C_E2 : ℝ := 2 * φQ ^ 2 * (K_u + Q.real univ * m * (1 + R1)) * v
      have h_up : Tendsto (fun T : ℝ ↦ C_E2 * T⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
      have hTv_nn : 0 ≤ T * v := mul_nonneg hT.le hv_pos.le
      have h_n_int := h.integrable_sq_centeredCount hm hf hf₀ hbdd hf_int hFi hFlt hH_int
        MeasurableSet.univ hTv_nn
      have h_M_int : Integrable (fun ω ↦ (compensatedCount Q m f N (T * v) univ ω) ^ 2) P :=
        (h.integrable_and_memLp_compensatedCount hm hf hf₀ hbdd hFi hFlt
          MeasurableSet.univ hTv_nn).2.integrable_sq
      calc
        ∫ ω, (E2 T ω - 0) ^ 2 ∂P
            ≤ ∫ ω, 2 * (φQ * T⁻¹) ^ 2 *
                ((centeredCount P N (T * v) univ ω) ^ 2 +
                  (compensatedCount Q m f N (T * v) univ ω) ^ 2) ∂P := by
              refine integral_mono (h_E2_int hT)
                ((h_n_int.add h_M_int).const_mul _) fun ω ↦ ?_
              dsimp only [E2]; rw [sub_zero, h_diff hT]
              have h2 := two_mul_le_add_sq (centeredCount P N (T * v) univ ω)
                (-(compensatedCount Q m f N (T * v) univ ω))
              nlinarith [sq_nonneg (centeredCount P N (T * v) univ ω +
                compensatedCount Q m f N (T * v) univ ω), sq_nonneg (φQ * T⁻¹)]
        _ = 2 * (φQ * T⁻¹) ^ 2 *
              ((∫ ω, (centeredCount P N (T * v) univ ω) ^ 2 ∂P) +
                ∫ ω, (compensatedCount Q m f N (T * v) univ ω) ^ 2 ∂P) := by
              rw [integral_const_mul, integral_add h_n_int h_M_int]
        _ ≤ 2 * (φQ * T⁻¹) ^ 2 *
              (K_u * (T * v) + Q.real univ * m * (1 + R1) * (T * v)) :=
              mul_le_mul_of_nonneg_left
                (add_le_add
                  (h.integral_sq_centeredCount_le hm hf hf₀ hbdd hf_int hFi hFlt hH_int
                    MeasurableSet.univ hTv_nn)
                  (h.integral_sq_compensatedCount_le hm hf hf₀ hbdd hFi hFlt
                    MeasurableSet.univ hTv_nn))
                (by positivity)
        _ = C_E2 * T⁻¹ := by dsimp only [C_E2]; field_simp [hT.ne']
    have hE3_lim : TendstoInMeasure P (fun T _ ↦ E3 T) atTop (fun _ ↦ 0) := by
      refine tendstoInMeasure_const_fun ?_
      have hb3 := h.tendsto_sSup_inv_mul_integral_intensity_sub hm hf hf₀ hbdd hFi hFlt htF
        hv_pos.le
      have h_at_v : Tendsto (fun T : ℝ ↦
          |T⁻¹ * (∫ ω', (∫ s in Ioc 0 (T * v),
            hawkesIntensityOfMeasure m f (N.pointMeasure ω') s) ∂P) -
            v * m * (R1 + 1)|) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb3
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
        rw [h_swap hT hv_pos.le]
        refine le_csSup ?_ ⟨v, ⟨hv_pos.le, le_rfl⟩, rfl⟩
        refine ⟨m * (1 + R1) * v + |v * m * (R1 + 1)|, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        have hlam_aesm : AEStronglyMeasurable
            (fun s ↦ ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P)
            (volume.restrict (Ioc 0 (T * u))) := by
          have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
            @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
              inferInstance inferInstance inferInstance
              (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun q ↦ (𝒩 q.1, q.2))
              (measurable_hawkesIntensityCfg m hf hf₀)
              (Measurable.prodMk (h.isPoissonRandomMeasure.measurable.comp measurable_fst)
                measurable_snd)
          exact (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable
            |>.restrict.congr
            (Eventually.of_forall fun s ↦ integral_congr_ae
              (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω' hω' ↦ (hω' s).symm))
        have hlam_int : IntegrableOn
            (fun s ↦ ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P)
            (Ioc 0 (T * u)) :=
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := m * (1 + R1))).mono'
            hlam_aesm ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω' ↦
                hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
              exact h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
        have h_le : ∫ s in Ioc 0 (T * u),
            ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P ≤
            m * (1 + R1) * (T * u) := by
          calc
            ∫ s in Ioc 0 (T * u), ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P
                ≤ ∫ _ in Ioc 0 (T * u), m * (1 + R1) :=
                  setIntegral_mono_on hlam_int
                    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
                    fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s
            _ = m * (1 + R1) * (T * u) := by
                  rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                    ENNReal.toReal_ofReal (mul_nonneg hT.le hu.1), smul_eq_mul, mul_comm]
        calc
          |T⁻¹ * (∫ s in Ioc 0 (T * u),
              ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P) -
              u * m * (R1 + 1)|
              ≤ |T⁻¹ * (∫ s in Ioc 0 (T * u),
                  ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P)| +
                  |u * m * (R1 + 1)| := abs_sub _ _
          _ ≤ m * (1 + R1) * v + |v * m * (R1 + 1)| := by
                rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hT.le)
                    (setIntegral_nonneg measurableSet_Ioc fun s _ ↦ integral_nonneg fun ω' ↦
                      hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)),
                  abs_of_nonneg (mul_nonneg (mul_nonneg hu.1 hm) (add_nonneg hR1_nn zero_le_one)),
                  abs_of_nonneg
                    (mul_nonneg (mul_nonneg hv_pos.le hm) (add_nonneg hR1_nn zero_le_one))]
                have h1 : T⁻¹ * (∫ s in Ioc 0 (T * u),
                    ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P) ≤
                    m * (1 + R1) * v := by
                  calc
                    T⁻¹ * (∫ s in Ioc 0 (T * u),
                        ∫ ω', hawkesIntensityOfMeasure m f (N.pointMeasure ω') s ∂P)
                        ≤ T⁻¹ * (m * (1 + R1) * (T * u)) :=
                          mul_le_mul_of_nonneg_left h_le (inv_nonneg.mpr hT.le)
                    _ = m * (1 + R1) * u := by field_simp [hT.ne']
                    _ ≤ m * (1 + R1) * v :=
                          mul_le_mul_of_nonneg_left hu.2
                            (mul_nonneg hm (add_nonneg zero_le_one hR1_nn))
                have h2 : u * m * (R1 + 1) ≤ v * m * (R1 + 1) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2 hm)
                    (add_nonneg hR1_nn zero_le_one)
                linarith
      have h_signed : Tendsto E3 atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun T ↦ ?_)
          (by simpa using Filter.Tendsto.const_mul |φQ| h_at_v)
        dsimp only [E3]; rw [Real.norm_eq_abs, abs_mul]
      exact h_signed
    have hsum12 := tendstoInMeasure_add hE1_lim hE2_lim
    have hsum123 := tendstoInMeasure_add hsum12 hE3_lim
    have hshift : TendstoInMeasure P
        (fun T ω ↦ (E1 T ω + E2 T ω + E3 T) + ψ_v) atTop (fun _ ↦ (0 + 0 + 0) + ψ_v) :=
      tendstoInMeasure_add hsum123 (tendstoInMeasure_const_fun tendsto_const_nhds)
    have h0_eq : (fun _ : Ω ↦ ((0 : ℝ) + 0 + 0) + ψ_v) = fun _ ↦ ψ_v := by ext _; ring
    rw [h0_eq] at hshift
    refine hshift.congr' (Eventually.of_forall fun T ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [E1, E2, E3, ψ_v, φQ]
    have h_int_const : (∫ s in Ioc 0 (T * v), (∫ x, φ x ∂Q) *
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) =
        (∫ x, φ x ∂Q) * ∫ s in Ioc 0 (T * v),
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) s :=
      integral_const_mul _ _
    rw [h_int_const]
    ring

end IsMarkedHawkesThinning

end CompoundFunctionalLaw

end Papers.arxiv_2510_24293
