module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Şengönül, "Tauberian Properties of
   Riesz Means for Sequences of Uncertain Variables", arXiv:2509.03756,
   https://arxiv.org/abs/2509.03756. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03756.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Monotone

/-!
# Foundational Lemmas for Sequences of Uncertain Variables

This module formalizes the foundational lemmas from Sections 2 and 3 of `arXiv:2509.03756`
(*Tauberian Properties of Riesz Means for Sequences of Uncertain Variables*, Mehmet Şengönül):

1. **Section 2 (`expectedValue_eq_liu_formula`)**: Equivalence of `expectedValue M ξ` with Liu's
   two-integral expected value operator `∫_0^∞ M(ξ ≥ r) dr - ∫_{-∞}^0 M(ξ ≤ r) dr`.
2. Measurability of Riesz transforms (`measurable_rieszTransform`) and Riesz inverses
   (`measurable_rieszInverse`).
3. **Lemma 3.1**: Generalized Markov / Chebyshev inequality for Orlicz functions
   (`orlicz_markov_ineq`).
4. **Lemma 3.2**: Borel–Cantelli lemma for countably subadditive uncertainty measures
   (`borel_cantelli`).
5. **Lemma 3.4 (Section 3, lines 381–386)**: Subsequence characterization of convergence in
   measure via uniformly almost sure convergence
   (`convMeasure_iff_forall_subseq_exists_convUnifAS`).

## Main declarations

- `Papers.arxiv_2509_03756.expectedValue_eq_liu_formula`: Liu's two-integral representation of
  `expectedValue M ξ` on uncertainty spaces.
- `Papers.arxiv_2509_03756.measurable_rieszTransform`, `measurable_rieszInverse`: measurability
  of Riesz means and their inverses.
- `Papers.arxiv_2509_03756.orlicz_markov_ineq`: Lemma 3.1, bounding
  `M {γ | t ≤ |ξ γ|}` by `E[φ(|ξ|)] / φ(t)` for any Orlicz function `φ` and `t > 0`.
- `Papers.arxiv_2509_03756.markov_ineq`: specialization of Lemma 3.1 to `φ(x) = x`.
- `Papers.arxiv_2509_03756.borel_cantelli`: Lemma 3.2, Borel–Cantelli
  lemma for countably subadditive uncertainty measures.
- `Papers.arxiv_2509_03756.convMeasure_iff_forall_subseq_exists_convUnifAS`: Lemma 3.4,
  characterizing `ConvMeasure M ξs ξ` via uniformly almost sure convergent sub-subsequences.

## Source correspondence

- `Riesz_uncertain_variables.tex` (Section 2, lines 74–78;
  Section 3, lines 183–191, 253–298, and 381–386; Lemma 3.3 is addressed in
  `ErrataCounterexamples.lean`)
-/

public section

open Filter Set MeasureTheory PaperLib
open scoped Topology

namespace Papers.arxiv_2509_03756

section LiuExpectation

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Section 2 (lines 74–78)**: For any measurable uncertain variable `ξ : Γ → ℝ` on an
uncertainty space `(Γ, L, M)`, `expectedValue M ξ` coincides with Liu's two-integral formula
`(∫ r in Ioi 0, M {γ | r ≤ ξ γ}) - ∫ r in Iic 0, M {γ | ξ γ ≤ r}`. -/
theorem expectedValue_eq_liu_formula {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {ξ : Γ → ℝ} (hξ : Measurable ξ) :
    expectedValue M ξ =
      (∫ r in Ioi (0 : ℝ), M {γ | r ≤ ξ γ}) - ∫ r in Iic (0 : ℝ), M {γ | ξ γ ≤ r} := by
  rw [expectedValue_def, choquetIntegral_def, sub_eq_add_neg, ← integral_neg]
  congr 1
  have h_mono : Monotone (fun t : ℝ ↦ M {γ | ξ γ ≤ t}) := fun s t hst ↦
    hM.mono (measurableSet_le hξ measurable_const) (measurableSet_le hξ measurable_const)
      fun _ hγ ↦ hγ.trans hst
  refine setIntegral_congr_ae measurableSet_Iic ?_
  filter_upwards [ae_iff.mpr (h_mono.countable_not_continuousAt.measure_zero volume)] with t ht _
  have h_compl : {γ : Γ | t ≤ ξ γ}ᶜ = {γ : Γ | ξ γ < t} := by ext γ; simp
  have h_dual := hM.measure_compl (A := {γ | t ≤ ξ γ}) (measurableSet_le measurable_const hξ)
  rw [h_compl] at h_dual
  have h_lt_eq_le : M {γ | ξ γ < t} = M {γ | ξ γ ≤ t} := by
    have h_le : M {γ | ξ γ < t} ≤ M {γ | ξ γ ≤ t} :=
      hM.mono (measurableSet_lt hξ measurable_const) (measurableSet_le hξ measurable_const)
        fun _ hγ ↦ by
          simp only [mem_ofPred_eq] at hγ ⊢
          exact hγ.le
    have h_seq : Tendsto (fun n : ℕ ↦ t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    have h_lim : Tendsto (fun n : ℕ ↦ M {γ | ξ γ ≤ t - 1 / ((n : ℝ) + 1)}) atTop
        (𝓝 (M {γ | ξ γ ≤ t})) :=
      ht.tendsto.comp h_seq
    have h_ge : M {γ | ξ γ ≤ t} ≤ M {γ | ξ γ < t} := by
      refine le_of_tendsto_of_tendsto h_lim tendsto_const_nhds (Eventually.of_forall fun n ↦ ?_)
      refine hM.mono (measurableSet_le hξ measurable_const) (measurableSet_lt hξ measurable_const)
        fun γ hγ ↦ ?_
      simp only [mem_ofPred_eq] at hγ ⊢
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact le_antisymm h_le h_ge
  linarith [hM.measure_univ, h_dual, h_lt_eq_le]

end LiuExpectation

section Measurability

variable {Γ : Type*} [MeasurableSpace Γ]

/-- Every Riesz transform `rieszTransform p ξs n` of a sequence of measurable uncertain
variables is measurable. -/
theorem measurable_rieszTransform (p : ℕ → ℝ) {ξs : ℕ → Γ → ℝ}
    (hξs : ∀ k : ℕ, Measurable (ξs k)) (n : ℕ) :
    Measurable (rieszTransform p ξs n) := by
  have h_eq : rieszTransform p ξs n =
      fun γ ↦ (rieszPartialSum p n)⁻¹ * ∑ k ∈ Finset.range n, p k * ξs k γ := by
    ext γ
    exact rieszTransform_eq_inv_mul_sum p ξs n γ
  rw [h_eq]
  refine measurable_const.mul (Finset.measurable_sum (Finset.range n) fun k _ ↦ ?_)
  exact measurable_const.mul (hξs k)

/-- Every entry `rieszInverse p ηs k` of the inverse Riesz transform of a sequence of measurable
uncertain variables is measurable. -/
theorem measurable_rieszInverse (p : ℕ → ℝ) {ηs : ℕ → Γ → ℝ}
    (hηs : ∀ k : ℕ, Measurable (ηs k)) (k : ℕ) :
    Measurable (rieszInverse p ηs k) := by
  cases k with
  | zero => exact hηs 0
  | succ k =>
    have h_eq : rieszInverse p ηs (k + 1) =
        fun γ ↦ (rieszPartialSum p (k + 2) * ηs (k + 1) γ -
          rieszPartialSum p (k + 1) * ηs k γ) / p (k + 1) := by
      ext γ
      exact rieszInverse_succ p ηs k γ
    rw [h_eq]
    exact ((measurable_const.mul (hηs (k + 1))).sub
      (measurable_const.mul (hηs k))).div_const _

end Measurability

/-! ### Lemma 3.1: Orlicz Markov / Chebyshev Inequality -/

section Markov

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Lemma 3.1**: Let `ξ : Γ → ℝ` be an uncertain variable on an uncertainty
space `(Γ, L, M)` and let `φ` be an Orlicz function (`MusielakOrliczSeq.OrliczFun`). If
`r ↦ M {γ | r ≤ φ |ξ γ|}` is integrable on `(0, ∞)`, then for every `t > 0`,
`M {γ | t ≤ |ξ γ|} ≤ expectedValue M (fun γ ↦ φ |ξ γ|) / φ t`. -/
theorem orlicz_markov_ineq {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    (φ : MusielakOrliczSeq.OrliczFun) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hInt : IntegrableOn (fun r : ℝ ↦ M {γ | r ≤ φ |ξ γ|}) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    M {γ | t ≤ |ξ γ|} ≤ expectedValue M (fun γ ↦ φ |ξ γ|) / φ t := by
  have hφ_cont : Continuous (fun x : ℝ ↦ φ |x|) :=
    φ.continuousOn.comp_continuous continuous_abs (fun _ ↦ abs_nonneg _)
  have hY_meas : Measurable (fun γ ↦ φ |ξ γ|) := hφ_cont.measurable.comp hξ
  have hY_nonneg : ∀ γ, 0 ≤ φ |ξ γ| := fun γ ↦ φ.nonneg (abs_nonneg _)
  have h_markov := hM.mul_measure_le_choquetIntegral hY_meas hY_nonneg hInt (t := φ t)
    (φ.pos_of_pos ht)
  have h_sub : {γ | t ≤ |ξ γ|} ⊆ {γ | φ t ≤ φ |ξ γ|} := by
    intro γ hγ
    exact φ.monotoneOn ht.le (abs_nonneg _) hγ
  have h_mono : M {γ | t ≤ |ξ γ|} ≤ M {γ | φ t ≤ φ |ξ γ|} :=
    hM.mono (measurableSet_le measurable_const hξ.norm)
      (measurableSet_le measurable_const hY_meas) h_sub
  have h_mul : φ t * M {γ | t ≤ |ξ γ|} ≤ expectedValue M (fun γ ↦ φ |ξ γ|) :=
    (mul_le_mul_of_nonneg_left h_mono (φ.pos_of_pos ht).le).trans h_markov
  exact (le_div_iff₀' (φ.pos_of_pos ht)).mpr h_mul

/-- Specialization of Lemma 3.1 to `φ(x) = x`: for `t > 0`,
`M {γ | t ≤ |ξ γ|} ≤ expectedValue M (fun γ ↦ |ξ γ|) / t`. -/
theorem markov_ineq {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hInt : IntegrableOn (fun r : ℝ ↦ M {γ | r ≤ |ξ γ|}) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    M {γ | t ≤ |ξ γ|} ≤ expectedValue M (fun γ ↦ |ξ γ|) / t := by
  have h := orlicz_markov_ineq hM (MusielakOrliczSeq.OrliczFun.power 1 le_rfl) hξ
    (by simpa [MusielakOrliczSeq.OrliczFun.power_apply] using hInt) ht
  simpa [MusielakOrliczSeq.OrliczFun.power_apply] using h

end Markov

/-! ### Lemma 3.2: Borel–Cantelli Lemma -/

section BorelCantelli

variable {Γ : Type*} [MeasurableSpace Γ]

/-- **Lemma 3.2**: Borel–Cantelli lemma for countably subadditive uncertainty
measures. If `∑' n, M (E n)` converges, then `M (⋂ m, ⋃ n ≥ m, E n) = 0`. -/
theorem borel_cantelli {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M) (E : ℕ → Set Γ)
    (hE : ∀ n, MeasurableSet (E n)) (hsum : Summable (fun n ↦ M (E n))) :
    M (⋂ m, ⋃ n ≥ m, E n) = 0 :=
  hM.borel_cantelli E hE hsum

end BorelCantelli

/-! ### Lemma 3.4: Subsequence Criterion for Convergence in Measure -/

section SubsequenceCriterion

variable {Γ : Type*} [MeasurableSpace Γ]

private lemma exists_strictMono_measure_le {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {ηs : ℕ → Γ → ℝ} (hηs : ∀ n, Measurable (ηs n)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hconv : ConvMeasure M ηs ξ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ k : ℕ, M {γ | (1 / (k + 1 : ℝ)) ≤ |ηs (ψ k) γ - ξ γ|} ≤ (1 / 2 : ℝ) ^ k := by
  have h_step : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N,
      M {γ | (1 / (k + 1 : ℝ)) ≤ |ηs m γ - ξ γ|} ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have hδ : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hconv (1 / (k + 1 : ℝ)) hε)) ((1 / 2 : ℝ) ^ k) hδ
    refine ⟨N, fun m hm ↦ ?_⟩
    have hdist := hN m hm
    have hmeas : MeasurableSet {γ | (1 / (k + 1 : ℝ)) ≤ |ηs m γ - ξ γ|} :=
      measurableSet_le measurable_const ((hηs m).sub hξ).norm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hmeas)] at hdist
    exact hdist.le
  choose N hN using h_step
  let ψ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hψ_mono : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (le_max_left _ _)
  have hψ_ge : ∀ k : ℕ, N k ≤ ψ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  exact ⟨ψ, hψ_mono, fun k ↦ hN k (ψ k) (hψ_ge k)⟩

private lemma convMeasure_imp_convUnifAS_subseq {M : Set Γ → ℝ} (hM : IsUncertaintyMeasure M)
    {ηs : ℕ → Γ → ℝ} (hηs : ∀ n, Measurable (ηs n)) {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hconv : ConvMeasure M ηs ξ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ConvUnifAS M (fun k ↦ ηs (ψ k)) ξ := by
  obtain ⟨ψ, hψ_mono, hψ_bound⟩ := exists_strictMono_measure_le hM hηs hξ hconv
  let B : ℕ → Set Γ := fun j ↦ {γ | (1 / (j + 1 : ℝ)) ≤ |ηs (ψ j) γ - ξ γ|}
  have hB_meas : ∀ j, MeasurableSet (B j) := fun j ↦
    measurableSet_le measurable_const ((hηs (ψ j)).sub hξ).norm
  have h_geom : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hB_sum : Summable (fun j : ℕ ↦ M (B j)) :=
    Summable.of_nonneg_of_le (fun j ↦ hM.nonneg (hB_meas j)) hψ_bound h_geom
  let E : ℕ → Set Γ := fun k ↦ ⋃ j : ℕ, B (j + k)
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    MeasurableSet.iUnion fun j ↦ hB_meas (j + k)
  have hE_le : ∀ k : ℕ, M (E k) ≤ ∑' j : ℕ, M (B (j + k)) := fun k ↦
    hM.measure_iUnion_le (fun j ↦ B (j + k)) (fun j ↦ hB_meas (j + k))
      ((summable_nat_add_iff k).mpr hB_sum)
  have h_tail : Tendsto (fun k : ℕ ↦ ∑' j : ℕ, M (B (j + k))) atTop (nhds 0) := by
    have h_eq : (fun k : ℕ ↦ ∑' j : ℕ, M (B (j + k))) =
        fun k : ℕ ↦ (∑' i : ℕ, M (B i)) - ∑ i ∈ Finset.range k, M (B i) := by
      ext k
      linarith [hB_sum.sum_add_tsum_nat_add k]
    rw [h_eq]
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' i : ℕ, M (B i))).sub hB_sum.hasSum.tendsto_sum_nat
  have hE_tendsto : Tendsto (fun k ↦ M (E k)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_tail
      (fun k ↦ hM.nonneg (hE_meas k)) hE_le
  refine ⟨ψ, hψ_mono, E, hE_meas, hE_tendsto, ?_⟩
  intro k ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨k + N₀, fun n hn γ hγ ↦ ?_⟩
  have hγ_not : γ ∉ B ((n - k) + k) := fun hmem ↦
    hγ (mem_iUnion.mpr ⟨n - k, hmem⟩)
  rw [Nat.sub_add_cancel (le_trans (Nat.le_add_right k N₀) hn)] at hγ_not
  simp only [B, mem_ofPred_eq, not_le] at hγ_not
  have h_inv : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have h2 : (N₀ : ℝ) ≤ (n : ℝ) + 1 := by
      have : N₀ ≤ n := le_trans (Nat.le_add_left N₀ k) hn
      exact_mod_cast Nat.le_succ_of_le this
    nlinarith
  exact hγ_not.trans h_inv

private lemma convMeasure_of_forall_subseq_exists_convUnifAS {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {ξs : ℕ → Γ → ℝ} (hξs : ∀ n, Measurable (ξs n))
    {ξ : Γ → ℝ} (hξ : Measurable ξ)
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ConvUnifAS M (fun k ↦ ξs (φ (ψ k))) ξ) :
    ConvMeasure M ξs ξ := by
  intro ε hε
  rw [Metric.tendsto_atTop]
  by_contra h_not
  push Not at h_not
  obtain ⟨δ, hδ, h_inf⟩ := h_not
  have h_step : ∀ k : ℕ, ∃ n ≥ k, δ ≤ M {γ | ε ≤ |ξs n γ - ξ γ|} := by
    intro k
    obtain ⟨n, hnk, hn⟩ := h_inf k
    have hmeas : MeasurableSet {γ | ε ≤ |ξs n γ - ξ γ|} :=
      measurableSet_le measurable_const ((hξs n).sub hξ).norm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg hmeas)] at hn
    exact ⟨n, hnk, hn⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (h_step 0))
    fun k prev ↦ Classical.choose (h_step (prev + 1))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    exact (Classical.choose_spec (h_step (φ k + 1))).1
  have hφ_ge : ∀ k : ℕ, δ ≤ M {γ | ε ≤ |ξs (φ k) γ - ξ γ|} := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (h_step 0)).2
    | succ k => exact (Classical.choose_spec (h_step (φ k + 1))).2
  obtain ⟨ψ, hψ_mono, E, hE_meas, hE_tendsto, hE_unif⟩ := hsub φ hφ_mono
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hE_tendsto) (δ / 2) (by linarith)
  have hEK : M (E K) < δ / 2 := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM.nonneg (hE_meas K))] at h1
    exact h1
  obtain ⟨N, hN⟩ := hE_unif K ε hε
  have h_sub_EK : {γ | ε ≤ |ξs (φ (ψ N)) γ - ξ γ|} ⊆ E K := by
    intro γ hγ
    by_contra hγ_not
    exact not_lt_of_ge hγ (hN N le_rfl γ hγ_not)
  have h_le_EK : M {γ | ε ≤ |ξs (φ (ψ N)) γ - ξ γ|} ≤ M (E K) :=
    hM.mono (measurableSet_le measurable_const ((hξs (φ (ψ N))).sub hξ).norm)
      (hE_meas K) h_sub_EK
  linarith [hφ_ge (ψ N)]

/-- **Lemma 3.4 (Section 3, lines 381–386)**: A sequence `(ξ_n)` of uncertain variables converges
in measure to `ξ` if and only if every subsequence `(ξ_{φ(n)})` admits a further subsequence
`(ξ_{φ(ψ(k))})` that converges uniformly almost surely to `ξ`. -/
theorem convMeasure_iff_forall_subseq_exists_convUnifAS {M : Set Γ → ℝ}
    (hM : IsUncertaintyMeasure M) {ξs : ℕ → Γ → ℝ} (hξs : ∀ n, Measurable (ξs n))
    {ξ : Γ → ℝ} (hξ : Measurable ξ) :
    ConvMeasure M ξs ξ ↔
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ConvUnifAS M (fun k ↦ ξs (φ (ψ k))) ξ := by
  constructor
  · intro hconv φ hφ
    have hconv_sub : ConvMeasure M (fun m ↦ ξs (φ m)) ξ := fun ε hε ↦
      (hconv ε hε).comp hφ.tendsto_atTop
    exact convMeasure_imp_convUnifAS_subseq hM (fun m ↦ hξs (φ m)) hξ hconv_sub
  · exact convMeasure_of_forall_subseq_exists_convUnifAS hM hξs hξ

end SubsequenceCriterion

end Papers.arxiv_2509_03756
