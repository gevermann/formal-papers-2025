module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Matvei Zhukov, "Sharp
   constants relating the sub-Gaussian norm and the sub-Gaussian parameter", arXiv:2507.05928,
   https://arxiv.org/abs/2507.05928, DOI: https://doi.org/10.1214/26-ecp761. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_05928.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.MetricSpace.Sequences
import Papers.arxiv_2507_05928.Compactness
import Papers.arxiv_2507_05928.ExtremalElements
import Papers.arxiv_2507_05928.NoMaxOnH3

/-!
# Reduction of the MGF Supremum to Finitely Supported and Binary Laws

Formalizes Lemma 2.7 and Proposition 2.1 of Leskelä and Zhukov: for every $s \in \mathbb{R}$, the
supremum $\sup_{\mu \in \mathcal{H}} M_\mu(s)$ is attained first on
$\mathcal{H}_2 \cup \mathcal{H}_3$ via Krein–Milman extreme-point reduction, and subsequently on
the binary stratum $\mathcal{H}_2$ by ruling out $\mathcal{H}_3$ via Lemma 2.8, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_05928.isClosed_union_finiteSupportMomentSet_three`,
  `Papers.arxiv_2507_05928.not_isClosed_finiteSupportMomentSet_three`: Weak closedness of
  $\mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ and non-closedness of $\mathcal{H}_3$ in
  `ProbabilityMeasure ℝ`.
* `Papers.arxiv_2507_05928.exists_isMaxOn_measureMGF_union_finiteSupportMomentSet_three`:
  Attainment of the maximum of `fun μ ↦ measureMGF μ s` on `momentSet` at some element of
  $\mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ via Krein–Milman.
* `Papers.arxiv_2507_05928.exists_mem_finiteSupportMomentSet_two_or_three_isMaxOn_measureMGF`,
  `Papers.arxiv_2507_05928.exists_mem_finiteSupportMomentSet_two_or_three_measureMGF_eq_sSup`:
  Lemma 2.7, reducing the MGF supremum on $\mathcal{H}$ to
  $\mathcal{H}_2 \cup \mathcal{H}_3$.
* `Papers.arxiv_2507_05928.exists_mem_finiteSupportMomentSet_two_isMaxOn_measureMGF`,
  `Papers.arxiv_2507_05928.exists_mem_finiteSupportMomentSet_two_measureMGF_eq_sSup`:
  Proposition 2.1, reducing the MGF supremum on $\mathcal{H}$
  to centered binary laws $\mathcal{H}_2$.

## Source correspondence

`Paper.tex` (`arXiv:2507.05928v1`):
* `\label{the:ReductionToFinite}` (Lemma 2.7):
  `exists_mem_finiteSupportMomentSet_two_or_three_isMaxOn_measureMGF`,
  `exists_mem_finiteSupportMomentSet_two_or_three_measureMGF_eq_sSup`.
* `\label{sec:ReductionToBinaryDistributions}` (`Paper.tex:802`):
  `not_isClosed_finiteSupportMomentSet_three`.
* `\label{the:ReductionToBinary}` (Proposition 2.1):
  `exists_mem_finiteSupportMomentSet_two_isMaxOn_measureMGF`,
  `exists_mem_finiteSupportMomentSet_two_measureMGF_eq_sSup`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2507_05928

/-! ### Weak closedness of $\mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ -/

section ClosedUnionThree

private lemma integral_fintype_sum_three {f : ℝ → ℝ} {μ : Fin 3 → Measure ℝ}
    (hf : ∀ i, Integrable f (μ i)) : ∫ x, f x ∂(∑ i, μ i) = ∑ i, ∫ x, f x ∂(μ i) := by
  have hsum : Integrable f (Measure.sum μ) :=
    integrable_sum_measure hf (hasSum_fintype _).summable
  rw [← Measure.sum_fintype, integral_sum_measure hsum, tsum_fintype]

private lemma exists_three_atom_repr_of_mem_union
    {μ : ProbabilityMeasure ℝ}
    (hμ : μ ∈ finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3) :
    ∃ p x : Fin 3 → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 3, p i = 1) ∧
      (∑ i : Fin 3, p i * Real.exp (x i ^ 2) ≤ 2) ∧
      (μ : Measure ℝ) = ∑ i : Fin 3, ENNReal.ofReal (p i) • Measure.dirac (x i) := by
  have hμ_mem : μ ∈ momentSet := by
    rcases hμ with (h1 | h2) | h3
    · exact h1.1
    · exact h2.1
    · exact h3.1
  have huniv_eq : ∀ {m : ℕ} (q : Fin m → ℝ) (y : Fin m → ℝ),
      (∀ i, 0 ≤ q i) →
      (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (q i) • Measure.dirac (y i) →
      ∑ i : Fin m, q i = 1 := by
    intro m q y hq hsum
    have h1 : (μ : Measure ℝ) Set.univ = 1 := measure_univ
    rw [hsum] at h1
    simp only [sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one] at h1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq i)] at h1
    have hone : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
    rw [hone, ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ ↦ hq i) zero_le_one] at h1
    exact h1
  have hexp_le : ∀ {m : ℕ} (q : Fin m → ℝ) (y : Fin m → ℝ),
      (∀ i, 0 ≤ q i) →
      (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (q i) • Measure.dirac (y i) →
      ∑ i : Fin m, q i * Real.exp (y i ^ 2) ≤ 2 := by
    intro m q y hq hsum
    have h2 : ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (z ^ 2)) ∂(μ : Measure ℝ) ≤ 2 := hμ_mem.1
    rw [hsum, lintegral_finsetSum_measure] at h2
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at h2
    simp_rw [← ENNReal.ofReal_mul (hq _)] at h2
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (hq i) (Real.exp_pos _).le)] at h2
    have htwo : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [htwo, ENNReal.ofReal_le_ofReal_iff zero_le_two] at h2
    exact h2
  rcases hμ with (h1 | h2) | h3
  · obtain ⟨_, q, y, _, hq, hsum⟩ := mem_finiteSupportMomentSet_iff.mp h1
    have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ (hq i).le
    have hq_sum := huniv_eq q y hq_nn hsum
    have hq_exp := hexp_le q y hq_nn hsum
    refine ⟨![q 0, 0, 0], ![y 0, 0, 0], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hq_nn 0]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, add_zero]
      simpa [Fin.sum_univ_one] using hq_sum
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, zero_mul, add_zero]
      simpa [Fin.sum_univ_one] using hq_exp
    · rw [hsum, Fin.sum_univ_one, Fin.sum_univ_three]
      simp [ENNReal.ofReal_zero]
  · obtain ⟨_, q, y, _, hq, hsum⟩ := mem_finiteSupportMomentSet_iff.mp h2
    have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ (hq i).le
    have hq_sum := huniv_eq q y hq_nn hsum
    have hq_exp := hexp_le q y hq_nn hsum
    refine ⟨![q 0, q 1, 0], ![y 0, y 1, 0], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hq_nn 0, hq_nn 1]
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      simpa [Fin.sum_univ_two] using hq_sum
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two]
      simpa [Fin.sum_univ_two] using hq_exp
    · rw [hsum, Fin.sum_univ_two, Fin.sum_univ_three]
      simp [ENNReal.ofReal_zero]
  · obtain ⟨_, q, y, _, hq, hsum⟩ := mem_finiteSupportMomentSet_iff.mp h3
    have hq_nn : ∀ i, 0 ≤ q i := fun i ↦ (hq i).le
    exact ⟨q, y, hq_nn, huniv_eq q y hq_nn hsum, hexp_le q y hq_nn hsum, hsum⟩

private lemma exists_subseq_atom_tendsto {p x : ℕ → ℝ}
    (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (hexp : ∀ n, p n * Real.exp (x n ^ 2) ≤ 2) :
    ∃ (q y : ℝ) (ψ : ℕ → ℕ), 0 ≤ q ∧ StrictMono ψ ∧
      Tendsto (fun k ↦ p (ψ k)) atTop (𝓝 q) ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto (fun k ↦ p (ψ k) * f (x (ψ k))) atTop (𝓝 (q * f y)) := by
  by_cases hpos : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ n in atTop, δ ≤ p n
  · obtain ⟨δ, hδ, hfreq⟩ := hpos
    obtain ⟨φ₀, hφ₀_mono, hφ₀_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
    let R : ℝ := √(max 0 (Real.log (2 / δ)))
    have hx_bdd : ∀ k : ℕ, x (φ₀ k) ∈ Set.Icc (-R) R := by
      intro k
      have hk := hφ₀_ge k
      have hexp_le : Real.exp (x (φ₀ k) ^ 2) ≤ 2 / δ := by
        rw [le_div_iff₀ hδ]
        calc Real.exp (x (φ₀ k) ^ 2) * δ ≤ Real.exp (x (φ₀ k) ^ 2) * p (φ₀ k) :=
              mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le
          _ = p (φ₀ k) * Real.exp (x (φ₀ k) ^ 2) := mul_comm _ _
          _ ≤ 2 := hexp (φ₀ k)
      have hsq_le : x (φ₀ k) ^ 2 ≤ R ^ 2 := by
        have hlog : x (φ₀ k) ^ 2 ≤ Real.log (2 / δ) :=
          (Real.le_log_iff_exp_le (div_pos zero_lt_two hδ)).mpr hexp_le
        rw [Real.sq_sqrt (le_max_left _ _)]
        exact hlog.trans (le_max_right _ _)
      have habs_le : |x (φ₀ k)| ≤ R := by
        have h1 : |x (φ₀ k)| ^ 2 ≤ R ^ 2 := by rwa [sq_abs]
        nlinarith [abs_nonneg (x (φ₀ k)), Real.sqrt_nonneg (max 0 (Real.log (2 / δ)))]
      exact abs_le.mp habs_le
    obtain ⟨q, hq_mem, ψ₁, hψ₁_mono, hq_lim⟩ :=
      tendsto_subseq_of_bounded (Metric.isBounded_Icc (0 : ℝ) 1)
        (fun k ↦ ⟨hp0 (φ₀ k), hp1 (φ₀ k)⟩)
    rw [closure_Icc] at hq_mem
    obtain ⟨y, _, ψ₂, hψ₂_mono, hy_lim⟩ :=
      tendsto_subseq_of_bounded (Metric.isBounded_Icc (-R) R) (fun k ↦ hx_bdd (ψ₁ k))
    refine ⟨q, y, φ₀ ∘ ψ₁ ∘ ψ₂, hq_mem.1, hφ₀_mono.comp (hψ₁_mono.comp hψ₂_mono), ?_, ?_⟩
    · exact hq_lim.comp hψ₂_mono.tendsto_atTop
    · intro f
      have hq' : Tendsto (fun k ↦ p ((φ₀ ∘ ψ₁ ∘ ψ₂) k)) atTop (𝓝 q) :=
        hq_lim.comp hψ₂_mono.tendsto_atTop
      have hf' : Tendsto (fun k ↦ f (x ((φ₀ ∘ ψ₁ ∘ ψ₂) k))) atTop (𝓝 (f y)) :=
        (f.continuous.tendsto y).comp hy_lim
      exact hq'.mul hf'
  · push Not at hpos
    have hp_zero : Tendsto p atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hpos ε hε] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hp0 n)]
      exact hn
    refine ⟨0, 0, id, le_rfl, strictMono_id, hp_zero, fun f ↦ ?_⟩
    rw [zero_mul, Metric.tendsto_nhds]
    intro ε hε
    have hnorm1 : 0 < ‖f‖ + 1 := by positivity
    filter_upwards [hpos (ε / (‖f‖ + 1)) (div_pos hε hnorm1)] with n hn
    dsimp only [id_eq]
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (hp0 n)]
    calc p n * |f (x n)| ≤ p n * ‖f‖ :=
          mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (x n)) (hp0 n)
      _ ≤ p n * (‖f‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (hp0 n)
      _ < (ε / (‖f‖ + 1)) * (‖f‖ + 1) := mul_lt_mul_of_pos_right hn hnorm1
      _ = ε := div_mul_cancel₀ ε hnorm1.ne'

private lemma eq_sum_dirac_three_of_measure_compl_range_eq_zero {y : Fin 3 → ℝ}
    (μ : ProbabilityMeasure ℝ) (hμ_mem : μ ∈ momentSet)
    (h : (μ : Measure ℝ) (Set.range y)ᶜ = 0) :
    μ ∈ finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3 := by
  let S : Finset ℝ := (Set.range y).toFinset
  let S₀ : Finset ℝ := S.filter (fun z ↦ 0 < (μ : Measure ℝ).real {z})
  have hS_card : S.card ≤ 3 := by
    have hsub : S ⊆ Finset.univ.image y := by
      intro z hz
      rw [Set.mem_toFinset, Set.mem_range] at hz
      obtain ⟨i, rfl⟩ := hz
      exact Finset.mem_image_of_mem y (Finset.mem_univ i)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le (s := Finset.univ) (f := y)).trans (by simp))
  have hS₀_card : S₀.card ≤ 3 := (Finset.card_filter_le _ _).trans hS_card
  have hS₀_compl : (μ : Measure ℝ) (S₀ : Set ℝ)ᶜ = 0 := by
    have hsub : ((S₀ : Set ℝ))ᶜ ⊆ (Set.range y)ᶜ ∪ ⋃ z ∈ S \ S₀, ({z} : Set ℝ) := by
      intro z hz
      by_cases hzS : z ∈ S
      · right
        refine Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨?_, Set.mem_singleton z⟩⟩
        exact Finset.mem_sdiff.mpr ⟨hzS, by simpa [S₀] using hz⟩
      · left
        simpa [S] using hzS
    refine measure_mono_null hsub (measure_union_null h ?_)
    refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun z hz ↦ ?_
    have hnot_pos : ¬ 0 < (μ : Measure ℝ).real {z} := by
      have hy' := (Finset.mem_sdiff.mp hz).2
      simpa [S₀, (Finset.mem_sdiff.mp hz).1] using hy'
    have hreal0 : (μ : Measure ℝ).real {z} = 0 :=
      le_antisymm (not_lt.mp hnot_pos) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal0
  let m : ℕ := S₀.card
  let e : Fin m ≃ S₀ := S₀.equivFin.symm
  let z : Fin m → ℝ := fun i ↦ (e i : ℝ)
  let w : Fin m → ℝ := fun i ↦ (μ : Measure ℝ).real {z i}
  have hz_inj : Function.Injective z := Subtype.val_injective.comp e.injective
  have hw_pos : ∀ i, 0 < w i := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have hrange : Set.range z = (S₀ : Set ℝ) := by
    ext t
    simp only [Set.mem_range, Finset.mem_coe, z]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun ht ↦ ⟨e.symm ⟨t, ht⟩, by simp⟩⟩
  have hsum_repr : (μ : Measure ℝ) = ∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (z i) := by
    have hrange_meas : MeasurableSet (Set.range z) := (Set.finite_range z).measurableSet
    ext s hs
    have hs_split : (μ : Measure ℝ) s = (μ : Measure ℝ) (s ∩ Set.range z) := by
      have hdiff : (μ : Measure ℝ) (s \ Set.range z) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) (hrange ▸ hS₀_compl)
      rw [← measure_inter_add_sdiff s hrange_meas, hdiff, add_zero]
    have hinter_eq : s ∩ Set.range z = ⋃ i : Fin m, (s ∩ {z i}) := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
      tauto
    have hdisj : Pairwise fun i j : Fin m ↦ Disjoint (s ∩ {z i}) (s ∩ {z j}) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun t hti htj ↦ ?_
      exact hij (hz_inj (hti.2.symm.trans htj.2))
    rw [hs_split, hinter_eq, measure_iUnion hdisj fun i ↦ hs.inter (measurableSet_singleton (z i)),
      tsum_fintype]
    simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hzi : z i ∈ s
    · have hset : s ∩ {z i} = {z i} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hzi)
      dsimp only [w]
      rw [hset, Set.indicator_of_mem hzi, Pi.one_apply, mul_one, Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hset : s ∩ {z i} = ∅ := Set.inter_singleton_eq_empty.mpr hzi
      rw [hset, measure_empty, Set.indicator_of_notMem hzi, mul_zero]
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have huniv : (μ : Measure ℝ) Set.univ = 1 := measure_univ
    rw [hsum_repr] at huniv
    have hempty : (∑ i : Fin m, ENNReal.ofReal (w i) • Measure.dirac (z i)) Set.univ = 0 := by
      simp [hm0]
    rw [hempty] at huniv
    exact zero_ne_one huniv
  have hmem_m : μ ∈ finiteSupportMomentSet m := ⟨hμ_mem, w, z, hz_inj, hw_pos, hsum_repr⟩
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm_cases with hm1 | hm2 | hm3
  · rw [hm1] at hmem_m; exact Or.inl (Or.inl hmem_m)
  · rw [hm2] at hmem_m; exact Or.inl (Or.inr hmem_m)
  · rw [hm3] at hmem_m; exact Or.inr hmem_m

/-- The union $\mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ of centered $\psi_2$-unit-ball
laws supported on at most three points is weakly closed in `ProbabilityMeasure ℝ`. -/
theorem isClosed_union_finiteSupportMomentSet_three :
    IsClosed (finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3) := by
  refine IsSeqClosed.isClosed fun {u μ} hu hlim ↦ ?_
  have hsub_moment :
      finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3 ⊆
        momentSet := by
    rintro ν ((h1 | h2) | h3)
    · exact h1.1
    · exact h2.1
    · exact h3.1
  have hμ_mem : μ ∈ momentSet := isClosed_momentSet.mem_of_tendsto hlim
    (Eventually.of_forall fun n ↦ hsub_moment (hu n))
  choose p x hp0 hpsum hpexp hurepr using fun n ↦ exists_three_atom_repr_of_mem_union (hu n)
  have hp1 : ∀ (i : Fin 3) (n : ℕ), p n i ≤ 1 := fun i n ↦ by
    have hle := Finset.single_le_sum (fun j _ ↦ hp0 n j) (Finset.mem_univ i)
    linarith [hpsum n]
  have hpexp_i : ∀ (i : Fin 3) (n : ℕ), p n i * Real.exp (x n i ^ 2) ≤ 2 := fun i n ↦ by
    have hle := Finset.single_le_sum (f := fun j ↦ p n j * Real.exp (x n j ^ 2))
      (fun j _ ↦ mul_nonneg (hp0 n j) (Real.exp_pos _).le) (Finset.mem_univ i)
    linarith [hpexp n]
  obtain ⟨q₀, y₀, ψ₀, hq₀, hψ₀_mono, hq₀_lim, hf₀_lim⟩ :=
    exists_subseq_atom_tendsto (fun n ↦ hp0 n 0) (hp1 0) (hpexp_i 0)
  obtain ⟨q₁, y₁, ψ₁, hq₁, hψ₁_mono, hq₁_lim, hf₁_lim⟩ :=
    exists_subseq_atom_tendsto (fun k ↦ hp0 (ψ₀ k) 1) (fun k ↦ hp1 1 (ψ₀ k))
      (fun k ↦ hpexp_i 1 (ψ₀ k))
  obtain ⟨q₂, y₂, ψ₂, hq₂, hψ₂_mono, hq₂_lim, hf₂_lim⟩ :=
    exists_subseq_atom_tendsto (fun k ↦ hp0 (ψ₀ (ψ₁ k)) 2) (fun k ↦ hp1 2 (ψ₀ (ψ₁ k)))
      (fun k ↦ hpexp_i 2 (ψ₀ (ψ₁ k)))
  let φ : ℕ → ℕ := ψ₀ ∘ ψ₁ ∘ ψ₂
  have hφ_mono : StrictMono φ := hψ₀_mono.comp (hψ₁_mono.comp hψ₂_mono)
  let q : Fin 3 → ℝ := ![q₀, q₁, q₂]
  let y : Fin 3 → ℝ := ![y₀, y₁, y₂]
  have hq_nn : ∀ i : Fin 3, 0 ≤ q i := fun i ↦ by fin_cases i <;> assumption
  have hq_lim : ∀ i : Fin 3, Tendsto (fun k ↦ p (φ k) i) atTop (𝓝 (q i)) := fun i ↦ by
    fin_cases i
    · exact hq₀_lim.comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
    · exact hq₁_lim.comp hψ₂_mono.tendsto_atTop
    · exact hq₂_lim
  have hf_lim : ∀ (i : Fin 3) (f : ℝ →ᵇ ℝ),
      Tendsto (fun k ↦ p (φ k) i * f (x (φ k) i)) atTop (𝓝 (q i * f (y i))) := fun i f ↦ by
    fin_cases i
    · exact (hf₀_lim f).comp (hψ₁_mono.comp hψ₂_mono).tendsto_atTop
    · exact (hf₁_lim f).comp hψ₂_mono.tendsto_atTop
    · exact hf₂_lim f
  have hq_sum : ∑ i : Fin 3, q i = 1 := by
    have hsum_tendsto :
        Tendsto (fun k ↦ ∑ i : Fin 3, p (φ k) i) atTop (𝓝 (∑ i : Fin 3, q i)) := by
      simp only [Fin.sum_univ_three, add_assoc]
      exact (hq_lim 0).add ((hq_lim 1).add (hq_lim 2))
    have hconst : (fun k ↦ ∑ i : Fin 3, p (φ k) i) = fun _ ↦ (1 : ℝ) :=
      funext fun k ↦ hpsum (φ k)
    rw [hconst] at hsum_tendsto
    exact tendsto_nhds_unique hsum_tendsto tendsto_const_nhds
  let mν : Measure ℝ := ∑ i : Fin 3, ENNReal.ofReal (q i) • Measure.dirac (y i)
  have hmν_prob : IsProbabilityMeasure mν := ⟨by
    simp only [mν, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hq_nn i), hq_sum]
    norm_num⟩
  let ν : ProbabilityMeasure ℝ := ⟨mν, hmν_prob⟩
  have hμ_eq_ν : μ = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    have hfin : μ.toFiniteMeasure = ν.toFiniteMeasure := by
      refine FiniteMeasure.ext_of_forall_integral_eq fun f ↦ ?_
      have hlim_μ : Tendsto (fun k ↦ ∫ z : ℝ, f z ∂(u (φ k) : Measure ℝ)) atTop
          (𝓝 (∫ z : ℝ, f z ∂(μ : Measure ℝ))) :=
        ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f).comp
          hφ_mono.tendsto_atTop
      have hlim_ν : Tendsto (fun k ↦ ∫ z : ℝ, f z ∂(u (φ k) : Measure ℝ)) atTop
          (𝓝 (∫ z : ℝ, f z ∂(ν : Measure ℝ))) := by
        have h_eq_k : ∀ k : ℕ,
            ∫ z : ℝ, f z ∂(u (φ k) : Measure ℝ) = ∑ i : Fin 3, p (φ k) i * f (x (φ k) i) := by
          intro k
          rw [hurepr (φ k), integral_fintype_sum_three fun i ↦
            (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp0 (φ k) i),
            smul_eq_mul]
        have h_eq_ν :
            ∫ z : ℝ, f z ∂(ν : Measure ℝ) = ∑ i : Fin 3, q i * f (y i) := by
          change ∫ z : ℝ, f z ∂mν = _
          rw [integral_fintype_sum_three fun i ↦
            (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq_nn i), smul_eq_mul]
        simp_rw [h_eq_k, h_eq_ν, Fin.sum_univ_three, add_assoc]
        exact (hf_lim 0 f).add ((hf_lim 1 f).add (hf_lim 2 f))
      exact tendsto_nhds_unique hlim_μ hlim_ν
    exact congrArg FiniteMeasure.toMeasure hfin
  have hν_compl : (ν : Measure ℝ) (Set.range y)ᶜ = 0 := by
    change mν (Set.range y)ᶜ = 0
    simp only [mν, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : y i ∈ Set.range y := ⟨i, rfl⟩
    rw [Measure.dirac_apply' _ (Set.finite_range y).measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
  rw [hμ_eq_ν]
  have hν_mem : ν ∈ momentSet := hμ_eq_ν ▸ hμ_mem
  have := eq_sum_dirac_three_of_measure_compl_range_eq_zero ν hν_mem hν_compl
  rcases this with (h1 | h2) | h3
  · exact Or.inl (Or.inl ⟨hν_mem, h1.2⟩)
  · exact Or.inl (Or.inr ⟨hν_mem, h2.2⟩)
  · exact Or.inr ⟨hν_mem, h3.2⟩

/-- As noted in Section 2.1.3 (`Paper.tex:802`), `finiteSupportMomentSet 3` ($\mathcal{H}_3$) is
not a closed subset of the compact set `momentSet` ($\mathcal{H}$). -/
theorem not_isClosed_finiteSupportMomentSet_three : ¬ IsClosed (finiteSupportMomentSet 3) := by
  intro hclosed
  have hcomp : IsCompact (finiteSupportMomentSet 3) :=
    isCompact_momentSet.of_isClosed_subset hclosed (finiteSupportMomentSet_subset 3)
  have hne : (finiteSupportMomentSet 3).Nonempty :=
    ⟨threePointStrictInterior, threePointStrictInterior_mem_finiteSupportMomentSet_three⟩
  have hmax := hcomp.exists_isMaxOn hne
    ((continuousOn_measureMGF_momentSet 1).mono (finiteSupportMomentSet_subset 3))
  exact not_exists_isMaxOn_measureMGF_finiteSupportMomentSet_three one_ne_zero hmax

end ClosedUnionThree

/-! ### Krein–Milman reduction to extreme points and finite supports (Lemma 2.7) -/

section ReductionToFinite

private noncomputable def truncExpBCF (s K : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ℝ ↦ min (Real.exp (s * x)) (Real.exp (|s| * K)))
    (by fun_prop)
    (Real.exp (|s| * K))
    (fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le (Real.exp_pos _).le)]
      exact min_le_right _ _)

private lemma truncExpBCF_le_exp (s K x : ℝ) : truncExpBCF s K x ≤ Real.exp (s * x) :=
  min_le_left _ _

private lemma exists_truncExp_cutoff (s ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 2 * |s| ≤ K ∧ 2 * Real.exp (-(K ^ 2) / 2) < ε / 3 := by
  let K : ℝ := max (2 * |s|) (max 2 (6 / ε + 1))
  refine ⟨K, le_max_left _ _, ?_⟩
  have hK2 : 2 ≤ K := (le_max_left 2 (6 / ε + 1)).trans (le_max_right _ _)
  have hKε : 6 / ε + 1 ≤ K := (le_max_right 2 (6 / ε + 1)).trans (le_max_right _ _)
  have hKpos : 0 < K := by linarith
  have h6ε : 0 < 6 / ε := div_pos (by norm_num) hε
  have hKsq : 2 * (6 / ε + 1) ≤ K ^ 2 := by
    calc 2 * (6 / ε + 1) ≤ K * K := mul_le_mul hK2 hKε (by positivity) hKpos.le
      _ = K ^ 2 := (sq K).symm
  have hhalf : 6 / ε < K ^ 2 / 2 := by linarith
  have hexp_gt : 6 / ε < Real.exp (K ^ 2 / 2) := by
    linarith [Real.add_one_le_exp (K ^ 2 / 2)]
  have hneg : -(K ^ 2) / 2 = -(K ^ 2 / 2) := by ring
  rw [hneg, Real.exp_neg]
  have hinv : (Real.exp (K ^ 2 / 2))⁻¹ < (6 / ε)⁻¹ := inv_strictAnti₀ h6ε hexp_gt
  calc 2 * (Real.exp (K ^ 2 / 2))⁻¹ < 2 * (6 / ε)⁻¹ := by linarith
    _ = ε / 3 := by field_simp; ring

private lemma sub_integral_truncExpBCF_le {μ : ProbabilityMeasure ℝ} (hμ : μ ∈ momentSet)
    {s K : ℝ} (hK : 2 * |s| ≤ K) :
    measureMGF μ s - ∫ x : ℝ, truncExpBCF s K x ∂(μ : Measure ℝ) ≤
      2 * Real.exp (-(K ^ 2) / 2) := by
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (s * x)) (μ : Measure ℝ) :=
    integrable_exp_mul_of_lintegral_exp_sq_le_two hμ.1 s
  have hint_trunc : Integrable (fun x : ℝ ↦ truncExpBCF s K x) (μ : Measure ℝ) :=
    (truncExpBCF s K).integrable (μ : Measure ℝ)
  have hm : MeasurableSet {y : ℝ | K ≤ |y|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint_ind :
      Integrable (Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|)) (μ : Measure ℝ) :=
    (integrable_exp_abs_mul_of_lintegral_exp_sq_le_two hμ.1 s).indicator hm
  have hpt : ∀ x : ℝ, Real.exp (s * x) - truncExpBCF s K x ≤
      Set.indicator {y : ℝ | K ≤ |y|} (fun y ↦ Real.exp |s * y|) x := by
    intro x
    by_cases hx : K ≤ |x|
    · rw [Set.indicator_of_mem hx]
      have hnonneg : 0 ≤ truncExpBCF s K x :=
        le_min (Real.exp_pos _).le (Real.exp_pos _).le
      have hexp : Real.exp (s * x) ≤ Real.exp |s * x| :=
        Real.exp_le_exp.mpr (le_abs_self _)
      linarith
    · rw [Set.indicator_of_notMem hx]
      have hlt : |x| < K := not_le.mp hx
      have hle : s * x ≤ |s| * K := by
        calc s * x ≤ |s * x| := le_abs_self _
          _ = |s| * |x| := abs_mul s x
          _ ≤ |s| * K := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg s)
      change Real.exp (s * x) - min (Real.exp (s * x)) (Real.exp (|s| * K)) ≤ 0
      rw [min_eq_left (Real.exp_le_exp.mpr hle), sub_self]
  rw [measureMGF_def, mgf]
  simp only [id_eq]
  rw [← integral_sub hint_exp hint_trunc]
  exact (integral_mono (hint_exp.sub hint_trunc) hint_ind hpt).trans
    (integral_indicator_exp_abs_mul_le hμ.1 hK)

/-- For every `s : ℝ`, the moment-generating functional `μ ↦ measureMGF μ s` attains its maximum
on `momentSet` at some measure in
`finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3`. -/
theorem exists_isMaxOn_measureMGF_union_finiteSupportMomentSet_three (s : ℝ) :
    ∃ μ₀ ∈ finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3,
      IsMaxOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) momentSet μ₀ := by
  let U₃ : Set (ProbabilityMeasure ℝ) :=
    finiteSupportMomentSet 1 ∪ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3
  have hU₃_sub : U₃ ⊆ momentSet := by
    rintro ν ((h1 | h2) | h3)
    · exact h1.1
    · exact h2.1
    · exact h3.1
  have hU₃_comp : IsCompact U₃ :=
    isCompact_momentSet.of_isClosed_subset isClosed_union_finiteSupportMomentSet_three hU₃_sub
  have hU₃_ne : U₃.Nonempty := ⟨diracZeroProb, Or.inl (Or.inl (by
    rw [finiteSupportMomentSet_one_eq]; exact Set.mem_singleton diracZeroProb))⟩
  obtain ⟨μ₀, hμ₀_mem, hμ₀_max⟩ :=
    hU₃_comp.exists_isMaxOn hU₃_ne ((continuousOn_measureMGF_momentSet s).mono hU₃_sub)
  obtain ⟨μ_bar, hμ_bar_mem, hμ_bar_max⟩ := exists_isMaxOn_measureMGF_momentSet s
  let M₀ : ℝ := measureMGF μ₀ s
  let M : ℝ := measureMGF μ_bar s
  have hM₀_le_M : M₀ ≤ M := hμ_bar_max (hU₃_sub hμ₀_mem)
  have hM_le_M₀ : M ≤ M₀ := by
    by_contra hlt
    push Not at hlt
    have hε : 0 < M - M₀ := sub_pos.mpr hlt
    obtain ⟨K, hK, hKε⟩ := exists_truncExp_cutoff s (M - M₀) hε
    let fK : ℝ →ᵇ ℝ := truncExpBCF s K
    let C : Set (WeakDual ℝ (ℝ →ᵇ ℝ)) := {w | w fK ≤ M₀}
    have hC_closed : IsClosed C :=
      isClosed_le (WeakDual.eval_continuous fK) continuous_const
    have hC_conv : Convex ℝ C := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      change (a • w₁ + b • w₂) fK ≤ M₀
      have hlin : (a • w₁ + b • w₂) fK = a * w₁ fK + b * w₂ fK := rfl
      rw [hlin]
      calc a * w₁ fK + b * w₂ fK ≤ a * M₀ + b * M₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
        _ = (a + b) * M₀ := by ring
        _ = M₀ := by rw [hab, one_mul]
    let S_dual : Set (WeakDual ℝ (ℝ →ᵇ ℝ)) := probMeasureToWeakDual '' momentSet
    have hS_comp : IsCompact S_dual :=
      isCompact_momentSet.image continuous_probMeasureToWeakDual
    have hS_conv : Convex ℝ S_dual := convex_image_probMeasureToWeakDual_momentSet
    have hext_sub : S_dual.extremePoints ℝ ⊆ C := by
      intro w hw
      obtain ⟨ν, hν_ext, rfl⟩ := mem_extremePoints_image_probMeasureToWeakDual_iff.mp hw
      have hν_U₃ : ν ∈ U₃ := isExtremalInMomentSet_subset_union_three hν_ext
      have hν_le_M₀ : measureMGF ν s ≤ M₀ := hμ₀_max hν_U₃
      have htrunc_le : probMeasureToWeakDual ν fK ≤ measureMGF ν s := by
        rw [probMeasureToWeakDual_apply, measureMGF_def, mgf]
        simp only [id_eq]
        exact integral_mono ((fK).integrable (ν : Measure ℝ))
          (integrable_exp_mul_of_lintegral_exp_sq_le_two hν_ext.1.1 s) (truncExpBCF_le_exp s K)
      exact htrunc_le.trans hν_le_M₀
    have hcl_sub : closure (convexHull ℝ (S_dual.extremePoints ℝ)) ⊆ C :=
      hC_closed.closure_subset_iff.mpr (convexHull_min hext_sub hC_conv)
    have hKM : closure (convexHull ℝ (S_dual.extremePoints ℝ)) = S_dual := by
      have := locallyConvexSpace_weakDualBoundedContinuousFunction
      exact closure_convexHull_extremePoints hS_comp hS_conv
    have hbar_in_S : probMeasureToWeakDual μ_bar ∈ S_dual := ⟨μ_bar, hμ_bar_mem, rfl⟩
    have hbar_in_C : probMeasureToWeakDual μ_bar ∈ C := by
      rw [← hKM] at hbar_in_S
      exact hcl_sub hbar_in_S
    have hsub_bar := sub_integral_truncExpBCF_le hμ_bar_mem hK
    have hbar_eval : probMeasureToWeakDual μ_bar fK ≤ M₀ := hbar_in_C
    rw [probMeasureToWeakDual_apply] at hbar_eval
    dsimp only [M, fK] at hsub_bar hbar_eval
    linarith
  have hM_eq : M₀ = M := le_antisymm hM₀_le_M hM_le_M₀
  refine ⟨μ₀, hμ₀_mem, fun ν hν ↦ ?_⟩
  exact (hμ_bar_max hν).trans_eq hM_eq.symm

/-- **Lemma 2.7**: for every `s : ℝ`, there exists a finitely
supported probability measure `μ_star ∈ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3`
maximizing `fun μ ↦ measureMGF μ s` on `momentSet`. -/
theorem exists_mem_finiteSupportMomentSet_two_or_three_isMaxOn_measureMGF (s : ℝ) :
    ∃ μ_star ∈ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3,
      IsMaxOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) momentSet μ_star := by
  obtain ⟨μ₀, hμ₀, hmax₀⟩ := exists_isMaxOn_measureMGF_union_finiteSupportMomentSet_three s
  rcases hμ₀ with (h1 | h2) | h3
  · rw [finiteSupportMomentSet_one_eq, Set.mem_singleton_iff] at h1
    subst h1
    let μ₂ : ProbabilityMeasure ℝ :=
      ⟨binaryCenteredMeasure 1 (√(Real.log 2)),
        isProbabilityMeasure_binaryCenteredMeasure zero_lt_one _⟩
    have hμ₂ : μ₂ ∈ finiteSupportMomentSet 2 := binaryCenteredMeasure_mem_finiteSupportMomentSet_two
    have hle1 : measureMGF μ₂ s ≤ 1 := by
      have hle : measureMGF μ₂ s ≤ measureMGF diracZeroProb s := hmax₀ hμ₂.1
      rwa [measureMGF_diracZeroProb] at hle
    have hge1 : 1 ≤ measureMGF μ₂ s := one_le_measureMGF_of_mem_momentSet hμ₂.1 s
    have heq1 : measureMGF μ₂ s = 1 := le_antisymm hle1 hge1
    refine ⟨μ₂, Or.inl hμ₂, fun ν hν ↦ ?_⟩
    have hle : measureMGF ν s ≤ measureMGF diracZeroProb s := hmax₀ hν
    change measureMGF ν s ≤ measureMGF μ₂ s
    rwa [measureMGF_diracZeroProb, ← heq1] at hle
  · exact ⟨μ₀, Or.inl h2, hmax₀⟩
  · exact ⟨μ₀, Or.inr h3, hmax₀⟩

/-- **Lemma 2.7 (`\label{the:ReductionToFinite}`, supremum form)**: for every `s : ℝ`, there exists
`μ_star ∈ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3` such that
`measureMGF μ_star s = sSup ((fun μ ↦ measureMGF μ s) '' momentSet)`. -/
theorem exists_mem_finiteSupportMomentSet_two_or_three_measureMGF_eq_sSup (s : ℝ) :
    ∃ μ_star ∈ finiteSupportMomentSet 2 ∪ finiteSupportMomentSet 3,
      measureMGF μ_star s =
        sSup ((fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) '' momentSet) := by
  obtain ⟨μ_star, hμ_star, hmax⟩ :=
    exists_mem_finiteSupportMomentSet_two_or_three_isMaxOn_measureMGF s
  have hmem : μ_star ∈ momentSet := hμ_star.elim (fun h ↦ h.1) (fun h ↦ h.1)
  refine ⟨μ_star, hμ_star, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_image_measureMGF_momentSet s) ⟨μ_star, hmem, rfl⟩
  · refine csSup_le ⟨measureMGF μ_star s, ⟨μ_star, hmem, rfl⟩⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact hmax hν

end ReductionToFinite

/-! ### Reduction to centered binary distributions (Proposition 2.1) -/

section ReductionToBinary

/-- **Proposition 2.1**: for every `s : ℝ`, there exists a
centered binary probability measure `μ_star ∈ finiteSupportMomentSet 2` maximizing
`fun μ ↦ measureMGF μ s` on `momentSet`. -/
theorem exists_mem_finiteSupportMomentSet_two_isMaxOn_measureMGF (s : ℝ) :
    ∃ μ_star ∈ finiteSupportMomentSet 2,
      IsMaxOn (fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) momentSet μ_star := by
  by_cases hs : s = 0
  · subst hs
    let μ₂ : ProbabilityMeasure ℝ :=
      ⟨binaryCenteredMeasure 1 (√(Real.log 2)),
        isProbabilityMeasure_binaryCenteredMeasure zero_lt_one _⟩
    refine ⟨μ₂, binaryCenteredMeasure_mem_finiteSupportMomentSet_two, fun ν _ ↦ ?_⟩
    simp
  · obtain ⟨μ_star, hμ_star, hmax⟩ :=
      exists_mem_finiteSupportMomentSet_two_or_three_isMaxOn_measureMGF s
    rcases hμ_star with h2 | h3
    · exact ⟨μ_star, h2, hmax⟩
    · exact absurd ⟨μ_star, h3, hmax⟩ (not_exists_isMaxOn_measureMGF_momentSet_of_mem_three hs)

/-- **Proposition 2.1 (`\label{the:ReductionToBinary}`, supremum form)**: for every `s : ℝ`, there
exists `μ_star ∈ finiteSupportMomentSet 2` such that
`measureMGF μ_star s = sSup ((fun μ ↦ measureMGF μ s) '' momentSet)`. -/
theorem exists_mem_finiteSupportMomentSet_two_measureMGF_eq_sSup (s : ℝ) :
    ∃ μ_star ∈ finiteSupportMomentSet 2,
      measureMGF μ_star s =
        sSup ((fun μ : ProbabilityMeasure ℝ ↦ measureMGF μ s) '' momentSet) := by
  obtain ⟨μ_star, hμ_star, hmax⟩ := exists_mem_finiteSupportMomentSet_two_isMaxOn_measureMGF s
  refine ⟨μ_star, hμ_star, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_image_measureMGF_momentSet s) ⟨μ_star, hμ_star.1, rfl⟩
  · refine csSup_le ⟨measureMGF μ_star s, ⟨μ_star, hμ_star.1, rfl⟩⟩ ?_
    rintro _ ⟨ν, hν, rfl⟩
    exact hmax hν

end ReductionToBinary

end Papers.arxiv_2507_05928
end
