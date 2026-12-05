module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina M. Gottschling, David Iagaru, Jakob
   Gawlikowski, Ioannis Sgouralis, "Average Kernel Sizes -- Computable Sharp Accuracy Bounds for
   Inverse Problems", arXiv:2510.10229, https://arxiv.org/abs/2510.10229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10229.Disintegration
public import PaperLib.Probability.Concentration.UStatisticHoeffding
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Two-Stage Sampling Convergence of Average Kernel Sizes

Formalization of Theorem `thm:convavgalgnon` from Section 5 (`sec:additionalassconv`) and
Section 8.3 of Gottschling et al. (`arXiv:2510.10229`), proved under standard Lean axioms:

1. Product Markov kernels (`piMarkovKernel`, `markovizeKernel`), pairwise distance kernel
   (`pairDistPowKernel`), U-statistic rewriting (`orderedUStatistic_pairDistPowKernel_eq`), and
   `sampleAverageKernelSizePow` / `sampleAverageKernelSize`.
2. Per-block conditional U-statistic Hoeffding tail (`perBlock_orderedUStatistic_prob_le_guarded`).
3. Union-bound convergence (`convAvgAlg_union_bound_prob_le_guarded`,
   `convAvgAlg_sampleComplexity_sufficient`, `convAvgAlg_union_bound_tendsto_zero`) with repaired
   `⌊N₀ / 2⌋` threshold and `N(K) / log K → ∞` (both required for the union-bound argument).
4. Unconditional block-independent convergence (`convAvgAlg_blockIndep_prob_le_guarded`,
   `convAvgAlg_blockIndep_tendsto_zero`) valid for every `N(K) ≥ 2`.
-/

public section

namespace Papers.arxiv_2510_10229

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 3. Two-Stage Sampling Model, $U$-Statistics, and `thm:convavgalgnon` -/

section AverageKernelConvergence

/-- Product Markov kernel $y \mapsto \kappa(y)^{\otimes N}$ over a finite sample block. -/
noncomputable def piMarkovKernel {Y α : Type*} [MeasurableSpace Y] [MeasurableSpace α]
    (κ : Kernel Y α) [IsMarkovKernel κ] (N : ℕ) : Kernel Y (Fin N → α) where
  toFun y := Measure.pi fun _ : Fin N ↦ κ y
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (S := Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin N ↦ {s : Set α | MeasurableSet s})
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨B, hB, rfl⟩; simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod Finset.univ fun i _ ↦ κ.measurable_coe (hB i (Set.mem_univ i))

instance isMarkovKernel_piMarkovKernel {Y α : Type*} [MeasurableSpace Y] [MeasurableSpace α]
    (κ : Kernel Y α) [IsMarkovKernel κ] (N : ℕ) : IsMarkovKernel (piMarkovKernel κ N) :=
  ⟨fun y ↦ by change IsProbabilityMeasure (Measure.pi fun _ : Fin N ↦ κ y); infer_instance⟩

@[simp, grind =]
theorem piMarkovKernel_apply {Y α : Type*} [MeasurableSpace Y] [MeasurableSpace α]
    (κ : Kernel Y α) [IsMarkovKernel κ] (N : ℕ) (y : Y) :
    piMarkovKernel κ N y = Measure.pi fun _ : Fin N ↦ κ y := by rfl

/-- Modifying a fiberwise disintegration kernel on its null set `N` to produce a Markov kernel. -/
noncomputable def markovizeKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (N : Set Y) (hN : MeasurableSet N) (κ : Kernel Y X) (q₀ : X) : Kernel Y X := by
  classical exact Kernel.piecewise hN (Kernel.const Y (Measure.dirac q₀)) κ

theorem markovizeKernel_apply_of_mem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N : Set Y} (hN : MeasurableSet N) (κ : Kernel Y X) (q₀ : X) {y : Y} (hy : y ∈ N) :
    markovizeKernel N hN κ q₀ y = Measure.dirac q₀ := by
  classical change Kernel.piecewise hN (Kernel.const Y (Measure.dirac q₀)) κ y = Measure.dirac q₀
  simp only [Kernel.piecewise_apply, hy, ↓reduceIte, Kernel.const_apply]

theorem markovizeKernel_apply_of_notMem {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {N : Set Y} (hN : MeasurableSet N) (κ : Kernel Y X) (q₀ : X) {y : Y} (hy : y ∉ N) :
    markovizeKernel N hN κ q₀ y = κ y := by
  classical change Kernel.piecewise hN (Kernel.const Y (Measure.dirac q₀)) κ y = κ y
  simp only [Kernel.piecewise_apply, hy, ↓reduceIte]

theorem isMarkovKernel_markovizeKernel {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] {s : X → Y} {μ : Measure X} {N : Set Y} {κ : Kernel Y X}
    (hdis : IsFiberwiseDisintegration s μ N κ) (q₀ : X) :
    IsMarkovKernel (markovizeKernel N hdis.measurableSet κ q₀) := ⟨fun y ↦ by
  by_cases hy : y ∈ N
  · rw [markovizeKernel_apply_of_mem hdis.measurableSet κ q₀ hy]; infer_instance
  · rw [markovizeKernel_apply_of_notMem hdis.measurableSet κ q₀ hy]
    exact hdis.isProbabilityMeasure_of_notMem hy⟩

theorem markovizeKernel_ae_eq {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] {s : X → Y} {μ : Measure X} {N : Set Y} {κ : Kernel Y X}
    (hdis : IsFiberwiseDisintegration s μ N κ) (q₀ : X) :
    ∀ᵐ y ∂(μ.map s), markovizeKernel N hdis.measurableSet κ q₀ y = κ y :=
  (measure_eq_zero_iff_ae_notMem.mp hdis.map_null).mono fun _ hy ↦
    markovizeKernel_apply_of_notMem hdis.measurableSet κ q₀ hy

theorem compProd_piMarkovKernel_eq_of_ae_eq {Y α : Type*} [MeasurableSpace Y] [MeasurableSpace α]
    (ν : Measure Y) (κ₁ κ₂ : Kernel Y α) [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] (hae : ∀ᵐ y ∂ν, κ₁ y = κ₂ y) (N : ℕ) :
    ν ⊗ₘ piMarkovKernel κ₁ N = ν ⊗ₘ piMarkovKernel κ₂ N :=
  Measure.compProd_congr (hae.mono fun _ hy ↦ by simp [hy])

/-- Symmetric pairwise $p$-th power distance kernel on `(Fin 2 → X × Z)`. -/
noncomputable def pairDistPowKernel (X Z : Type*) [PseudoMetricSpace X] (p : ℝ)
    (q : Fin 2 → X × Z) : ℝ := (dist (q 0).1 (q 1).1) ^ p

theorem pairDistPowKernel_def (X Z : Type*) [PseudoMetricSpace X] (p : ℝ) :
    pairDistPowKernel X Z p = fun q ↦ (dist (q 0).1 (q 1).1) ^ p := by rfl

@[simp, grind =]
theorem pairDistPowKernel_apply (X Z : Type*) [PseudoMetricSpace X] (p : ℝ)
    (q : Fin 2 → X × Z) : pairDistPowKernel X Z p q = (dist (q 0).1 (q 1).1) ^ p := by rfl

theorem measurable_pairDistPowKernel {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [MeasurableSpace Z] {p : ℝ}
    (hp : 0 ≤ p) : Measurable (pairDistPowKernel X Z p) :=
  ((continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr hp).measurable.comp
    ((measurable_fst.comp (measurable_pi_apply 0)).prodMk
      (measurable_fst.comp (measurable_pi_apply 1)))

/-- Equality between the complete ordered $U$-statistic of `pairDistPowKernel` and the blockwise
pairwise sum in `averageKernelSize`. -/
theorem orderedUStatistic_pairDistPowKernel_eq {X Z : Type*} [PseudoMetricSpace X] (N : ℕ)
    (p : ℝ) (z : Fin N → X × Z) :
    orderedUStatistic (pairDistPowKernel X Z p) z = (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
      ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2),
        (dist (z q.1).1 (z q.2).1) ^ p := by
  by_cases hN : 2 ≤ N
  · have hsum_emb : ∑ e : Fin 2 ↪ Fin N, pairDistPowKernel X Z p (z ∘ e) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2),
          (dist (z q.1).1 (z q.2).1) ^ p :=
      Finset.sum_bij (fun e _ ↦ (e 0, e 1))
        (fun e _ ↦ by simp [e.injective.ne (by decide : (0 : Fin 2) ≠ 1)])
        (fun e₁ _ e₂ _ h ↦ DFunLike.ext e₁ e₂ fun i ↦ by
          fin_cases i; exacts [congrArg Prod.fst h, congrArg Prod.snd h])
        (fun q hq ↦ ⟨⟨![q.1, q.2], fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;>
            simp_all [(Finset.mem_filter.mp hq).2, (Finset.mem_filter.mp hq).2.symm]⟩,
          Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hdisj : Disjoint (Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2))
        (Finset.univ.filter (fun q : Fin N × Fin N ↦ q.2 < q.1)) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact lt_asymm h1 h2
    have hunion : Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 ≠ q.2) =
        Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2) ∪
          Finset.univ.filter (fun q : Fin N × Fin N ↦ q.2 < q.1) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hswap : ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.2 < q.1),
          (dist (z q.1).1 (z q.2).1) ^ p =
        ∑ q ∈ Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2),
          (dist (z q.1).1 (z q.2).1) ^ p :=
      Finset.sum_bij (fun q _ ↦ q.swap) (fun _ hq ↦ by simpa using hq)
        (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
        (fun q hq ↦ ⟨q.swap, by simpa using hq, Prod.swap_swap q⟩) (fun _ _ ↦ by simp [dist_comm])
    have hcard : Fintype.card (Fin 2 ↪ Fin N) = N * (N - 1) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Nat.descFactorial_succ, Nat.descFactorial_one, Nat.mul_comm]
    have hcast : ((Fintype.card (Fin 2 ↪ Fin N) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      rw [hcard, Nat.cast_mul, Nat.cast_sub (Nat.one_le_of_lt hN), Nat.cast_one]
    rw [orderedUStatistic_def, smul_eq_mul, hsum_emb, hunion, Finset.sum_union hdisj, hswap,
      ← two_mul, hcast]; ring
  · have : IsEmpty (Fin 2 ↪ Fin N) := ⟨fun e ↦ by
      have := Fintype.card_le_of_injective e e.injective
      simp only [Fintype.card_fin] at this; omega⟩
    have hemp : Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q _
      have h1 := q.1.isLt; have h2 := q.2.isLt; change ¬(q.1.val < q.2.val); omega
    rw [orderedUStatistic_of_isEmpty, hemp, Finset.sum_empty, mul_zero]

section SampleAvgDefs
variable {X Z : Type*} [PseudoMetricSpace X] {K N : ℕ}

/-- $p$-th power sample average kernel size over `K` blocks of size `N`. -/
noncomputable def sampleAverageKernelSizePow (Xsamp : Fin K → Fin N → X × Z) (p : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, orderedUStatistic (pairDistPowKernel X Z p) (Xsamp k)

theorem sampleAverageKernelSizePow_def (Xsamp : Fin K → Fin N → X × Z) (p : ℝ) :
    sampleAverageKernelSizePow Xsamp p =
      (K : ℝ)⁻¹ * ∑ k : Fin K, orderedUStatistic (pairDistPowKernel X Z p) (Xsamp k) := by rfl

theorem sampleAverageKernelSizePow_nonneg (Xsamp : Fin K → Fin N → X × Z) (p : ℝ) :
    0 ≤ sampleAverageKernelSizePow Xsamp p := by
  rw [sampleAverageKernelSizePow_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun k _ ↦ ?_)
  rw [orderedUStatistic_pairDistPowKernel_eq]
  by_cases hN : 2 ≤ N
  · refine mul_nonneg (div_nonneg (by norm_num) ?_)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p)
    have h2 : (2 : ℝ) ≤ N := mod_cast hN; nlinarith
  · have hemp : Finset.univ.filter (fun q : Fin N × Fin N ↦ q.1 < q.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q _
      have h1 := q.1.isLt; have h2 := q.2.isLt; change ¬(q.1.val < q.2.val); omega
    rw [hemp, Finset.sum_empty, mul_zero]

/-- Sample average kernel size over `K` blocks of size `N`. -/
noncomputable def sampleAverageKernelSize (Xsamp : Fin K → Fin N → X × Z) (p : ℝ) : ℝ :=
  (sampleAverageKernelSizePow Xsamp p) ^ (1 / p)

theorem sampleAverageKernelSize_def (Xsamp : Fin K → Fin N → X × Z) (p : ℝ) :
    sampleAverageKernelSize Xsamp p = (sampleAverageKernelSizePow Xsamp p) ^ (1 / p) := by rfl

theorem sampleAverageKernelSize_nonneg (Xsamp : Fin K → Fin N → X × Z) (p : ℝ) :
    0 ≤ sampleAverageKernelSize Xsamp p :=
  Real.rpow_nonneg (sampleAverageKernelSizePow_nonneg Xsamp p) _

theorem sampleAverageKernelSize_rpow_eq (Xsamp : Fin K → Fin N → X × Z) {p : ℝ} (hp : 0 < p) :
    (sampleAverageKernelSize Xsamp p) ^ p = sampleAverageKernelSizePow Xsamp p := by
  rw [sampleAverageKernelSize_def, one_div]
  exact Real.rpow_inv_rpow (sampleAverageKernelSizePow_nonneg Xsamp p) hp.ne'

end SampleAvgDefs

theorem averageKernelSize_pow_eq_sampleAverageKernelSizePow {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K N₀ : ℕ}
    (A : FeasibleAllocation F M₁ E K (fun _ ↦ N₀)) {p : ℝ} (hp : 0 < p) :
    (averageKernelSize A p) ^ p =
      sampleAverageKernelSizePow (fun k n ↦ (A.x k n, A.e k n)) p := by
  rw [averageKernelSize_pow_eq_of_const (fun _ ↦ rfl) A hp, sampleAverageKernelSizePow_def]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦
    (orderedUStatistic_pairDistPowKernel_eq N₀ p (fun n ↦ (A.x k n, A.e k n))).symm)

theorem averageKernelSize_eq_sampleAverageKernelSize {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K N₀ : ℕ}
    (A : FeasibleAllocation F M₁ E K (fun _ ↦ N₀)) {p : ℝ} (hp : 0 < p) :
    averageKernelSize A p = sampleAverageKernelSize (fun k n ↦ (A.x k n, A.e k n)) p := by
  have h1 := averageKernelSize_nonneg A p
  have h2 := sampleAverageKernelSize_nonneg (fun k n ↦ (A.x k n, A.e k n)) p
  have hpow : (averageKernelSize A p) ^ p =
      (sampleAverageKernelSize (fun k n ↦ (A.x k n, A.e k n)) p) ^ p := by
    rw [averageKernelSize_pow_eq_sampleAverageKernelSizePow A hp,
      sampleAverageKernelSize_rpow_eq _ hp]
  exact le_antisymm ((Real.rpow_le_rpow_iff h1 h2 hp).mp hpow.le)
    ((Real.rpow_le_rpow_iff h2 h1 hp).mp hpow.symm.le)

private lemma measurePreserving_piFinTwo {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ ↦ α))
      (Measure.pi fun _ : Fin 2 ↦ ν) (ν.prod ν) := by
  refine ⟨(MeasurableEquiv.piFinTwo (fun _ ↦ α)).measurable,
    (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
  rw [Measure.map_apply (MeasurableEquiv.piFinTwo (fun _ ↦ α)).measurable (hs.prod ht),
    show (MeasurableEquiv.piFinTwo (fun _ ↦ α)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun i : Fin 2 ↦ if i = 0 then s else t) by ext q; simp [Fin.forall_fin_two],
    Measure.pi_pi, Fin.prod_univ_two]; simp

/-- Guarded Hoeffding tail inequality for the sample average of i.i.d. bounded variables. -/
theorem measureReal_abs_avg_sub_le_guarded_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K) {Z : Fin K → Ω → ℝ}
    (hZ_meas : ∀ k, Measurable (Z k)) (hZ_indep : iIndepFun Z P) {a b : ℝ}
    (hab : ∀ k ω, Z k ω ∈ Set.Icc a b) {m : ℝ} (hZ_mean : ∀ k, P[Z k] = m) {δ : ℝ}
    (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω - m|} ≤
      if a = b then (if δ = 0 then 1 else 0)
      else 2 * Real.exp (-2 * (K : ℝ) * δ ^ 2 / (b - a) ^ 2) := by
  have hab_le : a ≤ b :=
    let ω₀ := Classical.choice (nonempty_of_isProbabilityMeasure P)
    (hab ⟨0, hK⟩ ω₀).1.trans (hab ⟨0, hK⟩ ω₀).2
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  by_cases heq : a = b
  · subst heq; simp only [↓reduceIte]
    have hZc : ∀ k ω, Z k ω = a := fun k ω ↦ le_antisymm (hab k ω).2 (hab k ω).1
    have hm : m = a := by simpa [hZc, probReal_univ] using (hZ_mean ⟨0, hK⟩).symm
    rcases hδ.eq_or_lt with rfl | hδp
    · simp only [↓reduceIte]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    · simp only [hδp.ne', ↓reduceIte]
      rw [show {ω | δ ≤ |(K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω - m|} = ∅ by
        ext ω; simp [hZc, hm, hK0, not_le.mpr hδp], measureReal_empty]
  · simp only [heq, ↓reduceIte]
    have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab_le heq)
    have hsub : ∀ k, HasSubgaussianMGF (fun ω ↦ Z k ω - m) ((‖b - a‖₊ / 2) ^ 2) P := fun k ↦ by
      have hk := hasSubgaussianMGF_of_mem_Icc (μ := P)
        (hZ_meas k).aemeasurable (ae_of_all _ (hab k))
      rwa [hZ_mean k] at hk
    have hZ_indep_sub : iIndepFun (fun k ω ↦ Z k ω - m) P :=
      hZ_indep.comp (fun _ x ↦ x - m) fun _ ↦ measurable_id.sub measurable_const
    have hnn : ((‖b - a‖₊ : ℝ≥0) : ℝ) = b - a := by rw [coe_nnNorm, Real.norm_of_nonneg hba.le]
    have hsum_bd : ∑ _ : Fin K, (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) =
        (K : ℝ) * (b - a) ^ 2 / 4 := by
      simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, hnn, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hexp : -((K : ℝ) * δ) ^ 2 / (2 * ∑ _ : Fin K, (((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
        -2 * (K : ℝ) * δ ^ 2 / (b - a) ^ 2 := by
      rw [hsum_bd]; field_simp [hK0, hba.ne']; ring
    have hKδ : 0 ≤ (K : ℝ) * δ := mul_nonneg (Nat.cast_nonneg K) hδ
    have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep_sub
      (s := Finset.univ) (fun k _ ↦ hsub k) hKδ
    have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hZ_indep_sub.comp (fun _ (x : ℝ) ↦ -x) fun _ ↦ measurable_neg)
      (s := Finset.univ) (fun k _ ↦ (hsub k).neg) hKδ
    dsimp only [Function.comp_def, Pi.neg_apply] at h2
    rw [NNReal.coe_sum] at h1 h2
    have hpos_set : {ω | δ ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω - m} =
        {ω | (K : ℝ) * δ ≤ ∑ k : Fin K, (Z k ω - m)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      constructor
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K)
        rwa [mul_sub, ← mul_assoc, mul_inv_cancel₀ hK0, one_mul] at h'
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg K))
        rwa [← mul_assoc, inv_mul_cancel₀ hK0, one_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hK0, one_mul] at h'
    have hneg_set : {ω | δ ≤ -((K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω - m)} =
        {ω | (K : ℝ) * δ ≤ ∑ k : Fin K, -(Z k ω - m)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      constructor
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K)
        rw [mul_neg, mul_sub, ← mul_assoc, mul_inv_cancel₀ hK0, one_mul] at h'
        linarith
      · intro h
        have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg K))
        rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ hK0, one_mul] at h'
        linarith
    rw [show {ω | δ ≤ |(K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω - m|} =
        {ω | δ ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω - m} ∪
          {ω | δ ≤ -((K : ℝ)⁻¹ * ∑ k : Fin K, Z k ω - m)} by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs', le_neg, or_comm],
      hpos_set, hneg_set]
    rw [hexp] at h1 h2
    exact (measureReal_union_le _ _).trans (by linarith)

/-- A.e. equivalence between `normMeasMeasure F μ` and `μ.map (Function.uncurry F)`. -/
theorem ae_normMeasMeasure_iff {X Z Y : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {μ : Measure (X × Z)} [IsFiniteMeasure μ]
    {P : Y → Prop} :
    (∀ᵐ y ∂(normMeasMeasure F μ), P y) ↔ ∀ᵐ y ∂(μ.map (Function.uncurry F)), P y := by
  simp only [ae_iff, normMeasMeasure_def, smul_apply, smul_eq_mul, mul_eq_zero,
    ENNReal.inv_eq_zero, measure_ne_top μ _, false_or]

private noncomputable def fiberKernelMeas {X Z Y : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] (κ : Kernel Y (X × Z)) (p : ℝ)
    (y : Y) : ℝ :=
  (∫⁻ q, ENNReal.ofReal ((dist q.1.1 q.2.1) ^ p) ∂(κ ×ₖ κ) y).toReal

private lemma measurable_fiberKernelMeas {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] (κ : Kernel Y (X × Z)) {p : ℝ} (hp : 0 ≤ p) :
    Measurable (fiberKernelMeas κ p) :=
  ENNReal.measurable_toReal.comp
    (ENNReal.measurable_ofReal.comp (continuous_pairDistPow X Z hp).measurable).lintegral_kernel

private noncomputable def truncPairDistPow {X Z Y : Type*} [PseudoMetricSpace X]
    (M₁ : Set X) (E : Set Z) (s' : X × Z → Y) (p : ℝ) (y : Y) (q : Fin 2 → X × Z) : ℝ := by
  classical
  exact if q 0 ∈ M₁ ×ˢ E ∧ q 1 ∈ M₁ ×ˢ E ∧ s' (q 0) = y ∧ s' (q 1) = y
    then pairDistPowKernel X Z p q else 0

private lemma truncPairDistPow_mem_Icc {X Z Y : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁) {E : Set Z} {s' : X × Z → Y}
    (hs' : ∀ q ∈ M₁ ×ˢ E, s' q = Function.uncurry F q) {p : ℝ} (hp : 0 ≤ p) (y : Y)
    (q : Fin 2 → X × Z) :
    truncPairDistPow M₁ E s' p y q ∈ Set.Icc 0 (maxFiberPairDistPow F M₁ E p) := by
  classical dsimp only [truncPairDistPow]; split_ifs with h
  · exact ⟨Real.rpow_nonneg dist_nonneg p, dist_rpow_le_maxFiberPairDistPow hM₁ hp
      (((hs' _ h.1).symm.trans h.2.2.1) ▸ mem_measurementImage_of_mem h.1.1 h.1.2)
      (mem_feasibleSet_iff.mpr ⟨h.1.1, (q 0).2, h.1.2, (hs' _ h.1).symm.trans h.2.2.1⟩)
      (mem_feasibleSet_iff.mpr ⟨h.2.1.1, (q 1).2, h.2.1.2, (hs' _ h.2.1).symm.trans h.2.2.2⟩)⟩
  · exact ⟨le_rfl, maxFiberPairDistPow_nonneg F M₁ E p⟩

private lemma measurable_truncPairDistPow_prod {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Z] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {N₀ : ℕ} {M₁ : Set X} {E : Set Z}
    (hM₁ : MeasurableSet M₁) (hE : MeasurableSet E) {s' : X × Z → Y} (hs' : Measurable s')
    {p : ℝ} (hp : 0 ≤ p) (e : Fin 2 ↪ Fin N₀) :
    Measurable (fun yx : Y × (Fin N₀ → X × Z) ↦ truncPairDistPow M₁ E s' p yx.1 (yx.2 ∘ e)) := by
  classical
  have hME := hM₁.prod hE; have hD := (isClosed_diagonal (X := Y)).measurableSet
  have hm0 : Measurable (fun yx : Y × (Fin N₀ → X × Z) ↦ yx.2 (e 0)) :=
    (measurable_pi_apply (e 0)).comp measurable_snd
  have hm1 : Measurable (fun yx : Y × (Fin N₀ → X × Z) ↦ yx.2 (e 1)) :=
    (measurable_pi_apply (e 1)).comp measurable_snd
  have hcond : MeasurableSet {yx : Y × (Fin N₀ → X × Z) |
      yx.2 (e 0) ∈ M₁ ×ˢ E ∧ yx.2 (e 1) ∈ M₁ ×ˢ E ∧
        s' (yx.2 (e 0)) = yx.1 ∧ s' (yx.2 (e 1)) = yx.1} := by
    let p0 : Y × (Fin N₀ → X × Z) → X × Z := fun yx ↦ yx.2 (e 0)
    let p1 : Y × (Fin N₀ → X × Z) → X × Z := fun yx ↦ yx.2 (e 1)
    rw [show {yx : Y × (Fin N₀ → X × Z) |
        yx.2 (e 0) ∈ M₁ ×ˢ E ∧ yx.2 (e 1) ∈ M₁ ×ˢ E ∧
          s' (yx.2 (e 0)) = yx.1 ∧ s' (yx.2 (e 1)) = yx.1} =
        ((p0 ⁻¹' (M₁ ×ˢ E)) ∩ (p1 ⁻¹' (M₁ ×ˢ E))) ∩
          (((fun yx ↦ (s' (p0 yx), yx.1)) ⁻¹' Set.diagonal Y) ∩
            ((fun yx ↦ (s' (p1 yx), yx.1)) ⁻¹' Set.diagonal Y)) by
      ext yx; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff,
        Set.mem_ofPred_eq, p0, p1, and_assoc]]
    exact ((hm0 hME).inter (hm1 hME)).inter
      ((((hs'.comp hm0).prodMk measurable_fst) hD).inter
        (((hs'.comp hm1).prodMk measurable_fst) hD))
  exact Measurable.ite hcond ((measurable_pairDistPowKernel hp).comp
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (e i)).comp measurable_snd))
    measurable_const

private lemma measurable_truncPairDistPow {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Z] [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {M₁ : Set X} {E : Set Z} (hM₁ : MeasurableSet M₁)
    (hE : MeasurableSet E) {s' : X × Z → Y} (hs' : Measurable s') {p : ℝ} (hp : 0 ≤ p) (y : Y) :
    Measurable (truncPairDistPow M₁ E s' p y) :=
  (measurable_truncPairDistPow_prod hM₁ hE hs' hp (Equiv.refl (Fin 2)).toEmbedding).comp
    (measurable_const.prodMk measurable_id)

private lemma orderedUStatistic_mem_Icc {m n : ℕ} (hmn : m ≤ n) {α : Type*}
    {h : (Fin m → α) → ℝ} {a b : ℝ} (hab : ∀ q, h q ∈ Set.Icc a b) (x : Fin n → α) :
    orderedUStatistic h x ∈ Set.Icc a b := by
  have hne : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩⟩
  have hc : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin n) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hconst : ∀ c : ℝ, (Fintype.card (Fin m ↪ Fin n) : ℝ)⁻¹ * ∑ _ : Fin m ↪ Fin n, c = c :=
    fun c ↦ by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc.ne', one_mul]
  rw [orderedUStatistic_def, smul_eq_mul]
  exact ⟨(hconst a).symm.trans_le (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ ↦ (hab _).1) (inv_nonneg.mpr hc.le)),
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ (hab _).2)
      (inv_nonneg.mpr hc.le)).trans_eq (hconst b)⟩

/-- Existence of a measurable extension `s'` agreeing with `uncurry F` on `M₁ ×ˢ E`. -/
theorem exists_restrictedForward_of_pos {X Z Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X}
    {E : Set Z} (hM₁ : MeasurableSet M₁) (hE : MeasurableSet E)
    (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F))) {μ : Measure (X × Z)}
    (hpos : 0 < μ (M₁ ×ˢ E)) :
    ∃ s' : X × Z → Y, Measurable s' ∧ ∀ q ∈ M₁ ×ˢ E, s' q = Function.uncurry F q := by
  have hne : (M₁ ×ˢ E).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty.mp hem, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  let q₀ := Classical.choice hne.to_subtype
  exact ⟨restrictedForward F M₁ E (F q₀.1.1 q₀.1.2), measurable_restrictedForward hM₁ hE hF _,
    fun q hq ↦ (restrictedForward_of_mem hq).trans (Function.uncurry_apply_pair F q.1 q.2).symm⟩

/-- Samples from `normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀` lie in `(M₁ ×ˢ E)` and the
fiber of `F` a.s. -/
theorem ae_block_mem_fiber {X Z Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [MeasurableSpace Z]
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁)
    {E : Set Z} (hE : MeasurableSet E)
    (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F))) {μ : Measure (X × Z)}
    [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hpos : 0 < μ (M₁ ×ˢ E)) {N : Set Y}
    {κ : Kernel Y (X × Z)} (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ)
    (κ' : Kernel Y (X × Z)) [IsMarkovKernel κ']
    (hκ' : ∀ᵐ y ∂(normMeasMeasure F μ), κ' y = κ y) {s' : X × Z → Y} (hs'_meas : Measurable s')
    (hs'_mem : ∀ q ∈ M₁ ×ˢ E, s' q = Function.uncurry F q) (N₀ : ℕ) :
    ∀ᵐ yx ∂(normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀),
      ∀ n : Fin N₀, yx.2 n ∈ M₁ ×ˢ E ∧ Function.uncurry F (yx.2 n) = yx.1 := by
  have := isProbabilityMeasure_normMeasMeasure hM₁.isClosed.measurableSet hE hF μ hsupp hpos
  have hM := hM₁.isClosed.measurableSet.prod hE
  have : IsFiniteKernel κ := hdis.isFiniteKernel
  let G : Set (Y × (Fin N₀ → X × Z)) :=
    {yx | ∀ n : Fin N₀, yx.2 n ∈ M₁ ×ˢ E ∧ s' (yx.2 n) = yx.1}
  have hG_meas : MeasurableSet G := by
    have hD := (isClosed_diagonal (X := Y)).measurableSet
    rw [show G = ⋂ n : Fin N₀, ((fun yx : Y × (Fin N₀ → X × Z) ↦ yx.2 n) ⁻¹' (M₁ ×ˢ E)) ∩
        ((fun yx : Y × (Fin N₀ → X × Z) ↦ (s' (yx.2 n), yx.1)) ⁻¹' Set.diagonal Y) by
      ext yx; simp [G]]
    exact MeasurableSet.iInter fun n ↦ ((measurable_pi_apply n).comp measurable_snd hM).inter
      (((hs'_meas.comp ((measurable_pi_apply n).comp measurable_snd)).prodMk measurable_fst) hD)
  have hG_null : (normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀) Gᶜ = 0 := by
    rw [Measure.compProd_apply hG_meas.compl]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hG_meas.compl)).mpr ?_
    have h_ae_mem : ∀ᵐ y ∂(normMeasMeasure F μ),
        κ' y = κ y ∧ y ∉ N ∧ ∀ᵐ q ∂(κ y), q ∈ M₁ ×ˢ E ∧ Function.uncurry F q = y :=
      hκ'.and (ae_normMeasMeasure_iff.mpr (ae_fiber_mem_support hM hsupp hdis))
    filter_upwards [h_ae_mem] with y ⟨hyκ, hyN, hae_q⟩
    have : IsProbabilityMeasure (κ y) := hdis.isProbabilityMeasure_of_notMem hyN
    rw [piMarkovKernel_apply, hyκ, show Prod.mk y ⁻¹' Gᶜ =
        ⋃ n : Fin N₀, Function.eval n ⁻¹' (M₁ ×ˢ E ∩ s' ⁻¹' {y})ᶜ by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq, Function.eval, Set.mem_singleton_iff, G]
      exact ⟨fun h ↦ by push Not at h; rcases h with ⟨n, hn⟩; exact ⟨n, by tauto⟩,
        fun ⟨n, hn⟩ h ↦ hn (h n)⟩]
    refine measure_iUnion_null fun n ↦ ?_
    rw [(measurePreserving_eval (fun _ : Fin N₀ ↦ κ y) n).measure_preimage
      ((hM.inter (hs'_meas (measurableSet_singleton y))).compl.nullMeasurableSet),
      measure_eq_zero_iff_ae_notMem]
    exact hae_q.mono fun q ⟨hqM, hqF⟩ hmem ↦ by
      change ¬ (q ∈ M₁ ×ˢ E ∧ s' q = y) at hmem
      exact hmem ⟨hqM, (hs'_mem q hqM).trans hqF⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hG_null] with yx hyx n
  have hn := not_not.mp hyx n; exact ⟨hn.1, (hs'_mem (yx.2 n) hn.1).symm.trans hn.2⟩

private lemma ae_fiber_truncPairDistPow {X Z Y : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace Y] {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁) {E : Set Z}
    (hE : MeasurableSet E) (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
    {μ : Measure (X × Z)} [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hpos : 0 < μ (M₁ ×ˢ E))
    {N : Set Y} {κ : Kernel Y (X × Z)} (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ)
    (κ' : Kernel Y (X × Z))
    (hκ' : ∀ᵐ y ∂(normMeasMeasure F μ), κ' y = κ y) {s' : X × Z → Y}
    (hs'_mem : ∀ q ∈ M₁ ×ˢ E, s' q = Function.uncurry F q) {p : ℝ} (hp : 0 ≤ p) (N₀ : ℕ) :
    ∀ᵐ y ∂(normMeasMeasure F μ), y ∉ N ∧ κ' y = κ y ∧ IsProbabilityMeasure (κ y) ∧
      fiberKernelSizePow κ p y = fiberKernelMeas κ p y ∧
      fiberKernelMeas κ p y ∈ Set.Icc 0 (maxFiberPairDistPow F M₁ E p) ∧
      fiberKernelSizePow κ p y =
        ∫ q : Fin 2 → X × Z, truncPairDistPow M₁ E s' p y q ∂(Measure.pi fun _ : Fin 2 ↦ κ y) ∧
      ∀ᵐ x : Fin N₀ → X × Z ∂(Measure.pi fun _ : Fin N₀ ↦ κ y),
        orderedUStatistic (pairDistPowKernel X Z p) x =
          orderedUStatistic (truncPairDistPow M₁ E s' p y) x := by
  have := isProbabilityMeasure_normMeasMeasure hM₁.isClosed.measurableSet hE hF μ hsupp hpos
  have hM := hM₁.isClosed.measurableSet.prod hE; have : IsFiniteKernel κ := hdis.isFiniteKernel
  have hf_meas : Measurable (fun q : (X × Z) × (X × Z) ↦ (dist q.1.1 q.2.1) ^ p) :=
    (continuous_pairDistPow X Z hp).measurable
  have h_ae_all : ∀ᵐ y ∂(normMeasMeasure F μ), κ' y = κ y ∧
      (y ∉ N ∧ ∀ᵐ q ∂(κ y), q ∈ M₁ ×ˢ E ∧ Function.uncurry F q = y) ∧
      fiberKernelSizePow κ p y =
          (∫⁻ q, ENNReal.ofReal ((dist q.1.1 q.2.1) ^ p) ∂(κ ×ₖ κ) y).toReal ∧
        ∫⁻ q, ENNReal.ofReal ((dist q.1.1 q.2.1) ^ p) ∂(κ ×ₖ κ) y ≤
          ENNReal.ofReal (maxFiberPairDistPow F M₁ E p) :=
    hκ'.and ((ae_normMeasMeasure_iff.mpr (ae_fiber_mem_support hM hsupp hdis)).and
      (ae_normMeasMeasure_iff.mpr (fiberKernelSizePow_ae_eq_toReal hM₁ hE hsupp hdis hp)))
  filter_upwards [h_ae_all] with y ⟨hyκ, ⟨hyN, hae_q⟩, ⟨hy_eq, hy_le⟩⟩
  have : IsProbabilityMeasure (κ y) := hdis.isProbabilityMeasure_of_notMem hyN
  have h_pi : fiberKernelSizePow κ p y =
      ∫ q : Fin 2 → X × Z, pairDistPowKernel X Z p q ∂(Measure.pi fun _ : Fin 2 ↦ κ y) := by
    have h1 := (measurePreserving_piFinTwo (κ y)).integral_comp'
      (fun q : (X × Z) × (X × Z) ↦ (dist q.1.1 q.2.1) ^ p)
    have h2 : ∫ q : (X × Z) × (X × Z), (dist q.1.1 q.2.1) ^ p ∂((κ y).prod (κ y)) =
        (∫⁻ q, ENNReal.ofReal ((dist q.1.1 q.2.1) ^ p) ∂(κ ×ₖ κ) y).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg dist_nonneg p)
        hf_meas.aestronglyMeasurable, ← Kernel.prod_apply κ κ y]
    exact hy_eq.trans (h1.trans h2).symm
  have hae_fin : ∀ (n : ℕ), ∀ᵐ x : Fin n → X × Z ∂(Measure.pi fun _ : Fin n ↦ κ y),
      ∀ i : Fin n, x i ∈ M₁ ×ˢ E ∧ Function.uncurry F (x i) = y := fun n ↦
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ κ y) i).quasiMeasurePreserving.ae hae_q
  refine ⟨hyN, hyκ, this, hy_eq, ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal (maxFiberPairDistPow_nonneg F M₁ E p) hy_le⟩, ?_, ?_⟩
  · refine h_pi.trans (integral_congr_ae ((hae_fin 2).mono fun q hq ↦ ?_))
    classical have h0 := hq 0; have h1 := hq 1
    simp [truncPairDistPow, h0.1, h1.1, hs'_mem _ h0.1, hs'_mem _ h1.1, h0.2, h1.2]
  · refine (hae_fin N₀).mono fun x hx ↦ ?_
    simp only [orderedUStatistic_def]; congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    classical have h0 := hx (e 0); have h1 := hx (e 1)
    simp [truncPairDistPow, h0.1, h1.1, hs'_mem _ h0.1, hs'_mem _ h1.1, h0.2, h1.2]

/-- Exponential decay `2 * exp (-n * c) → 0` as `n → ∞` for `0 < c`. -/
theorem tendsto_two_mul_exp_neg_const_mul {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) * c)) Filter.atTop (nhds 0) := by
  have hbot : Filter.Tendsto (fun n : ℕ ↦ -(n : ℝ) * c) Filter.atTop Filter.atBot := by
    rw [Filter.tendsto_atTop_atBot]; intro b; obtain ⟨n₀, hn₀⟩ := exists_nat_gt (-b / c)
    exact ⟨n₀, fun n hn ↦ by
      have h1 : -b / c ≤ (n : ℝ) := hn₀.le.trans (Nat.cast_le.mpr hn)
      have h2 : -b ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp h1
      linarith⟩
  simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (2 : ℝ)

/-- Growth `N_samp K / log K → ∞` implies `2 ≤ N_samp K` eventually. -/
theorem eventually_two_le_of_div_log_tendsto {N_samp : ℕ → ℕ}
    (hN_log : Filter.Tendsto (fun K : ℕ ↦ (N_samp K : ℝ) / Real.log K) Filter.atTop Filter.atTop) :
    ∀ᶠ K : ℕ in Filter.atTop, 2 ≤ N_samp K := by
  filter_upwards [hN_log.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with K h1 h2
  have hlog : (1 : ℝ) ≤ Real.log K := h2
  exact_mod_cast (show (2 : ℝ) ≤ 2 * Real.log K by linarith).trans
    ((le_div_iff₀ (by linarith)).mp h1)

/-- Union-bound error probability `2 * K * exp (-⌊N K / 2⌋ * δ^2 / (2 v^2)) + ... → 0`
under `N_samp K / log K → ∞`. -/
theorem tendsto_unionBound_tail_zero {N_samp : ℕ → ℕ}
    (hN_log : Filter.Tendsto (fun K : ℕ ↦ (N_samp K : ℝ) / Real.log K) Filter.atTop Filter.atTop)
    {δ v : ℝ} (hδ : 0 < δ) (hv : 0 < v) :
    Filter.Tendsto (fun K : ℕ ↦
      2 * (K : ℝ) * Real.exp (-((N_samp K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2)) +
        2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v ^ 2))) Filter.atTop (nhds 0) := by
  let c := δ ^ 2 / (2 * v ^ 2); have hc_pos : 0 < c := by positivity
  have h1 : Filter.Tendsto (fun K : ℕ ↦
      2 * (K : ℝ) * Real.exp (-((N_samp K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun K : ℕ ↦ 2 * (K : ℝ)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [Filter.eventually_ge_atTop 3, hN_log.eventually_ge_atTop (4 / c + 1),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with K hK hNK hlogK
    have hlogK' : (1 : ℝ) ≤ Real.log K := hlogK
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hN_half : (2 / c) * Real.log K ≤ ((N_samp K / 2 : ℕ) : ℝ) := by
      have hnat : (N_samp K : ℝ) ≤ 2 * ((N_samp K / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : N_samp K ≤ 2 * (N_samp K / 2) + 1)
      have h_mul : (4 / c + 1) * Real.log K ≤ (N_samp K : ℝ) :=
        (le_div_iff₀ (by linarith)).mp hNK
      calc (2 / c) * Real.log K = (4 / c) * Real.log K / 2 := by ring
        _ ≤ ((4 / c + 1) * Real.log K - 1) / 2 := by linarith
        _ ≤ ((N_samp K / 2 : ℕ) : ℝ) := by linarith
    have hexp : -((N_samp K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2) ≤ Real.log (((K : ℝ) ^ 2)⁻¹) := by
      rw [Real.log_inv, Real.log_pow]
      have h2 : 2 * Real.log K ≤ ((N_samp K / 2 : ℕ) : ℝ) * c :=
        (show 2 * Real.log K = (2 / c * Real.log K) * c by field_simp [hc_pos.ne']).trans_le
          (mul_le_mul_of_nonneg_right hN_half hc_pos.le)
      linarith [show -((N_samp K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2) =
        -(((N_samp K / 2 : ℕ) : ℝ) * c) by simp only [c]; ring]
    calc 2 * (K : ℝ) * Real.exp (-((N_samp K / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v ^ 2))
        ≤ 2 * (K : ℝ) * Real.exp (Real.log (((K : ℝ) ^ 2)⁻¹)) := by gcongr
      _ = 2 * (K : ℝ)⁻¹ := by rw [Real.exp_log (by positivity)]; field_simp [hK_pos.ne']
  have h2 : Filter.Tendsto (fun K : ℕ ↦ 2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v ^ 2)))
      Filter.atTop (nhds 0) :=
    (tendsto_two_mul_exp_neg_const_mul hc_pos).congr fun _ ↦ by congr 2; simp only [c]; ring
  simpa using h1.add h2

private lemma measureReal_abs_sub_le_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {m δ c : ℝ}
    (hle : P.real {ω | δ ≤ |f ω - m|} ≤ c) :
    1 - c ≤ P.real {ω | |f ω - m| ≤ δ} := by
  have huniv : (Set.univ : Set Ω) ⊆ {ω | |f ω - m| ≤ δ} ∪ {ω | δ ≤ |f ω - m|} :=
    fun ω _ ↦ le_total |f ω - m| δ
  have h1 : (1 : ℝ) ≤ P.real {ω | |f ω - m| ≤ δ} + P.real {ω | δ ≤ |f ω - m|} :=
    probReal_univ.symm.trans_le
      ((measureReal_mono huniv (measure_ne_top _ _)).trans (measureReal_union_le _ _))
  linarith

private lemma sampleAverageKernelSizePow_congr_fst {X Z Y Ω : Type*} [PseudoMetricSpace X]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} {K N₀ : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀))
    (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hA_x : ∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1) {p : ℝ} (hp : 0 < p) :
    (fun ω ↦ (averageKernelSize (A ω) p) ^ p) =ᵐ[P]
      fun ω ↦ sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p := by
  filter_upwards [hA_x] with ω hω
  rw [averageKernelSize_pow_eq_sampleAverageKernelSizePow (A ω) hp,
    sampleAverageKernelSizePow_def, sampleAverageKernelSizePow_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [orderedUStatistic_def, pairDistPowKernel_apply]; congr 1
  exact Finset.sum_congr rfl fun e _ ↦ by simp [hω k (e 0), hω k (e 1)]

private lemma normAsymptoticAverageKernelSizePow_eq_inv_measImage {X Z Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [MeasurableSpace Z] [MeasurableSpace Y]
    {F : X → Z → Y} {M₁ : Set X} {E : Set Z} (hM₁ : MeasurableSet M₁) (hE : MeasurableSet E)
    (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F))) (μ : Measure (X × Z))
    (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hM₂ : MeasurableSet (measurementImage F M₁ E))
    (κ : Kernel Y (X × Z)) (p : ℝ) :
    normAsymptoticAverageKernelSizePow F μ κ p =
      ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal⁻¹ *
        (asymptoticAverageKernelSize F μ κ p) ^ p := by
  rw [normAsymptoticAverageKernelSizePow_def, measure_univ_eq_of_compl_null μ hsupp,
    ← map_uncurry_measurementImage_eq hM₁ hE hF μ hsupp hM₂]

section ConvKernelTheorems

variable {X Z Y : Type*}
  [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : X → Z → Y} {M₁ : Set X} (hM₁ : IsCompact M₁) {E : Set Z} (hE : MeasurableSet E)
  (hF : Measurable ((M₁ ×ˢ E).domRestrict (Function.uncurry F)))
  (μ : Measure (X × Z)) [IsFiniteMeasure μ] (hsupp : μ (M₁ ×ˢ E)ᶜ = 0) (hpos : 0 < μ (M₁ ×ˢ E))
  {N : Set Y} {κ : Kernel Y (X × Z)} (hdis : IsFiberwiseDisintegration (Function.uncurry F) μ N κ)
  (κ' : Kernel Y (X × Z)) [IsMarkovKernel κ'] (hκ' : ∀ᵐ y ∂(normMeasMeasure F μ), κ' y = κ y)
include hM₁ hE hF hsupp hpos hdis hκ'

/-- Per-block Hoeffding tail inequality for the conditional `U`-statistic around
`fiberKernelSizePow κ p (Y_rv ω)` under two-stage sampling (`2 ≤ N₀`). -/
theorem perBlock_orderedUStatistic_prob_le_guarded {p : ℝ} (hp : 0 ≤ p) {N₀ : ℕ} (hN₀ : 2 ≤ N₀)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y_rv : Ω → Y) (X_rv : Ω → Fin N₀ → X × Z) (hY_meas : Measurable Y_rv)
    (hX_meas : Measurable X_rv)
    (h_law : P.map (fun ω ↦ (Y_rv ω, X_rv ω)) = normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |orderedUStatistic (pairDistPowKernel X Z p) (X_rv ω) -
        fiberKernelSizePow κ p (Y_rv ω)|} ≤
      if maxFiberPairDistPow F M₁ E p = 0 then (if δ = 0 then 1 else 0)
      else 2 * Real.exp
        (-2 * ((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (maxFiberPairDistPow F M₁ E p) ^ 2) := by
  have := isProbabilityMeasure_normMeasMeasure hM₁.isClosed.measurableSet hE hF μ hsupp hpos
  have : IsFiniteKernel κ := hdis.isFiniteKernel
  obtain ⟨s', hs'_meas, hs'_mem⟩ :=
    exists_restrictedForward_of_pos hM₁.isClosed.measurableSet hE hF hpos
  have hae := ae_fiber_truncPairDistPow hM₁ hE hF hsupp hpos hdis κ' hκ' hs'_mem hp N₀
  have hP_Y : P.map Y_rv = normMeasMeasure F μ := by
    rw [← Measure.fst_map_prodMk hY_meas hX_meas, h_law, Measure.fst_compProd]
  have hae_Y : (fun ω ↦ fiberKernelSizePow κ p (Y_rv ω)) =ᵐ[P]
      fun ω ↦ fiberKernelMeas κ p (Y_rv ω) := by
    have hae_map : ∀ᵐ y ∂(P.map Y_rv), fiberKernelSizePow κ p y = fiberKernelMeas κ p y := by
      rw [hP_Y]; exact hae.mono fun _ h ↦ h.2.2.2.1
    exact ae_of_ae_map hY_meas.aemeasurable hae_map
  have hmU : Measurable
      (fun x : Fin N₀ → X × Z ↦ orderedUStatistic (pairDistPowKernel X Z p) x) := by
    simp only [orderedUStatistic_def, smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
      (measurable_pairDistPowKernel hp).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (e i)))
  let S' : Set (Y × (Fin N₀ → X × Z)) :=
    {yx | δ ≤ |orderedUStatistic (pairDistPowKernel X Z p) yx.2 - fiberKernelMeas κ p yx.1|}
  have hS'_meas : MeasurableSet S' := measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      ((hmU.comp measurable_snd).sub ((measurable_fiberKernelMeas κ hp).comp measurable_fst)))
  have hae_S' :
      ({ω | δ ≤ |orderedUStatistic (pairDistPowKernel X Z p) (X_rv ω) -
          fiberKernelSizePow κ p (Y_rv ω)|} : Set Ω) =ᵐ[P]
        (fun ω ↦ (Y_rv ω, X_rv ω)) ⁻¹' S' :=
    hae_Y.mono fun ω hω ↦ by
      dsimp only at hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S', hω]
  have hcong : P.real {ω | δ ≤ |orderedUStatistic (pairDistPowKernel X Z p) (X_rv ω) -
        fiberKernelSizePow κ p (Y_rv ω)|} =
      (normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀).real S' := by
    rw [measureReal_congr hae_S', measureReal_def,
      ← Measure.map_apply (hY_meas.prodMk hX_meas) hS'_meas, h_law]; rfl
  rw [hcong, measureReal_def, Measure.compProd_apply hS'_meas]
  let B := if maxFiberPairDistPow F M₁ E p = 0 then (if δ = 0 then 1 else 0)
    else 2 * Real.exp (-2 * ((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (maxFiberPairDistPow F M₁ E p) ^ 2)
  refine ENNReal.toReal_le_of_le_ofReal (by split_ifs <;> positivity) ?_
  calc ∫⁻ y, (piMarkovKernel κ' N₀ y) (Prod.mk y ⁻¹' S') ∂(normMeasMeasure F μ)
      ≤ ∫⁻ _ : Y, ENNReal.ofReal B ∂(normMeasMeasure F μ) := by
        refine lintegral_mono_ae (hae.mono fun y ⟨_, hyκ, hyP, hy_fm, _, hy_int, hy_u⟩ ↦ ?_)
        have hae_x : (Prod.mk y ⁻¹' S' : Set (Fin N₀ → X × Z)) =ᵐ[Measure.pi fun _ : Fin N₀ ↦ κ y]
            {x | δ ≤ |orderedUStatistic (truncPairDistPow M₁ E s' p y) x -
              ∫ q : Fin 2 → X × Z, truncPairDistPow M₁ E s' p y q
                ∂(Measure.pi fun _ : Fin 2 ↦ κ y)|} :=
          hy_u.mono fun x hx ↦ by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, S', hx, ← hy_fm, hy_int]
        rw [piMarkovKernel_apply, hyκ, measure_congr hae_x,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
        refine ENNReal.ofReal_le_ofReal ((measureReal_abs_orderedUStatistic_sub_ge_le_guarded
          (m := 2) (n := N₀) (by norm_num) hN₀ (κ y)
          (measurable_truncPairDistPow hM₁.isClosed.measurableSet hE hs'_meas hp y)
          (truncPairDistPow_mem_Icc hM₁ hs'_mem hp y) hδ).trans_eq ?_)
        dsimp only [B]; by_cases hv : maxFiberPairDistPow F M₁ E p = 0
        · simp [hv]
        · simp [hv, Ne.symm hv, sub_zero]
    _ = ENNReal.ofReal B := by simp

/-- **Theorem `thm:convavgalgnon` (Union-bound form, guarded at `v_max = 0`)**
(`arxivedited.tex:1611-1616, 1920-1981`). -/
theorem convAvgAlg_union_bound_prob_le_guarded {p : ℝ} (hp : 0 < p) {K N₀ : ℕ} (hK : 0 < K)
    (hN₀ : 2 ≤ N₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hY_indep : iIndepFun Y_samp P)
    (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p|} ≤
      if maxFiberPairDistPow F M₁ E p = 0 then (if δ = 0 then 1 else 0)
      else 2 * (K : ℝ) * Real.exp
          (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) +
        2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) := by
  let v_max := maxFiberPairDistPow F M₁ E p
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · refine ((measureReal_mono (Set.subset_univ _)
        (measure_ne_top _ _)).trans_eq probReal_univ).trans ?_
    by_cases hv : v_max = 0
    · simp [v_max, hv]
    · simp only [v_max, hv, ↓reduceIte]; have hK1 : (1 : ℝ) ≤ K := mod_cast hK
      have h0 : -((N₀ / 2 : ℕ) : ℝ) * (0 : ℝ) ^ 2 / (2 * v_max ^ 2) = 0 := by ring
      have h1 : -(K : ℝ) * (0 : ℝ) ^ 2 / (2 * v_max ^ 2) = 0 := by ring
      rw [h0, h1, Real.exp_zero]; linarith
  have := isProbabilityMeasure_normMeasMeasure hM₁.isClosed.measurableSet hE hF μ hsupp hpos
  have : IsFiniteKernel κ := hdis.isFiniteKernel
  obtain ⟨_, _, hs'_mem⟩ :=
    exists_restrictedForward_of_pos hM₁.isClosed.measurableSet hE hF hpos
  have hae := ae_fiber_truncPairDistPow hM₁ hE hF hsupp hpos hdis κ' hκ' hs'_mem hp.le N₀
  let truncFiber : Y → ℝ := fun y ↦ min (fiberKernelMeas κ p y) v_max
  have htf_meas : Measurable truncFiber :=
    (measurable_fiberKernelMeas κ hp.le).min measurable_const
  let Z_rv : Fin K → Ω → ℝ := fun k ω ↦ truncFiber (Y_samp k ω)
  have hP_Y : ∀ k, P.map (Y_samp k) = normMeasMeasure F μ := fun k ↦ by
    rw [← Measure.fst_map_prodMk (hY_meas k) (hX_meas k), h_block_law k, Measure.fst_compProd]
  have hZ_mean : ∀ k, P[Z_rv k] = normAsymptoticAverageKernelSizePow F μ κ p := fun k ↦ by
    rw [← integral_map (hY_meas k).aemeasurable htf_meas.aestronglyMeasurable, hP_Y k,
      normAsymptoticAverageKernelSizePow_eq_integral F μ κ hp]
    refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
    dsimp only [truncFiber]
    rw [min_eq_left hy.2.2.2.2.1.2, ← hy.2.2.2.1, fiberKernelSizePow_apply]
  let A : Fin K → Set Ω := fun k ↦ {ω | δ / 2 ≤
    |orderedUStatistic (pairDistPowKernel X Z p) (X_samp k ω) -
      fiberKernelSizePow κ p (Y_samp k ω)|}
  let B := {ω | δ / 2 ≤ |(K : ℝ)⁻¹ * ∑ k : Fin K, Z_rv k ω -
    normAsymptoticAverageKernelSizePow F μ κ p|}
  let Nset : Fin K → Set Ω := fun k ↦ {ω | Z_rv k ω ≠ fiberKernelSizePow κ p (Y_samp k ω)}
  have hN_zero : ∀ k, P.real (Nset k) = 0 := fun k ↦ by
    have hae_map : ∀ᵐ y ∂(P.map (Y_samp k)), truncFiber y = fiberKernelSizePow κ p y := by
      rw [hP_Y k]; exact hae.mono fun y hy ↦ by
        dsimp only [truncFiber]; rw [min_eq_left hy.2.2.2.2.1.2, ← hy.2.2.2.1]
    have hae_k : Z_rv k =ᵐ[P] fun ω ↦ fiberKernelSizePow κ p (Y_samp k ω) :=
      ae_of_ae_map (hY_meas k).aemeasurable hae_map
    rw [measureReal_def, ae_iff.mp hae_k, ENNReal.toReal_zero]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsub : {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p|} ⊆
      (⋃ k ∈ Finset.univ, A k) ∪ B ∪ (⋃ k ∈ Finset.univ, Nset k) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, not_or, not_exists] at hnot
    rcases hnot with ⟨⟨hA, hB⟩, hN⟩
    have hdiff : |(K : ℝ)⁻¹ * ∑ k : Fin K,
          orderedUStatistic (pairDistPowKernel X Z p) (X_samp k ω) -
        (K : ℝ)⁻¹ * ∑ k : Fin K, Z_rv k ω| < δ / 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))]
      calc (K : ℝ)⁻¹ * |∑ k : Fin K,
            (orderedUStatistic (pairDistPowKernel X Z p) (X_samp k ω) - Z_rv k ω)|
          ≤ (K : ℝ)⁻¹ * ∑ k : Fin K,
              |orderedUStatistic (pairDistPowKernel X Z p) (X_samp k ω) - Z_rv k ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg K))
        _ < (K : ℝ)⁻¹ * ∑ _ : Fin K, (δ / 2) := mul_lt_mul_of_pos_left
            (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hK⟩, Finset.mem_univ _⟩ fun k _ ↦ by
              rw [not_not.mp (hN k trivial)]; exact not_le.mp (hA k trivial))
            (inv_pos.mpr (Nat.cast_pos.mpr hK))
        _ = δ / 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]
    have htri := (abs_sub_le _ ((K : ℝ)⁻¹ * ∑ k : Fin K, Z_rv k ω) _).trans_lt
      (add_lt_add hdiff (not_le.mp hB))
    rw [add_halves] at htri; exact absurd (hω.trans_lt htri) (lt_irrefl δ)
  have hδ2 : δ / 2 ≠ 0 := by positivity
  have hA_bd : ∀ k, P.real (A k) ≤ if v_max = 0 then 0
      else 2 * Real.exp (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) := fun k ↦ by
    have hpb := perBlock_orderedUStatistic_prob_le_guarded hM₁ hE hF μ hsupp hpos hdis κ' hκ'
      hp.le hN₀ (Y_samp k) (X_samp k) (hY_meas k) (hX_meas k) (h_block_law k)
      (by linarith : 0 ≤ δ / 2)
    by_cases hv : v_max = 0
    · simpa [v_max, hv, hδ2] using hpb
    · simp only [v_max, hv, ↓reduceIte] at hpb ⊢; refine hpb.trans_eq ?_; congr 2; ring
  have hB_bd : P.real B ≤
      if v_max = 0 then 0 else 2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) := by
    have htail := measureReal_abs_avg_sub_le_guarded_of_iIndepFun hK
      (fun k ↦ htf_meas.comp (hY_meas k)) (hY_indep.comp (fun _ ↦ truncFiber) fun _ ↦ htf_meas)
      (fun k ω ↦ ⟨le_min ENNReal.toReal_nonneg (maxFiberPairDistPow_nonneg F M₁ E p),
        min_le_right _ _⟩) hZ_mean (by linarith : 0 ≤ δ / 2)
    by_cases hv : v_max = 0
    · simpa [hv, hδ2] using htail
    · simp only [hv, Ne.symm hv, ↓reduceIte, sub_zero] at htail ⊢
      refine htail.trans_eq ?_; congr 2; ring
  have h_tot := (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_biUnion_finset_le Finset.univ A) hB_bd))
      ((measureReal_biUnion_finset_le Finset.univ Nset).trans_eq
        (Finset.sum_eq_zero fun k _ ↦ hN_zero k))))
  by_cases hv : v_max = 0
  · simp only [v_max, hv, ↓reduceIte, hδ_pos.ne'] at h_tot hA_bd hB_bd ⊢
    exact h_tot.trans (by simpa using Finset.sum_le_sum fun k _ ↦ hA_bd k)
  · simp only [v_max, hv, ↓reduceIte] at h_tot hA_bd hB_bd ⊢
    have hsumA : ∑ k : Fin K, P.real (A k) ≤
        2 * (K : ℝ) * Real.exp (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) :=
      (Finset.sum_le_sum fun k _ ↦ hA_bd k).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
    linarith

/-- Union-bound form of `thm:convavgalgnon` when `0 < maxFiberPairDistPow F M₁ E p`. -/
theorem convAvgAlg_union_bound_prob_le {p : ℝ} (hp : 0 < p) {K N₀ : ℕ} (hK : 0 < K) (hN₀ : 2 ≤ N₀)
    (hv : 0 < maxFiberPairDistPow F M₁ E p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hY_indep : iIndepFun Y_samp P)
    (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p|} ≤
      2 * (K : ℝ) * Real.exp
          (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) +
        2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) := by
  simpa [hv.ne'] using convAvgAlg_union_bound_prob_le_guarded hM₁ hE hF μ hsupp hpos hdis κ' hκ'
    hp hK hN₀ Y_samp X_samp hY_meas hY_indep hX_meas h_block_law hδ

/-- Complement `1 - c ≤ P.real {... ≤ δ}` union-bound form of `thm:convavgalgnon` when
`0 < maxFiberPairDistPow F M₁ E p` (`arxivedited.tex:1612-1615`). -/
theorem convAvgAlg_union_bound_prob_ge {p : ℝ} (hp : 0 < p) {K N₀ : ℕ} (hK : 0 < K) (hN₀ : 2 ≤ N₀)
    (hv : 0 < maxFiberPairDistPow F M₁ E p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hY_indep : iIndepFun Y_samp P)
    (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - (2 * (K : ℝ) * Real.exp
          (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) +
        2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2))) ≤
      P.real {ω | |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p| ≤ δ} :=
  measureReal_abs_sub_le_ge_one_sub
    (convAvgAlg_union_bound_prob_le hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN₀ hv
      Y_samp X_samp hY_meas hY_indep hX_meas h_block_law hδ)

/-- Corrected sample-complexity sufficiency for `thm:convavgalgnon` (`arxivedited.tex:1620-1626`,
requiring `⌊N₀/2⌋` rather than `N₀`). -/
theorem convAvgAlg_sampleComplexity_sufficient {p : ℝ} (hp : 0 < p) {K N₀ : ℕ} (hK : 0 < K)
    (hN₀ : 2 ≤ N₀) (hv : 0 < maxFiberPairDistPow F M₁ E p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (Y_samp : Fin K → Ω → Y)
    (X_samp : Fin K → Ω → Fin N₀ → X × Z) (hY_meas : ∀ k, Measurable (Y_samp k))
    (hY_indep : iIndepFun Y_samp P) (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hK_suff : (2 * (maxFiberPairDistPow F M₁ E p) ^ 2 / δ ^ 2) * Real.log (4 / η) ≤ (K : ℝ))
    (hN_suff : (2 * (maxFiberPairDistPow F M₁ E p) ^ 2 / δ ^ 2) *
      Real.log (4 * (K : ℝ) / η) ≤ ((N₀ / 2 : ℕ) : ℝ)) :
    P.real {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p|} ≤ η := by
  have hprob := convAvgAlg_union_bound_prob_le hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN₀ hv
    Y_samp X_samp hY_meas hY_indep hX_meas h_block_law hδ.le
  set v_max := maxFiberPairDistPow F M₁ E p; have hc : 0 < δ ^ 2 / (2 * v_max ^ 2) := by positivity
  have hK_exp : 2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) ≤ η / 2 := by
    have h1 : Real.log (4 / η) ≤ (K : ℝ) * (δ ^ 2 / (2 * v_max ^ 2)) :=
      (show Real.log (4 / η) =
          (2 * v_max ^ 2 / δ ^ 2 * Real.log (4 / η)) * (δ ^ 2 / (2 * v_max ^ 2)) by
        field_simp [hv.ne', hδ.ne']).trans_le (mul_le_mul_of_nonneg_right hK_suff hc.le)
    have hlog : -(K : ℝ) * δ ^ 2 / (2 * v_max ^ 2) ≤ Real.log (η / 4) := by
      have hinv_log : Real.log (η / 4) = -Real.log (4 / η) := by
        rw [Real.log_div hη.ne' (by norm_num), Real.log_div (by norm_num) hη.ne']; ring
      linarith [show -(K : ℝ) * δ ^ 2 / (2 * v_max ^ 2) = -((K : ℝ) * (δ ^ 2 / (2 * v_max ^ 2)))
        by ring]
    calc 2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * v_max ^ 2))
        ≤ 2 * Real.exp (Real.log (η / 4)) := by gcongr
      _ = η / 2 := by rw [Real.exp_log (by positivity)]; ring
  have hN_exp : 2 * (K : ℝ) * Real.exp (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2)) ≤ η / 2 := by
    have h1 : Real.log (4 * (K : ℝ) / η) ≤ ((N₀ / 2 : ℕ) : ℝ) * (δ ^ 2 / (2 * v_max ^ 2)) :=
      (show Real.log (4 * (K : ℝ) / η) = (2 * v_max ^ 2 / δ ^ 2 * Real.log (4 * (K : ℝ) / η)) *
        (δ ^ 2 / (2 * v_max ^ 2)) by field_simp [hv.ne', hδ.ne']).trans_le
        (mul_le_mul_of_nonneg_right hN_suff hc.le)
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hlog : -((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2) ≤ Real.log (η / (4 * (K : ℝ))) := by
      have hinv_log : Real.log (η / (4 * (K : ℝ))) = -Real.log (4 * (K : ℝ) / η) := by
        rw [Real.log_div hη.ne' (by positivity), Real.log_div (by positivity) hη.ne']; ring
      linarith [show -((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2) =
        -(((N₀ / 2 : ℕ) : ℝ) * (δ ^ 2 / (2 * v_max ^ 2))) by ring]
    calc 2 * (K : ℝ) * Real.exp (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * v_max ^ 2))
        ≤ 2 * (K : ℝ) * Real.exp (Real.log (η / (4 * (K : ℝ)))) := by gcongr
      _ = η / 2 := by rw [Real.exp_log (by positivity)]; field_simp [hKpos.ne']; norm_num
  linarith

/-- Complement `1 - η ≤ P.real {... ≤ δ}` sample-complexity sufficiency for `thm:convavgalgnon`
(`arxivedited.tex:1620-1626`, requiring `⌊N₀/2⌋` rather than `N₀`). -/
theorem convAvgAlg_sampleComplexity_sufficient_prob_ge {p : ℝ} (hp : 0 < p) {K N₀ : ℕ}
    (hK : 0 < K) (hN₀ : 2 ≤ N₀) (hv : 0 < maxFiberPairDistPow F M₁ E p) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (Y_samp : Fin K → Ω → Y)
    (X_samp : Fin K → Ω → Fin N₀ → X × Z) (hY_meas : ∀ k, Measurable (Y_samp k))
    (hY_indep : iIndepFun Y_samp P) (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hK_suff : (2 * (maxFiberPairDistPow F M₁ E p) ^ 2 / δ ^ 2) * Real.log (4 / η) ≤ (K : ℝ))
    (hN_suff : (2 * (maxFiberPairDistPow F M₁ E p) ^ 2 / δ ^ 2) *
      Real.log (4 * (K : ℝ) / η) ≤ ((N₀ / 2 : ℕ) : ℝ)) :
    1 - η ≤
      P.real {ω | |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p| ≤ δ} :=
  measureReal_abs_sub_le_ge_one_sub
    (convAvgAlg_sampleComplexity_sufficient hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN₀ hv
      Y_samp X_samp hY_meas hY_indep hX_meas h_block_law hδ hη hK_suff hN_suff)

/-- Convergence of the union-bound form of `thm:convavgalgnon` under `N(K) / log K → ∞`. -/
theorem convAvgAlg_union_bound_tendsto_zero {p : ℝ} (hp : 0 < p) {Ω_K : ℕ → Type*}
    [∀ K, MeasurableSpace (Ω_K K)] {P : ∀ K, Measure (Ω_K K)} [∀ K, IsProbabilityMeasure (P K)]
    (N_samp : ℕ → ℕ)
    (hN_log : Filter.Tendsto (fun K : ℕ ↦ (N_samp K : ℝ) / Real.log K) Filter.atTop Filter.atTop)
    (Y_samp : ∀ K, Fin K → Ω_K K → Y) (X_samp : ∀ K, Fin K → Ω_K K → Fin (N_samp K) → X × Z)
    (hY_meas : ∀ K k, Measurable (Y_samp K k)) (hY_indep : ∀ K, iIndepFun (Y_samp K) (P K))
    (hX_meas : ∀ K k, Measurable (X_samp K k))
    (h_block_law : ∀ K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P K).map (fun ω ↦ (Y_samp K k ω, X_samp K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun K ↦ (P K).real
        {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp K k ω) p -
          normAsymptoticAverageKernelSizePow F μ κ p|})
      Filter.atTop (nhds 0) := by
  have hK_ge : ∀ᶠ K : ℕ in Filter.atTop, 1 ≤ K := Filter.eventually_ge_atTop 1
  have hN_ge := eventually_two_le_of_div_log_tendsto hN_log
  set v_max := maxFiberPairDistPow F M₁ E p
  by_cases hv : v_max = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hK_ge, hN_ge] with K hK hN
    symm; refine le_antisymm ?_ measureReal_nonneg
    simpa [v_max, hv, hδ.ne'] using convAvgAlg_union_bound_prob_le_guarded hM₁ hE hF μ hsupp hpos
      hdis κ' hκ' hp hK hN (Y_samp K) (X_samp K) (hY_meas K) (hY_indep K) (hX_meas K)
      (h_block_law K hK hN) hδ.le
  · have hv_pos : 0 < v_max := lt_of_le_of_ne (maxFiberPairDistPow_nonneg F M₁ E p) (Ne.symm hv)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_unionBound_tail_zero hN_log hδ hv_pos)
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hK_ge, hN_ge] with K hK hN
    exact convAvgAlg_union_bound_prob_le hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN hv_pos
      (Y_samp K) (X_samp K) (hY_meas K) (hY_indep K) (hX_meas K) (h_block_law K hK hN) hδ.le

/-- Direct `averageKernelSize` union-bound form of `thm:convavgalgnon` matching
`eq:convergence` (`arxivedited.tex:1613-1616`) with `(F_* μ)(M₂)` normalization. -/
theorem convAvgAlg_union_bound_averageKernelSize_prob_le {p : ℝ} (hp : 0 < p) {K N₀ : ℕ}
    (hK : 0 < K) (hN₀ : 2 ≤ N₀) (hv : 0 < maxFiberPairDistPow F M₁ E p)
    (hM₂ : MeasurableSet (measurementImage F M₁ E)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀))
    (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hY_indep : iIndepFun Y_samp P)
    (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    (hA_x : ∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(averageKernelSize (A ω) p) ^ p -
        ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal⁻¹ *
          (asymptoticAverageKernelSize F μ κ p) ^ p|} ≤
      2 * (K : ℝ) * Real.exp
          (-((N₀ / 2 : ℕ) : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) +
        2 * Real.exp (-(K : ℝ) * δ ^ 2 / (2 * (maxFiberPairDistPow F M₁ E p) ^ 2)) := by
  have hnorm := normAsymptoticAverageKernelSizePow_eq_inv_measImage
    hM₁.isClosed.measurableSet hE hF μ hsupp hM₂ κ p
  have hae :
      ({ω | δ ≤ |(averageKernelSize (A ω) p) ^ p -
          ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal⁻¹ *
            (asymptoticAverageKernelSize F μ κ p) ^ p|} : Set Ω) =ᵐ[P]
        {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
          normAsymptoticAverageKernelSizePow F μ κ p|} :=
    (sampleAverageKernelSizePow_congr_fst A X_samp hA_x hp).mono fun ω hω ↦ by
      dsimp only at hω; simp [hω, hnorm]
  rw [measureReal_congr hae]
  exact convAvgAlg_union_bound_prob_le hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN₀ hv
    Y_samp X_samp hY_meas hY_indep hX_meas h_block_law hδ

/-- Direct `averageKernelSize` union-bound convergence for `thm:convavgalgnon` matching
`eq:convergence` (`arxivedited.tex:1613-1616`) under `N(K) / log K → ∞`. -/
theorem convAvgAlg_union_bound_averageKernelSize_tendsto_zero {p : ℝ} (hp : 0 < p)
    (hM₂ : MeasurableSet (measurementImage F M₁ E)) {Ω_K : ℕ → Type*}
    [∀ K, MeasurableSpace (Ω_K K)] {P : ∀ K, Measure (Ω_K K)} [∀ K, IsProbabilityMeasure (P K)]
    (N_samp : ℕ → ℕ)
    (hN_log : Filter.Tendsto (fun K : ℕ ↦ (N_samp K : ℝ) / Real.log K) Filter.atTop Filter.atTop)
    (A : ∀ K, Ω_K K → FeasibleAllocation F M₁ E K (fun _ ↦ N_samp K))
    (Y_samp : ∀ K, Fin K → Ω_K K → Y) (X_samp : ∀ K, Fin K → Ω_K K → Fin (N_samp K) → X × Z)
    (hY_meas : ∀ K k, Measurable (Y_samp K k)) (hY_indep : ∀ K, iIndepFun (Y_samp K) (P K))
    (hX_meas : ∀ K k, Measurable (X_samp K k))
    (h_block_law : ∀ K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P K).map (fun ω ↦ (Y_samp K k ω, X_samp K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    (hA_x : ∀ K, 0 < K → 2 ≤ N_samp K →
      ∀ᵐ ω ∂(P K), ∀ k n, (A K ω).x k n = (X_samp K k ω n).1)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun K ↦ (P K).real
        {ω | δ ≤ |(averageKernelSize (A K ω) p) ^ p -
          ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal⁻¹ *
            (asymptoticAverageKernelSize F μ κ p) ^ p|})
      Filter.atTop (nhds 0) := by
  have hnorm := normAsymptoticAverageKernelSizePow_eq_inv_measImage
    hM₁.isClosed.measurableSet hE hF μ hsupp hM₂ κ p
  refine (convAvgAlg_union_bound_tendsto_zero hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp N_samp
    hN_log Y_samp X_samp hY_meas hY_indep hX_meas h_block_law hδ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, eventually_two_le_of_div_log_tendsto hN_log]
    with K hK hN
  refine measureReal_congr
    ((sampleAverageKernelSizePow_congr_fst (A K) (X_samp K) (hA_x K hK hN) hp).symm.mono
      fun ω hω ↦ by dsimp only at hω; simp [hω, hnorm])

/-- **Theorem `thm:convavgalgnon` (Unconditional block-independent form, guarded at
`v_max = 0`)**: valid for every `N₀ ≥ 2` without any growth condition on `N₀`. -/
theorem convAvgAlg_blockIndep_prob_le_guarded {p : ℝ} (hp : 0 < p) {K N₀ : ℕ} (hK : 0 < K)
    (hN₀ : 2 ≤ N₀) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_indep : iIndepFun (fun k ω ↦ (Y_samp k ω, X_samp k ω)) P)
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p|} ≤
      if maxFiberPairDistPow F M₁ E p = 0 then (if δ = 0 then 1 else 0)
      else 2 * Real.exp
        (-2 * (K : ℝ) * δ ^ 2 / (maxFiberPairDistPow F M₁ E p) ^ 2) := by
  have := isProbabilityMeasure_normMeasMeasure hM₁.isClosed.measurableSet hE hF μ hsupp hpos
  have : IsFiniteKernel κ := hdis.isFiniteKernel
  obtain ⟨s', hs'_meas, hs'_mem⟩ :=
    exists_restrictedForward_of_pos hM₁.isClosed.measurableSet hE hF hpos
  let v_max := maxFiberPairDistPow F M₁ E p
  let g_tr : Y × (Fin N₀ → X × Z) → ℝ := fun yx ↦
    orderedUStatistic (truncPairDistPow M₁ E s' p yx.1) yx.2
  have htr_meas : Measurable g_tr := by
    rw [show g_tr = fun yx ↦ (Fintype.card (Fin 2 ↪ Fin N₀) : ℝ)⁻¹ *
        ∑ e : Fin 2 ↪ Fin N₀, truncPairDistPow M₁ E s' p yx.1 (yx.2 ∘ e) by
      ext yx; simp only [g_tr, orderedUStatistic_def, smul_eq_mul]]
    exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun e _ ↦
      measurable_truncPairDistPow_prod hM₁.isClosed.measurableSet hE hs'_meas hp.le e)
  let Z_rv : Fin K → Ω → ℝ := fun k ω ↦ g_tr (Y_samp k ω, X_samp k ω)
  have hZ_bd : ∀ k ω, Z_rv k ω ∈ Set.Icc 0 v_max := fun k ω ↦
    orderedUStatistic_mem_Icc (by omega : 2 ≤ N₀)
      (truncPairDistPow_mem_Icc hM₁ hs'_mem hp.le (Y_samp k ω)) (X_samp k ω)
  have hae := ae_fiber_truncPairDistPow hM₁ hE hF hsupp hpos hdis κ' hκ' hs'_mem hp.le N₀
  have hZ_mean : ∀ k, P[Z_rv k] = normAsymptoticAverageKernelSizePow F μ κ p := fun k ↦ by
    rw [← integral_map ((hY_meas k).prodMk (hX_meas k)).aemeasurable htr_meas.aestronglyMeasurable,
      h_block_law k]
    have h_int : Integrable g_tr (normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀) :=
      Integrable.of_bound htr_meas.aestronglyMeasurable v_max (ae_of_all _ fun yx ↦ by
        have hbd := orderedUStatistic_mem_Icc (by omega : 2 ≤ N₀)
          (truncPairDistPow_mem_Icc hM₁ hs'_mem hp.le yx.1) yx.2
        rw [Real.norm_of_nonneg hbd.1]; exact hbd.2)
    rw [Measure.integral_compProd h_int, normAsymptoticAverageKernelSizePow_eq_integral F μ κ hp]
    refine integral_congr_ae (hae.mono fun y ⟨_, hyκ, _, _, _, hy_eq, _⟩ ↦ ?_)
    dsimp only; rw [piMarkovKernel_apply, hyκ]
    have hm_tr := measurable_truncPairDistPow hM₁.isClosed.measurableSet hE hs'_meas hp.le y
    have hh_int : Integrable (truncPairDistPow M₁ E s' p y) (Measure.pi fun _ : Fin 2 ↦ κ y) :=
      Integrable.of_bound hm_tr.aestronglyMeasurable v_max (ae_of_all _ fun q ↦ by
        have hbd := truncPairDistPow_mem_Icc hM₁ hs'_mem hp.le y q
        rw [Real.norm_of_nonneg hbd.1]; exact hbd.2)
    rw [← fiberKernelSizePow_apply κ p y, hy_eq,
      ← integral_orderedUStatistic_pi ⟨⟨Fin.castLE hN₀, Fin.castLE_injective hN₀⟩⟩ (κ y) hh_int]
  have hae_block : ∀ k, (fun ω ↦ orderedUStatistic (pairDistPowKernel X Z p) (X_samp k ω))
      =ᵐ[P] Z_rv k := fun k ↦ by
    have h_mem' : ∀ᵐ yx ∂(P.map (fun ω ↦ (Y_samp k ω, X_samp k ω))),
        ∀ n : Fin N₀, yx.2 n ∈ M₁ ×ˢ E ∧ Function.uncurry F (yx.2 n) = yx.1 := by
      rw [h_block_law k]
      exact ae_block_mem_fiber hM₁ hE hF hsupp hpos hdis κ' hκ' hs'_meas hs'_mem N₀
    filter_upwards [ae_of_ae_map ((hY_meas k).prodMk (hX_meas k)).aemeasurable h_mem'] with ω hω
    simp only [Z_rv, g_tr, orderedUStatistic_def]; congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    classical have h0 := hω (e 0); have h1 := hω (e 1)
    simp [truncPairDistPow, h0.1, h1.1, hs'_mem _ h0.1, hs'_mem _ h1.1, h0.2, h1.2]
  have hae_avg : (fun ω ↦ sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p) =ᵐ[P]
      fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, Z_rv k ω :=
    (ae_all_iff.mpr hae_block).mono fun ω hω ↦ by
      simp only [sampleAverageKernelSizePow_def]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hω k
  have hae_set :
      ({ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
          normAsymptoticAverageKernelSizePow F μ κ p|} : Set Ω) =ᵐ[P]
        {ω | δ ≤ |(K : ℝ)⁻¹ * ∑ k : Fin K, Z_rv k ω -
          normAsymptoticAverageKernelSizePow F μ κ p|} :=
    hae_avg.mono fun ω hω ↦ by
      dsimp only at hω
      simp only [Set.mem_ofPred_eq, hω]
  rw [measureReal_congr hae_set]
  refine (measureReal_abs_avg_sub_le_guarded_of_iIndepFun hK
    (fun k ↦ htr_meas.comp ((hY_meas k).prodMk (hX_meas k)))
    (h_block_indep.comp (fun _ ↦ g_tr) fun _ ↦ htr_meas) hZ_bd hZ_mean hδ).trans_eq ?_
  by_cases hv : v_max = 0
  · simp [v_max, hv]
  · simp [v_max, hv, Ne.symm hv, sub_zero]

/-- Unconditional block-independent form of `thm:convavgalgnon` when
`0 < maxFiberPairDistPow F M₁ E p`. -/
theorem convAvgAlg_blockIndep_prob_le {p : ℝ} (hp : 0 < p) {K N₀ : ℕ} (hK : 0 < K) (hN₀ : 2 ≤ N₀)
    (hv : 0 < maxFiberPairDistPow F M₁ E p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_indep : iIndepFun (fun k ω ↦ (Y_samp k ω, X_samp k ω)) P)
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p|} ≤
      2 * Real.exp (-2 * (K : ℝ) * δ ^ 2 / (maxFiberPairDistPow F M₁ E p) ^ 2) := by
  simpa [hv.ne'] using convAvgAlg_blockIndep_prob_le_guarded hM₁ hE hF μ hsupp hpos hdis κ' hκ'
    hp hK hN₀ Y_samp X_samp hY_meas hX_meas h_block_indep h_block_law hδ

/-- Complement `1 - c ≤ P.real {... ≤ δ}` unconditional block-independent form of
`thm:convavgalgnon` when `0 < maxFiberPairDistPow F M₁ E p` (`arxivedited.tex:1612-1615`). -/
theorem convAvgAlg_blockIndep_prob_ge {p : ℝ} (hp : 0 < p) {K N₀ : ℕ} (hK : 0 < K) (hN₀ : 2 ≤ N₀)
    (hv : 0 < maxFiberPairDistPow F M₁ E p) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_indep : iIndepFun (fun k ω ↦ (Y_samp k ω, X_samp k ω)) P)
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    1 - 2 * Real.exp (-2 * (K : ℝ) * δ ^ 2 / (maxFiberPairDistPow F M₁ E p) ^ 2) ≤
      P.real {ω | |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
        normAsymptoticAverageKernelSizePow F μ κ p| ≤ δ} :=
  measureReal_abs_sub_le_ge_one_sub
    (convAvgAlg_blockIndep_prob_le hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN₀ hv
      Y_samp X_samp hY_meas hX_meas h_block_indep h_block_law hδ)

/-- Unconditional convergence of `sampleAverageKernelSizePow` to
`normAsymptoticAverageKernelSizePow` for any `N_samp K ≥ 2` under block independence. -/
theorem convAvgAlg_blockIndep_tendsto_zero {p : ℝ} (hp : 0 < p) {Ω_K : ℕ → Type*}
    [∀ K, MeasurableSpace (Ω_K K)] {P : ∀ K, Measure (Ω_K K)} [∀ K, IsProbabilityMeasure (P K)]
    (N_samp : ℕ → ℕ) (hN_ge : ∀ᶠ K in Filter.atTop, 2 ≤ N_samp K)
    (Y_samp : ∀ K, Fin K → Ω_K K → Y) (X_samp : ∀ K, Fin K → Ω_K K → Fin (N_samp K) → X × Z)
    (hY_meas : ∀ K k, Measurable (Y_samp K k)) (hX_meas : ∀ K k, Measurable (X_samp K k))
    (h_block_indep : ∀ K, 0 < K → 2 ≤ N_samp K →
      iIndepFun (fun k ω ↦ (Y_samp K k ω, X_samp K k ω)) (P K))
    (h_block_law : ∀ K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P K).map (fun ω ↦ (Y_samp K k ω, X_samp K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun K ↦ (P K).real
        {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp K k ω) p -
          normAsymptoticAverageKernelSizePow F μ κ p|})
      Filter.atTop (nhds 0) := by
  have hK_ge : ∀ᶠ K : ℕ in Filter.atTop, 1 ≤ K := Filter.eventually_ge_atTop 1
  set v_max := maxFiberPairDistPow F M₁ E p
  by_cases hv : v_max = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hK_ge, hN_ge] with K hK hN
    symm; refine le_antisymm ?_ measureReal_nonneg
    simpa [v_max, hv, hδ.ne'] using convAvgAlg_blockIndep_prob_le_guarded hM₁ hE hF μ hsupp hpos
      hdis κ' hκ' hp hK hN (Y_samp K) (X_samp K) (hY_meas K) (hX_meas K)
      (h_block_indep K hK hN) (h_block_law K hK hN) hδ.le
  · have hv_pos : 0 < v_max := lt_of_le_of_ne (maxFiberPairDistPow_nonneg F M₁ E p) (Ne.symm hv)
    let c := 2 * δ ^ 2 / v_max ^ 2
    have hexp : Filter.Tendsto (fun K : ℕ ↦ 2 * Real.exp (-2 * (K : ℝ) * δ ^ 2 / v_max ^ 2))
        Filter.atTop (nhds 0) :=
      (tendsto_two_mul_exp_neg_const_mul (by positivity : 0 < c)).congr fun _ ↦ by
        congr 2; simp only [c]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hK_ge, hN_ge] with K hK hN
    exact convAvgAlg_blockIndep_prob_le hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN hv_pos
      (Y_samp K) (X_samp K) (hY_meas K) (hX_meas K) (h_block_indep K hK hN)
      (h_block_law K hK hN) hδ.le

/-- Direct `averageKernelSize` unconditional block-independent form of `thm:convavgalgnon`
matching `eq:convergence` (`arxivedited.tex:1613-1616`) when `0 < maxFiberPairDistPow F M₁ E p`. -/
theorem convAvgAlg_blockIndep_averageKernelSize_prob_le {p : ℝ} (hp : 0 < p) {K N₀ : ℕ}
    (hK : 0 < K) (hN₀ : 2 ≤ N₀) (hv : 0 < maxFiberPairDistPow F M₁ E p)
    (hM₂ : MeasurableSet (measurementImage F M₁ E)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Ω → FeasibleAllocation F M₁ E K (fun _ ↦ N₀))
    (Y_samp : Fin K → Ω → Y) (X_samp : Fin K → Ω → Fin N₀ → X × Z)
    (hY_meas : ∀ k, Measurable (Y_samp k)) (hX_meas : ∀ k, Measurable (X_samp k))
    (h_block_indep : iIndepFun (fun k ω ↦ (Y_samp k ω, X_samp k ω)) P)
    (h_block_law : ∀ k, P.map (fun ω ↦ (Y_samp k ω, X_samp k ω)) =
      normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' N₀)
    (hA_x : ∀ᵐ ω ∂P, ∀ k n, (A ω).x k n = (X_samp k ω n).1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    P.real {ω | δ ≤ |(averageKernelSize (A ω) p) ^ p -
        ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal⁻¹ *
          (asymptoticAverageKernelSize F μ κ p) ^ p|} ≤
      2 * Real.exp (-2 * (K : ℝ) * δ ^ 2 / (maxFiberPairDistPow F M₁ E p) ^ 2) := by
  have hnorm := normAsymptoticAverageKernelSizePow_eq_inv_measImage
    hM₁.isClosed.measurableSet hE hF μ hsupp hM₂ κ p
  have hae :
      ({ω | δ ≤ |(averageKernelSize (A ω) p) ^ p -
          ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal⁻¹ *
            (asymptoticAverageKernelSize F μ κ p) ^ p|} : Set Ω) =ᵐ[P]
        {ω | δ ≤ |sampleAverageKernelSizePow (fun k ↦ X_samp k ω) p -
          normAsymptoticAverageKernelSizePow F μ κ p|} :=
    (sampleAverageKernelSizePow_congr_fst A X_samp hA_x hp).mono fun ω hω ↦ by
      dsimp only at hω; simp [hω, hnorm]
  rw [measureReal_congr hae]
  exact convAvgAlg_blockIndep_prob_le hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp hK hN₀ hv
    Y_samp X_samp hY_meas hX_meas h_block_indep h_block_law hδ

/-- Direct `averageKernelSize` unconditional block-independent convergence for `thm:convavgalgnon`
matching `eq:convergence` (`arxivedited.tex:1613-1616`) for any `N_samp K ≥ 2`. -/
theorem convAvgAlg_blockIndep_averageKernelSize_tendsto_zero {p : ℝ} (hp : 0 < p)
    (hM₂ : MeasurableSet (measurementImage F M₁ E)) {Ω_K : ℕ → Type*}
    [∀ K, MeasurableSpace (Ω_K K)] {P : ∀ K, Measure (Ω_K K)} [∀ K, IsProbabilityMeasure (P K)]
    (N_samp : ℕ → ℕ) (hN_ge : ∀ᶠ K in Filter.atTop, 2 ≤ N_samp K)
    (A : ∀ K, Ω_K K → FeasibleAllocation F M₁ E K (fun _ ↦ N_samp K))
    (Y_samp : ∀ K, Fin K → Ω_K K → Y) (X_samp : ∀ K, Fin K → Ω_K K → Fin (N_samp K) → X × Z)
    (hY_meas : ∀ K k, Measurable (Y_samp K k)) (hX_meas : ∀ K k, Measurable (X_samp K k))
    (h_block_indep : ∀ K, 0 < K → 2 ≤ N_samp K →
      iIndepFun (fun k ω ↦ (Y_samp K k ω, X_samp K k ω)) (P K))
    (h_block_law : ∀ K, 0 < K → 2 ≤ N_samp K → ∀ k,
      (P K).map (fun ω ↦ (Y_samp K k ω, X_samp K k ω)) =
        normMeasMeasure F μ ⊗ₘ piMarkovKernel κ' (N_samp K))
    (hA_x : ∀ K, 0 < K → 2 ≤ N_samp K →
      ∀ᵐ ω ∂(P K), ∀ k n, (A K ω).x k n = (X_samp K k ω n).1)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun K ↦ (P K).real
        {ω | δ ≤ |(averageKernelSize (A K ω) p) ^ p -
          ((μ.map (Function.uncurry F)) (measurementImage F M₁ E)).toReal⁻¹ *
            (asymptoticAverageKernelSize F μ κ p) ^ p|})
      Filter.atTop (nhds 0) := by
  have hnorm := normAsymptoticAverageKernelSizePow_eq_inv_measImage
    hM₁.isClosed.measurableSet hE hF μ hsupp hM₂ κ p
  refine (convAvgAlg_blockIndep_tendsto_zero hM₁ hE hF μ hsupp hpos hdis κ' hκ' hp N_samp
    hN_ge Y_samp X_samp hY_meas hX_meas h_block_indep h_block_law hδ).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1, hN_ge] with K hK hN
  refine measureReal_congr
    ((sampleAverageKernelSizePow_congr_fst (A K) (X_samp K) (hA_x K hK hN) hp).symm.mono
      fun ω hω ↦ by dsimp only at hω; simp [hω, hnorm])

end ConvKernelTheorems

end AverageKernelConvergence


end Papers.arxiv_2510_10229
