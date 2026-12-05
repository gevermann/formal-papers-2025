module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.PotentialEnergy
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Weak-* Compactness, Product Convergence, and Capacity-to-Energy Bridge

Weak-* support preservation, Stone–Weierstrass convergence of product integrals on `Δ × Δ`,
lower semicontinuity of shifted logarithmic energy, sequential weak-* compactness of measures of
converging mass supported on `Δ = [-1, 1]`, and Fekete-point construction of finite-energy
probability measures on compact sets of positive logarithmic capacity.

## Main declarations

* `Papers.arxiv_2501_09199.finiteMeasure_compl_deltaSet_eq_zero_of_tendsto`: weak-* limits of
  finite measures supported on `deltaSet` remain supported on `deltaSet`.
* `Papers.arxiv_2501_09199.tendsto_integral_prod_of_tendsto`: convergence of double integrals
  for functions continuous on `deltaSet ×ˢ deltaSet`.
* `Papers.arxiv_2501_09199.shiftedLogEnergy_le_liminf_of_tendsto`,
  `Papers.arxiv_2501_09199.shiftedLogEnergy_le_of_tendsto_of_eventually_le`: lower
  semicontinuity of `shiftedLogEnergy` under weak-* convergence on `deltaSet`.
* `Papers.arxiv_2501_09199.exists_subseq_tendsto_isMassSupported`: weak-* sequential
  compactness for sequences in `IsMassSupported (τs n) (μs n) deltaSet` with `τs n → τ`.
* `Papers.arxiv_2501_09199.exists_hasFiniteLogEnergyOnIcc_of_logCapacity_pos`: Frostman/Fekete
  existence of a probability measure of finite shifted logarithmic energy on any compact
  `K ⊆ deltaSet` of positive logarithmic capacity.

## Source correspondence

Foundational logarithmic potential theory supporting Section 2 of `arXiv:2501.09199` under
standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set TauCeti Topology
open scoped BigOperators ENNReal NNReal Real BoundedContinuousFunction

namespace Papers.arxiv_2501_09199

/-! ### Part 1: Closed-set support preservation under weak-* limits -/

private noncomputable def distCutoffFun (F : Set ℝ) (n : ℕ) : ℝ →ᵇ ℝ≥0 where
  toFun x := Real.toNNReal (min 1 ((n : ℝ) * Metric.infDist x F))
  continuous_toFun := by fun_prop
  map_bounded' := ⟨1, fun x y ↦ by
    have ha : 0 ≤ (Real.toNNReal (min 1 ((n : ℝ) * Metric.infDist x F)) : ℝ) :=
      NNReal.coe_nonneg _
    have hb : 0 ≤ (Real.toNNReal (min 1 ((n : ℝ) * Metric.infDist y F)) : ℝ) :=
      NNReal.coe_nonneg _
    have hx1 : (Real.toNNReal (min 1 ((n : ℝ) * Metric.infDist x F)) : ℝ) ≤ 1 := by
      rw [Real.coe_toNNReal']
      exact max_le (min_le_left _ _) zero_le_one
    have hy1 : (Real.toNNReal (min 1 ((n : ℝ) * Metric.infDist y F)) : ℝ) ≤ 1 := by
      rw [Real.coe_toNNReal']
      exact max_le (min_le_left _ _) zero_le_one
    rw [NNReal.dist_eq]
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩

private lemma distCutoffFun_apply (F : Set ℝ) (n : ℕ) (x : ℝ) :
    distCutoffFun F n x = Real.toNNReal (min 1 ((n : ℝ) * Metric.infDist x F)) := rfl

private lemma distCutoffFun_apply_of_mem {F : Set ℝ} (n : ℕ) {x : ℝ} (hx : x ∈ F) :
    distCutoffFun F n x = 0 := by
  rw [distCutoffFun_apply, Metric.infDist_zero_of_mem hx, mul_zero,
    min_eq_right zero_le_one, Real.toNNReal_zero]

private lemma distCutoffFun_monotone (F : Set ℝ) (x : ℝ) :
    Monotone (fun n : ℕ ↦ (distCutoffFun F n x : ℝ≥0∞)) := by
  intro m n hmn
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, distCutoffFun_apply, distCutoffFun_apply,
    Real.coe_toNNReal', Real.coe_toNNReal']
  have hm : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn
  gcongr
  exact Metric.infDist_nonneg

private lemma iSup_distCutoffFun_eq_indicator {F : Set ℝ} (hF : IsClosed F) (hFne : F.Nonempty)
    (x : ℝ) :
    (⨆ n : ℕ, (distCutoffFun F n x : ℝ≥0∞)) = Fᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
  by_cases hx : x ∈ F
  · simp [Set.indicator_of_notMem (notMem_compl_iff.2 hx), distCutoffFun_apply_of_mem _ hx]
  · rw [Set.indicator_of_mem hx]
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, distCutoffFun_apply,
        Real.coe_toNNReal', NNReal.coe_one]
      exact max_le (min_le_left _ _) zero_le_one
    · have hpos : 0 < Metric.infDist x F :=
        lt_of_le_of_ne Metric.infDist_nonneg
          (Ne.symm fun h0 ↦ hx ((hF.mem_iff_infDist_zero hFne).2 h0))
      obtain ⟨n, hn⟩ := exists_nat_ge (Metric.infDist x F)⁻¹
      have hge1 : 1 ≤ (n : ℝ) * Metric.infDist x F := by
        calc (1 : ℝ) = (Metric.infDist x F)⁻¹ * Metric.infDist x F :=
              (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ (n : ℝ) * Metric.infDist x F :=
              mul_le_mul_of_nonneg_right hn Metric.infDist_nonneg
      refine le_iSup_of_le n ?_
      rw [distCutoffFun_apply, min_eq_left hge1, Real.toNNReal_one, ENNReal.coe_one]

private lemma compl_eq_zero_of_isClosed_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)] {F : Set ℝ} (hF : IsClosed F)
    (hμs : ∀ᶠ i in l, μs i Fᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩)) :
    μ Fᶜ = 0 := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · have hmass : ∀ᶠ i in l, FiniteMeasure.mass ⟨μs i, inferInstance⟩ = 0 := by
      filter_upwards [hμs] with i hi
      simp only [Set.compl_empty] at hi
      simp only [FiniteMeasure.mass, FiniteMeasure.mk_apply, hi, ENNReal.toNNReal_zero]
    have hlim := Filter.Tendsto.mass htend
    have h0 : FiniteMeasure.mass ⟨μ, inferInstance⟩ = 0 :=
      tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hmass.mono fun _ h ↦ h.symm))
    simpa [FiniteMeasure.mass, ← ENNReal.coe_inj] using h0
  · have hint0 : ∀ n : ℕ, ∫⁻ x, (distCutoffFun F n x : ℝ≥0∞) ∂μ = 0 := fun n ↦ by
      have hev : ∀ᶠ i in l, ∫⁻ x, (distCutoffFun F n x : ℝ≥0∞) ∂(μs i) = 0 := by
        filter_upwards [hμs] with i hi
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [mem_ae_iff.2 hi] with x hx
        simp [distCutoffFun_apply_of_mem n hx]
      have hlim := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 htend)
        (distCutoffFun F n)
      exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hmeas : ∀ n : ℕ, Measurable fun x : ℝ ↦ (distCutoffFun F n x : ℝ≥0∞) := fun n ↦
      ENNReal.continuous_coe.measurable.comp (distCutoffFun F n).continuous.measurable
    have hind : μ Fᶜ = ∫⁻ x, Fᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator hF.measurableSet.compl, lintegral_const,
        Measure.restrict_apply_univ, one_mul]
    rw [hind]
    have hswap := lintegral_iSup (μ := μ) hmeas (fun m n hmn x ↦ distCutoffFun_monotone F x hmn)
    simp_rw [iSup_distCutoffFun_eq_indicator hF hFne] at hswap
    rw [hswap]
    simp [hint0]

/-- Weak-* limits of finite measures supported on `deltaSet = [-1, 1]` remain supported on
`deltaSet`. -/
theorem finiteMeasure_compl_deltaSet_eq_zero_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)]
    (hμs : ∀ᶠ i in l, μs i deltaSetᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩)) :
    μ deltaSetᶜ = 0 :=
  compl_eq_zero_of_isClosed_of_tendsto isClosed_deltaSet hμs htend

/-! ### Part 2: Product-measure convergence via Stone–Weierstrass -/

private lemma prod_compl_Icc_eq_zero {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
    (ν.prod ν) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)ᶜ =
      ((Set.Icc (-1 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Icc (-1 : ℝ) 1)ᶜ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_compl_iff, Set.mem_prod, not_and_or, Set.mem_union, Set.mem_univ,
      and_true, true_and]
  rw [hsub]
  refine le_antisymm ((measure_union_le _ _).trans ?_) zero_le
  rw [Measure.prod_prod, Measure.prod_prod, hν, zero_mul, mul_zero, add_zero]

private noncomputable def projIccMap : ℝ → Set.Icc (-1 : ℝ) 1 :=
  Set.projIcc (-1 : ℝ) 1 (by norm_num)

private noncomputable def extIccBCF (g : C(↥(Set.Icc (-1 : ℝ) 1), ℝ)) : ℝ →ᵇ ℝ :=
  have : CompactSpace ↥(Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  (ContinuousMap.equivBoundedOfCompact _ _ g).compContinuous ⟨projIccMap, continuous_projIcc⟩

private lemma extIccBCF_apply (g : C(↥(Set.Icc (-1 : ℝ) 1), ℝ)) (x : ℝ) :
    extIccBCF g x = g (projIccMap x) := rfl

private noncomputable def extIccProdBCF
    (φ : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ)) : (ℝ × ℝ) →ᵇ ℝ :=
  have : CompactSpace ↥(Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  (ContinuousMap.equivBoundedOfCompact _ _ φ).compContinuous
    ⟨fun p : ℝ × ℝ ↦ (projIccMap p.1, projIccMap p.2),
      continuous_projIcc.prodMap continuous_projIcc⟩

private lemma extIccProdBCF_apply
    (φ : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ)) (p : ℝ × ℝ) :
    extIccProdBCF φ p = φ (projIccMap p.1, projIccMap p.2) := rfl

private lemma extIccProdBCF_apply_of_mem
    (φ : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ)) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ Set.Icc (-1 : ℝ) 1) (hp2 : p.2 ∈ Set.Icc (-1 : ℝ) 1) :
    extIccProdBCF φ p = φ (⟨p.1, hp1⟩, ⟨p.2, hp2⟩) := by
  rw [extIccProdBCF_apply]
  congr 1
  exact Prod.ext (Set.projIcc_of_mem (by norm_num) hp1) (Set.projIcc_of_mem (by norm_num) hp2)

private noncomputable def prodSubalgebraSet :
    Set C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ) :=
  {ψ | ∃ g h : C(↥(Set.Icc (-1 : ℝ) 1), ℝ),
    ψ = g.comp ContinuousMap.fst * h.comp ContinuousMap.snd}

private noncomputable def prodSubalgebra :
    Subalgebra ℝ C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ) where
  carrier := (Submodule.span ℝ prodSubalgebraSet :
    Set C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ))
  one_mem' := Submodule.subset_span ⟨1, 1, by ext; simp⟩
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  mul_mem' := by
    intro x y hx hy
    change x ∈ Submodule.span ℝ prodSubalgebraSet at hx
    change y ∈ Submodule.span ℝ prodSubalgebraSet at hy
    change x * y ∈ Submodule.span ℝ prodSubalgebraSet
    induction hx using Submodule.span_induction with
    | mem u hu =>
        rcases hu with ⟨g₁, h₁, rfl⟩
        induction hy using Submodule.span_induction with
        | mem v hv =>
            rcases hv with ⟨g₂, h₂, rfl⟩
            refine Submodule.subset_span ⟨g₁ * g₂, h₁ * h₂, ?_⟩
            ext p; simp; ring
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
        | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
    | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  algebraMap_mem' r := by
    change algebraMap ℝ _ r ∈ Submodule.span ℝ prodSubalgebraSet
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1, 1, by ext; simp⟩)

private lemma prodSubalgebra_separatesPoints : prodSubalgebra.SeparatesPoints := by
  intro p q hpq
  let valMap : C(↥(Set.Icc (-1 : ℝ) 1), ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let fstMap : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ↥(Set.Icc (-1 : ℝ) 1)) :=
    ContinuousMap.fst
  let sndMap : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ↥(Set.Icc (-1 : ℝ) 1)) :=
    ContinuousMap.snd
  by_cases h1 : p.1 ≠ q.1
  · let ψ := valMap.comp fstMap * (1 : C(↥(Set.Icc (-1 : ℝ) 1), ℝ)).comp sndMap
    refine ⟨ψ, ⟨ψ, Submodule.subset_span ⟨valMap, 1, rfl⟩, rfl⟩, ?_⟩
    simpa [ψ, valMap, fstMap, sndMap] using Subtype.coe_injective.ne h1
  · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext (not_not.1 h1) h)
    let ψ := (1 : C(↥(Set.Icc (-1 : ℝ) 1), ℝ)).comp fstMap * valMap.comp sndMap
    refine ⟨ψ, ⟨ψ, Submodule.subset_span ⟨1, valMap, rfl⟩, rfl⟩, ?_⟩
    simpa [ψ, valMap, fstMap, sndMap] using Subtype.coe_injective.ne h2

private lemma tendsto_integral_extIccProdBCF
    {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)]
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩))
    {φ : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ)} (hφ : φ ∈ prodSubalgebra) :
    Tendsto (fun i ↦ ∫ p : ℝ × ℝ, extIccProdBCF φ p ∂((μs i).prod (μs i))) l
      (𝓝 (∫ p : ℝ × ℝ, extIccProdBCF φ p ∂(μ.prod μ))) := by
  change φ ∈ Submodule.span ℝ prodSubalgebraSet at hφ
  induction hφ using Submodule.span_induction with
  | mem ψ hψ =>
      rcases hψ with ⟨g, h, rfl⟩
      have heq (ν : Measure ℝ) [IsFiniteMeasure ν] :
          ∫ p : ℝ × ℝ, extIccProdBCF (g.comp ContinuousMap.fst * h.comp ContinuousMap.snd) p
            ∂(ν.prod ν) =
          (∫ x : ℝ, extIccBCF g x ∂ν) * (∫ y : ℝ, extIccBCF h y ∂ν) := by
        have hfun : (fun p : ℝ × ℝ ↦
              extIccProdBCF (g.comp ContinuousMap.fst * h.comp ContinuousMap.snd) p) =
            fun p : ℝ × ℝ ↦ extIccBCF g p.1 * extIccBCF h p.2 := by
          ext p
          simp [extIccProdBCF_apply, extIccBCF_apply]
        rw [hfun, integral_prod_mul]
      simp_rw [heq]
      exact ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 htend) (extIccBCF g)).mul
        ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 htend) (extIccBCF h))
  | zero =>
      have hz (ν : Measure ℝ) [IsFiniteMeasure ν] :
          ∫ p : ℝ × ℝ, extIccProdBCF 0 p ∂(ν.prod ν) = 0 := by
        simp [extIccProdBCF_apply]
      simp_rw [hz]
      exact tendsto_const_nhds
  | add φ₁ φ₂ _ _ ih1 ih2 =>
      have hadd (ν : Measure ℝ) [IsFiniteMeasure ν] :
          ∫ p : ℝ × ℝ, extIccProdBCF (φ₁ + φ₂) p ∂(ν.prod ν) =
            (∫ p : ℝ × ℝ, extIccProdBCF φ₁ p ∂(ν.prod ν)) +
              (∫ p : ℝ × ℝ, extIccProdBCF φ₂ p ∂(ν.prod ν)) := by
        have hfun : (fun p : ℝ × ℝ ↦ extIccProdBCF (φ₁ + φ₂) p) =
            fun p : ℝ × ℝ ↦ extIccProdBCF φ₁ p + extIccProdBCF φ₂ p := by
          ext p; simp [extIccProdBCF_apply]
        rw [hfun, integral_add ((extIccProdBCF φ₁).integrable _)
          ((extIccProdBCF φ₂).integrable _)]
      simp_rw [hadd]
      exact ih1.add ih2
  | smul c φ₀ _ ih =>
      have hsmul (ν : Measure ℝ) [IsFiniteMeasure ν] :
          ∫ p : ℝ × ℝ, extIccProdBCF (c • φ₀) p ∂(ν.prod ν) =
            c * ∫ p : ℝ × ℝ, extIccProdBCF φ₀ p ∂(ν.prod ν) := by
        have hfun : (fun p : ℝ × ℝ ↦ extIccProdBCF (c • φ₀) p) =
            fun p : ℝ × ℝ ↦ c * extIccProdBCF φ₀ p := by
          ext p; simp [extIccProdBCF_apply]
        rw [hfun, integral_const_mul]
      simp_rw [hsmul]
      exact ih.const_mul c

/-- Weak-* convergence of finite measures supported on `deltaSet = [-1, 1]` implies convergence
of double integrals `∬ f(x, y) d(μᵢ × μᵢ)` for every function `f` continuous on
`deltaSet ×ˢ deltaSet`. -/
theorem tendsto_integral_prod_of_tendsto
    {ι : Type*} {l : Filter ι} {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)]
    (hμs : ∀ᶠ i in l, μs i deltaSetᶜ = 0) (hμ : μ deltaSetᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩))
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (deltaSet ×ˢ deltaSet)) :
    Tendsto (fun i ↦ ∫ p : ℝ × ℝ, f p ∂((μs i).prod (μs i))) l
      (𝓝 (∫ p : ℝ × ℝ, f p ∂(μ.prod μ))) := by
  rw [deltaSet_def] at hμs hμ hf
  have : CompactSpace ↥(Set.Icc (-1 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  let f₀ : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ) :=
    { toFun := fun q ↦ f (q.1.1, q.2.1)
      continuous_toFun := hf.comp_continuous
        (continuous_subtype_val.prodMap continuous_subtype_val) fun q ↦ ⟨q.1.2, q.2.2⟩ }
  have heq_int {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0) :
      ∫ p : ℝ × ℝ, f p ∂(ν.prod ν) = ∫ p : ℝ × ℝ, extIccProdBCF f₀ p ∂(ν.prod ν) := by
    refine integral_congr_ae ?_
    filter_upwards [mem_ae_iff.2 (prod_compl_Icc_eq_zero hν)] with p hp
    rw [extIccProdBCF_apply_of_mem f₀ hp.1 hp.2]
    rfl
  have hreal (ν : Measure ℝ) [IsFiniteMeasure ν] :
      ((FiniteMeasure.mass ⟨ν, inferInstance⟩ : ℝ≥0) : ℝ) = ν.real Set.univ := by
    dsimp only [FiniteMeasure.mass, FiniteMeasure.mk_apply]
    rw [measureReal_def, ENNReal.toReal]
  have hM_tend : Tendsto (fun i ↦ (μs i).real Set.univ) l (𝓝 (μ.real Set.univ)) := by
    simpa only [hreal] using NNReal.tendsto_coe.2 (Filter.Tendsto.mass htend)
  let M : ℝ := μ.real Set.univ + 1
  have hM_pos : 0 < M := by linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  have hμ_le_M : μ.real Set.univ ≤ M := by linarith
  have hM_ev : ∀ᶠ i in l, (μs i).real Set.univ ≤ M :=
    hM_tend (Iic_mem_nhds (by linarith : μ.real Set.univ < M))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (4 * M ^ 2)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    prodSubalgebra prodSubalgebra_separatesPoints f₀ δ hδ
  have hg_pt : ∀ p : ℝ × ℝ, |extIccProdBCF g.1 p - extIccProdBCF f₀ p| < δ := fun p ↦ by
    have h1 : |g.1 (projIccMap p.1, projIccMap p.2) - f₀ (projIccMap p.1, projIccMap p.2)| ≤
        ‖(g : C(↥(Set.Icc (-1 : ℝ) 1) × ↥(Set.Icc (-1 : ℝ) 1), ℝ)) - f₀‖ := by
      rw [← Real.norm_eq_abs]
      exact ContinuousMap.norm_coe_le_norm (g.1 - f₀) (projIccMap p.1, projIccMap p.2)
    rw [extIccProdBCF_apply, extIccProdBCF_apply]
    exact h1.trans_lt hg
  have hdiff_bd {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν.real Set.univ ≤ M) :
      |∫ p : ℝ × ℝ, extIccProdBCF f₀ p ∂(ν.prod ν) -
        ∫ p : ℝ × ℝ, extIccProdBCF g.1 p ∂(ν.prod ν)| ≤ ε / 4 := by
    rw [← integral_sub ((extIccProdBCF f₀).integrable _) ((extIccProdBCF g.1).integrable _)]
    calc |∫ p : ℝ × ℝ, (extIccProdBCF f₀ p - extIccProdBCF g.1 p) ∂(ν.prod ν)|
        ≤ ∫ p : ℝ × ℝ, |extIccProdBCF f₀ p - extIccProdBCF g.1 p| ∂(ν.prod ν) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun p : ℝ × ℝ ↦ extIccProdBCF f₀ p - extIccProdBCF g.1 p)
      _ ≤ ∫ _p : ℝ × ℝ, δ ∂(ν.prod ν) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const δ) (Eventually.of_forall fun p ↦ ?_)
          dsimp only
          rw [abs_sub_comm]; exact (hg_pt p).le
      _ = δ * (ν.prod ν).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
      _ = δ * (ν.real Set.univ) ^ 2 := by
          rw [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
            ← measureReal_def, sq]
      _ ≤ δ * M ^ 2 := by gcongr
      _ = ε / 4 := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hgtend := tendsto_integral_extIccProdBCF htend g.2
  have hgev := Metric.tendsto_nhds.1 hgtend (ε / 4) (by positivity)
  filter_upwards [hμs, hM_ev, hgev] with i hi_supp hi_M hi_g
  rw [Real.dist_eq] at hi_g
  rw [heq_int hi_supp, heq_int hμ, Real.dist_eq]
  have h1 := hdiff_bd hi_M
  have h2 := hdiff_bd hμ_le_M
  let a := ∫ p : ℝ × ℝ, extIccProdBCF f₀ p ∂((μs i).prod (μs i))
  let b := ∫ p : ℝ × ℝ, extIccProdBCF g.1 p ∂((μs i).prod (μs i))
  let c := ∫ p : ℝ × ℝ, extIccProdBCF g.1 p ∂(μ.prod μ)
  let d := ∫ p : ℝ × ℝ, extIccProdBCF f₀ p ∂(μ.prod μ)
  have htri1 : |a - d| ≤ |a - b + (b - c)| + |c - d| := by
    rw [show a - d = (a - b + (b - c)) + (c - d) by ring]
    exact abs_add_le _ _
  have htri2 : |a - b + (b - c)| ≤ |a - b| + |b - c| := abs_add_le _ _
  have hcd : |c - d| = |d - c| := abs_sub_comm c d
  change |a - d| < ε
  have h1' : |a - b| ≤ ε / 4 := h1
  have h2' : |d - c| ≤ ε / 4 := h2
  have h3' : |b - c| < ε / 4 := hi_g
  linarith

/-! ### Part 3: Lower semicontinuity of shifted logarithmic energy -/

private noncomputable def truncShiftedReal (M : ℕ) (p : ℝ × ℝ) : ℝ :=
  max 0 (min (M : ℝ) (Real.log 2 - Real.log (max (Real.exp (-(M : ℝ))) |p.1 - p.2|)))

private lemma continuous_truncShiftedReal (M : ℕ) : Continuous (truncShiftedReal M) := by
  refine continuous_const.max (continuous_const.min (continuous_const.sub ?_))
  refine Continuous.log ?_ fun p ↦ ((Real.exp_pos _).trans_le (le_max_left _ _)).ne'
  exact continuous_const.max (continuous_fst.sub continuous_snd).abs

private lemma truncShiftedReal_nonneg (M : ℕ) (p : ℝ × ℝ) : 0 ≤ truncShiftedReal M p :=
  le_max_left _ _

private lemma truncShiftedReal_le (M : ℕ) (p : ℝ × ℝ) : truncShiftedReal M p ≤ (M : ℝ) :=
  max_le (Nat.cast_nonneg M) (min_le_left _ _)

private lemma truncShiftedReal_monotone (p : ℝ × ℝ) :
    Monotone (fun M : ℕ ↦ truncShiftedReal M p) := by
  intro M N hMN
  dsimp only [truncShiftedReal]
  have hMN' : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hMN
  have hexp : Real.exp (-(N : ℝ)) ≤ Real.exp (-(M : ℝ)) := Real.exp_le_exp.2 (by linarith)
  have hmax : max (Real.exp (-(N : ℝ))) |p.1 - p.2| ≤ max (Real.exp (-(M : ℝ))) |p.1 - p.2| :=
    max_le_max hexp le_rfl
  have hlog : Real.log (max (Real.exp (-(N : ℝ))) |p.1 - p.2|) ≤
      Real.log (max (Real.exp (-(M : ℝ))) |p.1 - p.2|) :=
    Real.log_le_log ((Real.exp_pos _).trans_le (le_max_left _ _)) hmax
  exact max_le_max le_rfl (min_le_min hMN' (by linarith))

private lemma integrable_truncShiftedReal (M : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (truncShiftedReal M) (ν.prod ν) :=
  Integrable.of_bound (continuous_truncShiftedReal M).aestronglyMeasurable (M : ℝ)
    (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncShiftedReal_nonneg M p)]
      exact truncShiftedReal_le M p)

private lemma ofReal_truncShiftedReal_le_shiftedLogKernel (M : ℕ) {p : ℝ × ℝ}
    (hp1 : p.1 ∈ deltaSet) (hp2 : p.2 ∈ deltaSet) :
    ENNReal.ofReal (truncShiftedReal M p) ≤ shiftedLogKernel p.1 p.2 := by
  by_cases hxy : p.1 = p.2
  · rw [hxy, shiftedLogKernel_self]; exact le_top
  · rw [shiftedLogKernel_of_ne hxy]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mem_deltaSet_iff] at hp1 hp2
    have h2 : |p.1 - p.2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hexp2 : Real.exp (-(M : ℝ)) ≤ 2 :=
      (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M])).trans
        (by norm_num)
    have hlog2 : 0 ≤ Real.log 2 - Real.log (max (Real.exp (-(M : ℝ))) |p.1 - p.2|) :=
      sub_nonneg.2 (Real.log_le_log ((Real.exp_pos _).trans_le (le_max_left _ _))
        (max_le hexp2 h2))
    have hmin_nn :
        0 ≤ min (M : ℝ) (Real.log 2 - Real.log (max (Real.exp (-(M : ℝ))) |p.1 - p.2|)) :=
      le_min (Nat.cast_nonneg M) hlog2
    rw [truncShiftedReal, max_eq_right hmin_nn]
    refine (min_le_right _ _).trans ?_
    have hlog : Real.log |p.1 - p.2| ≤ Real.log (max (Real.exp (-(M : ℝ))) |p.1 - p.2|) :=
      Real.log_le_log (abs_pos.2 (sub_ne_zero.2 hxy)) (le_max_right _ _)
    linarith

private lemma iSup_ofReal_truncShiftedReal_eq {p : ℝ × ℝ}
    (hp1 : p.1 ∈ deltaSet) (hp2 : p.2 ∈ deltaSet) :
    (⨆ M : ℕ, ENNReal.ofReal (truncShiftedReal M p)) = shiftedLogKernel p.1 p.2 := by
  refine le_antisymm (iSup_le fun M ↦ ofReal_truncShiftedReal_le_shiftedLogKernel M hp1 hp2) ?_
  by_cases hxy : p.1 = p.2
  · rw [hxy, shiftedLogKernel_self, top_le_iff]
    refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (c : ℝ)
    refine le_iSup_of_le M ?_
    have hval : truncShiftedReal M p = (M : ℝ) := by
      dsimp only [truncShiftedReal]
      rw [hxy, sub_self, abs_zero, max_eq_left (Real.exp_pos _).le, Real.log_exp]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [min_eq_left (by linarith), max_eq_right (Nat.cast_nonneg M)]
    rw [hval, ENNReal.ofReal_natCast]
    exact_mod_cast hM
  · rw [shiftedLogKernel_of_ne hxy]
    have hpos : 0 < |p.1 - p.2| := abs_pos.2 (sub_ne_zero.2 hxy)
    rw [mem_deltaSet_iff] at hp1 hp2
    have h2 : |p.1 - p.2| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hnn : 0 ≤ Real.log 2 - Real.log |p.1 - p.2| :=
      sub_nonneg.2 (Real.log_le_log hpos h2)
    obtain ⟨M, hM⟩ :=
      exists_nat_ge (max (-Real.log |p.1 - p.2|) (Real.log 2 - Real.log |p.1 - p.2|))
    have hM1 : -Real.log |p.1 - p.2| ≤ (M : ℝ) := (le_max_left _ _).trans hM
    have hM2 : Real.log 2 - Real.log |p.1 - p.2| ≤ (M : ℝ) := (le_max_right _ _).trans hM
    have hexp : Real.exp (-(M : ℝ)) ≤ |p.1 - p.2| := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 (by linarith)
    refine le_iSup_of_le M ?_
    dsimp only [truncShiftedReal]
    rw [max_eq_right hexp, min_eq_right hM2, max_eq_right hnn]

private lemma shiftedLogEnergy_eq_iSup_integral_truncShiftedReal {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν deltaSetᶜ = 0) :
    shiftedLogEnergy ν ν =
      ⨆ M : ℕ, ENNReal.ofReal (∫ p : ℝ × ℝ, truncShiftedReal M p ∂(ν.prod ν)) := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 ∈ deltaSet ∧ p.2 ∈ deltaSet := by
    rw [deltaSet_def] at hν ⊢
    exact mem_ae_iff.2 (prod_compl_Icc_eq_zero hν)
  have hker : (fun p : ℝ × ℝ ↦ shiftedLogKernel p.1 p.2) =ᵐ[ν.prod ν]
      fun p : ℝ × ℝ ↦ ⨆ M : ℕ, ENNReal.ofReal (truncShiftedReal M p) :=
    hae.mono fun p ⟨hp1, hp2⟩ ↦ (iSup_ofReal_truncShiftedReal_eq hp1 hp2).symm
  rw [shiftedLogEnergy_def, lintegral_congr_ae hker, lintegral_iSup]
  · refine iSup_congr fun M ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (integrable_truncShiftedReal M ν)
      (Eventually.of_forall fun p ↦ truncShiftedReal_nonneg M p)).symm
  · intro M
    exact ENNReal.continuous_ofReal.measurable.comp (continuous_truncShiftedReal M).measurable
  · intro M N hMN p
    exact ENNReal.ofReal_le_ofReal (truncShiftedReal_monotone p hMN)

private lemma ofReal_integral_truncShiftedReal_le_shiftedLogEnergy {ν : Measure ℝ}
    [IsFiniteMeasure ν] (hν : ν deltaSetᶜ = 0) (M : ℕ) :
    ENNReal.ofReal (∫ p : ℝ × ℝ, truncShiftedReal M p ∂(ν.prod ν)) ≤ shiftedLogEnergy ν ν := by
  rw [shiftedLogEnergy_eq_iSup_integral_truncShiftedReal hν]
  exact le_iSup (fun k : ℕ ↦ ENNReal.ofReal (∫ p : ℝ × ℝ, truncShiftedReal k p ∂(ν.prod ν))) M

/-- Lower semicontinuity of `shiftedLogEnergy` (`liminf` form) under weak-* convergence of
finite measures supported on `deltaSet`. -/
theorem shiftedLogEnergy_le_liminf_of_tendsto
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)]
    (hμs : ∀ᶠ i in l, μs i deltaSetᶜ = 0) (hμ : μ deltaSetᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩)) :
    shiftedLogEnergy μ μ ≤ Filter.liminf (fun i ↦ shiftedLogEnergy (μs i) (μs i)) l := by
  rw [shiftedLogEnergy_eq_iSup_integral_truncShiftedReal hμ]
  refine iSup_le fun M ↦ ?_
  have hT : Tendsto
      (fun i ↦ ENNReal.ofReal (∫ p : ℝ × ℝ, truncShiftedReal M p ∂((μs i).prod (μs i)))) l
      (𝓝 (ENNReal.ofReal (∫ p : ℝ × ℝ, truncShiftedReal M p ∂(μ.prod μ)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_integral_prod_of_tendsto hμs hμ htend (continuous_truncShiftedReal M).continuousOn)
  rw [← hT.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  filter_upwards [hμs] with i hi
  exact ofReal_integral_truncShiftedReal_le_shiftedLogEnergy hi M

/-- Lower semicontinuity of `shiftedLogEnergy` under weak-* convergence of finite measures
supported on `deltaSet`. -/
theorem shiftedLogEnergy_le_of_tendsto_of_eventually_le
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → Measure ℝ} {μ : Measure ℝ}
    [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (μs i)]
    (hμs : ∀ᶠ i in l, μs i deltaSetᶜ = 0) (hμ : μ deltaSetᶜ = 0)
    (htend : Tendsto (β := FiniteMeasure ℝ) (fun i ↦ ⟨μs i, inferInstance⟩) l
      (𝓝 ⟨μ, inferInstance⟩))
    {C : ℝ≥0∞} (hbd : ∀ᶠ i in l, shiftedLogEnergy (μs i) (μs i) ≤ C) :
    shiftedLogEnergy μ μ ≤ C :=
  ((shiftedLogEnergy_le_liminf_of_tendsto hμs hμ htend).trans
    (Filter.liminf_le_liminf hbd)).trans_eq (liminf_const C)

/-! ### Part 4: Weak-* sequential compactness on `deltaSet` -/

private lemma measure_Icc_eq_ofReal_of_isMassSupported {τ : ℝ} {ν : Measure ℝ}
    (hsupp : IsMassSupported τ ν deltaSet) :
    ν (Set.Icc (-1 : ℝ) 1) = ENNReal.ofReal τ := by
  have := hsupp.isFiniteMeasure
  obtain ⟨_, _, huniv_eq, hcompl_delta⟩ := (isMassSupported_iff τ ν deltaSet).1 hsupp
  have hcompl : ν (Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by rw [← deltaSet_def]; exact hcompl_delta
  have huniv : ν (Set.Icc (-1 : ℝ) 1) + ν (Set.Icc (-1 : ℝ) 1)ᶜ = ν Set.univ :=
    measure_add_measure_compl isClosed_Icc.measurableSet
  rw [hcompl, add_zero, huniv_eq] at huniv
  exact huniv

/-- Sequential weak-* compactness for sequences of finite measures supported on `deltaSet` whose
total masses converge to `τ ≥ 0`. -/
theorem exists_subseq_tendsto_isMassSupported
    {μs : ℕ → Measure ℝ} {τs : ℕ → ℝ} {τ : ℝ}
    (hsupp : ∀ n, IsMassSupported (τs n) (μs n) deltaSet)
    (htau : Tendsto τs atTop (𝓝 τ)) (hτ : 0 ≤ τ) :
    ∃ (s : ℕ → ℕ) (μ : Measure ℝ), StrictMono s ∧
      ∃ hμ : IsMassSupported τ μ deltaSet,
        Tendsto (β := FiniteMeasure ℝ)
          (fun n ↦ ⟨μs (s n), (hsupp (s n)).isFiniteMeasure⟩) atTop
          (𝓝 ⟨μ, hμ.isFiniteMeasure⟩) := by
  rcases eq_or_lt_of_le hτ with rfl | hτpos
  · have hμ0 : IsMassSupported 0 0 deltaSet :=
      (isMassSupported_iff 0 0 deltaSet).2 ⟨le_rfl, isFiniteMeasureZero, by simp, by simp⟩
    refine ⟨id, 0, strictMono_id, hμ0, ?_⟩
    have hmass : Tendsto
        (fun n ↦ FiniteMeasure.mass ⟨μs n, (hsupp n).isFiniteMeasure⟩) atTop (𝓝 0) := by
      have hreal : ∀ n,
          (FiniteMeasure.mass ⟨μs n, (hsupp n).isFiniteMeasure⟩ : ℝ) = τs n := fun n ↦ by
        have huniv := ((isMassSupported_iff (τs n) (μs n) deltaSet).1 (hsupp n)).2.2.1
        simp only [FiniteMeasure.mass, FiniteMeasure.mk_apply, huniv]
        exact ENNReal.toReal_ofReal (hsupp n).nonneg
      rw [← NNReal.tendsto_coe]
      simpa [hreal] using htau
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hmass
  · classical
    let Δ := Set.Icc (-1 : ℝ) 1
    have : CompactSpace Δ := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty Δ := ⟨⟨0, by simp [Δ]⟩⟩
    have hf_emb : IsClosedEmbedding (Subtype.val : Δ → ℝ) :=
      IsClosed.isClosedEmbedding_subtypeVal isClosed_Icc
    let P : ℕ → ProbabilityMeasure Δ := fun n ↦
      if h : 0 < τs n then
        ⟨ENNReal.ofReal (τs n)⁻¹ • (μs n).comap Subtype.val, ⟨by
          rw [smul_apply, smul_eq_mul, Measure.comap_apply _ Subtype.val_injective
            (fun t ht ↦ hf_emb.measurableEmbedding.measurableSet_image' ht) _ MeasurableSet.univ,
            Set.image_univ, Subtype.range_coe, measure_Icc_eq_ofReal_of_isMassSupported (hsupp n),
            ← ENNReal.ofReal_mul (inv_nonneg.2 h.le), inv_mul_cancel₀ h.ne', ENNReal.ofReal_one]⟩⟩
      else ⟨Measure.dirac ⟨0, by simp [Δ]⟩, Measure.dirac.isProbabilityMeasure⟩
    obtain ⟨P₀, -, s, hs, hP_tend⟩ := isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (P n))
    let μ : Measure ℝ := ENNReal.ofReal τ • (P₀ : Measure Δ).map Subtype.val
    have hfin_μ : IsFiniteMeasure μ := ⟨by
      simp only [μ, smul_apply, smul_eq_mul,
        Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ, mul_one, ENNReal.ofReal_lt_top]⟩
    have hμ_supp : IsMassSupported τ μ deltaSet := by
      refine (isMassSupported_iff τ μ deltaSet).2 ⟨hτ, hfin_μ, ?_, ?_⟩
      · simp only [μ, smul_apply, smul_eq_mul,
          Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ, mul_one]
      · simp only [μ, smul_apply, smul_eq_mul]
        rw [Measure.map_apply continuous_subtype_val.measurable
          isClosed_deltaSet.measurableSet.compl]
        have hem : (Subtype.val : Δ → ℝ) ⁻¹' deltaSetᶜ = ∅ := by
          ext x; simp [deltaSet_def]
        rw [hem, measure_empty, mul_zero]
    refine ⟨s, μ, hs, hμ_supp, ?_⟩
    have hP_fin : Tendsto (fun n ↦ (P (s n)).toFiniteMeasure) atTop (𝓝 P₀.toFiniteMeasure) :=
      (ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds atTop).1 hP_tend
    have hmap : Tendsto (fun n ↦ (P (s n)).toFiniteMeasure.map (Subtype.val : Δ → ℝ)) atTop
        (𝓝 (P₀.toFiniteMeasure.map (Subtype.val : Δ → ℝ))) :=
      FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ hP_fin continuous_subtype_val
    let cSeq : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (τs (s n))
    let cLim : ℝ≥0 := Real.toNNReal τ
    have hc_tend : Tendsto cSeq atTop (𝓝 cLim) :=
      (continuous_real_toNNReal.tendsto τ).comp (htau.comp hs.tendsto_atTop)
    have hsmul_tend := hc_tend.smul hmap
    have hev_pos : ∀ᶠ n in atTop, 0 < τs (s n) :=
      (htau.comp hs.tendsto_atTop) (Ioi_mem_nhds hτpos)
    have hcongr : (fun n ↦ cSeq n • (P (s n)).toFiniteMeasure.map (Subtype.val : Δ → ℝ)) =ᶠ[atTop]
        fun n ↦ (⟨μs (s n), (hsupp (s n)).isFiniteMeasure⟩ : FiniteMeasure ℝ) := by
      filter_upwards [hev_pos] with n hn
      ext B hB
      simp only [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        smul_apply, FiniteMeasure.toMeasure_mk]
      dsimp only [P]
      simp only [hn, ↓reduceDIte]
      rw [ProbabilityMeasure.coe_mk, Measure.map_apply continuous_subtype_val.measurable hB,
        smul_apply, smul_eq_mul, Measure.comap_apply _ Subtype.val_injective
          (fun t ht ↦ hf_emb.measurableEmbedding.measurableSet_image' ht) _
          (continuous_subtype_val.measurable hB),
        Set.image_preimage_eq_inter_range, Subtype.range_coe]
      have hB_eq : μs (s n) (B ∩ Δ) = μs (s n) B := by
        have hnull_delta := ((isMassSupported_iff (τs (s n)) (μs (s n)) deltaSet).1
          (hsupp (s n))).2.2.2
        have hnull : μs (s n) Δᶜ = 0 := by
          change μs (s n) (Set.Icc (-1 : ℝ) 1)ᶜ = 0
          rw [← deltaSet_def]; exact hnull_delta
        have h1 : μs (s n) (B ∩ Δ) + μs (s n) (B \ Δ) = μs (s n) B := by
          simpa [Set.sdiff_eq] using measure_inter_add_sdiff B isClosed_Icc.measurableSet
        have h2 : μs (s n) (B \ Δ) = 0 :=
          measure_mono_null (fun _ h ↦ h.2) hnull
        rw [h2, add_zero] at h1
        exact h1
      rw [hB_eq, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
      have hc : (cSeq n : ℝ≥0∞) = ENNReal.ofReal (τs (s n)) := rfl
      rw [hc, ← ENNReal.ofReal_mul hn.le, mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one, one_mul]
    have hlim_eq : cLim • P₀.toFiniteMeasure.map (Subtype.val : Δ → ℝ) =
        (⟨μ, hμ_supp.isFiniteMeasure⟩ : FiniteMeasure ℝ) := by
      ext B _hB
      simp only [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map,
        ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
        smul_apply, smul_eq_mul, FiniteMeasure.toMeasure_mk, μ, cLim]
      rfl
    simpa only [hlim_eq] using hsmul_tend.congr' hcongr

/-! ### Part 5: Fekete-point capacity-to-energy existence theorem -/

private lemma vandermonde_split_update {m : ℕ} (x : Fin m → ℝ) (i₀ : Fin m) (z : ℝ) :
    (∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, |Function.update x i₀ z p.1 -
        Function.update x i₀ z p.2|) =
      (∏ j ∈ Finset.univ.erase i₀, |z - x j|) ^ 2 *
        ∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.1 ≠ i₀ ∧ p.2 ≠ i₀),
          |x p.1 - x p.2| := by
  classical
  let off := (Finset.univ : Finset (Fin m)).offDiag
  let S₀ := off.filter (fun p ↦ p.1 ≠ i₀ ∧ p.2 ≠ i₀)
  let S₁ := off.filter (fun p ↦ ¬ (p.1 ≠ i₀ ∧ p.2 ≠ i₀))
  have hpart (u : Fin m → ℝ) :
      (∏ p ∈ off, |u p.1 - u p.2|) =
        (∏ p ∈ S₁, |u p.1 - u p.2|) * (∏ p ∈ S₀, |u p.1 - u p.2|) := by
    rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not off (fun p ↦ p.1 ≠ i₀ ∧ p.2 ≠ i₀)]
  have hS₀ : (∏ p ∈ S₀, |Function.update x i₀ z p.1 - Function.update x i₀ z p.2|) =
      ∏ p ∈ S₀, |x p.1 - x p.2| := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rcases (Finset.mem_filter.1 hp).2 with ⟨h1, h2⟩
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  let A : Finset (Fin m × Fin m) :=
    (Finset.univ.erase i₀).map ⟨fun j ↦ (i₀, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let B : Finset (Fin m × Fin m) :=
    (Finset.univ.erase i₀).map ⟨fun j ↦ (j, i₀), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hpA hpB
    rcases Finset.mem_map.1 hpA with ⟨j, _, rfl⟩
    rcases Finset.mem_map.1 hpB with ⟨k, hk, heq⟩
    have : i₀ = k := (Prod.mk.inj heq).1.symm
    exact (Finset.mem_erase.1 hk).1 this.symm
  have hS₁_eq : S₁ = A ∪ B := by
    ext ⟨a, b⟩
    simp only [S₁, off, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      not_and, not_not, Finset.mem_union]
    constructor
    · rintro ⟨hab, himp⟩
      by_cases ha : a = i₀
      · subst ha
        exact Or.inl (Finset.mem_map.2 ⟨b, Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ _⟩, rfl⟩)
      · have hb : b = i₀ := himp ha
        subst hb
        exact Or.inr (Finset.mem_map.2 ⟨a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩, rfl⟩)
    · rintro (hA | hB)
      · rcases Finset.mem_map.1 hA with ⟨j, hj, heq⟩
        have hja : i₀ = a ∧ j = b := Prod.mk.inj heq
        rw [← hja.1, ← hja.2]
        exact ⟨(Finset.mem_erase.1 hj).1.symm, fun h ↦ absurd rfl h⟩
      · rcases Finset.mem_map.1 hB with ⟨j, hj, heq⟩
        have hjb : j = a ∧ i₀ = b := Prod.mk.inj heq
        rw [← hjb.1, ← hjb.2]
        exact ⟨(Finset.mem_erase.1 hj).1, fun _ ↦ rfl⟩
  have hA : (∏ p ∈ A, |Function.update x i₀ z p.1 - Function.update x i₀ z p.2|) =
      ∏ j ∈ Finset.univ.erase i₀, |z - x j| := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    change |Function.update x i₀ z i₀ - Function.update x i₀ z j| = |z - x j|
    rw [Function.update_self, Function.update_of_ne (Finset.mem_erase.1 hj).1]
  have hB : (∏ p ∈ B, |Function.update x i₀ z p.1 - Function.update x i₀ z p.2|) =
      ∏ j ∈ Finset.univ.erase i₀, |z - x j| := by
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    change |Function.update x i₀ z j - Function.update x i₀ z i₀| = |z - x j|
    rw [Function.update_self, Function.update_of_ne (Finset.mem_erase.1 hj).1, abs_sub_comm]
  rw [hpart, hS₀, hS₁_eq, Finset.prod_union hdisj, hA, hB, sq]

/-- On any compact subset `K ⊆ deltaSet` of positive logarithmic capacity `c > 0`, there exists a
Borel probability measure `σ` supported on `K` of finite shifted logarithmic energy satisfying
`shiftedLogEnergy σ σ ≤ ENNReal.ofReal (Real.log 2 - Real.log c)`. -/
theorem exists_hasFiniteLogEnergyOnIcc_of_logCapacity_pos
    {K : Set ℝ} (hK : IsCompact K) (hKsub : K ⊆ deltaSet)
    (hcap : 0 < Complex.logCapacity (Complex.ofReal '' K)) :
    ∃ σ : Measure ℝ, IsMassSupported 1 σ K ∧ HasFiniteLogEnergyOnIcc σ ∧
      shiftedLogEnergy σ σ ≤
        ENNReal.ofReal (Real.log 2 - Real.log (Complex.logCapacity (Complex.ofReal '' K))) := by
  classical
  set c : ℝ := Complex.logCapacity (Complex.ofReal '' K)
  have hKinf : K.Infinite := by
    intro hfin
    have heq : c = 0 := Complex.logCapacity_of_finite (hfin.image Complex.ofReal)
    linarith
  have : Infinite ↥K := Set.infinite_coe_iff.mpr hKinf
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have : Nonempty ↥K := hKinf.nonempty.to_subtype
  have hKbddC : Bornology.IsBounded (Complex.ofReal '' K) :=
    (hK.image Complex.continuous_ofReal).isBounded
  have hc_le_two : c ≤ 2 := by
    have hK_subC : Complex.ofReal '' K ⊆ Complex.ofReal '' deltaSet := Set.image_mono hKsub
    have hbdd_delta : Bornology.IsBounded (Complex.ofReal '' deltaSet) :=
      (isCompact_deltaSet.image Complex.continuous_ofReal).isBounded
    have hcap_le := (Complex.logCapacity_mono hK_subC hbdd_delta).trans_eq (by
      rw [deltaSet_def, Complex.logCapacity_ofReal_Icc_neg_one_one])
    linarith
  have hc_log : 0 ≤ Real.log 2 - Real.log c :=
    sub_nonneg.2 (Real.log_le_log hcap hc_le_two)
  have hFekete : ∀ n : ℕ, ∃ x : Fin (n + 2) → ↥K,
      Function.Injective x ∧
        ∀ i₀ : Fin (n + 2),
          c ^ (n + 1) ≤ ∏ j ∈ Finset.univ.erase i₀, |(x i₀ : ℝ) - (x j : ℝ)| := by
    intro n
    let m := n + 2
    let V : (Fin m → ↥K) → ℝ := fun x ↦
      ∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, |(x p.1 : ℝ) - (x p.2 : ℝ)|
    have hVcont : Continuous V := by fun_prop
    obtain ⟨xstar, -, hxmax⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hVcont.continuousOn
    let x₀ : Fin m → ↥K := fun i ↦ Infinite.natEmbedding ↥K i
    have hx₀_inj : Function.Injective x₀ :=
      (Infinite.natEmbedding ↥K).injective.comp Fin.val_injective
    have hVx₀_pos : 0 < V x₀ := by
      refine Finset.prod_pos fun p hp ↦ ?_
      rw [Finset.mem_offDiag] at hp
      exact abs_pos.2 (sub_ne_zero.2 (Subtype.coe_injective.ne (hx₀_inj.ne hp.2.2)))
    have hVx_pos : 0 < V xstar := hVx₀_pos.trans_le (hxmax (Set.mem_univ x₀))
    have hx_inj : Function.Injective xstar := by
      intro i j hij
      by_contra hne
      have hmem : (i, j) ∈ (Finset.univ : Finset (Fin m)).offDiag :=
        Finset.mem_offDiag.2 ⟨Finset.mem_univ i, Finset.mem_univ j, hne⟩
      have hV0 : V xstar = 0 :=
        Finset.prod_eq_zero hmem (by rw [hij, sub_self, abs_zero])
      linarith
    refine ⟨xstar, hx_inj, fun i₀ ↦ ?_⟩
    let S₀ := (Finset.univ : Finset (Fin m)).offDiag.filter (fun p ↦ p.1 ≠ i₀ ∧ p.2 ≠ i₀)
    let R₀ : ℝ := ∏ p ∈ S₀, |(xstar p.1 : ℝ) - (xstar p.2 : ℝ)|
    have hR₀_pos : 0 < R₀ := by
      refine Finset.prod_pos fun p hp ↦ ?_
      have hmem := Finset.mem_offDiag.1 (Finset.mem_filter.1 hp).1
      exact abs_pos.2 (sub_ne_zero.2 (Subtype.coe_injective.ne (hx_inj.ne hmem.2.2)))
    have hpoly_bd : ∀ w ∈ Complex.ofReal '' K,
        ‖(∏ j ∈ Finset.univ.erase i₀,
          (Polynomial.X - Polynomial.C ((xstar j : ℝ) : ℂ))).eval w‖ ≤
          ∏ j ∈ Finset.univ.erase i₀, |(xstar i₀ : ℝ) - (xstar j : ℝ)| := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Polynomial.eval_prod, norm_prod]
      have hnorm : (∏ j ∈ Finset.univ.erase i₀,
            ‖Polynomial.eval (z : ℂ) (Polynomial.X - Polynomial.C ((xstar j : ℝ) : ℂ))‖) =
          ∏ j ∈ Finset.univ.erase i₀, |z - (xstar j : ℝ)| := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm]
      let y : Fin m → ↥K := Function.update xstar i₀ ⟨z, hz⟩
      have hy_coe : ∀ k : Fin m, (y k : ℝ) = Function.update (fun j ↦ (xstar j : ℝ)) i₀ z k :=
        fun k ↦ by by_cases hk : k = i₀ <;> simp [y, hk]
      have hV_eq : V y ≤ V xstar := hxmax (Set.mem_univ y)
      have h_upd : (∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag,
            |Function.update (fun k ↦ (xstar k : ℝ)) i₀ z p.1 -
              Function.update (fun k ↦ (xstar k : ℝ)) i₀ z p.2|) ≤
          ∏ p ∈ (Finset.univ : Finset (Fin m)).offDiag, |(xstar p.1 : ℝ) - (xstar p.2 : ℝ)| := by
        simpa only [← hy_coe] using hV_eq
      have hsplit_y := vandermonde_split_update (fun k ↦ (xstar k : ℝ)) i₀ z
      have hsplit_x := vandermonde_split_update (fun k ↦ (xstar k : ℝ)) i₀ (xstar i₀ : ℝ)
      rw [Function.update_eq_self] at hsplit_x
      rw [hsplit_y, hsplit_x] at h_upd
      have hsq : (∏ j ∈ Finset.univ.erase i₀, |z - (xstar j : ℝ)|) ^ 2 ≤
          (∏ j ∈ Finset.univ.erase i₀, |(xstar i₀ : ℝ) - (xstar j : ℝ)|) ^ 2 :=
        le_of_mul_le_mul_right h_upd hR₀_pos
      exact le_of_pow_le_pow_left₀ two_ne_zero
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hsq
    let P : Polynomial ℂ :=
      ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C ((xstar j : ℝ) : ℂ))
    have hPmon : P.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hPdeg : P.natDegree = n + 1 := by
      dsimp only [P]
      rw [Polynomial.natDegree_prod_of_monic (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]
      simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
    let r : ℝ := ∏ j ∈ Finset.univ.erase i₀, |(xstar i₀ : ℝ) - (xstar j : ℝ)|
    have hr_nn : 0 ≤ r := Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
    have hcheb := Complex.chebyshevNumber_le_of_monic hKbddC hPmon hPdeg hr_nn hpoly_bd
    have hcap_rpow := (Complex.logCapacity_le_chebyshevNumber_rpow hKbddC (n := n + 1)
      (by omega)).trans (Real.rpow_le_rpow (Complex.chebyshevNumber_nonneg _ _) hcheb
        (by positivity))
    have hpow := Real.rpow_le_rpow hcap.le hcap_rpow (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
    rw [← Real.rpow_mul hr_nn, inv_mul_cancel₀ (by positivity), Real.rpow_one,
      Real.rpow_natCast] at hpow
    exact hpow
  choose xstar hx_inj hx_bd using hFekete
  let σs : ℕ → Measure ℝ := fun n ↦
    ENNReal.ofReal ((n + 2 : ℕ) : ℝ)⁻¹ •
      ∑ i : Fin (n + 2), Measure.dirac (xstar n i : ℝ)
  have hσs_univ : ∀ n : ℕ, σs n Set.univ = ENNReal.ofReal 1 := fun n ↦ by
    have hm_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    simp only [σs, smul_apply, smul_eq_mul, sum_apply, measure_univ,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.2 hm_pos.le),
      inv_mul_cancel₀ hm_pos.ne', ENNReal.ofReal_one]
  have hσs_K : ∀ n : ℕ, IsMassSupported 1 (σs n) K := fun n ↦ by
    have hfin : IsFiniteMeasure (σs n) := ⟨by rw [hσs_univ n]; simp⟩
    refine (isMassSupported_iff 1 (σs n) K).2 ⟨zero_le_one, hfin, hσs_univ n, ?_⟩
    simp only [σs, smul_apply, smul_eq_mul, sum_apply,
      Measure.dirac_apply' _ hK.measurableSet.compl]
    rw [Finset.sum_eq_zero, mul_zero]
    intro i _
    simp [(xstar n i).2]
  have hσs_delta : ∀ n : ℕ, IsMassSupported 1 (σs n) deltaSet := fun n ↦
    (isMassSupported_iff 1 (σs n) deltaSet).2
      ⟨zero_le_one, (hσs_K n).isFiniteMeasure, hσs_univ n,
        measure_mono_null (Set.compl_subset_compl.2 hKsub)
          ((isMassSupported_iff 1 (σs n) K).1 (hσs_K n)).2.2.2⟩
  obtain ⟨s, σ, hs, hσ_delta, htend⟩ :=
    exists_subseq_tendsto_isMassSupported hσs_delta tendsto_const_nhds zero_le_one
  have : IsFiniteMeasure σ := hσ_delta.isFiniteMeasure
  have : ∀ k : ℕ, IsFiniteMeasure (σs (s k)) := fun k ↦ (hσs_K (s k)).isFiniteMeasure
  have hσ_complK : σ Kᶜ = 0 :=
    compl_eq_zero_of_isClosed_of_tendsto hK.isClosed
      (Eventually.of_forall fun k ↦ ((isMassSupported_iff 1 (σs (s k)) K).1 (hσs_K (s k))).2.2.2)
      htend
  have hσK : IsMassSupported 1 σ K :=
    (isMassSupported_iff 1 σ K).2
      ⟨zero_le_one, hσ_delta.isFiniteMeasure,
        ((isMassSupported_iff 1 σ deltaSet).1 hσ_delta).2.2.1, hσ_complK⟩
  have htrunc_bd : ∀ (M n : ℕ),
      ∫ p : ℝ × ℝ, truncShiftedReal M p ∂((σs n).prod (σs n)) ≤
        (M : ℝ) / ((n + 2 : ℕ) : ℝ) + (Real.log 2 - Real.log c) := by
    intro M n
    let m := n + 2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have : IsFiniteMeasure (σs n) := (hσs_K n).isFiniteMeasure
    have hsum_int : ∀ (f : ℝ → ℝ),
        ∫ x : ℝ, f x ∂(σs n) = (m : ℝ)⁻¹ * ∑ i : Fin m, f (xstar n i : ℝ) := fun f ↦ by
      dsimp only [σs]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hm_pos.le), smul_eq_mul,
        integral_finsetSum_measure (fun i _ ↦ integrable_dirac (by simp))]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ integral_dirac f (xstar n i : ℝ)
    rw [integral_prod _ (integrable_truncShiftedReal M (σs n))]
    simp_rw [show ∀ x : ℝ, ∫ y : ℝ, truncShiftedReal M (x, y) ∂(σs n) =
        (m : ℝ)⁻¹ * ∑ j : Fin m, truncShiftedReal M (x, (xstar n j : ℝ)) from fun x ↦
      hsum_int _]
    rw [hsum_int _]
    simp_rw [← Finset.mul_sum, ← mul_assoc]
    have hsplit :
        (∑ i : Fin m, ∑ j : Fin m, truncShiftedReal M ((xstar n i : ℝ), (xstar n j : ℝ))) ≤
          (m : ℝ) * (M : ℝ) + ((m : ℝ) * ((n + 1 : ℕ) : ℝ)) * (Real.log 2 - Real.log c) := by
      have hrow : ∀ i : Fin m,
          (∑ j : Fin m, truncShiftedReal M ((xstar n i : ℝ), (xstar n j : ℝ))) ≤
            (M : ℝ) + ∑ j ∈ Finset.univ.erase i,
              (Real.log 2 - Real.log |(xstar n i : ℝ) - (xstar n j : ℝ)|) := fun i ↦ by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        refine add_le_add (truncShiftedReal_le M _) (Finset.sum_le_sum fun j hj ↦ ?_)
        have hne : (xstar n i : ℝ) ≠ (xstar n j : ℝ) :=
          Subtype.coe_injective.ne ((hx_inj n).ne (Finset.mem_erase.1 hj).1.symm)
        have h_of := ofReal_truncShiftedReal_le_shiftedLogKernel M
          (p := ((xstar n i : ℝ), (xstar n j : ℝ)))
          (hKsub (xstar n i).2) (hKsub (xstar n j).2)
        rw [shiftedLogKernel_of_ne hne] at h_of
        have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_of
        rwa [ENNReal.toReal_ofReal (truncShiftedReal_nonneg M _),
          ENNReal.toReal_ofReal] at hle
        exact sub_nonneg.2 (Real.log_le_log (abs_pos.2 (sub_ne_zero.2 hne))
          (abs_le.2 ⟨by linarith [(mem_deltaSet_iff _).1 (hKsub (xstar n i).2),
            (mem_deltaSet_iff _).1 (hKsub (xstar n j).2)],
            by linarith [(mem_deltaSet_iff _).1 (hKsub (xstar n i).2),
            (mem_deltaSet_iff _).1 (hKsub (xstar n j).2)]⟩))
      calc (∑ i : Fin m, ∑ j : Fin m, truncShiftedReal M ((xstar n i : ℝ), (xstar n j : ℝ)))
          ≤ ∑ i : Fin m, ((M : ℝ) + ∑ j ∈ Finset.univ.erase i,
              (Real.log 2 - Real.log |(xstar n i : ℝ) - (xstar n j : ℝ)|)) :=
            Finset.sum_le_sum fun i _ ↦ hrow i
        _ = (m : ℝ) * (M : ℝ) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
              (Real.log 2 - Real.log |(xstar n i : ℝ) - (xstar n j : ℝ)|) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ = (m : ℝ) * (M : ℝ) + ((m : ℝ) * ((n + 1 : ℕ) : ℝ)) * Real.log 2 -
              ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
                Real.log |(xstar n i : ℝ) - (xstar n j : ℝ)| := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem
              (Finset.mem_univ _), Finset.card_fin, show m - 1 = n + 1 by omega, nsmul_eq_mul]
            rw [← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, add_sub_assoc]
        _ ≤ (m : ℝ) * (M : ℝ) + ((m : ℝ) * ((n + 1 : ℕ) : ℝ)) * Real.log 2 -
              ((m : ℝ) * ((n + 1 : ℕ) : ℝ)) * Real.log c := by
            refine sub_le_sub_left ?_ _
            have hlog_sum :
                (∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
                    Real.log |(xstar n i : ℝ) - (xstar n j : ℝ)|) =
                  Real.log (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i,
                    |(xstar n i : ℝ) - (xstar n j : ℝ)|) := by
              rw [Real.log_prod]
              · refine Finset.sum_congr rfl fun i _ ↦ (Real.log_prod ?_).symm
                intro j hj
                exact abs_ne_zero.2 (sub_ne_zero.2
                  (Subtype.coe_injective.ne ((hx_inj n).ne (Finset.mem_erase.1 hj).1.symm)))
              · intro i _
                exact (Finset.prod_pos fun j hj ↦ abs_pos.2 (sub_ne_zero.2
                  (Subtype.coe_injective.ne ((hx_inj n).ne (Finset.mem_erase.1 hj).1.symm)))).ne'
            rw [hlog_sum]
            have hprod_ge : c ^ (m * (n + 1)) ≤
                ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, |(xstar n i : ℝ) - (xstar n j : ℝ)| := by
              calc c ^ (m * (n + 1)) = ∏ _i : Fin m, c ^ (n + 1) := by
                    rw [Finset.prod_const, Finset.card_fin, ← pow_mul, mul_comm]
                _ ≤ ∏ i : Fin m, ∏ j ∈ Finset.univ.erase i,
                      |(xstar n i : ℝ) - (xstar n j : ℝ)| :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hcap.le _) fun i _ ↦ hx_bd n i
            have hc_pos : 0 < c ^ (m * (n + 1)) := pow_pos hcap _
            have hle := Real.log_le_log hc_pos hprod_ge
            rwa [Real.log_pow, Nat.cast_mul] at hle
        _ = (m : ℝ) * (M : ℝ) + ((m : ℝ) * ((n + 1 : ℕ) : ℝ)) * (Real.log 2 - Real.log c) := by
            ring
    calc ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) *
          ∑ i : Fin m, ∑ j : Fin m, truncShiftedReal M ((xstar n i : ℝ), (xstar n j : ℝ))
        ≤ ((m : ℝ)⁻¹ * (m : ℝ)⁻¹) *
            ((m : ℝ) * (M : ℝ) + ((m : ℝ) * ((n + 1 : ℕ) : ℝ)) * (Real.log 2 - Real.log c)) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (M : ℝ) / (m : ℝ) + (((n + 1 : ℕ) : ℝ) / (m : ℝ)) * (Real.log 2 - Real.log c) := by
          field_simp [hm_pos.ne']
      _ ≤ (M : ℝ) / (m : ℝ) + 1 * (Real.log 2 - Real.log c) := by
          gcongr
          rw [div_le_one hm_pos]
          exact_mod_cast (by omega : n + 1 ≤ n + 2)
      _ = (M : ℝ) / ((n + 2 : ℕ) : ℝ) + (Real.log 2 - Real.log c) := by simp [m]
  have hσ_compl_delta : σ deltaSetᶜ = 0 :=
    ((isMassSupported_iff 1 σ deltaSet).1 hσ_delta).2.2.2
  have hσ_trunc : ∀ M : ℕ,
      ∫ p : ℝ × ℝ, truncShiftedReal M p ∂(σ.prod σ) ≤ Real.log 2 - Real.log c := fun M ↦ by
    have hlim_lhs := tendsto_integral_prod_of_tendsto
      (Eventually.of_forall fun k ↦
        ((isMassSupported_iff 1 (σs (s k)) deltaSet).1 (hσs_delta (s k))).2.2.2)
      hσ_compl_delta htend (continuous_truncShiftedReal M).continuousOn
    have hlim_rhs :
        Tendsto (fun k : ℕ ↦ (M : ℝ) / ((s k + 2 : ℕ) : ℝ) + (Real.log 2 - Real.log c))
          atTop (𝓝 (Real.log 2 - Real.log c)) := by
      have hnat : Tendsto (fun k : ℕ ↦ ((s k + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun k ↦ le_add_right le_rfl) hs.tendsto_atTop)
      simpa using (tendsto_const_nhds.div_atTop hnat).add_const (Real.log 2 - Real.log c)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun k ↦ htrunc_bd M (s k)
  have hσ_energy : shiftedLogEnergy σ σ ≤ ENNReal.ofReal (Real.log 2 - Real.log c) := by
    rw [shiftedLogEnergy_eq_iSup_integral_truncShiftedReal hσ_compl_delta]
    exact iSup_le fun M ↦ ENNReal.ofReal_le_ofReal (hσ_trunc M)
  have hσ_fin : HasFiniteLogEnergyOnIcc σ :=
    (hasFiniteLogEnergyOnIcc_iff σ).2 ⟨hσK.isFiniteMeasure, hσ_compl_delta,
      lt_of_le_of_lt (by simpa [shiftedLogEnergy_def] using hσ_energy) ENNReal.ofReal_lt_top⟩
  exact ⟨σ, hσK, hσ_fin, hσ_energy⟩

end Papers.arxiv_2501_09199
