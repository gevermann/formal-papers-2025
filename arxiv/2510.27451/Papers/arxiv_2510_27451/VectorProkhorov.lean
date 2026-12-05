module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27451.MeasurePair

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.VectorMeasure.Variation.Basic

/-!
# Vector Prokhorov Compactness and Marginal Coupling Stability

This module proves vector-measure Prokhorov compactness in `BimartingaleMeasurePair E` (both
topological `IsCompact` and subsequential limits), uniqueness of finite-dimensional vector measures
from bounded continuous inner-product tests, positivity preservation under weak limits, and weak
closedness/stability of `Γ(μ, ν) × Q(μ, ν)` under marginal convergence for Karol Bołbotowski,
*"Bi-martingale optimal transport and its applications"* (`arXiv:2510.27451v1`).

## Main declarations

* `Papers.arxiv_2510_27451.vecCoord_jordan_parts_le_variation`: domination of coordinate Jordan
  parts by total variation.
* `Papers.arxiv_2510_27451.bimartingaleMeasurePair_subseq_limit`: subsequential Prokhorov
  compactness for tight mass-bounded sequences in `BimartingaleMeasurePair E`.
* `Papers.arxiv_2510_27451.isCompact_closure_bimartingaleMeasurePair_of_tight`: topological
  relative compactness of tight mass-bounded subsets of `BimartingaleMeasurePair E`.
* `Papers.arxiv_2510_27451.isCoupling_and_mem_couplingSpaceQ_of_tendsto`: weak stability of
  `Γ(μₙ, νₙ) × Q(μₙ, νₙ)` along arbitrary convergent filters.
* `Papers.arxiv_2510_27451.isClosed_coupling_prod_couplingSpaceQ`: topological closedness of
  `{(γ.toSignedMeasure, q) | γ ∈ Γ(μ, ν) ∧ q ∈ Q(μ, ν)}` in `BimartingaleMeasurePair E`.

## Source correspondence

* Section `\label{sec:notation}` (`\eqref{eq:moment-martingale}`).
* Section `\label{ssec:existence}` (`prop:compactness`).
* Section `\label{ssec:liminf}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

section VectorProkhorov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Both Jordan parts of a signed measure are dominated by its total variation measure. -/
private lemma jordan_parts_le_variation {α : Type*} [MeasurableSpace α] (s : SignedMeasure α) :
    s.toJordanDecomposition.posPart ≤ s.variation ∧
      s.toJordanDecomposition.negPart ≤ s.variation := by
  obtain ⟨i, hi, hpos, hneg, hp, hn⟩ := s.toJordanDecomposition_spec
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · let t' : Set α := toMeasurable s.variation t
    have ht'_meas : MeasurableSet t' := measurableSet_toMeasurable s.variation t
    have h1 : s.toJordanDecomposition.posPart t ≤ s.toJordanDecomposition.posPart t' :=
      measure_mono (subset_toMeasurable s.variation t)
    have h2 : s.toJordanDecomposition.posPart t' = ENNReal.ofReal (s (i ∩ t')) := by
      rw [hp, s.toMeasureOfZeroLE_apply hpos hi ht'_meas]
      exact ENNReal.ofReal_coe_nnreal.symm
    have h3 : ENNReal.ofReal (s (i ∩ t')) ≤ ‖s (i ∩ t')‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    calc s.toJordanDecomposition.posPart t ≤ s.toJordanDecomposition.posPart t' := h1
      _ = ENNReal.ofReal (s (i ∩ t')) := h2
      _ ≤ ‖s (i ∩ t')‖ₑ := h3
      _ ≤ s.variation (i ∩ t') := VectorMeasure.eNorm_measure_le_variation s (i ∩ t')
      _ ≤ s.variation t' := measure_mono inter_subset_right
      _ = s.variation t := measure_toMeasurable t
  · let t' : Set α := toMeasurable s.variation t
    have ht'_meas : MeasurableSet t' := measurableSet_toMeasurable s.variation t
    have h1 : s.toJordanDecomposition.negPart t ≤ s.toJordanDecomposition.negPart t' :=
      measure_mono (subset_toMeasurable s.variation t)
    have h2 : s.toJordanDecomposition.negPart t' = ENNReal.ofReal (-s (iᶜ ∩ t')) := by
      rw [hn, s.toMeasureOfLEZero_apply hneg hi.compl ht'_meas]
      exact ENNReal.ofReal_coe_nnreal.symm
    have h3 : ENNReal.ofReal (-s (iᶜ ∩ t')) ≤ ‖s (iᶜ ∩ t')‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    calc s.toJordanDecomposition.negPart t ≤ s.toJordanDecomposition.negPart t' := h1
      _ = ENNReal.ofReal (-s (iᶜ ∩ t')) := h2
      _ ≤ ‖s (iᶜ ∩ t')‖ₑ := h3
      _ ≤ s.variation (iᶜ ∩ t') := VectorMeasure.eNorm_measure_le_variation s (iᶜ ∩ t')
      _ ≤ s.variation t' := measure_mono inter_subset_right
      _ = s.variation t := measure_toMeasurable t

omit [MeasurableSpace E] [BorelSpace E] in
/-- Coordinate Jordan parts of a vector measure `q` are bounded above by `q.variation`. -/
lemma vecCoord_jordan_parts_le_variation {α : Type*} [MeasurableSpace α]
    (q : VectorMeasure α E) (i : Fin (Module.finrank ℝ E)) :
    (vecCoordSignedMeasure q i).toJordanDecomposition.posPart ≤ q.variation ∧
      (vecCoordSignedMeasure q i).toJordanDecomposition.negPart ≤ q.variation := by
  obtain ⟨hp, hn⟩ := jordan_parts_le_variation (vecCoordSignedMeasure q i)
  have hvar : (vecCoordSignedMeasure q i).variation ≤ q.variation := by
    rw [vecCoordSignedMeasure_def]
    have h1 := VectorMeasure.variation_mapRangeL_le
      (innerSL ℝ (stdOrthonormalBasis ℝ E i)) q
    have hnorm : ‖innerSL ℝ (stdOrthonormalBasis ℝ E i)‖₊ ≤ 1 := by
      change ‖innerSL ℝ (stdOrthonormalBasis ℝ E i)‖ ≤ 1
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [one_mul, innerSL_apply_apply]
        exact (abs_real_inner_le_norm _ v).trans (by
          rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, one_mul]))
    refine h1.trans fun s ↦ ?_
    calc (‖innerSL ℝ (stdOrthonormalBasis ℝ E i)‖₊ • q.variation) s
        = (‖innerSL ℝ (stdOrthonormalBasis ℝ E i)‖₊ : ℝ≥0∞) * q.variation s := by
          simp only [Measure.coe_nnreal_smul_apply]
      _ ≤ (1 : ℝ≥0∞) * q.variation s :=
          mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr hnorm) zero_le
      _ = q.variation s := one_mul _
  exact ⟨hp.trans hvar, hn.trans hvar⟩

/-- Tightness passes downward under pointwise `≤` of measures. -/
private lemma isTightMeasureSet_of_forall_le {α ι : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μs νs : ι → Measure α} (hν : IsTightMeasureSet (Set.range νs)) (hle : ∀ n, μs n ≤ νs n) :
    IsTightMeasureSet (Set.range μs) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hν ⊢
  intro ε hε
  obtain ⟨K, hK, hbound⟩ := hν ε hε
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hle n Kᶜ).trans (hbound _ ⟨n, rfl⟩)

/-- Diagonal subsequential Prokhorov extraction for a finite family of tight, uniformly
mass-bounded sequences of measures on a separable metrizable space. -/
private lemma subseq_limit_fin_family {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [TopologicalSpace.SeparableSpace α]
    [T2Space α] [BorelSpace α] :
    ∀ (k : ℕ) (σ : Fin k → ℕ → Measure α) (C : ℝ≥0),
      (∀ i n, σ i n Set.univ ≤ (C : ENNReal)) →
      (∀ i, IsTightMeasureSet (Set.range (σ i))) →
      ∃ (μ₀ : Fin k → Measure α) (φ : ℕ → ℕ),
        (∀ i, IsFiniteMeasure (μ₀ i)) ∧ StrictMono φ ∧ (∀ i, μ₀ i Set.univ ≤ (C : ENNReal)) ∧
          ∀ i (g : α →ᵇ ℝ), Tendsto (fun m ↦ ∫ x, g x ∂(σ i (φ m))) atTop (𝓝 (∫ x, g x ∂μ₀ i))
  | 0, _, _, _, _ =>
      ⟨Fin.elim0, id, fun i ↦ i.elim0, strictMono_id, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, σ, C, hmass, hTight => by
    obtain ⟨μ_init, φ₁, hfin_init, hφ₁_mono, hmass_init, htend_init⟩ :=
      subseq_limit_fin_family k (fun i ↦ σ i.castSucc) C
        (fun i n ↦ hmass i.castSucc n) (fun i ↦ hTight i.castSucc)
    let τ : ℕ → Measure α := fun m ↦ σ (Fin.last k) (φ₁ m)
    have hτ_mass : ∀ m, τ m Set.univ ≤ (C : ENNReal) := fun m ↦ hmass (Fin.last k) (φ₁ m)
    have hτ_tight : IsTightMeasureSet (Set.range τ) :=
      (hTight (Fin.last k)).subset (by rintro _ ⟨m, rfl⟩; exact ⟨φ₁ m, rfl⟩)
    obtain ⟨μ_last, φ₂, hfin_last, hφ₂_mono, hmass_last, htend_last⟩ :=
      TauCeti.finite_measure_subseq_limit τ C hτ_mass hτ_tight
    refine ⟨Fin.snoc μ_init μ_last, φ₁ ∘ φ₂, ?_, hφ₁_mono.comp hφ₂_mono, ?_, ?_⟩
    · exact Fin.lastCases (by simpa only [Fin.snoc_last] using hfin_last)
        fun j ↦ by simpa only [Fin.snoc_castSucc] using hfin_init j
    · exact Fin.lastCases (by simpa only [Fin.snoc_last] using hmass_last)
        fun j ↦ by simpa only [Fin.snoc_castSucc] using hmass_init j
    · intro i g
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa only [Fin.snoc_last, τ, Function.comp_apply] using htend_last g
      · simp only [Fin.snoc_castSucc, Function.comp_apply]
        exact (htend_init j g).comp hφ₂_mono.tendsto_atTop

/-- Auxiliary inner-product expansion for a finite sum of coordinate signed measures. -/
private lemma integral_inner_sum_coord {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (pos neg : Fin d → Measure (E × E))
    (hpos : ∀ i, IsFiniteMeasure (pos i)) (hneg : ∀ i, IsFiniteMeasure (neg i))
    (Φ : (E × E) →ᵇ E) :
    ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ);
      ∑ i : Fin d, ((pos i).toSignedMeasure - (neg i).toSignedMeasure).mapRangeL
        (ContinuousLinearMap.toSpanSingleton ℝ (b i))] =
      ∑ i : Fin d, ((∫ z, ⟪Φ z, b i⟫ ∂pos i) - (∫ z, ⟪Φ z, b i⟫ ∂neg i)) := by
  have hΦ_int (i : Fin d) :
      (((pos i).toSignedMeasure - (neg i).toSignedMeasure).mapRangeL
        (ContinuousLinearMap.toSpanSingleton ℝ (b i))).Integrable Φ :=
    vectorMeasure_integrable_of_bounded _ Φ.continuous.aestronglyMeasurable
      (fun z ↦ Φ.norm_coe_le_norm z)
  rw [VectorMeasure.integral_finsetSum_vectorMeasure fun i _ ↦ hΦ_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let sᵢ : SignedMeasure (E × E) := (pos i).toSignedMeasure - (neg i).toSignedMeasure
  have hnat := VectorMeasure.map_integral_comp_eq_integral_mapRangeL sᵢ
    (vectorMeasure_integrable_of_bounded sᵢ Φ.continuous.aestronglyMeasurable
      (fun z ↦ Φ.norm_coe_le_norm z))
    (innerSL ℝ (b i)) (ContinuousLinearMap.toSpanSingleton ℝ (b i)) (ContinuousLinearMap.id ℝ ℝ)
    (B := ContinuousLinearMap.mul ℝ ℝ) (B' := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))
    (fun x y ↦ show ⟪b i, x⟫ * y = ⟪x, y • b i⟫ by
      rw [real_inner_smul_right, real_inner_comm, mul_comm])
  simp only [ContinuousLinearMap.id_apply, innerSL_apply_apply] at hnat
  have hψ_pos : (pos i).toSignedMeasure.Integrable (fun z ↦ ⟪b i, Φ z⟫) :=
    vectorMeasure_integrable_of_bounded _
      (continuous_const.inner Φ.continuous).aestronglyMeasurable
      (fun z ↦ (abs_real_inner_le_norm (b i) (Φ z)).trans (by
        rw [b.orthonormal.1 i, one_mul]; exact Φ.norm_coe_le_norm z))
  have hψ_neg : (neg i).toSignedMeasure.Integrable (fun z ↦ ⟪b i, Φ z⟫) :=
    vectorMeasure_integrable_of_bounded _
      (continuous_const.inner Φ.continuous).aestronglyMeasurable
      (fun z ↦ (abs_real_inner_le_norm (b i) (Φ z)).trans (by
        rw [b.orthonormal.1 i, one_mul]; exact Φ.norm_coe_le_norm z))
  have hsub_int : ∫ᵛ z, ⟪b i, Φ z⟫ ∂[ContinuousLinearMap.mul ℝ ℝ; sᵢ] =
      (∫ᵛ z, ⟪b i, Φ z⟫ ∂[ContinuousLinearMap.mul ℝ ℝ; (pos i).toSignedMeasure]) -
        ∫ᵛ z, ⟪b i, Φ z⟫ ∂[ContinuousLinearMap.mul ℝ ℝ; (neg i).toSignedMeasure] := by
    simpa only [sᵢ] using VectorMeasure.integral_sub_vectorMeasure hψ_pos hψ_neg
  have := hpos i
  have := hneg i
  rw [← hnat, hsub_int, VectorMeasure.integral_mul_toSignedMeasure,
    VectorMeasure.integral_mul_toSignedMeasure]
  simp_rw [real_inner_comm (b i) (Φ _)]

/-- Auxiliary inner-product expansion for any vector measure `q` on `E × E` via its coordinate
Jordan decompositions. -/
private lemma integral_inner_eq_sum_jordan (q : VectorMeasure (E × E) E) (Φ : (E × E) →ᵇ E) :
    ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] =
      ∑ i : Fin (Module.finrank ℝ E),
        ((∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
            ∂(vecCoordSignedMeasure q i).toJordanDecomposition.posPart) -
          (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
            ∂(vecCoordSignedMeasure q i).toJordanDecomposition.negPart)) := by
  have hq_rep : q = ∑ i : Fin (Module.finrank ℝ E),
      (((vecCoordSignedMeasure q i).toJordanDecomposition.posPart).toSignedMeasure -
        ((vecCoordSignedMeasure q i).toJordanDecomposition.negPart).toSignedMeasure).mapRangeL
        (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)) := by
    conv_lhs => rw [vecMeasure_eq_sum_mapRangeL q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← JordanDecomposition.toSignedMeasure,
      (vecCoordSignedMeasure q i).toSignedMeasure_toJordanDecomposition]
  conv_lhs => rw [hq_rep]
  exact integral_inner_sum_coord (stdOrthonormalBasis ℝ E)
    (fun i ↦ (vecCoordSignedMeasure q i).toJordanDecomposition.posPart)
    (fun i ↦ (vecCoordSignedMeasure q i).toJordanDecomposition.negPart)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) Φ

/-- Helper: `Tendsto` for finite sums over a `Finset`. -/
private lemma tendsto_finset_sum_seq {α ι : Type*} {F : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) F (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Subsequential Prokhorov compactness in `BimartingaleMeasurePair E`: if nonnegative `γₙ` and
total variations `|qₙ|` are tight and uniformly mass-bounded, a subsequence converges weakly to a
nonnegative-scalar pair `⟨(γ₀ : Measure (E × E)).toSignedMeasure, q₀⟩`. -/
theorem bimartingaleMeasurePair_subseq_limit
    {γs : ℕ → Measure (E × E)} {qs : ℕ → VectorMeasure (E × E) E} {Cγ Cq : ℝ≥0}
    (hγ_mass : ∀ n, γs n Set.univ ≤ (Cγ : ENNReal))
    (hγ_tight : IsTightMeasureSet (Set.range γs))
    (hq_mass : ∀ n, (qs n).variation Set.univ ≤ (Cq : ENNReal))
    (hq_tight : IsTightMeasureSet (Set.range fun n ↦ (qs n).variation)) :
    ∃ (γ₀ : FiniteMeasure (E × E)) (q₀ : VectorMeasure (E × E) E) (φ : ℕ → ℕ),
      StrictMono φ ∧ (γ₀ : Measure (E × E)) Set.univ ≤ (Cγ : ENNReal) ∧
        Tendsto (fun k ↦ (⟨@Measure.toSignedMeasure _ _ (γs (φ k))
          ⟨(hγ_mass (φ k)).trans_lt ENNReal.coe_lt_top⟩, qs (φ k)⟩ : BimartingaleMeasurePair E))
          atTop (𝓝 ⟨(γ₀ : Measure (E × E)).toSignedMeasure, q₀⟩) := by
  let d : ℕ := Module.finrank ℝ E
  let C : ℝ≥0 := max Cγ Cq
  let σ : Fin (1 + d + d) → ℕ → Measure (E × E) := fun idx n ↦
    if h0 : idx.1 = 0 then γs n
    else if h1 : idx.1 ≤ d then
      (vecCoordSignedMeasure (qs n) ⟨idx.1 - 1, by omega⟩).toJordanDecomposition.posPart
    else
      (vecCoordSignedMeasure (qs n) ⟨idx.1 - 1 - d, by omega⟩).toJordanDecomposition.negPart
  have hσ_mass : ∀ idx n, σ idx n Set.univ ≤ (C : ENNReal) := fun idx n ↦ by
    dsimp only [σ]
    split_ifs with h0 h1
    · exact (hγ_mass n).trans (ENNReal.coe_le_coe.mpr (le_max_left _ _))
    · exact ((vecCoord_jordan_parts_le_variation (qs n) _).1 Set.univ).trans
        ((hq_mass n).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _)))
    · exact ((vecCoord_jordan_parts_le_variation (qs n) _).2 Set.univ).trans
        ((hq_mass n).trans (ENNReal.coe_le_coe.mpr (le_max_right _ _)))
  have hσ_tight : ∀ idx, IsTightMeasureSet (Set.range (σ idx)) := fun idx ↦ by
    dsimp only [σ]
    split_ifs with h0 h1
    · exact hγ_tight
    · exact isTightMeasureSet_of_forall_le hq_tight fun n ↦
        (vecCoord_jordan_parts_le_variation (qs n) _).1
    · exact isTightMeasureSet_of_forall_le hq_tight fun n ↦
        (vecCoord_jordan_parts_le_variation (qs n) _).2
  obtain ⟨μ₀, φ, hfin, hφ_mono, hmass, htend⟩ :=
    subseq_limit_fin_family (1 + d + d) σ C hσ_mass hσ_tight
  let γ₀ : Measure (E × E) := μ₀ ⟨0, by omega⟩
  have hγ₀_fin : IsFiniteMeasure γ₀ := hfin ⟨0, by omega⟩
  let posLim : Fin d → Measure (E × E) := fun i ↦ μ₀ ⟨1 + i.1, by omega⟩
  let negLim : Fin d → Measure (E × E) := fun i ↦ μ₀ ⟨1 + d + i.1, by omega⟩
  have hpos_fin : ∀ i, IsFiniteMeasure (posLim i) := fun i ↦ hfin ⟨1 + i.1, by omega⟩
  have hneg_fin : ∀ i, IsFiniteMeasure (negLim i) := fun i ↦ hfin ⟨1 + d + i.1, by omega⟩
  let q₀ : VectorMeasure (E × E) E := ∑ i : Fin d,
    ((posLim i).toSignedMeasure - (negLim i).toSignedMeasure).mapRangeL
      (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i))
  have hγ₀_mass : γ₀ Set.univ ≤ (Cγ : ENNReal) := by
    have hconst : Tendsto (fun k ↦ ∫ _ : E × E, (1 : ℝ) ∂γs (φ k)) atTop
        (𝓝 (∫ _ : E × E, (1 : ℝ) ∂γ₀)) := by
      have h0 := htend ⟨0, by omega⟩ (BoundedContinuousFunction.const (E × E) (1 : ℝ))
      simpa only [σ, ↓reduceDIte, BoundedContinuousFunction.const_apply] using h0
    have hfin_γ : ∀ k, IsFiniteMeasure (γs (φ k)) := fun k ↦
      ⟨(hγ_mass (φ k)).trans_lt ENNReal.coe_lt_top⟩
    have hconst_real : Tendsto (fun k ↦ (γs (φ k) Set.univ).toReal) atTop
        (𝓝 (γ₀ Set.univ).toReal) := by
      simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def] using hconst
    have hlim_real : (γ₀ Set.univ).toReal ≤ Cγ := by
      refine le_of_tendsto hconst_real (Eventually.of_forall fun k ↦ ?_)
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hγ_mass (φ k))
    calc γ₀ Set.univ = ENNReal.ofReal (γ₀ Set.univ).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top γ₀ Set.univ)).symm
      _ ≤ ENNReal.ofReal Cγ := ENNReal.ofReal_le_ofReal hlim_real
      _ = (Cγ : ENNReal) := ENNReal.ofReal_coe_nnreal
  let γ₀_fm : FiniteMeasure (E × E) := ⟨γ₀, hγ₀_fin⟩
  refine ⟨γ₀_fm, q₀, φ, hφ_mono, hγ₀_mass, ?_⟩
  rw [tendsto_bimartingaleMeasurePair_iff]
  refine ⟨fun ψ ↦ ?_, fun Φ ↦ ?_⟩
  · have h_int := htend ⟨0, by omega⟩ ψ
    have heq_γ : ∀ k, ∫ z, ψ z ∂σ ⟨0, by omega⟩ (φ k) =
        ∫ᵛ z, ψ z ∂[ContinuousLinearMap.mul ℝ ℝ;
          @Measure.toSignedMeasure _ _ (γs (φ k))
            ⟨(hγ_mass (φ k)).trans_lt ENNReal.coe_lt_top⟩] := fun k ↦ by
      have : IsFiniteMeasure (γs (φ k)) := ⟨(hγ_mass (φ k)).trans_lt ENNReal.coe_lt_top⟩
      simp only [σ, ↓reduceDIte, VectorMeasure.integral_mul_toSignedMeasure]
    have heq_γ₀ : ∫ z, ψ z ∂μ₀ ⟨0, by omega⟩ =
        ∫ᵛ z, ψ z ∂[ContinuousLinearMap.mul ℝ ℝ; (γ₀_fm : Measure (E × E)).toSignedMeasure] :=
      (VectorMeasure.integral_mul_toSignedMeasure (ν := (γ₀_fm : Measure (E × E))) ψ).symm
    dsimp only
    rw [← heq_γ₀]
    exact h_int.congr fun k ↦ heq_γ k
  · simp_rw [integral_inner_eq_sum_jordan (qs _)]
    have hq0_eq : ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q₀] =
        ∑ i : Fin d, ((∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫ ∂posLim i) -
          (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫ ∂negLim i)) :=
      integral_inner_sum_coord (stdOrthonormalBasis ℝ E) posLim negLim hpos_fin hneg_fin Φ
    rw [hq0_eq]
    refine tendsto_finset_sum_seq Finset.univ fun i _ ↦ ?_
    let ψ : (E × E) →ᵇ ℝ :=
      { toFun := fun z ↦ ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
        continuous_toFun := Φ.continuous.inner continuous_const
        map_bounded' := ⟨2 * ‖Φ‖, fun z₁ z₂ ↦ by
          rw [Real.dist_eq, ← inner_sub_left]
          exact (abs_real_inner_le_norm _ _).trans (by
            rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one]
            exact (norm_sub_le _ _).trans
              (by linarith [Φ.norm_coe_le_norm z₁, Φ.norm_coe_le_norm z₂]))⟩ }
    have hpos_t := htend ⟨1 + i.1, by omega⟩ ψ
    have hneg_t := htend ⟨1 + d + i.1, by omega⟩ ψ
    have hpos_eq : ∀ k, σ ⟨1 + i.1, by omega⟩ (φ k) =
        (vecCoordSignedMeasure (qs (φ k)) i).toJordanDecomposition.posPart := fun k ↦ by
      simp [σ, show 1 + i.1 ≤ d by omega]
    have hneg_eq : ∀ k, σ ⟨1 + d + i.1, by omega⟩ (φ k) =
        (vecCoordSignedMeasure (qs (φ k)) i).toJordanDecomposition.negPart := fun k ↦ by
      dsimp only [σ]
      split_ifs with h0 h1
      · exact False.elim (by omega)
      · exact False.elim (by omega)
      · have hidx : (⟨1 + d + i.1 - 1 - d, by omega⟩ : Fin d) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
    simpa only [ψ, BoundedContinuousFunction.coe_mk, hpos_eq, hneg_eq] using hpos_t.sub hneg_t

/-- Reconstruction map from finite nonnegative scalar and coordinate Jordan measures to
`BimartingaleMeasurePair E`. -/
private noncomputable def reconstructPair
    (x : FiniteMeasure (E × E) ×
      (Fin (Module.finrank ℝ E) → FiniteMeasure (E × E) × FiniteMeasure (E × E))) :
    BimartingaleMeasurePair E :=
  ⟨(x.1 : Measure (E × E)).toSignedMeasure,
    ∑ i : Fin (Module.finrank ℝ E),
      ((x.2 i).1.toMeasure.toSignedMeasure - (x.2 i).2.toMeasure.toSignedMeasure).mapRangeL
        (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i))⟩

/-- Weak-* continuity of `reconstructPair`. -/
private lemma continuous_reconstructPair : Continuous (reconstructPair (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  change Tendsto (fun x ↦ reconstructPair x) (𝓝 x₀) (𝓝 (reconstructPair x₀))
  rw [tendsto_bimartingaleMeasurePair_iff]
  refine ⟨fun φ ↦ ?_, fun Φ ↦ ?_⟩
  · have h_int : Tendsto (fun x : FiniteMeasure (E × E) ×
        (Fin (Module.finrank ℝ E) → FiniteMeasure (E × E) × FiniteMeasure (E × E)) ↦
        ∫ z, φ z ∂(x.1 : Measure (E × E))) (𝓝 x₀) (𝓝 (∫ z, φ z ∂(x₀.1 : Measure (E × E)))) :=
      ((FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id φ).comp
        continuous_fst).tendsto x₀
    simpa only [reconstructPair, VectorMeasure.integral_mul_toSignedMeasure] using h_int
  · simp_rw [reconstructPair, integral_inner_sum_coord (stdOrthonormalBasis ℝ E)
      (fun i ↦ (x₀.2 i).1.toMeasure) (fun i ↦ (x₀.2 i).2.toMeasure)
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) Φ]
    have hstep : ∀ (x : FiniteMeasure (E × E) ×
        (Fin (Module.finrank ℝ E) → FiniteMeasure (E × E) × FiniteMeasure (E × E))),
        ∫ᵛ z, Φ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ);
          ∑ i : Fin (Module.finrank ℝ E),
            ((x.2 i).1.toMeasure.toSignedMeasure - (x.2 i).2.toMeasure.toSignedMeasure).mapRangeL
              (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i))] =
          ∑ i : Fin (Module.finrank ℝ E),
            ((∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫ ∂(x.2 i).1.toMeasure) -
              (∫ z, ⟪Φ z, stdOrthonormalBasis ℝ E i⟫ ∂(x.2 i).2.toMeasure)) := fun x ↦
      integral_inner_sum_coord (stdOrthonormalBasis ℝ E)
        (fun i ↦ (x.2 i).1.toMeasure) (fun i ↦ (x.2 i).2.toMeasure)
        (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) Φ
    simp_rw [hstep]
    refine tendsto_finset_sum_seq Finset.univ fun i _ ↦ ?_
    let ψ : (E × E) →ᵇ ℝ :=
      { toFun := fun z ↦ ⟪Φ z, stdOrthonormalBasis ℝ E i⟫
        continuous_toFun := Φ.continuous.inner continuous_const
        map_bounded' := ⟨2 * ‖Φ‖, fun z₁ z₂ ↦ by
          rw [Real.dist_eq, ← inner_sub_left]
          exact (abs_real_inner_le_norm _ _).trans (by
            rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one]
            exact (norm_sub_le _ _).trans
              (by linarith [Φ.norm_coe_le_norm z₁, Φ.norm_coe_le_norm z₂]))⟩ }
    have hcont_int :
        Continuous fun μ : FiniteMeasure (E × E) ↦ ∫ z, ψ z ∂(μ : Measure (E × E)) :=
      FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id ψ
    have ht1 : Tendsto (fun x : FiniteMeasure (E × E) ×
        (Fin (Module.finrank ℝ E) → FiniteMeasure (E × E) × FiniteMeasure (E × E)) ↦
        ∫ z, ψ z ∂(x.2 i).1.toMeasure) (𝓝 x₀) (𝓝 (∫ z, ψ z ∂(x₀.2 i).1.toMeasure)) :=
      (hcont_int.comp (continuous_fst.comp ((continuous_apply i).comp continuous_snd))).tendsto x₀
    have ht2 : Tendsto (fun x : FiniteMeasure (E × E) ×
        (Fin (Module.finrank ℝ E) → FiniteMeasure (E × E) × FiniteMeasure (E × E)) ↦
        ∫ z, ψ z ∂(x.2 i).2.toMeasure) (𝓝 x₀) (𝓝 (∫ z, ψ z ∂(x₀.2 i).2.toMeasure)) :=
      (hcont_int.comp (continuous_snd.comp ((continuous_apply i).comp continuous_snd))).tendsto x₀
    simpa only [ψ, BoundedContinuousFunction.coe_mk] using ht1.sub ht2

/-- Topological relative compactness in `BimartingaleMeasurePair E`: a set `S` whose nonnegative
scalar parts `γ` and total variations `|q|` are uniformly mass-bounded and tight has compact
closure. -/
theorem isCompact_closure_bimartingaleMeasurePair_of_tight
    {S : Set (BimartingaleMeasurePair E)}
    {γOf : BimartingaleMeasurePair E → FiniteMeasure (E × E)}
    (hγ_spec : ∀ p ∈ S, p.gamma = (γOf p : Measure (E × E)).toSignedMeasure)
    {Cγ Cq : ℝ≥0}
    (hγ_mass : ∀ p ∈ S, (γOf p : Measure (E × E)) Set.univ ≤ (Cγ : ENNReal))
    (hγ_tight : IsTightMeasureSet ((fun p ↦ (γOf p : Measure (E × E))) '' S))
    (hq_mass : ∀ p ∈ S, p.q.variation Set.univ ≤ (Cq : ENNReal))
    (hq_tight : IsTightMeasureSet ((fun p : BimartingaleMeasurePair E ↦ p.q.variation) '' S)) :
    IsCompact (closure S) := by
  let Sγ : Set (FiniteMeasure (E × E)) := { μ | ∃ p ∈ S, μ = γOf p }
  have hSγ_mass : ∀ μ ∈ Sγ, μ.mass ≤ Cγ := by
    rintro μ ⟨p, hp, rfl⟩
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    exact hγ_mass p hp
  have hSγ_tight : IsTightMeasureSet {(μ : Measure (E × E)) | μ ∈ Sγ} :=
    hγ_tight.subset (by rintro _ ⟨μ, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩)
  have hKγ : IsCompact (closure Sγ) :=
    TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le hSγ_tight hSγ_mass
  let Sp : Fin (Module.finrank ℝ E) → Set (FiniteMeasure (E × E)) := fun i ↦
    { μ | ∃ p ∈ S,
      (μ : Measure (E × E)) = (vecCoordSignedMeasure p.q i).toJordanDecomposition.posPart }
  let Sn : Fin (Module.finrank ℝ E) → Set (FiniteMeasure (E × E)) := fun i ↦
    { μ | ∃ p ∈ S,
      (μ : Measure (E × E)) = (vecCoordSignedMeasure p.q i).toJordanDecomposition.negPart }
  have hKp : ∀ i, IsCompact (closure (Sp i)) := fun i ↦ by
    refine TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le (C := Cq) ?_ ?_
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hq_tight ⊢
      intro ε hε
      obtain ⟨K, hK, hbound⟩ := hq_tight ε hε
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨μ, ⟨p, hp, hμ⟩, rfl⟩
      exact hμ ▸ ((vecCoord_jordan_parts_le_variation p.q i).1 Kᶜ).trans
        (hbound _ ⟨p, hp, rfl⟩)
    · rintro μ ⟨p, hp, hμ⟩
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, hμ]
      exact ((vecCoord_jordan_parts_le_variation p.q i).1 Set.univ).trans (hq_mass p hp)
  have hKn : ∀ i, IsCompact (closure (Sn i)) := fun i ↦ by
    refine TauCeti.isCompact_closure_of_isTightMeasureSet_of_mass_le (C := Cq) ?_ ?_
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hq_tight ⊢
      intro ε hε
      obtain ⟨K, hK, hbound⟩ := hq_tight ε hε
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨μ, ⟨p, hp, hμ⟩, rfl⟩
      exact hμ ▸ ((vecCoord_jordan_parts_le_variation p.q i).2 Kᶜ).trans
        (hbound _ ⟨p, hp, rfl⟩)
    · rintro μ ⟨p, hp, hμ⟩
      rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, hμ]
      exact ((vecCoord_jordan_parts_le_variation p.q i).2 Set.univ).trans (hq_mass p hp)
  let Kprod : Set (FiniteMeasure (E × E) ×
      (Fin (Module.finrank ℝ E) → FiniteMeasure (E × E) × FiniteMeasure (E × E))) :=
    closure Sγ ×ˢ Set.pi Set.univ fun i ↦ closure (Sp i) ×ˢ closure (Sn i)
  have hKprod : IsCompact Kprod :=
    hKγ.prod (isCompact_univ_pi fun i ↦ (hKp i).prod (hKn i))
  have hKimg : IsCompact (reconstructPair '' Kprod) :=
    hKprod.image continuous_reconstructPair
  have hSK : S ⊆ reconstructPair '' Kprod := by
    intro p hp
    let pf : Fin (Module.finrank ℝ E) → FiniteMeasure (E × E) × FiniteMeasure (E × E) :=
      fun i ↦
        (⟨(vecCoordSignedMeasure p.q i).toJordanDecomposition.posPart, inferInstance⟩,
         ⟨(vecCoordSignedMeasure p.q i).toJordanDecomposition.negPart, inferInstance⟩)
    refine ⟨(γOf p, pf), ⟨subset_closure ⟨p, hp, rfl⟩, fun i _ ↦
      ⟨subset_closure ⟨p, hp, rfl⟩, subset_closure ⟨p, hp, rfl⟩⟩⟩, ?_⟩
    apply BimartingaleMeasurePair.ext
    · exact (hγ_spec p hp).symm
    · simp only [reconstructPair, pf]
      conv_rhs => rw [vecMeasure_eq_sum_mapRangeL p.q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (VectorMeasure.mapRangeL
        (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)))
        ((vecCoordSignedMeasure p.q i).toJordanDecomposition.posPart.toSignedMeasure -
          (vecCoordSignedMeasure p.q i).toJordanDecomposition.negPart.toSignedMeasure) =
        (VectorMeasure.mapRangeL
          (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)))
          (vecCoordSignedMeasure p.q i)
      rw [← JordanDecomposition.toSignedMeasure,
        (vecCoordSignedMeasure p.q i).toSignedMeasure_toJordanDecomposition]
  exact hKimg.of_isClosed_subset isClosed_closure (closure_minimal hSK hKimg.isClosed)

/-- Equality of two finite-dimensional vector measures on `E` determined by all bounded continuous
inner-product integrals `Φ : E →ᵇ E`. -/
lemma vectorMeasure_eq_of_forall_bcf_integral_eq {q₁ q₂ : VectorMeasure E E}
    (h : ∀ Φ : E →ᵇ E,
      ∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q₁] =
        ∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q₂]) :
    q₁ = q₂ := by
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      vecCoordSignedMeasure q₁ i = vecCoordSignedMeasure q₂ i := fun i ↦ by
    let s₁ := vecCoordSignedMeasure q₁ i
    let s₂ := vecCoordSignedMeasure q₂ i
    let μ₁ : FiniteMeasure E :=
      ⟨s₁.toJordanDecomposition.posPart + s₂.toJordanDecomposition.negPart, inferInstance⟩
    let μ₂ : FiniteMeasure E :=
      ⟨s₂.toJordanDecomposition.posPart + s₁.toJordanDecomposition.negPart, inferInstance⟩
    have hμ : μ₁ = μ₂ := FiniteMeasure.ext_of_forall_integral_eq fun φ ↦ by
      let eᵢ : E := stdOrthonormalBasis ℝ E i
      let Φ : E →ᵇ E :=
        { toFun := fun x ↦ φ x • eᵢ
          continuous_toFun := φ.continuous.smul continuous_const
          map_bounded' := ⟨2 * ‖φ‖, fun x₁ x₂ ↦ by
            rw [dist_eq_norm, ← sub_smul, norm_smul,
              (stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one, Real.norm_eq_abs]
            have h1 : |φ x₁| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x₁
            have h2 : |φ x₂| ≤ ‖φ‖ := by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x₂
            exact (abs_sub _ _).trans (by linarith)⟩ }
      have hnat (q : VectorMeasure E E) :
          ∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] =
            ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; vecCoordSignedMeasure q i] := by
        have hφ_int : q.Integrable φ := vectorMeasure_integrable_of_bounded q
          φ.continuous.aestronglyMeasurable (fun x ↦ φ.norm_coe_le_norm x)
        have hnat' := VectorMeasure.map_integral_comp_eq_integral_mapRangeL q hφ_int
          (ContinuousLinearMap.toSpanSingleton ℝ eᵢ) (innerSL ℝ eᵢ) (ContinuousLinearMap.id ℝ ℝ)
          (B := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) (B' := ContinuousLinearMap.mul ℝ ℝ)
          (fun x y ↦ show ⟪x • eᵢ, y⟫ = x * ⟪eᵢ, y⟫ from real_inner_smul_left eᵢ y x)
        simpa only [ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
          vecCoordSignedMeasure_def, BoundedContinuousFunction.coe_mk, Φ, eᵢ] using hnat'
      have hsc := (hnat q₁).symm.trans ((h Φ).trans (hnat q₂))
      have hφ_s1 : s₁.Integrable φ := vectorMeasure_integrable_of_bounded s₁
        φ.continuous.aestronglyMeasurable (fun x ↦ φ.norm_coe_le_norm x)
      have hφ_s2 : s₂.Integrable φ := vectorMeasure_integrable_of_bounded s₂
        φ.continuous.aestronglyMeasurable (fun x ↦ φ.norm_coe_le_norm x)
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart s₁ hφ_s1,
        VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart s₂ hφ_s2] at hsc
      change ∫ x, φ x ∂(s₁.toJordanDecomposition.posPart + s₂.toJordanDecomposition.negPart) =
        ∫ x, φ x ∂(s₂.toJordanDecomposition.posPart + s₁.toJordanDecomposition.negPart)
      rw [integral_add_measure (φ.integrable _) (φ.integrable _),
        integral_add_measure (φ.integrable _) (φ.integrable _)]
      linarith
    have hm := congrArg (fun m : FiniteMeasure E ↦ m.toMeasure.toSignedMeasure) hμ
    change (s₁.toJordanDecomposition.posPart + s₂.toJordanDecomposition.negPart).toSignedMeasure =
      (s₂.toJordanDecomposition.posPart + s₁.toJordanDecomposition.negPart).toSignedMeasure at hm
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add] at hm
    change s₁ = s₂
    rw [← s₁.toSignedMeasure_toJordanDecomposition, ← s₂.toSignedMeasure_toJordanDecomposition,
      JordanDecomposition.toSignedMeasure, JordanDecomposition.toSignedMeasure]
    calc s₁.toJordanDecomposition.posPart.toSignedMeasure -
          s₁.toJordanDecomposition.negPart.toSignedMeasure
        = (s₁.toJordanDecomposition.posPart.toSignedMeasure +
            s₂.toJordanDecomposition.negPart.toSignedMeasure) -
          (s₁.toJordanDecomposition.negPart.toSignedMeasure +
            s₂.toJordanDecomposition.negPart.toSignedMeasure) := by abel
      _ = (s₂.toJordanDecomposition.posPart.toSignedMeasure +
            s₁.toJordanDecomposition.negPart.toSignedMeasure) -
          (s₁.toJordanDecomposition.negPart.toSignedMeasure +
            s₂.toJordanDecomposition.negPart.toSignedMeasure) := by rw [hm]
      _ = s₂.toJordanDecomposition.posPart.toSignedMeasure -
          s₂.toJordanDecomposition.negPart.toSignedMeasure := by abel
  rw [vecMeasure_eq_sum_mapRangeL q₁, vecMeasure_eq_sum_mapRangeL q₂]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]

/-- A signed measure on `E × E` whose integrals against all nonnegative bounded continuous
functions are nonnegative is itself nonnegative (`negPart = 0`, hence
`s = posPart.toSignedMeasure`). -/
lemma signedMeasure_eq_posPart_of_nonneg_bcf_integral (s : SignedMeasure (E × E))
    (hnn : ∀ φ : (E × E) →ᵇ ℝ, (∀ z, 0 ≤ φ z) →
      0 ≤ ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; s]) :
    s.toJordanDecomposition.negPart = 0 ∧
      s = s.toJordanDecomposition.posPart.toSignedMeasure := by
  let p := s.toJordanDecomposition.posPart
  let n := s.toJordanDecomposition.negPart
  have hneg0 : n = 0 := by
    by_contra hne
    have hn_pos : 0 < n Set.univ := pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hne)
    obtain ⟨B, hB, hpB, hnBc⟩ := s.toJordanDecomposition.mutuallySingular
    have hnB : n B = n Set.univ := by
      have hsplit := measure_add_measure_compl hB (μ := n)
      rw [hnBc, add_zero] at hsplit
      exact hsplit
    have hnB_pos : 0 < n B := hnB ▸ hn_pos
    let ε : ℝ≥0∞ := (n B) / 4
    have hε0 : ε ≠ 0 := by
      simp only [ε, ne_eq, ENNReal.div_eq_zero_iff, hnB_pos.ne', ENNReal.ofNat_ne_top, or_self,
        not_false_eq_true]
    obtain ⟨K, hKB, hK_comp, hK_cl, hnK⟩ :=
      hB.exists_isCompact_isClosed_lt_add (measure_ne_top n B) hε0
    have hpK : p K = 0 := measure_mono_null hKB hpB
    obtain ⟨V, hKV, hV_open, hpV⟩ :=
      Set.exists_isOpen_lt_add (μ := p) K (measure_ne_top p K) hε0
    rw [hpK, zero_add] at hpV
    obtain ⟨f, hfVc, hfK, hf01⟩ := exists_continuous_zero_one_of_isClosed
      hV_open.isClosed_compl hK_cl (Set.disjoint_compl_left_iff_subset.mpr hKV)
    let φ : (E × E) →ᵇ ℝ :=
      { toFun := f
        continuous_toFun := f.continuous
        map_bounded' := ⟨1, fun z₁ z₂ ↦ by
          rw [Real.dist_eq, abs_sub_le_iff]
          have h1 := hf01 z₁
          have h2 := hf01 z₂
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]⟩ }
    have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ (hf01 z).1
    have h_pos_int : ∫ z, φ z ∂p ≤ p.real V := by
      have hind : ∫ z, φ z ∂p ≤ ∫ z, V.indicator (fun _ ↦ (1 : ℝ)) z ∂p := by
        refine integral_mono (φ.integrable p)
          (IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_ne_top p V))
            hV_open.measurableSet) fun z ↦ ?_
        by_cases hz : z ∈ V
        · simp only [Set.indicator_of_mem hz]
          exact (hf01 z).2
        · have hzVc : z ∈ Vᶜ := hz
          simp only [Set.indicator_of_notMem hz]
          exact (hfVc hzVc).le
      have hid : ∫ z, V.indicator (fun _ ↦ (1 : ℝ)) z ∂p = p.real V := by
        rw [integral_indicator hV_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      exact hind.trans_eq hid
    have h_neg_int : n.real K ≤ ∫ z, φ z ∂n := by
      have hind : ∫ z, K.indicator (fun _ ↦ (1 : ℝ)) z ∂n ≤ ∫ z, φ z ∂n := by
        refine integral_mono
          (IntegrableOn.integrable_indicator (integrableOn_const (hs := measure_ne_top n K))
            hK_cl.measurableSet) (φ.integrable n) fun z ↦ ?_
        by_cases hz : z ∈ K
        · simp only [Set.indicator_of_mem hz]
          exact (hfK hz).ge
        · simp only [Set.indicator_of_notMem hz]
          exact (hf01 z).1
      have hid : ∫ z, K.indicator (fun _ ↦ (1 : ℝ)) z ∂n = n.real K := by
        rw [integral_indicator hK_cl.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
      exact hid.symm.trans_le hind
    have h_real_gap : p.real V < n.real K := by
      have hp_lt : p.real V < ε.toReal := by
        simpa [measureReal_def] using ENNReal.toReal_strict_mono (by finiteness : ε ≠ ⊤) hpV
      have hn_gt : (3 : ℝ) * ε.toReal < n.real K := by
        have hsum : (3 : ℝ≥0∞) * ε + ε = n B := by
          dsimp only [ε]
          rw [show (3 : ℝ≥0∞) * (n B / 4) + n B / 4 = n B / 4 * 4 by ring]
          exact ENNReal.div_mul_cancel (by norm_num) (by simp)
        have hlt3 : (3 : ℝ≥0∞) * ε < n K := by
          by_contra hle
          have hle' := not_lt.mp hle
          have hle'' := add_le_add hle' (le_refl ε)
          rw [hsum] at hle''
          exact absurd hnK (not_lt.mpr hle'')
        have he3_top : (3 : ℝ≥0∞) * ε ≠ ⊤ := by finiteness
        simpa [measureReal_def, ENNReal.toReal_mul] using
          ENNReal.toReal_strict_mono (measure_ne_top n K) hlt3
      have hε_nn : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
      linarith
    have hφ_int_s : s.Integrable φ := vectorMeasure_integrable_of_bounded s
      φ.continuous.aestronglyMeasurable (fun z ↦ φ.norm_coe_le_norm z)
    have h_s_neg : ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; s] < 0 := by
      rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart s hφ_int_s]
      change (∫ z, φ z ∂p) - (∫ z, φ z ∂n) < 0
      linarith
    exact absurd (hnn φ hφ_nn) (not_le_of_gt h_s_neg)
  refine ⟨hneg0, ?_⟩
  ext t ht
  calc s t = s.toJordanDecomposition.toSignedMeasure t := by
        rw [s.toSignedMeasure_toJordanDecomposition]
    _ = s.toJordanDecomposition.posPart.toSignedMeasure t -
          s.toJordanDecomposition.negPart.toSignedMeasure t := rfl
    _ = s.toJordanDecomposition.posPart.toSignedMeasure t := by
        rw [Measure.toSignedMeasure_apply_measurable ht,
          Measure.toSignedMeasure_apply_measurable ht,
          show s.toJordanDecomposition.negPart = 0 from hneg0]
        simp

/-- Weak stability of `Γ(μₙ, νₙ) × Q(μₙ, νₙ)`: if `(pₙ)` in `BimartingaleMeasurePair E` converges
weakly along a nontrivial filter `F` to `⟨γ₀.toSignedMeasure, q₀⟩`, with eventually finite
nonnegative `(γₙ, qₙ) ∈ Γ(μₙ, νₙ) × Q(μₙ, νₙ)`, `(μₙ), (νₙ)` having finite first moments,
`μₙ ⇀ μ`, `νₙ ⇀ ν`, and bounded continuous linear-test convergence, then `γ₀ ∈ Γ(μ, ν)` and
`q₀ ∈ Q(μ, ν)`. -/
theorem isCoupling_and_mem_couplingSpaceQ_of_tendsto {ι : Type*} {F : Filter ι} [F.NeBot]
    {p : ι → BimartingaleMeasurePair E} {μs νs : ι → Measure E}
    {γ₀ : Measure (E × E)} {q₀ : VectorMeasure (E × E) E} {μ ν : Measure E}
    [IsFiniteMeasure γ₀]
    (hp_mem : ∀ᶠ n in F, ∃ γn : FiniteMeasure (E × E),
      (p n).gamma = (γn : Measure (E × E)).toSignedMeasure ∧
        TauCeti.IsCoupling (γn : Measure (E × E)) (μs n) (νs n) ∧
        (p n).q ∈ couplingSpaceQ (μs n) (νs n))
    (hμs : ∀ᶠ n in F, HasFiniteFirstMoment (μs n))
    (hνs : ∀ᶠ n in F, HasFiniteFirstMoment (νs n))
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμ_weak : ∀ φ : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ x, φ x ∂μs n) F (𝓝 (∫ x, φ x ∂μ)))
    (hν_weak : ∀ φ : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ y, φ y ∂νs n) F (𝓝 (∫ y, φ y ∂ν)))
    (hμ_lin : ∀ Φ : E →ᵇ E, Tendsto (fun n ↦ ∫ x, ⟪Φ x, x⟫ ∂μs n) F (𝓝 (∫ x, ⟪Φ x, x⟫ ∂μ)))
    (hν_lin : ∀ Φ : E →ᵇ E, Tendsto (fun n ↦ ∫ y, ⟪Φ y, y⟫ ∂νs n) F (𝓝 (∫ y, ⟪Φ y, y⟫ ∂ν)))
    (htend : Tendsto p F (𝓝 ⟨γ₀.toSignedMeasure, q₀⟩)) :
    TauCeti.IsCoupling γ₀ μ ν ∧ q₀ ∈ couplingSpaceQ μ ν := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  rw [tendsto_bimartingaleMeasurePair_iff] at htend
  have hfst : γ₀.fst = μ := by
    have heq : (⟨γ₀.fst, inferInstance⟩ : FiniteMeasure E) = ⟨μ, inferInstance⟩ :=
      FiniteMeasure.ext_of_forall_integral_eq fun φ ↦ by
        let ψ : (E × E) →ᵇ ℝ := φ.compContinuous ContinuousMap.fst
        have h1 : Tendsto (fun n ↦ ∫ x, φ x ∂μs n) F (𝓝 (∫ z, ψ z ∂γ₀)) := by
          have ht1 := htend.1 ψ
          dsimp only at ht1
          rw [VectorMeasure.integral_mul_toSignedMeasure] at ht1
          refine ht1.congr' ?_
          filter_upwards [hp_mem] with n ⟨γn, hγ_n, hc_n, _⟩
          simp only [ψ, hγ_n, VectorMeasure.integral_mul_toSignedMeasure,
            BoundedContinuousFunction.compContinuous_apply, ContinuousMap.fst_apply]
          rw [← hc_n.fst_eq, Measure.fst,
            integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable]
        have hγ0_eq : ∫ x, φ x ∂γ₀.fst = ∫ z, φ z.1 ∂γ₀ := by
          rw [Measure.fst,
            integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable]
        change ∫ x, φ x ∂γ₀.fst = ∫ x, φ x ∂μ
        rw [hγ0_eq]
        simpa only [ψ, BoundedContinuousFunction.compContinuous_apply,
          ContinuousMap.fst_apply] using tendsto_nhds_unique h1 (hμ_weak φ)
    exact congrArg FiniteMeasure.toMeasure heq
  have hsnd : γ₀.snd = ν := by
    have heq : (⟨γ₀.snd, inferInstance⟩ : FiniteMeasure E) = ⟨ν, inferInstance⟩ :=
      FiniteMeasure.ext_of_forall_integral_eq fun φ ↦ by
        let ψ : (E × E) →ᵇ ℝ := φ.compContinuous ContinuousMap.snd
        have h2 : Tendsto (fun n ↦ ∫ y, φ y ∂νs n) F (𝓝 (∫ z, ψ z ∂γ₀)) := by
          have ht2 := htend.1 ψ
          dsimp only at ht2
          rw [VectorMeasure.integral_mul_toSignedMeasure] at ht2
          refine ht2.congr' ?_
          filter_upwards [hp_mem] with n ⟨γn, hγ_n, hc_n, _⟩
          simp only [ψ, hγ_n, VectorMeasure.integral_mul_toSignedMeasure,
            BoundedContinuousFunction.compContinuous_apply, ContinuousMap.snd_apply]
          rw [← hc_n.snd_eq, Measure.snd,
            integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable]
        have hγ0_eq : ∫ y, φ y ∂γ₀.snd = ∫ z, φ z.2 ∂γ₀ := by
          rw [Measure.snd,
            integral_map measurable_snd.aemeasurable φ.continuous.aestronglyMeasurable]
        change ∫ y, φ y ∂γ₀.snd = ∫ y, φ y ∂ν
        rw [hγ0_eq]
        simpa only [ψ, BoundedContinuousFunction.compContinuous_apply,
          ContinuousMap.snd_apply] using tendsto_nhds_unique h2 (hν_weak φ)
    exact congrArg FiniteMeasure.toMeasure heq
  refine ⟨⟨hfst, hsnd⟩, mem_couplingSpaceQ_iff.mpr ⟨?_, ?_⟩⟩
  · refine vectorMeasure_eq_of_forall_bcf_integral_eq fun Φ ↦ ?_
    let Ψ : (E × E) →ᵇ E := Φ.compContinuous ContinuousMap.fst
    have hq_nat (q : VectorMeasure (E × E) E) :
        ∫ᵛ z, Ψ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] =
          ∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q.map Prod.fst] := by
      have hΦ_int : q.Integrable (fun z : E × E ↦ Φ z.1) :=
        vectorMeasure_integrable_of_bounded q
          (Φ.continuous.comp continuous_fst).aestronglyMeasurable
          (fun z ↦ Φ.norm_coe_le_norm z.1)
      exact (VectorMeasure.integral_map measurable_fst
        (by
          have := isFiniteMeasure_variation_of_finiteDimensional q
          exact Φ.continuous.aestronglyMeasurable) hΦ_int).symm
    have ht_q : Tendsto (fun n ↦ ∫ x, ⟪Φ x, x⟫ ∂μs n) F
        (𝓝 (∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q₀.map Prod.fst])) := by
      have ht2 := htend.2 Ψ
      dsimp only at ht2
      rw [← hq_nat q₀]
      refine ht2.congr' ?_
      filter_upwards [hp_mem, hμs] with n ⟨_, _, _, hqn⟩ hμn
      rw [hq_nat (p n).q, (mem_couplingSpaceQ_iff.mp hqn).1,
        integral_inner_withDensityᵥ hμn.integrable_id
          (vectorMeasure_integrable_of_bounded _ Φ.continuous.aestronglyMeasurable
            (fun x ↦ Φ.norm_coe_le_norm x))]
      rfl
    have hμ_eq : ∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); μ.withDensityᵥ id] =
        ∫ x, ⟪Φ x, x⟫ ∂μ := by
      rw [integral_inner_withDensityᵥ hμ.integrable_id
        (vectorMeasure_integrable_of_bounded _ Φ.continuous.aestronglyMeasurable
          (fun x ↦ Φ.norm_coe_le_norm x))]
      rfl
    rw [hμ_eq]
    exact tendsto_nhds_unique ht_q (hμ_lin Φ)
  · refine vectorMeasure_eq_of_forall_bcf_integral_eq fun Φ ↦ ?_
    let Ψ : (E × E) →ᵇ E := Φ.compContinuous ContinuousMap.snd
    have hq_nat (q : VectorMeasure (E × E) E) :
        ∫ᵛ z, Ψ z ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q] =
          ∫ᵛ y, Φ y ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q.map Prod.snd] := by
      have hΦ_int : q.Integrable (fun z : E × E ↦ Φ z.2) :=
        vectorMeasure_integrable_of_bounded q
          (Φ.continuous.comp continuous_snd).aestronglyMeasurable
          (fun z ↦ Φ.norm_coe_le_norm z.2)
      exact (VectorMeasure.integral_map measurable_snd
        (by
          have := isFiniteMeasure_variation_of_finiteDimensional q
          exact Φ.continuous.aestronglyMeasurable) hΦ_int).symm
    have ht_q : Tendsto (fun n ↦ ∫ y, ⟪Φ y, y⟫ ∂νs n) F
        (𝓝 (∫ᵛ y, Φ y ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q₀.map Prod.snd])) := by
      have ht2 := htend.2 Ψ
      dsimp only at ht2
      rw [← hq_nat q₀]
      refine ht2.congr' ?_
      filter_upwards [hp_mem, hνs] with n ⟨_, _, _, hqn⟩ hνn
      rw [hq_nat (p n).q, (mem_couplingSpaceQ_iff.mp hqn).2,
        integral_inner_withDensityᵥ hνn.integrable_id
          (vectorMeasure_integrable_of_bounded _ Φ.continuous.aestronglyMeasurable
            (fun y ↦ Φ.norm_coe_le_norm y))]
      rfl
    have hν_eq : ∫ᵛ y, Φ y ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); ν.withDensityᵥ id] =
        ∫ y, ⟪Φ y, y⟫ ∂ν := by
      rw [integral_inner_withDensityᵥ hν.integrable_id
        (vectorMeasure_integrable_of_bounded _ Φ.continuous.aestronglyMeasurable
          (fun y ↦ Φ.norm_coe_le_norm y))]
      rfl
    rw [hν_eq]
    exact tendsto_nhds_unique ht_q (hν_lin Φ)

/-- For fixed marginals `μ, ν` with finite first moments, the embedded constraint set
`{(γ.toSignedMeasure, q) | γ ∈ Γ(μ, ν), q ∈ Q(μ, ν)}` is closed in `BimartingaleMeasurePair E`. -/
theorem isClosed_coupling_prod_couplingSpaceQ {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν) :
    IsClosed {p : BimartingaleMeasurePair E |
      ∃ γ : FiniteMeasure (E × E), p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
        TauCeti.IsCoupling (γ : Measure (E × E)) μ ν ∧ p.q ∈ couplingSpaceQ μ ν} := by
  rw [← closure_subset_iff_isClosed]
  intro p₀ hp₀
  rw [mem_closure_iff_nhdsWithin_neBot] at hp₀
  let S : Set (BimartingaleMeasurePair E) :=
    {p | ∃ γ : FiniteMeasure (E × E), p.gamma = (γ : Measure (E × E)).toSignedMeasure ∧
      TauCeti.IsCoupling (γ : Measure (E × E)) μ ν ∧ p.q ∈ couplingSpaceQ μ ν}
  change p₀ ∈ S
  have : (𝓝[S] p₀).NeBot := hp₀
  have htend : Tendsto id (𝓝[S] p₀) (𝓝 p₀) := nhdsWithin_le_nhds
  have hnn : ∀ φ : (E × E) →ᵇ ℝ, (∀ z, 0 ≤ φ z) →
      0 ≤ ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; p₀.gamma] := by
    intro φ hφ
    have h_int_tend : Tendsto (fun p : BimartingaleMeasurePair E ↦
        ∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; p.gamma]) (𝓝[S] p₀)
        (𝓝 (∫ᵛ z, φ z ∂[ContinuousLinearMap.mul ℝ ℝ; p₀.gamma])) :=
      (tendsto_bimartingaleMeasurePair_iff.mp htend).1 φ
    refine ge_of_tendsto h_int_tend ?_
    filter_upwards [self_mem_nhdsWithin] with p ⟨γ, hγ, _, _⟩
    rw [hγ, VectorMeasure.integral_mul_toSignedMeasure]
    exact integral_nonneg hφ
  obtain ⟨_, hp₀_pos⟩ := signedMeasure_eq_posPart_of_nonneg_bcf_integral p₀.gamma hnn
  let γ₀ : FiniteMeasure (E × E) := ⟨p₀.gamma.toJordanDecomposition.posPart, inferInstance⟩
  have hp₀_eq : p₀ = ⟨(γ₀ : Measure (E × E)).toSignedMeasure, p₀.q⟩ :=
    BimartingaleMeasurePair.ext hp₀_pos rfl
  have htend' : Tendsto (fun p : BimartingaleMeasurePair E ↦ p) (𝓝[S] p₀)
      (𝓝 ⟨(γ₀ : Measure (E × E)).toSignedMeasure, p₀.q⟩) := hp₀_eq ▸ htend
  obtain ⟨hcoup, hq⟩ := isCoupling_and_mem_couplingSpaceQ_of_tendsto (F := 𝓝[S] p₀)
    (p := id) (μs := fun _ ↦ μ) (νs := fun _ ↦ ν)
    self_mem_nhdsWithin (Eventually.of_forall fun _ ↦ hμ)
    (Eventually.of_forall fun _ ↦ hν) hμ hν
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds)
    (fun _ ↦ tendsto_const_nhds) (fun _ ↦ tendsto_const_nhds) htend'
  exact ⟨γ₀, hp₀_pos, hcoup, hq⟩

end VectorProkhorov

end Papers.arxiv_2510_27451
