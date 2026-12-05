module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, "On some properties of
   probability kernels", arXiv:2503.20489, https://arxiv.org/abs/2503.20489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2503_20489.Introduction

import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Characterization of A.E. Proper and Partition-Generated Regular Conditional Distributions

This module formalizes Section 3 of Hristo Sariev, *On some properties of probability kernels*
(`arXiv:2503.20489v1`, 2025-03-26), establishing structural characterizations of regular
conditional distributions (r.c.d.s) via stationarity `(S)` and a.e. totality `(T)` on the atoms
of $\sigma(R)$.

## Main declarations

- `Papers.arxiv_2503_20489.IsRegCondDistrib.exists_measurableSet_comap_val_eq_sigmaAlgebra`:
  Lemma 8, showing that if $R(\cdot) = \nu(\cdot \mid \mathcal{G})$ satisfies `(P)`, then
  $\mathcal{G}|_C = \sigma(R)|_C$ on some $C \in \mathcal{G}$ with $\nu(C) = 1$.
- `Papers.arxiv_2503_20489.exists_isCountablyGeneratedUnder_isRegCondDistrib_iff` and
  `Papers.arxiv_2503_20489.exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder`:
  Theorem 9, characterizing r.c.d.s given a $\nu$-countably generated sub-$\sigma$-algebra via
  `(S)` and `(T)` w.r.t. $\sigma(R)$, together with $\nu$-essential uniqueness of the conditioning
  $\sigma$-algebra.
- `Papers.arxiv_2503_20489.bind_isRegCondDistrib_sigmaAlgebra_of_isAETotalOnAtoms`:
  unnumbered Remark following Theorem 9, showing that `(T)` w.r.t. $\sigma(R)$ and $\nu$ alone
  makes $R$ an r.c.d. for $\pi := \nu \circ R$ given $\sigma(R)$.
- `Papers.arxiv_2503_20489.IsRegCondDistrib.ae_forall_apply_eq_tsum_indicator_cond` and
  `Papers.arxiv_2503_20489.IsRegCondDistrib.ae_absolutelyContinuous_of_partition`:
  partition conditional probability representation (Eq. (5)) and a.e. absolute continuity
  $R_x \ll \nu$ for r.c.d.s given a $\nu$-countably partition-generated sub-$\sigma$-algebra.
- `Papers.arxiv_2503_20489.exists_isCountablyPartitionGeneratedUnder_isRegCondDistrib_iff` and
  `Papers.arxiv_2503_20489.exists_measurableSet_comap_val_eq_of_isCountablyPartitionGeneratedUnder`:
  Theorem 10, characterizing r.c.d.s given a $\nu$-countably partition-generated
  sub-$\sigma$-algebra
  via `(S)`, `(T)` w.r.t. $\sigma(R)$, and $R_x \ll \nu$ for $\nu$-a.e. $x$, with $\nu$-essential
  uniqueness.

## Source correspondence

- `proper_rcd.tex`, Section 3 (Lemma 8, Theorem 9, unnumbered Remark following Theorem 9,
  Eq. (5), and Theorem 10).
-/

public section

namespace Papers.arxiv_2503_20489

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

section UniquenessAndGeneralCharacterization

variable {X : Type*} {G H : MeasurableSpace X} [mX : MeasurableSpace X]

/-- **Lemma 8**: if `R` is an r.c.d. for `ν` given `G` and satisfies `(P)` (is a.e. proper w.r.t.
`G`), then there exists `C` measurable in `G` with `ν C = 1` such that the trace $\sigma$-algebras
`G|_C` and `R.sigmaAlgebra|_C` coincide. -/
theorem IsRegCondDistrib.exists_measurableSet_comap_val_eq_sigmaAlgebra
    {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) (hP : IsAEProper R ν G) :
    ∃ C : Set X, MeasurableSet[G] C ∧ ν C = 1 ∧
      G.comap (Subtype.val : C → X) = R.sigmaAlgebra.comap (Subtype.val : C → X) := by
  obtain ⟨C, hCm, hC_one, hC_prop⟩ := (isAEProper_def R ν G).mp hP
  refine ⟨C, hCm, hC_one, ?_⟩
  rw [MeasurableSpace.comap_val_eq_iff_inter_eq]
  refine ⟨fun A hA ↦ ?_, fun t ht ↦ ⟨t, hR.sigmaAlgebra_le t ht, rfl⟩⟩
  refine ⟨{x : X | R x A = 1},
    (R.measurable_apply_sigmaAlgebra (hR.le A hA)) (measurableSet_singleton 1), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  refine and_congr_left fun hxC ↦ ?_
  rw [hC_prop x hxC A hA]
  by_cases hxA : x ∈ A <;> simp [hxA]

private lemma ae_indicator_mul_eq_apply_inter {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} [IsProbabilityMeasure ν] (hP : IsAEProper R ν R.sigmaAlgebra)
    {A B : Set X} (hA : MeasurableSet[R.sigmaAlgebra] A) :
    ∀ᵐ x ∂ν, A.indicator (1 : X → ℝ≥0∞) x * R x B = R x (A ∩ B) := by
  obtain ⟨G₀, hG₀m, hG₀_one, hG₀_prop⟩ := (isAEProper_def R ν R.sigmaAlgebra).mp hP
  have hG₀_mX : MeasurableSet G₀ := R.sigmaAlgebra_le G₀ hG₀m
  have h_ae_G₀ : ∀ᵐ x ∂ν, x ∈ G₀ := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hG₀_mX).mpr hG₀_one
  filter_upwards [h_ae_G₀] with x hxG₀
  have hRxA : R x A = A.indicator (1 : X → ℝ≥0∞) x := hG₀_prop x hxG₀ A hA
  by_cases hxA : x ∈ A
  · simp only [hxA, indicator_of_mem, Pi.one_apply, one_mul] at hRxA ⊢
    have h_compl : R x Aᶜ = 0 := (prob_compl_eq_zero_iff (R.sigmaAlgebra_le A hA)).mpr hRxA
    have h_null : R x (B \ A) = 0 := measure_mono_null (fun _ h ↦ h.2) h_compl
    have h_part := measure_inter_add_sdiff B (R.sigmaAlgebra_le A hA) (μ := R x)
    rw [inter_comm B A, h_null, add_zero] at h_part
    exact h_part.symm
  · rw [indicator_of_notMem hxA, zero_mul]
    rw [indicator_of_notMem hxA] at hRxA
    exact (measure_mono_null inter_subset_left hRxA).symm

private lemma isRegCondDistrib_sigmaAlgebra_of_invariant_of_isAETotalOnAtoms
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X} [IsProbabilityMeasure ν]
    (hS : R.Invariant ν) (hT : IsAETotalOnAtoms R ν R.sigmaAlgebra) :
    IsRegCondDistrib R ν R.sigmaAlgebra := by
  have hP : IsAEProper R ν R.sigmaAlgebra := hT.isAEProper R.sigmaAlgebra_le
  rw [isRegCondDistrib_iff]
  refine ⟨R.sigmaAlgebra_le, fun _ hB ↦ R.measurable_apply_sigmaAlgebra hB, fun A B hA hB ↦ ?_⟩
  have hAmX : MeasurableSet A := R.sigmaAlgebra_le A hA
  calc ∫⁻ x in A, R x B ∂ν
      = ∫⁻ x, A.indicator (fun y ↦ R y B) x ∂ν :=
          (lintegral_indicator hAmX fun y ↦ R y B).symm
    _ = ∫⁻ x, A.indicator (1 : X → ℝ≥0∞) x * R x B ∂ν := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : x ∈ A <;> simp [hx]
    _ = ∫⁻ x, R x (A ∩ B) ∂ν :=
          lintegral_congr_ae (ae_indicator_mul_eq_apply_inter hP hA)
    _ = (ν.bind R) (A ∩ B) :=
          (Measure.bind_apply (hAmX.inter hB) R.aemeasurable).symm
    _ = ν (A ∩ B) := by rw [hS.def]

private lemma isAETotalOnAtoms_sigmaAlgebra_of_isCountablyGeneratedUnder
    [CountablyGenerated X] {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hcg : G.IsCountablyGeneratedUnder ν) (hR : IsRegCondDistrib R ν G) :
    IsAETotalOnAtoms R ν R.sigmaAlgebra := by
  have h_iff := isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms hR
  have hTG : IsAETotalOnAtoms R ν G := (h_iff.1.trans h_iff.2).mp hcg
  obtain ⟨F₀, hF₀m, hF₀_one, h_atom⟩ := (isAETotalOnAtoms_def R ν G).mp hTG
  let C : Set X := {x : X | R x (@measurableAtom X R.sigmaAlgebra x) = 1}
  have hCm : MeasurableSet[R.sigmaAlgebra] C :=
    R.measurable_apply_measurableAtom_sigmaAlgebra (measurableSet_singleton 1)
  have hF₀_sub_C : F₀ ⊆ C := by
    intro x hxF₀
    have h_sub : @measurableAtom X G x ⊆ @measurableAtom X R.sigmaAlgebra x :=
      MeasurableSpace.measurableAtom_anti hR.sigmaAlgebra_le x
    exact le_antisymm prob_le_one ((h_atom x hxF₀).2 ▸ measure_mono h_sub)
  have hC_one : ν C = 1 :=
    le_antisymm prob_le_one (hF₀_one ▸ measure_mono hF₀_sub_C)
  exact (isAETotalOnAtoms_def R ν R.sigmaAlgebra).mpr
    ⟨C, hCm, hC_one, fun x hxC ↦ ⟨R.measurableSet_measurableAtom_sigmaAlgebra x, hxC⟩⟩

/-- **Theorem 9, part (a)**: on a countably generated measurable space `(X, mX)`, a Markov kernel
`R` is an r.c.d. for a probability measure `ν` given some `ν`-countably generated
sub-$\sigma$-algebra
`G ≤ mX` if and only if `R` is `ν`-invariant (`(S)`) and a.e. total on the atoms of
`R.sigmaAlgebra` (`(T)` w.r.t. $\sigma(R)$). -/
theorem exists_isCountablyGeneratedUnder_isRegCondDistrib_iff
    [CountablyGenerated X] (R : Kernel X X) [IsMarkovKernel R]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    (∃ G₀ : MeasurableSpace X, G₀ ≤ mX ∧ G₀.IsCountablyGeneratedUnder (m₀ := mX) ν ∧
      IsRegCondDistrib (mX := mX) R ν G₀) ↔
      R.Invariant ν ∧ IsAETotalOnAtoms R ν R.sigmaAlgebra := by
  constructor
  · rintro ⟨_, _, hcg, hR⟩
    exact ⟨hR.invariant (mX := mX),
      isAETotalOnAtoms_sigmaAlgebra_of_isCountablyGeneratedUnder (mX := mX) hcg hR⟩
  · rintro ⟨hS, hT⟩
    exact ⟨R.sigmaAlgebra, R.sigmaAlgebra_le,
      MeasurableSpace.IsCountablyGeneratedUnder.of_countablyGenerated ν
        R.countablyGenerated_sigmaAlgebra,
      isRegCondDistrib_sigmaAlgebra_of_invariant_of_isAETotalOnAtoms hS hT⟩

omit mX in
private lemma comap_val_eq_of_subset {m₁ m₂ : MeasurableSpace X} {C₁ C : Set X}
    (hsub : C ⊆ C₁) (heq : m₁.comap (Subtype.val : C₁ → X) = m₂.comap (Subtype.val : C₁ → X)) :
    m₁.comap (Subtype.val : C → X) = m₂.comap (Subtype.val : C → X) := by
  have hval : (Subtype.val : C → X) = (Subtype.val : C₁ → X) ∘ Set.inclusion hsub := rfl
  rw [hval, ← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp, heq]

/-- **Theorem 9, part (b)**: $\nu$-essential uniqueness of the conditioning $\sigma$-algebra among
all $\nu$-countably generated sub-$\sigma$-algebras `G, H ≤ mX` for which `R` is an r.c.d. -/
theorem exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X} [IsProbabilityMeasure ν]
    (hcgG : G.IsCountablyGeneratedUnder ν) (hRG : IsRegCondDistrib R ν G)
    (hcgH : H.IsCountablyGeneratedUnder ν) (hRH : IsRegCondDistrib R ν H) :
    ∃ C : Set X, MeasurableSet C ∧ ν C = 1 ∧
      G.comap (Subtype.val : C → X) = H.comap (Subtype.val : C → X) := by
  obtain ⟨C₁, hC₁m, hC₁_one, hC₁_eq⟩ :=
    hRG.exists_measurableSet_comap_val_eq_sigmaAlgebra
      (hRG.isAEProper_of_isCountablyGeneratedUnder hcgG)
  obtain ⟨C₂, hC₂m, hC₂_one, hC₂_eq⟩ :=
    hRH.exists_measurableSet_comap_val_eq_sigmaAlgebra
      (hRH.isAEProper_of_isCountablyGeneratedUnder hcgH)
  have hC₁mX : MeasurableSet C₁ := hRG.le C₁ hC₁m
  have hC₂mX : MeasurableSet C₂ := hRH.le C₂ hC₂m
  refine ⟨C₁ ∩ C₂, hC₁mX.inter hC₂mX, ?_, ?_⟩
  · rw [← prob_compl_eq_zero_iff (hC₁mX.inter hC₂mX), compl_inter]
    exact measure_union_null ((prob_compl_eq_zero_iff hC₁mX).mpr hC₁_one)
      ((prob_compl_eq_zero_iff hC₂mX).mpr hC₂_one)
  · exact (comap_val_eq_of_subset inter_subset_left hC₁_eq).trans
      (comap_val_eq_of_subset inter_subset_right hC₂_eq).symm

/-- Consequence of Theorem 9: stationarity `(S)` w.r.t. `ν` together with a.e. totality `(T)`
w.r.t. `R.sigmaAlgebra` implies reversibility `(R)` w.r.t. `ν`. -/
theorem isReversible_of_invariant_of_isAETotalOnAtoms_sigmaAlgebra
    {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hS : R.Invariant ν) (hT : IsAETotalOnAtoms R ν R.sigmaAlgebra) :
    R.IsReversible ν :=
  (isRegCondDistrib_sigmaAlgebra_of_invariant_of_isAETotalOnAtoms hS hT).isReversible

end UniquenessAndGeneralCharacterization

section RemarkTen

variable {X : Type*} [mX : MeasurableSpace X]

/-- **Remark (unnumbered, following Theorem 9)**: if `R` is a Markov kernel on `(X, mX)`
satisfying `(T)` w.r.t. `R.sigmaAlgebra` and a probability measure `ν` (without assuming
stationarity `(S)`), then `π := ν.bind R` is a probability measure agreeing with `ν` on
`R.sigmaAlgebra`, `R` is `π`-invariant and a.e. total on `R.sigmaAlgebra`-atoms under `π`, and
`R` is an r.c.d. for `π` given `R.sigmaAlgebra`. -/
theorem bind_isRegCondDistrib_sigmaAlgebra_of_isAETotalOnAtoms
    (R : Kernel X X) [IsMarkovKernel R]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hT : IsAETotalOnAtoms R ν R.sigmaAlgebra) :
    let π : Measure X := ν.bind R
    IsProbabilityMeasure π ∧
      π.trim R.sigmaAlgebra_le = ν.trim R.sigmaAlgebra_le ∧
      R.Invariant π ∧
      IsAETotalOnAtoms R π R.sigmaAlgebra ∧
      IsRegCondDistrib R π R.sigmaAlgebra := by
  dsimp only
  set π : Measure X := ν.bind R
  have hπ_prob : IsProbabilityMeasure π :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ R.aemeasurable]; simp⟩
  have hP : IsAEProper R ν R.sigmaAlgebra := hT.isAEProper R.sigmaAlgebra_le
  obtain ⟨G₀, hG₀m, hG₀_one, hG₀_prop⟩ := (isAEProper_def R ν R.sigmaAlgebra).mp hP
  have hG₀_mX : MeasurableSet G₀ := R.sigmaAlgebra_le G₀ hG₀m
  have h_ae_G₀ : ∀ᵐ x ∂ν, x ∈ G₀ := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hG₀_mX).mpr hG₀_one
  have h_trim : π.trim R.sigmaAlgebra_le = ν.trim R.sigmaAlgebra_le := by
    refine @Measure.ext X R.sigmaAlgebra _ _ fun A hA ↦ ?_
    have hAmX : MeasurableSet A := R.sigmaAlgebra_le A hA
    rw [trim_measurableSet_eq R.sigmaAlgebra_le hA, trim_measurableSet_eq R.sigmaAlgebra_le hA,
      Measure.bind_apply hAmX R.aemeasurable]
    have h_ae : ∀ᵐ x ∂ν, R x A = A.indicator (1 : X → ℝ≥0∞) x := by
      filter_upwards [h_ae_G₀] with x hxG₀
      exact hG₀_prop x hxG₀ A hA
    rw [lintegral_congr_ae h_ae, lintegral_indicator hAmX]
    simp
  have hT_π : IsAETotalOnAtoms R π R.sigmaAlgebra := by
    obtain ⟨G₁, hG₁m, hG₁_one, h_atom⟩ := (isAETotalOnAtoms_def R ν R.sigmaAlgebra).mp hT
    have hG₁_π : π G₁ = 1 := by
      have h_eq := congrArg (fun μ : @Measure X R.sigmaAlgebra ↦ μ G₁) h_trim
      rwa [trim_measurableSet_eq R.sigmaAlgebra_le hG₁m,
        trim_measurableSet_eq R.sigmaAlgebra_le hG₁m, hG₁_one] at h_eq
    exact (isAETotalOnAtoms_def R π R.sigmaAlgebra).mpr ⟨G₁, hG₁m, hG₁_π, h_atom⟩
  have hS_π : R.Invariant π := by
    rw [Kernel.Invariant]
    change (ν.bind R).bind R = ν.bind R
    rw [Measure.bind_bind R.aemeasurable R.aemeasurable]
    refine Measure.bind_congr_right ?_
    obtain ⟨G₁, hG₁m, hG₁_one, h_atom⟩ := (isAETotalOnAtoms_def R ν R.sigmaAlgebra).mp hT
    have h_ae_G₁ : ∀ᵐ v ∂ν, v ∈ G₁ := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff (R.sigmaAlgebra_le G₁ hG₁m)).mpr hG₁_one
    filter_upwards [h_ae_G₁] with v hv
    have h_comp := R.comp_apply_eq_of_apply_measurableAtom_eq_one
      (R.sigmaAlgebra_le _ (h_atom v hv).1) (h_atom v hv).2
    rwa [Kernel.comp_apply] at h_comp
  exact ⟨hπ_prob, h_trim, hS_π, hT_π,
    isRegCondDistrib_sigmaAlgebra_of_invariant_of_isAETotalOnAtoms hS_π hT_π⟩

end RemarkTen

section PartitionFormulaAndDominatedCharacterization

variable {X : Type*} {G H : MeasurableSpace X} [mX : MeasurableSpace X]

omit mX in
private lemma measurableAtom_eq_of_partition {C : Set X} (hCm : MeasurableSet[G] C)
    {D : ℕ → Set X} (hDdisj : Pairwise (Function.onFun Disjoint D)) (hDiUnion : ⋃ n, D n = C)
    (hgen : G.comap (Subtype.val : C → X) =
      generateFrom (Set.range fun n ↦ (Subtype.val : C → X) ⁻¹' D n))
    {n : ℕ} {x : X} (hx : x ∈ D n) :
    @measurableAtom X G x = D n := by
  have hxC : x ∈ C := hDiUnion ▸ mem_iUnion.mpr ⟨n, hx⟩
  have hDsub : D n ⊆ C := hDiUnion ▸ subset_iUnion D n
  let DC : ℕ → Set C := fun k ↦ (Subtype.val : C → X) ⁻¹' D k
  have hDC_disj : Pairwise (Function.onFun Disjoint DC) := fun i j hij ↦
    (hDdisj hij).preimage (Subtype.val : C → X)
  have hatom_C : @measurableAtom C (G.comap (Subtype.val : C → X)) ⟨x, hxC⟩ = DC n := by
    rw [hgen]
    exact MeasurableSpace.measurableAtom_generateFrom_partition hDC_disj hx
  rw [← MeasurableSpace.measurableAtom_image_comap_subtypeVal_eq hCm hxC, hatom_C]
  exact (Subtype.image_preimage_coe C (D n)).trans (inter_eq_right.mpr hDsub)

private lemma apply_eq_of_mem_measurableAtom {R : Kernel X X} {ν : Measure X}
    (hR : IsRegCondDistrib R ν G) {x y : X} (hy : y ∈ @measurableAtom X G x)
    {B : Set X} (hB : MeasurableSet B) :
    R y B = R x B := by
  have h_meas : MeasurableSet[G] {z : X | R z B = R x B} :=
    (hR.measurable hB) (measurableSet_singleton (R x B))
  exact (@measurableAtom_subset X G {z : X | R z B = R x B} x h_meas rfl) hy

private lemma apply_eq_cond_of_partition {R : Kernel X X} {ν : Measure X}
    [IsProbabilityMeasure ν] (hR : IsRegCondDistrib R ν G)
    {C : Set X} (hCm : MeasurableSet[G] C)
    {D : ℕ → Set X} (hDm : ∀ n, MeasurableSet[G] (D n))
    (hDdisj : Pairwise (Function.onFun Disjoint D)) (hDiUnion : ⋃ n, D n = C)
    (hgen : G.comap (Subtype.val : C → X) =
      generateFrom (Set.range fun n ↦ (Subtype.val : C → X) ⁻¹' D n))
    {n : ℕ} (hn_pos : ν (D n) ≠ 0) {x : X} (hx : x ∈ D n)
    {B : Set X} (hB : MeasurableSet B) :
    R x B = ProbabilityTheory.cond ν (D n) B := by
  have hDnmX : MeasurableSet (D n) := hR.le (D n) (hDm n)
  have hatom : @measurableAtom X G x = D n :=
    measurableAtom_eq_of_partition hCm hDdisj hDiUnion hgen hx
  have h_const : ∀ y ∈ D n, R y B = R x B := by
    intro y hy
    rw [← hatom] at hy
    exact apply_eq_of_mem_measurableAtom hR hy hB
  have h_int : ν (D n ∩ B) = R x B * ν (D n) := by
    calc ν (D n ∩ B)
        = ∫⁻ y in D n, R y B ∂ν := (hR.setLIntegral_eq (hDm n) hB).symm
      _ = ∫⁻ _ in D n, R x B ∂ν := setLIntegral_congr_fun hDnmX h_const
      _ = R x B * ν (D n) := setLIntegral_const (D n) (R x B)
  rw [ProbabilityTheory.cond_apply hDnmX ν B, h_int, mul_comm (R x B), ← mul_assoc,
    ENNReal.inv_mul_cancel hn_pos (measure_ne_top ν (D n)), one_mul]

/-- **Equation `(5)`**: if `G ≤ mX` is countably partition-generated under `ν` with witness
`(C, D)`, then for any r.c.d. `R` for `ν` given `G`,
`R x B = ∑' n, (D n).indicator (fun _ ↦ ProbabilityTheory.cond ν (D n) B) x` holds simultaneously
for all `mX`-measurable sets `B` at `ν`-a.e. `x`. -/
theorem IsRegCondDistrib.ae_forall_apply_eq_tsum_indicator_cond
    {R : Kernel X X} {ν : Measure X} [IsProbabilityMeasure ν]
    (hR : IsRegCondDistrib R ν G)
    {C : Set X} (hCm : MeasurableSet[G] C) (hC_one : ν C = 1)
    {D : ℕ → Set X} (hDm : ∀ n, MeasurableSet[G] (D n))
    (hDdisj : Pairwise (Function.onFun Disjoint D)) (hDiUnion : ⋃ n, D n = C)
    (hgen : G.comap (Subtype.val : C → X) =
      generateFrom (Set.range fun n ↦ (Subtype.val : C → X) ⁻¹' D n)) :
    ∀ᵐ x ∂ν, ∀ B : Set X, MeasurableSet B →
      R x B = ∑' n : ℕ, (D n).indicator (fun _ ↦ ProbabilityTheory.cond ν (D n) B) x := by
  let N_null : Set X := ⋃ n ∈ {n : ℕ | ν (D n) = 0}, D n
  have hN_null : ν N_null = 0 :=
    (measure_biUnion_null_iff (Set.to_countable _)).mpr fun _ hn ↦ hn
  have hCmX : MeasurableSet C := hR.le C hCm
  have hN_mX : MeasurableSet N_null :=
    MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hR.le (D n) (hDm n)
  have hC'_one : ν (C \ N_null) = 1 := by
    rw [measure_sdiff_null hN_null, hC_one]
  have h_ae_C' : ∀ᵐ x ∂ν, x ∈ C \ N_null := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (hCmX.diff hN_mX)).mpr hC'_one
  filter_upwards [h_ae_C'] with x ⟨hxC, hx_not_null⟩ B hB
  obtain ⟨n₀, hxn₀⟩ := mem_iUnion.mp (hDiUnion ▸ hxC)
  have hn₀_pos : ν (D n₀) ≠ 0 := fun h0 ↦
    hx_not_null (mem_biUnion h0 hxn₀)
  have h_tsum :
      (∑' n : ℕ, (D n).indicator (fun _ ↦ ProbabilityTheory.cond ν (D n) B) x) =
        ProbabilityTheory.cond ν (D n₀) B := by
    rw [tsum_eq_single n₀]
    · exact indicator_of_mem hxn₀ _
    · intro n hn
      have hxn : x ∉ D n := fun hmem ↦
        Set.disjoint_left.mp (hDdisj hn) hmem hxn₀
      exact indicator_of_notMem hxn _
  rw [h_tsum]
  exact apply_eq_cond_of_partition hR hCm hDm hDdisj hDiUnion hgen hn₀_pos hxn₀ hB

/-- Every r.c.d. `R` given a `G` witnessed by a countable partition `(C, D)` under `ν` satisfies
`R x ≪ ν` for `ν`-a.e. `x`. -/
theorem IsRegCondDistrib.ae_absolutelyContinuous_of_partition
    {R : Kernel X X} {ν : Measure X} [IsProbabilityMeasure ν]
    (hR : IsRegCondDistrib R ν G)
    {C : Set X} (hCm : MeasurableSet[G] C) (hC_one : ν C = 1)
    {D : ℕ → Set X} (hDm : ∀ n, MeasurableSet[G] (D n))
    (hDdisj : Pairwise (Function.onFun Disjoint D)) (hDiUnion : ⋃ n, D n = C)
    (hgen : G.comap (Subtype.val : C → X) =
      generateFrom (Set.range fun n ↦ (Subtype.val : C → X) ⁻¹' D n)) :
    ∀ᵐ x ∂ν, R x ≪ ν := by
  let N_null : Set X := ⋃ n ∈ {n : ℕ | ν (D n) = 0}, D n
  have hN_null : ν N_null = 0 :=
    (measure_biUnion_null_iff (Set.to_countable _)).mpr fun _ hn ↦ hn
  have hCmX : MeasurableSet C := hR.le C hCm
  have hN_mX : MeasurableSet N_null :=
    MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hR.le (D n) (hDm n)
  have hC'_one : ν (C \ N_null) = 1 := by
    rw [measure_sdiff_null hN_null, hC_one]
  have h_ae_C' : ∀ᵐ x ∂ν, x ∈ C \ N_null := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (hCmX.diff hN_mX)).mpr hC'_one
  filter_upwards [h_ae_C'] with x ⟨hxC, hx_not_null⟩
  obtain ⟨n₀, hxn₀⟩ := mem_iUnion.mp (hDiUnion ▸ hxC)
  have hn₀_pos : ν (D n₀) ≠ 0 := fun h0 ↦ hx_not_null (mem_biUnion h0 hxn₀)
  intro B hB_null
  have hB'_meas : MeasurableSet (toMeasurable ν B) := measurableSet_toMeasurable ν B
  have hB'_null : ν (toMeasurable ν B) = 0 := (measure_toMeasurable B).trans hB_null
  have h_le : R x B ≤ R x (toMeasurable ν B) := measure_mono (subset_toMeasurable ν B)
  rw [apply_eq_cond_of_partition hR hCm hDm hDdisj hDiUnion hgen hn₀_pos hxn₀ hB'_meas] at h_le
  have h_cond_zero : ProbabilityTheory.cond ν (D n₀) (toMeasurable ν B) = 0 :=
    ProbabilityTheory.cond_absolutelyContinuous hB'_null
  exact nonpos_iff_eq_zero.mp (h_le.trans (le_of_eq h_cond_zero))

/-- Every r.c.d. `R` given a `ν`-countably partition-generated `G ≤ mX` satisfies `R x ≪ ν` for
`ν`-a.e. `x`. -/
theorem IsRegCondDistrib.ae_absolutelyContinuous_of_isCountablyPartitionGeneratedUnder
    {R : Kernel X X} {ν : Measure X} [IsProbabilityMeasure ν]
    (hR : IsRegCondDistrib R ν G) (hgcp : G.IsCountablyPartitionGeneratedUnder ν) :
    ∀ᵐ x ∂ν, R x ≪ ν := by
  obtain ⟨C, hCm, hC_one, D, hDm, hDdisj, hDiUnion, hgen⟩ :=
    (MeasurableSpace.isCountablyPartitionGeneratedUnder_iff_prob hR.le).mp hgcp
  exact hR.ae_absolutelyContinuous_of_partition hCm hC_one hDm hDdisj hDiUnion hgen

private lemma countable_of_pairwiseDisjoint_measure_pos {ν : Measure X} [IsProbabilityMeasure ν]
    {𝒜 : Set (Set X)} (h𝒜_meas : ∀ A ∈ 𝒜, MeasurableSet A)
    (h𝒜_disj : 𝒜.Pairwise Disjoint) (h𝒜_pos : ∀ A ∈ 𝒜, 0 < ν A) :
    𝒜.Countable := by
  let 𝒜k : ℕ → Set (Set X) := fun k ↦ {A ∈ 𝒜 | (1 : ℝ≥0∞) / (k + 1) < ν A}
  have h_union : 𝒜 = ⋃ k : ℕ, 𝒜k k := by
    refine Subset.antisymm (fun A hA ↦ ?_) (iUnion_subset fun _ _ h ↦ h.1)
    have h_pos_real : 0 < (ν A).toReal :=
      ENNReal.toReal_pos (ne_of_gt (h𝒜_pos A hA)) (measure_ne_top ν A)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt h_pos_real
    refine mem_iUnion.mpr ⟨k, hA, ?_⟩
    have h_ofReal : ENNReal.ofReal (1 / ((k : ℝ) + 1)) < ENNReal.ofReal (ν A).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff h_pos_real).mpr hk
    rwa [ENNReal.ofReal_toReal (measure_ne_top ν A),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one] at h_ofReal
  rw [h_union]
  refine Set.countable_iUnion fun k ↦ Set.Finite.countable ?_
  by_contra h_inf
  obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq h_inf (k + 1)
  have hs_meas : ∀ A ∈ s, MeasurableSet A := fun A hA ↦ h𝒜_meas A (hs_sub hA).1
  have hs_disj : (s : Set (Set X)).PairwiseDisjoint id := fun A hA B hB hne ↦
    h𝒜_disj (hs_sub hA).1 (hs_sub hB).1 hne
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let c : ℝ≥0∞ := (1 : ℝ≥0∞) / (k + 1)
  have hc_lt : c < ν A₀ := (hs_sub hA₀).2
  have h_rest_le : (∑ _ ∈ s.erase A₀, c) ≤ ∑ A ∈ s.erase A₀, ν A :=
    Finset.sum_le_sum fun A hA ↦ le_of_lt (hs_sub (Finset.mem_of_mem_erase hA)).2
  have h_rest_ne_top : (∑ _ ∈ s.erase A₀, c) ≠ ⊤ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by simp [c])
  have h_sum_lt : (∑ _ ∈ s, c) < ∑ A ∈ s, ν A := by
    rw [← Finset.add_sum_erase s _ hA₀, ← Finset.add_sum_erase s _ hA₀]
    exact ENNReal.add_lt_add_of_lt_of_le h_rest_ne_top hc_lt h_rest_le
  have h_lhs : (∑ _ ∈ s, c) = 1 := by
    rw [Finset.sum_const, hs_card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    dsimp only [c]
    rw [one_div, ENNReal.mul_inv_cancel (by positivity) (by simp)]
  have h_union_meas : ν (⋃ A ∈ s, A) = ∑ A ∈ s, ν A :=
    measure_biUnion_finset hs_disj hs_meas
  have h_rhs : (∑ A ∈ s, ν A) ≤ 1 := by
    rw [← h_union_meas]
    exact prob_le_one
  rw [h_lhs] at h_sum_lt
  exact lt_irrefl 1 (h_sum_lt.trans_le h_rhs)

private lemma sigmaAlgebra_isCountablyPartitionGeneratedUnder_of_total_of_ac
    [CountablyGenerated X] {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hT : IsAETotalOnAtoms R ν R.sigmaAlgebra) (hac : ∀ᵐ x ∂ν, R x ≪ ν) :
    R.sigmaAlgebra.IsCountablyPartitionGeneratedUnder ν := by
  obtain ⟨G₀, hG₀m, hG₀_one, h_atom⟩ := (isAETotalOnAtoms_def R ν R.sigmaAlgebra).mp hT
  have hG₀_mX : MeasurableSet G₀ := R.sigmaAlgebra_le G₀ hG₀m
  obtain ⟨N_ac, hN_ac_sub, hN_ac_meas, hN_ac_null⟩ := exists_measurable_superset_of_null hac
  let E : Set X := G₀ ∩ N_acᶜ
  have hEm : MeasurableSet E := hG₀_mX.inter hN_ac_meas.compl
  have hE_one : ν E = 1 := by
    rw [← prob_compl_eq_zero_iff hEm, compl_inter, compl_compl]
    exact measure_union_null ((prob_compl_eq_zero_iff hG₀_mX).mpr hG₀_one) hN_ac_null
  have hE_ne : E.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    simp [h_empty] at hE_one
  let 𝒜 : Set (Set X) := {A : Set X | ∃ x ∈ E, A = @measurableAtom X R.sigmaAlgebra x}
  have h𝒜_meas_R : ∀ A ∈ 𝒜, MeasurableSet[R.sigmaAlgebra] A := by
    rintro _ ⟨x, _, rfl⟩
    exact R.measurableSet_measurableAtom_sigmaAlgebra x
  have h𝒜_pos : ∀ A ∈ 𝒜, 0 < ν A := by
    rintro _ ⟨x, ⟨hxG₀, hx_ac⟩, rfl⟩
    have hx_ac' : R x ≪ ν := by
      by_contra h_not
      exact hx_ac (hN_ac_sub h_not)
    rw [pos_iff_ne_zero]
    intro h_zero
    exact one_ne_zero ((h_atom x hxG₀).2.symm.trans (hx_ac' h_zero))
  have h𝒜_disj : 𝒜.Pairwise Disjoint := by
    rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    have h₁ : @measurableAtom X R.sigmaAlgebra z = @measurableAtom X R.sigmaAlgebra x₁ :=
      @measurableAtom_eq_of_mem X R.sigmaAlgebra z x₁ hz₁
    have h₂ : @measurableAtom X R.sigmaAlgebra z = @measurableAtom X R.sigmaAlgebra x₂ :=
      @measurableAtom_eq_of_mem X R.sigmaAlgebra z x₂ hz₂
    exact hne (h₁.symm.trans h₂)
  have h𝒜_count : 𝒜.Countable :=
    countable_of_pairwiseDisjoint_measure_pos
      (fun A hA ↦ R.sigmaAlgebra_le A (h𝒜_meas_R A hA)) h𝒜_disj h𝒜_pos
  have h𝒜_ne : 𝒜.Nonempty :=
    let ⟨x₀, hx₀⟩ := hE_ne; ⟨@measurableAtom X R.sigmaAlgebra x₀, x₀, hx₀, rfl⟩
  obtain ⟨D₀, hD₀_range⟩ := h𝒜_count.exists_eq_range h𝒜_ne
  let D : ℕ → Set X := fun n ↦ if ∃ k < n, D₀ k = D₀ n then ∅ else D₀ n
  have hD_mem_or_empty : ∀ n, D n = ∅ ∨ D n ∈ 𝒜 := by
    intro n
    dsimp only [D]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (hD₀_range ▸ mem_range_self n)
  have hDm : ∀ n, MeasurableSet[R.sigmaAlgebra] (D n) := by
    intro n
    rcases hD_mem_or_empty n with h0 | hA
    · rw [h0]; exact @MeasurableSet.empty X R.sigmaAlgebra
    · exact h𝒜_meas_R (D n) hA
  have hD_iUnion : (⋃ n, D n) = ⋃₀ 𝒜 := by
    refine Subset.antisymm (iUnion_subset fun n ↦ ?_) (sUnion_subset ?_)
    · rcases hD_mem_or_empty n with h0 | hA
      · rw [h0]; exact empty_subset _
      · exact subset_sUnion_of_mem hA
    · rintro A hA
      rw [hD₀_range] at hA
      obtain ⟨n, rfl⟩ := hA
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hex : ∃ k < n, D₀ k = D₀ n
        · obtain ⟨k, hkn, hkeq⟩ := hex
          rw [← hkeq]
          exact ih k hkn
        · have hDn : D n = D₀ n := ite_eq_right_iff.mpr fun h ↦ absurd h hex
          rw [← hDn]
          exact subset_iUnion D n
  have hDdisj : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    dsimp only [Function.onFun]
    rcases hD_mem_or_empty i with hi0 | hiA
    · rw [hi0]; exact empty_disjoint _
    · rcases hD_mem_or_empty j with hj0 | hjA
      · rw [hj0]; exact disjoint_empty _
      · have hDi_eq : D i = D₀ i := by
          dsimp only [D] at hiA ⊢
          split_ifs at hiA ⊢ with hex
          · exfalso
            rcases hiA with ⟨x, _, h_empty⟩
            have hx_mem : x ∈ (∅ : Set X) :=
              h_empty ▸ @mem_measurableAtom_self X R.sigmaAlgebra x
            exact hx_mem
          · rfl
        have hDj_eq : D j = D₀ j := by
          dsimp only [D] at hjA ⊢
          split_ifs at hjA ⊢ with hex
          · exfalso
            rcases hjA with ⟨x, _, h_empty⟩
            have hx_mem : x ∈ (∅ : Set X) :=
              h_empty ▸ @mem_measurableAtom_self X R.sigmaAlgebra x
            exact hx_mem
          · rfl
        have hne_set : D i ≠ D j := by
          intro heq
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have hex : ∃ k < j, D₀ k = D₀ j :=
              ⟨i, hlt, hDi_eq.symm.trans (heq.trans hDj_eq)⟩
            have hj_empty : D j = ∅ := ite_eq_left_iff.mpr fun h ↦ absurd hex h
            rw [hj_empty] at hjA
            rcases hjA with ⟨x, _, h_empty⟩
            have hx_mem : x ∈ (∅ : Set X) :=
              h_empty ▸ @mem_measurableAtom_self X R.sigmaAlgebra x
            exact hx_mem.elim
          · have hex : ∃ k < i, D₀ k = D₀ i :=
              ⟨j, hgt, hDj_eq.symm.trans (heq.symm.trans hDi_eq)⟩
            have hi_empty : D i = ∅ := ite_eq_left_iff.mpr fun h ↦ absurd hex h
            rw [hi_empty] at hiA
            rcases hiA with ⟨x, _, h_empty⟩
            have hx_mem : x ∈ (∅ : Set X) :=
              h_empty ▸ @mem_measurableAtom_self X R.sigmaAlgebra x
            exact hx_mem.elim
        exact h𝒜_disj hiA hjA hne_set
  let C : Set X := ⋃ n, D n
  have hCm : MeasurableSet[R.sigmaAlgebra] C :=
    @MeasurableSet.iUnion X ℕ R.sigmaAlgebra _ _ hDm
  have hE_sub_C : E ⊆ C := by
    intro x hxE
    change x ∈ ⋃ n, D n
    rw [hD_iUnion]
    exact mem_sUnion.mpr ⟨@measurableAtom X R.sigmaAlgebra x, ⟨x, hxE, rfl⟩,
      @mem_measurableAtom_self X R.sigmaAlgebra x⟩
  have hC_one : ν C = 1 := le_antisymm prob_le_one (hE_one ▸ measure_mono hE_sub_C)
  rw [MeasurableSpace.isCountablyPartitionGeneratedUnder_iff_prob R.sigmaAlgebra_le]
  refine ⟨C, hCm, hC_one, D, hDm, hDdisj, rfl, le_antisymm ?_ (generateFrom_le ?_)⟩
  · intro U hU
    obtain ⟨A, hAm, rfl⟩ := measurableSet_comap.mp hU
    let I : Set ℕ := {n : ℕ | (D n ∩ A).Nonempty}
    have hU_eq : (Subtype.val : C → X) ⁻¹' A =
        ⋃ n ∈ I, (Subtype.val : C → X) ⁻¹' D n := by
      ext ⟨y, hyC⟩
      simp only [mem_preimage, mem_iUnion, exists_prop, I, mem_ofPred_eq]
      constructor
      · intro hyA
        obtain ⟨n, hyn⟩ := mem_iUnion.mp hyC
        exact ⟨n, ⟨y, hyn, hyA⟩, hyn⟩
      · rintro ⟨n, ⟨z, hzD, hzA⟩, hyD⟩
        rcases hD_mem_or_empty n with h0 | ⟨x, _, hDn_eq⟩
        · rw [h0] at hzD; exact hzD.elim
        · rw [hDn_eq] at hzD hyD
          have h_eq_z : @measurableAtom X R.sigmaAlgebra z = @measurableAtom X R.sigmaAlgebra x :=
            @measurableAtom_eq_of_mem X R.sigmaAlgebra z x hzD
          have h_sub_A : @measurableAtom X R.sigmaAlgebra z ⊆ A :=
            @measurableAtom_subset X R.sigmaAlgebra A z hAm hzA
          exact h_sub_A (h_eq_z.symm ▸ hyD)
    rw [hU_eq]
    refine MeasurableSet.biUnion (Set.to_countable I) fun n _ ↦ ?_
    exact measurableSet_generateFrom (mem_range_self n)
  · rintro _ ⟨n, rfl⟩
    exact measurableSet_comap.mpr ⟨D n, hDm n, rfl⟩

/-- **Theorem 10, part (a)**: on a countably generated measurable space `(X, mX)`, a Markov kernel
`R` is an r.c.d. for a probability measure `ν` given some `ν`-countably partition-generated
sub-$\sigma$-algebra `G ≤ mX` if and only if `R` is `ν`-invariant (`(S)`), a.e. total on the atoms
of `R.sigmaAlgebra` (`(T)` w.r.t. $\sigma(R)$), and satisfies `R x ≪ ν` for `ν`-a.e. `x`. -/
theorem exists_isCountablyPartitionGeneratedUnder_isRegCondDistrib_iff
    [CountablyGenerated X] (R : Kernel X X) [IsMarkovKernel R]
    (ν : Measure X) [IsProbabilityMeasure ν] :
    (∃ G₀ : MeasurableSpace X, G₀ ≤ mX ∧ G₀.IsCountablyPartitionGeneratedUnder (m₀ := mX) ν ∧
      IsRegCondDistrib (mX := mX) R ν G₀) ↔
      R.Invariant ν ∧ IsAETotalOnAtoms R ν R.sigmaAlgebra ∧ ∀ᵐ x ∂ν, R x ≪ ν := by
  constructor
  · rintro ⟨_, _, hgcp, hR⟩
    exact ⟨hR.invariant (mX := mX),
      isAETotalOnAtoms_sigmaAlgebra_of_isCountablyGeneratedUnder (mX := mX)
        (hgcp.isCountablyGeneratedUnder (m₀ := mX)) hR,
      hR.ae_absolutelyContinuous_of_isCountablyPartitionGeneratedUnder (mX := mX) hgcp⟩
  · rintro ⟨hS, hT, hac⟩
    exact ⟨R.sigmaAlgebra, R.sigmaAlgebra_le,
      sigmaAlgebra_isCountablyPartitionGeneratedUnder_of_total_of_ac hT hac,
      isRegCondDistrib_sigmaAlgebra_of_invariant_of_isAETotalOnAtoms hS hT⟩

/-- **Theorem 10, part (b)**: $\nu$-essential uniqueness of the conditioning $\sigma$-algebra among
all $\nu$-countably partition-generated sub-$\sigma$-algebras `G, H ≤ mX` for which `R` is an
r.c.d. -/
theorem exists_measurableSet_comap_val_eq_of_isCountablyPartitionGeneratedUnder
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X} [IsProbabilityMeasure ν]
    (hgcpG : G.IsCountablyPartitionGeneratedUnder ν) (hRG : IsRegCondDistrib R ν G)
    (hgcpH : H.IsCountablyPartitionGeneratedUnder ν) (hRH : IsRegCondDistrib R ν H) :
    ∃ C : Set X, MeasurableSet C ∧ ν C = 1 ∧
      G.comap (Subtype.val : C → X) = H.comap (Subtype.val : C → X) :=
  exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder
    hgcpG.isCountablyGeneratedUnder hRG hgcpH.isCountablyGeneratedUnder hRH

end PartitionFormulaAndDominatedCharacterization

end Papers.arxiv_2503_20489
