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

public import Papers.arxiv_2503_20489.Defs

import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Characterization of A.E. Proper and A.E. Total Regular Conditional Distributions

This module formalizes Proposition 1 (`result:introduction:proper:characterization`) from Section 1
of Hristo Sariev, *On some properties of probability kernels* (`arXiv:2503.20489`, 2025-03-26):
for a regular conditional distribution $R(\cdot) = \nu(\cdot \mid \mathcal{G})$ on a countably
generated (in particular, standard Borel) measurable space $(\mathbb{X}, \mathcal{X})$, the
following three conditions are equivalent:

1. $\mathcal{G}$ is countably generated under $\nu$ (`MeasurableSpace.IsCountablyGeneratedUnder`);
2. $R$ satisfies `(P)` (`IsAEProper R ν G`, a.e. properness w.r.t. $\mathcal{G}$);
3. $R$ satisfies `(T)` (`IsAETotalOnAtoms R ν G`, a.e. totality on the atoms of $\mathcal{G}$).

## Main declarations

- `Papers.arxiv_2503_20489.IsRegCondDistrib.isAEProper_of_isCountablyGeneratedUnder`:
  implication $(i) \Rightarrow (ii)$ of Proposition 1 via a generating countable $\pi$-system on a
  full-measure $\mathcal{G}$-measurable set $C$.
- `Papers.arxiv_2503_20489.IsAEProper.isCountablyGeneratedUnder_of_isRegCondDistrib`:
  implication $(ii) \Rightarrow (i)$ of Proposition 1 via $\mathcal{G}^* = \sigma(R) \le
  \mathcal{G}$ and trace equality $\mathcal{G}|_F = \sigma(R)|_F$.
- `isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms`:
  full 3-way equivalence $(i) \Leftrightarrow (ii) \Leftrightarrow (iii)$ of Proposition 1 for any
  r.c.d. $R$, with specializations `isCountablyGeneratedUnder_iff_isAEProper_canonicalRCD` and
  `isCountablyGeneratedUnder_iff_isAETotalOnAtoms_canonicalRCD`.

## Source correspondence

- `proper_rcd.tex`, Section `\ref{section:introduction}`,
  Proposition `\ref{result:introduction:proper:characterization}` (`(i) ⇔ (ii) ⇔ (iii)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_20489

open MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

section PropositionOne

variable {X : Type*} {G : MeasurableSpace X} [mX : MeasurableSpace X]

/-- **Proposition 1, `(i) ⇒ (ii)`**: if `G` is countably generated under a probability measure
`ν`, then every r.c.d. Markov kernel `R` for `ν` given `G` satisfies `(P)` (is a.e. proper
w.r.t. `G`). -/
theorem IsRegCondDistrib.isAEProper_of_isCountablyGeneratedUnder
    {R : Kernel X X} [IsMarkovKernel R] {ν : Measure X} [IsProbabilityMeasure ν]
    (hR : IsRegCondDistrib R ν G) (hcg : G.IsCountablyGeneratedUnder ν) :
    IsAEProper R ν G := by
  obtain ⟨C, hCm, hC_one, hcgC⟩ := hcg.exists_measure_eq_one
  have hC_mX : MeasurableSet C := hR.le C hCm
  obtain ⟨ℬ, hℬ_count, hℬ_pi, hℬ_univ, hℬ_gen⟩ :=
    @MeasurableSpace.exists_countable_isPiSystem_generateFrom C (G.comap Subtype.val) hcgC
  have hB_lift : ∀ B ∈ ℬ, ∃ B_star : Set X, MeasurableSet[G] B_star ∧
      (Subtype.val : C → X) ⁻¹' B_star = B := fun B hB ↦
    measurableSet_comap.mp (hℬ_gen ▸ measurableSet_generateFrom hB)
  choose B_star hB_star_meas hB_star_pre using hB_lift
  let E : ∀ B ∈ ℬ, Set X := fun B hB ↦
    {x : X | R x (B_star B hB) = (B_star B hB).indicator (1 : X → ℝ≥0∞) x}
  have hE_meas : ∀ B (hB : B ∈ ℬ), MeasurableSet[G] (E B hB) := by
    intro B hB
    have h_lhs : Measurable[G] (fun x ↦ R x (B_star B hB)) :=
      hR.measurable (hR.le _ (hB_star_meas B hB))
    have h_rhs : Measurable[G] ((B_star B hB).indicator (1 : X → ℝ≥0∞)) :=
      measurable_const.indicator (hB_star_meas B hB)
    exact measurableSet_eq_fun h_lhs h_rhs
  have hE_one : ∀ B (hB : B ∈ ℬ), ν (E B hB) = 1 := by
    intro B hB
    rw [← prob_compl_eq_zero_iff (hR.le _ (hE_meas B hB))]
    have hae := hR.ae_apply_eq_indicator (hB_star_meas B hB)
    rwa [ae_iff] at hae
  let E_C : Set X := {x : X | R x C = 1}
  have hEC_meas : MeasurableSet[G] E_C :=
    measurableSet_eq_fun (hR.measurable hC_mX) measurable_const
  have hEC_one : ν E_C = 1 := by
    rw [← prob_compl_eq_zero_iff (hR.le E_C hEC_meas)]
    have hae_ind := hR.ae_apply_eq_indicator hCm
    have hae_mem : ∀ᵐ x ∂ν, x ∈ C := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff hC_mX).mpr hC_one
    have hae_one : ∀ᵐ x ∂ν, R x C = 1 := by
      filter_upwards [hae_ind, hae_mem] with x hx_ind hxC
      simpa [hxC] using hx_ind
    rwa [ae_iff] at hae_one
  have : Countable ℬ := hℬ_count.to_subtype
  let E_all : Set X := ⋂ b : ℬ, E b.1 b.2
  have hE_all_meas : MeasurableSet[G] E_all :=
    MeasurableSet.iInter (m := G) fun b : ℬ ↦ hE_meas b.1 b.2
  have hE_all_one : ν E_all = 1 := by
    rw [← prob_compl_eq_zero_iff (hR.le E_all hE_all_meas), compl_iInter]
    exact measure_iUnion_null fun b ↦
      (prob_compl_eq_zero_iff (hR.le _ (hE_meas b.1 b.2))).mpr (hE_one b.1 b.2)
  let F : Set X := C ∩ (E_C ∩ E_all)
  have hFm : MeasurableSet[G] F :=
    @MeasurableSet.inter X G _ _ hCm (@MeasurableSet.inter X G _ _ hEC_meas hE_all_meas)
  have hF_one : ν F = 1 := by
    rw [← prob_compl_eq_zero_iff (hR.le F hFm), compl_inter, compl_inter]
    exact measure_union_null ((prob_compl_eq_zero_iff hC_mX).mpr hC_one)
      (measure_union_null ((prob_compl_eq_zero_iff (hR.le E_C hEC_meas)).mpr hEC_one)
        ((prob_compl_eq_zero_iff (hR.le E_all hE_all_meas)).mpr hE_all_one))
  let 𝒞_X : Set (Set X) :=
    insert Set.univ (Set.range fun b : ℬ ↦ B_star b.1 b.2 ∩ C)
  have h𝒞_le_G : generateFrom 𝒞_X ≤ G := by
    refine generateFrom_le ?_
    rintro s (rfl | ⟨b, rfl⟩)
    · exact @MeasurableSet.univ X G
    · exact @MeasurableSet.inter X G _ _ (hB_star_meas b.1 b.2) hCm
  have h𝒞_pi : IsPiSystem 𝒞_X := by
    rintro s (rfl | ⟨b₁, rfl⟩) t (rfl | ⟨b₂, rfl⟩) hne
    · exact Or.inl (Set.univ_inter _)
    · exact Or.inr ⟨b₂, (Set.univ_inter _).symm⟩
    · exact Or.inr ⟨b₁, (Set.inter_univ _).symm⟩
    · have hb_inter : b₁.1 ∩ b₂.1 ∈ ℬ := by
        refine hℬ_pi b₁.1 b₁.2 b₂.1 b₂.2 ?_
        rcases hne with ⟨z, ⟨hz₁, hzC⟩, hz₂, _⟩
        refine ⟨⟨z, hzC⟩, ?_, ?_⟩
        · exact Set.ext_iff.mp (hB_star_pre b₁.1 b₁.2) ⟨z, hzC⟩ |>.mp hz₁
        · exact Set.ext_iff.mp (hB_star_pre b₂.1 b₂.2) ⟨z, hzC⟩ |>.mp hz₂
      refine Or.inr ⟨⟨b₁.1 ∩ b₂.1, hb_inter⟩, ?_⟩
      ext z
      simp only [mem_inter_iff]
      constructor
      · rintro ⟨hz12, hzC⟩
        have hz_mem : (⟨z, hzC⟩ : C) ∈ b₁.1 ∩ b₂.1 :=
          Set.ext_iff.mp (hB_star_pre (b₁.1 ∩ b₂.1) hb_inter) ⟨z, hzC⟩ |>.mp hz12
        exact ⟨⟨Set.ext_iff.mp (hB_star_pre b₁.1 b₁.2) ⟨z, hzC⟩ |>.mpr hz_mem.1, hzC⟩,
               ⟨Set.ext_iff.mp (hB_star_pre b₂.1 b₂.2) ⟨z, hzC⟩ |>.mpr hz_mem.2, hzC⟩⟩
      · rintro ⟨⟨hz₁, hzC⟩, hz₂, _⟩
        have hz_mem : (⟨z, hzC⟩ : C) ∈ b₁.1 ∩ b₂.1 :=
          ⟨Set.ext_iff.mp (hB_star_pre b₁.1 b₁.2) ⟨z, hzC⟩ |>.mp hz₁,
           Set.ext_iff.mp (hB_star_pre b₂.1 b₂.2) ⟨z, hzC⟩ |>.mp hz₂⟩
        exact ⟨Set.ext_iff.mp (hB_star_pre (b₁.1 ∩ b₂.1) hb_inter) ⟨z, hzC⟩ |>.mpr hz_mem, hzC⟩
  have hC_in : MeasurableSet[generateFrom 𝒞_X] C := by
    have h_eq : B_star Set.univ hℬ_univ ∩ C = C := by
      ext z
      simp only [mem_inter_iff, and_iff_right_iff_imp]
      intro hzC
      exact Set.ext_iff.mp (hB_star_pre Set.univ hℬ_univ) ⟨z, hzC⟩ |>.mpr trivial
    rw [← h_eq]
    exact measurableSet_generateFrom (Or.inr ⟨⟨Set.univ, hℬ_univ⟩, rfl⟩)
  have h_trace : ∀ B : Set C, MeasurableSet[G.comap Subtype.val] B →
      MeasurableSet[generateFrom 𝒞_X] ((Subtype.val : C → X) '' B) := by
    rw [hℬ_gen]
    intro B hB
    induction hB with
    | basic u hu =>
      have h_im : (Subtype.val : C → X) '' u = B_star u hu ∩ C := by
        ext z
        simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right, mem_inter_iff]
        refine ⟨fun ⟨hzC, hzu⟩ ↦ ?_, fun ⟨hzB, hzC⟩ ↦ ?_⟩
        · exact ⟨Set.ext_iff.mp (hB_star_pre u hu) ⟨z, hzC⟩ |>.mpr hzu, hzC⟩
        · exact ⟨hzC, Set.ext_iff.mp (hB_star_pre u hu) ⟨z, hzC⟩ |>.mp hzB⟩
      rw [h_im]
      exact measurableSet_generateFrom (Or.inr ⟨⟨u, hu⟩, rfl⟩)
    | empty =>
      simp
    | compl u _ ih =>
      have h_im : (Subtype.val : C → X) '' uᶜ = C \ ((Subtype.val : C → X) '' u) := by
        ext z
        simp only [mem_image, mem_compl_iff, Subtype.exists, exists_and_right, exists_eq_right,
          mem_sdiff]
        tauto
      rw [h_im]
      exact @MeasurableSet.diff X (generateFrom 𝒞_X) _ _ hC_in ih
    | iUnion f _ ih =>
      rw [Set.image_iUnion]
      exact @MeasurableSet.iUnion X ℕ (generateFrom 𝒞_X) _ _ ih
  have h_inter_meas : ∀ A : Set X, MeasurableSet[G] A →
      MeasurableSet[generateFrom 𝒞_X] (A ∩ C) := by
    intro A hA
    have h_eq : A ∩ C = (Subtype.val : C → X) '' ((Subtype.val : C → X) ⁻¹' A) := by
      rw [Subtype.image_preimage_coe, inter_comm]
    rw [h_eq]
    exact h_trace _ (measurableSet_comap.mpr ⟨A, hA, rfl⟩)
  rw [isAEProper_def]
  refine ⟨F, hFm, hF_one, fun x hx A hA ↦ ?_⟩
  rcases hx with ⟨hxC, hxEC, hxE_all⟩
  have hxEC' : R x C = 1 := hxEC
  have hxC_compl : R x Cᶜ = 0 := (prob_compl_eq_zero_iff hC_mX).mpr hxEC'
  have h_le_mX : generateFrom 𝒞_X ≤ mX := h𝒞_le_G.trans hR.le
  let μ₁ : @Measure X (generateFrom 𝒞_X) := (R x).trim h_le_mX
  let μ₂ : @Measure X (generateFrom 𝒞_X) := (@Measure.dirac X mX x).trim h_le_mX
  have hμ₁_eq_μ₂ : μ₁ = μ₂ := by
    refine @Measure.ext_of_generateFrom_of_iUnion X (generateFrom 𝒞_X) μ₁ μ₂
      (C := 𝒞_X) (B := fun _ : ℕ ↦ Set.univ) rfl h𝒞_pi (iUnion_const _)
      (fun _ ↦ Or.inl rfl) ?_ ?_
    · intro _
      rw [trim_measurableSet_eq h_le_mX (@MeasurableSet.univ X (generateFrom 𝒞_X))]
      exact measure_ne_top (R x) _
    · rintro s (rfl | ⟨b, rfl⟩)
      · rw [trim_measurableSet_eq h_le_mX (@MeasurableSet.univ X (generateFrom 𝒞_X)),
          trim_measurableSet_eq h_le_mX (@MeasurableSet.univ X (generateFrom 𝒞_X)),
          measure_univ, Measure.dirac_apply' x MeasurableSet.univ, indicator_univ, Pi.one_apply]
      · have hs_m : MeasurableSet[generateFrom 𝒞_X] (B_star b.1 b.2 ∩ C) :=
          measurableSet_generateFrom (Or.inr ⟨b, rfl⟩)
        have h_null_diff : R x (B_star b.1 b.2 \ C) = 0 :=
          measure_mono_null (fun _ h ↦ h.2) hxC_compl
        have h_Rx_inter : R x (B_star b.1 b.2 ∩ C) = R x (B_star b.1 b.2) := by
          have h_part := measure_inter_add_sdiff (B_star b.1 b.2) hC_mX (μ := R x)
          rw [h_null_diff, add_zero] at h_part
          exact h_part
        have hxE_B : R x (B_star b.1 b.2) = (B_star b.1 b.2).indicator (1 : X → ℝ≥0∞) x :=
          mem_iInter.mp hxE_all b
        rw [trim_measurableSet_eq h_le_mX hs_m, trim_measurableSet_eq h_le_mX hs_m,
          h_Rx_inter, hxE_B, Measure.dirac_apply' x (h_le_mX _ hs_m)]
        by_cases hxB : x ∈ B_star b.1 b.2
        · simp [hxB, hxC]
        · simp [hxB]
  have hAC_eq : μ₁ (A ∩ C) = μ₂ (A ∩ C) := congrArg (fun m ↦ m (A ∩ C)) hμ₁_eq_μ₂
  have h_null_A : R x (A \ C) = 0 := measure_mono_null (fun _ h ↦ h.2) hxC_compl
  have h_Rx_A : R x (A ∩ C) = R x A := by
    have h_part := measure_inter_add_sdiff A hC_mX (μ := R x)
    rw [h_null_A, add_zero] at h_part
    exact h_part
  rw [trim_measurableSet_eq h_le_mX (h_inter_meas A hA),
    trim_measurableSet_eq h_le_mX (h_inter_meas A hA), h_Rx_A,
    Measure.dirac_apply' x (h_le_mX _ (h_inter_meas A hA))] at hAC_eq
  by_cases hxA : x ∈ A
  · simpa [hxA, hxC] using hAC_eq
  · simpa [hxA] using hAC_eq

/-- **Proposition 1, `(ii) ⇒ (i)`**: on a countably generated space `(X, mX)`, if an r.c.d.
`R` for a probability measure `ν` given `G` satisfies `(P)` (is a.e. proper w.r.t. `G`), then `G`
is countably generated under `ν`. -/
theorem IsAEProper.isCountablyGeneratedUnder_of_isRegCondDistrib
    [CountablyGenerated X] {R : Kernel X X} [IsFiniteKernel R]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hR : IsRegCondDistrib R ν G) (hP : IsAEProper R ν G) :
    G.IsCountablyGeneratedUnder ν := by
  obtain ⟨F, hFm, hF_one, hF_prop⟩ := (isAEProper_def R ν G).mp hP
  have hcg_R : @CountablyGenerated X R.sigmaAlgebra := R.countablyGenerated_sigmaAlgebra
  have h_comap_eq : G.comap (Subtype.val : F → X) = R.sigmaAlgebra.comap (Subtype.val : F → X) := by
    rw [MeasurableSpace.comap_val_eq_iff_inter_eq]
    refine ⟨fun A hA ↦ ?_, fun t ht ↦ ⟨t, hR.sigmaAlgebra_le t ht, rfl⟩⟩
    refine ⟨{x : X | R x A = 1},
      (R.measurable_apply_sigmaAlgebra (hR.le A hA)) (measurableSet_singleton 1), ?_⟩
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_left fun hxF ↦ ?_
    rw [hF_prop x hxF A hA]
    by_cases hxA : x ∈ A <;> simp [hxA]
  refine ⟨F, hFm, (prob_compl_eq_zero_iff (hR.le F hFm)).mpr hF_one, ?_⟩
  rw [h_comap_eq]
  exact @CountablyGenerated.comap F X R.sigmaAlgebra hcg_R Subtype.val

/-- **Proposition 1 (`result:introduction:proper:characterization`)**: on a countably generated
space `(X, mX)`, for any r.c.d. Markov kernel `R` for a probability measure `ν` given `G`,
`(i)` `G` is countably generated under `ν`, `(ii)` `R` satisfies `(P)`, and `(iii)` `R` satisfies
`(T)` are mutually equivalent. -/
theorem isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms
    [CountablyGenerated X] {R : Kernel X X} [IsMarkovKernel R]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hR : IsRegCondDistrib R ν G) :
    (G.IsCountablyGeneratedUnder ν ↔ IsAEProper R ν G) ∧
      (IsAEProper R ν G ↔ IsAETotalOnAtoms R ν G) := by
  have h_ij : G.IsCountablyGeneratedUnder ν ↔ IsAEProper R ν G :=
    ⟨hR.isAEProper_of_isCountablyGeneratedUnder,
      fun hP ↦ hP.isCountablyGeneratedUnder_of_isRegCondDistrib hR⟩
  refine ⟨h_ij, ⟨fun hP ↦ ?_, fun hT ↦ hT.isAEProper hR.le⟩⟩
  obtain ⟨C, hCm, hC_one, hcgC⟩ := (h_ij.mpr hP).exists_measure_eq_one
  exact hP.isAETotalOnAtoms_of_exists_measurableSet_atom hR.le
    ⟨C, hCm, hC_one, fun _ hxC ↦
      MeasurableSpace.measurableSet_measurableAtom_of_countablyGenerated_comap hCm hcgC hxC⟩

/-- Specialization of Proposition 1 `(i) ↔ (ii)` to `canonicalRCD ν G hm` on a standard Borel
space. -/
theorem isCountablyGeneratedUnder_iff_isAEProper_canonicalRCD
    [StandardBorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (hm : G ≤ mX) :
    G.IsCountablyGeneratedUnder ν ↔ IsAEProper (canonicalRCD ν G hm) ν G :=
  (isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms
    (canonicalRCD_isRegCondDistrib ν hm)).1

/-- Specialization of Proposition 1 `(i) ↔ (iii)` to `canonicalRCD ν G hm` on a standard Borel
space. -/
theorem isCountablyGeneratedUnder_iff_isAETotalOnAtoms_canonicalRCD
    [StandardBorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν] (hm : G ≤ mX) :
    G.IsCountablyGeneratedUnder ν ↔ IsAETotalOnAtoms (canonicalRCD ν G hm) ν G :=
  (isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms
    (canonicalRCD_isRegCondDistrib ν hm)).1.trans
    (isCountablyGeneratedUnder_iff_isAEProper_and_isAETotalOnAtoms
      (canonicalRCD_isRegCondDistrib ν hm)).2

end PropositionOne

end Papers.arxiv_2503_20489
