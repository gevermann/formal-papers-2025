module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetsuya Hattori, "Choquet integration with
   submodular function on measurable space with sigma-algebra generating chain",
   arXiv:2509.11033, https://arxiv.org/abs/2509.11033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11033.ChainAlgebra
public import Mathlib.Data.List.TFAE

/-!
# Representation Formula for Submodular and Supermodular Set Functions

This module formalizes Section 2 of Tetsuya Hattori, *Choquet integration with submodular function
on measurable space with sigma-algebra generating chain* (`arXiv:2509.11033`):

- **Lemma 2.4** (`chainPreMeasureReal_le_of_submodular`, `\lema{terminalmeasureinC}`): domination
  `μ_{v,ℐ}(J) ≤ v(J)` on `generateSetAlgebra ℐ` for submodular `v`.
- **Proposition 2.3** (`isUpperContinuous_and_isLowerContinuous_of_continuous`,
  `\prpa{conti24toconti23}`): continuity implies upper and lower continuity.
- **Proposition 2.2** (`isContinuousCapacity_iff_upper_and_lower_of_submodular`,
  `\prpa{conti24equivconti23onsubmod}`): equivalence of Definition 2.1 with upper and lower
  continuity for submodular capacities.
- **Remark 2.6** (`isUpperContinuous_of_isLowerContinuous_of_submodular` and
  `exists_upperContinuous_not_lowerContinuous_submodular`): lower continuity implies upper
  continuity for submodular capacities, while the converse fails on `(0, 1]`.
- **Theorem 2.7** (`submodular_tfae`, `\thma{totorder2modularvarrepbigcoreequiv}`): four-way
  equivalence between submodularity, extremal measures belonging to the core, extremal-measure
  supremum representation, and local-core supremum representation.
- **Corollary 2.8** (`supermodular_tfae`, `\cora{totorder2modularvarrepbigcoreequiv}`): dual
  four-way equivalence for supermodular capacities (convex games) via `dualCapacity`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_11033

section TailUnionHelpers

variable {Ω : Type*}

private def tailUnion {n : ℕ} (C D : Fin n → Set Ω) (k : ℕ) : Set Ω :=
  ⋃ (j : Fin n) (_ : k ≤ j.1), C j \ D j

private lemma tailUnion_zero {n : ℕ} (C D : Fin n → Set Ω) :
    tailUnion C D 0 = ⋃ j : Fin n, C j \ D j := by
  ext x; simp [tailUnion]

private lemma tailUnion_eq_empty {n : ℕ} (C D : Fin n → Set Ω) :
    tailUnion C D n = ∅ := by
  ext x
  simp only [tailUnion, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  intro j hj
  omega

private lemma tailUnion_union_D {ℐ : Set (Set Ω)} {s : Set Ω}
    (d : ChainIntervalDecomp ℐ s) (i : Fin d.n) :
    tailUnion d.C d.D i.1 ∪ d.D i = d.C i := by
  ext x
  simp only [tailUnion, Set.mem_union, Set.mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro (⟨j, hij, hxjC, _⟩ | hxiD)
    · rcases eq_or_lt_of_le hij with heq | hlt
      · have hji : j = i := Fin.ext heq.symm
        rwa [← hji]
      · exact d.D_subset_C i (d.C_subset_D hlt hxjC)
    · exact d.D_subset_C i hxiD
  · intro hxiC
    by_cases hxiD : x ∈ d.D i
    · exact Or.inr hxiD
    · exact Or.inl ⟨i, le_rfl, hxiC, hxiD⟩

private lemma tailUnion_inter_D {ℐ : Set (Set Ω)} {s : Set Ω}
    (d : ChainIntervalDecomp ℐ s) (i : Fin d.n) :
    tailUnion d.C d.D i.1 ∩ d.D i = tailUnion d.C d.D (i.1 + 1) := by
  ext x
  simp only [tailUnion, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_sdiff]
  constructor
  · rintro ⟨⟨j, hij, hxjC, hxjD⟩, hxiD⟩
    rcases eq_or_lt_of_le hij with heq | hlt
    · have hji : j = i := Fin.ext heq.symm
      subst hji
      exact (hxjD hxiD).elim
    · exact ⟨j, Nat.succ_le_of_lt hlt, hxjC, hxjD⟩
  · rintro ⟨j, hij, hxjC, hxjD⟩
    have hlt : i < j := hij
    exact ⟨⟨j, Nat.le_of_lt hlt, hxjC, hxjD⟩, d.C_subset_D hlt hxjC⟩

end TailUnionHelpers

section Section2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma measurableSet_tailUnion {ℐ : Set (Set Ω)} (hℐ : IsGeneratingChain ℐ)
    {s : Set Ω} (d : ChainIntervalDecomp ℐ s) (k : ℕ) :
    MeasurableSet (tailUnion d.C d.D k) :=
  MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    (hℐ.measurableSet (d.C_mem j)).diff (hℐ.measurableSet (d.D_mem j))

/-! ### Lemma 2.4 (`\lema{terminalmeasureinC}`) -/

/-- **Lemma 2.4** (`\lema{terminalmeasureinC}`): for a submodular capacity `v` and generating chain
`ℐ`, the finitely additive pre-measure `μ_{v,ℐ}` satisfies `μ_{v,ℐ}(J) ≤ v(J)` for all
`J ∈ generateSetAlgebra ℐ`. -/
theorem chainPreMeasureReal_le_of_submodular {ℐ : Set (Set Ω)} (hℐ : IsGeneratingChain ℐ)
    {v : Set Ω → ℝ} (hv : IsSubmodularCapacity v) {J : Set Ω} (hJ : J ∈ generateSetAlgebra ℐ) :
    chainPreMeasureReal v ℐ J ≤ v J := by
  rw [← chainAlgebraRep_eq_generateSetAlgebra hℐ, mem_chainAlgebraRep] at hJ
  rcases hJ with ⟨d⟩
  rw [chainPreMeasureReal_eq_sum hℐ v d]
  have hstep : ∀ i : Fin d.n,
      v (d.C i) - v (d.D i) ≤ v (tailUnion d.C d.D i.1) - v (tailUnion d.C d.D (i.1 + 1)) := by
    intro i
    have hsub := hv.submodular (measurableSet_tailUnion hℐ d i.1) (hℐ.measurableSet (d.D_mem i))
    rw [tailUnion_union_D d i, tailUnion_inter_D d i] at hsub
    linarith
  have hsum : ∀ m : ℕ, m ≤ d.n →
      (∑ i : Fin d.n with i.1 < m, (v (d.C i) - v (d.D i))) ≤
        v (tailUnion d.C d.D 0) - v (tailUnion d.C d.D m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < d.n := hk
      let i0 : Fin d.n := ⟨k, hk_lt⟩
      have hsplit : (Finset.univ.filter fun i : Fin d.n ↦ i.1 < k + 1) =
          insert i0 (Finset.univ.filter fun i : Fin d.n ↦ i.1 < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, i0]; omega
      have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin d.n ↦ i.1 < k) := by simp [i0]
      rw [hsplit, Finset.sum_insert hi0_not]
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 := hstep i0
      linarith
  have hfull := hsum d.n le_rfl
  have hall : (Finset.univ.filter fun i : Fin d.n ↦ i.1 < d.n) = Finset.univ := by
    ext i; simp
  rw [hall, tailUnion_zero, d.union_eq, tailUnion_eq_empty, hv.isMonotoneCapacity.map_empty,
    sub_zero] at hfull
  exact hfull

/-! ### Propositions 2.3 and 2.2 (`conti24toconti23`, `conti24equivconti23onsubmod`) -/

/-- **Proposition 2.3** (`\prpa{conti24toconti23}`): if `generatingChains Ω` is nonempty, every
continuous capacity `v` satisfies both upper continuity `(upperconti)` and lower continuity
`(lowerconti)`. -/
theorem isUpperContinuous_and_isLowerContinuous_of_continuous
    (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ} (hv : IsContinuousCapacity v) :
    IsUpperContinuous v ∧ IsLowerContinuous v := by
  obtain ⟨ℐ, hℐ⟩ := hX
  rw [mem_generatingChains] at hℐ
  rw [isUpperContinuous_iff, isLowerContinuous_iff]
  refine ⟨?_, ?_⟩
  · intro A hA_meas hA_mono
    obtain ⟨hA_mem, hU_mem, hℐA⟩ := insertIncSeq_mem_generatingChains hℐ hA_meas hA_mono
    let μ := extremalMeasure v hv (insertIncSeq ℐ A) hℐA
    have := isFiniteMeasure_extremalMeasure hv hℐA
    have htend : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋃ n, A n))) :=
      tendsto_measure_iUnion_atTop hA_mono
    have htend' : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋃ n, A n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
    rw [extremalMeasure_real_of_mem_chain hv hℐA hU_mem] at htend'
    exact htend'.congr fun n ↦ extremalMeasure_real_of_mem_chain hv hℐA (hA_mem n)
  · intro A hA_meas hA_anti
    obtain ⟨hA_mem, hI_mem, hℐA⟩ := insertDecSeq_mem_generatingChains hℐ hA_meas hA_anti
    let μ := extremalMeasure v hv (insertDecSeq ℐ A) hℐA
    have := isFiniteMeasure_extremalMeasure hv hℐA
    have htend : Tendsto (fun n ↦ μ (A n)) atTop (𝓝 (μ (⋂ n, A n))) :=
      tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
        ⟨0, measure_ne_top μ (A 0)⟩
    have htend' : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋂ n, A n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend
    rw [extremalMeasure_real_of_mem_chain hv hℐA hI_mem] at htend'
    exact htend'.congr fun n ↦ extremalMeasure_real_of_mem_chain hv hℐA (hA_mem n)

/-- **Proposition 2.2** (`\prpa{conti24equivconti23onsubmod}`): if `generatingChains Ω` is nonempty
and `v` is a submodular capacity, then `v` is continuous (Definition 2.1) if and only if `v` is
both upper continuous `(upperconti)` and lower continuous `(lowerconti)`. -/
theorem isContinuousCapacity_iff_upper_and_lower_of_submodular
    (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ} (hv : IsSubmodularCapacity v) :
    IsContinuousCapacity v ↔ IsUpperContinuous v ∧ IsLowerContinuous v := by
  constructor
  · exact isUpperContinuous_and_isLowerContinuous_of_continuous hX
  · rintro ⟨_, hlower⟩
    rw [isLowerContinuous_iff] at hlower
    rw [isContinuousCapacity_iff_tendsto_zero hv.isMonotoneCapacity]
    intro ℐ hℐ s hs hanti hinter
    have hmeas : ∀ n, MeasurableSet (s n) := fun n ↦ by
      rw [← hℐ.generateFrom_eq, ← generateFrom_generateSetAlgebra_eq]
      exact MeasurableSpace.measurableSet_generateFrom (hs n)
    have hv_tend : Tendsto (fun n ↦ v (s n)) atTop (𝓝 0) := by
      have h := hlower s hmeas hanti
      rwa [hinter, hv.isMonotoneCapacity.map_empty] at h
    exact squeeze_zero (fun n ↦ chainPreMeasureReal_nonneg hℐ hv.isMonotoneCapacity (s n))
      (fun n ↦ chainPreMeasureReal_le_of_submodular hℐ hv (hs n)) hv_tend

/-! ### Remark 2.6 -/

/-- **Remark 2.6 (first part)**: for a submodular capacity `v`, lower continuity `(lowerconti)`
implies upper continuity `(upperconti)`. -/
theorem isUpperContinuous_of_isLowerContinuous_of_submodular {v : Set Ω → ℝ}
    (hv : IsSubmodularCapacity v) (hlower : IsLowerContinuous v) :
    IsUpperContinuous v := by
  rw [isLowerContinuous_iff] at hlower
  rw [isUpperContinuous_iff]
  intro C hC_meas hC_mono
  let U := ⋃ n, C n
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hC_meas
  let D : ℕ → Set Ω := fun n ↦ U \ C n
  have hD_meas : ∀ n, MeasurableSet (D n) := fun n ↦ hU_meas.diff (hC_meas n)
  have hD_anti : Antitone D := fun i j hij ↦ Set.sdiff_subset_sdiff_right (hC_mono hij)
  have hD_inter : (⋂ n, D n) = ∅ := by
    ext x
    simp only [D, U, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, Set.mem_empty_iff_false,
      iff_false, not_forall]
    by_cases h : ∃ i, x ∈ C i
    · rcases h with ⟨k, hxk⟩
      exact ⟨k, fun h' ↦ h'.2 hxk⟩
    · exact ⟨0, fun h' ↦ h h'.1⟩
  have hD_tend : Tendsto (fun n ↦ v (D n)) atTop (𝓝 0) := by
    have h := hlower D hD_meas hD_anti
    rwa [hD_inter, hv.isMonotoneCapacity.map_empty] at h
  have hbound : ∀ n, 0 ≤ v U - v (C n) ∧ v U - v (C n) ≤ v (D n) := by
    intro n
    have hle : v (C n) ≤ v U :=
      hv.isMonotoneCapacity.mono (hC_meas n) hU_meas (Set.subset_iUnion C n)
    have hsub := hv.submodular (hC_meas n) (hD_meas n)
    have hun : C n ∪ D n = U := Set.union_sdiff_cancel (Set.subset_iUnion C n)
    have hin : C n ∩ D n = ∅ := Set.inter_sdiff_self (C n) U
    rw [hun, hin, hv.isMonotoneCapacity.map_empty, add_zero] at hsub
    exact ⟨sub_nonneg.mpr hle, by linarith⟩
  have hdiff_tend : Tendsto (fun n ↦ v U - v (C n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2) hD_tend
  have hsub_tend := (tendsto_const_nhds (x := v U)).sub hdiff_tend
  simp only [sub_zero] at hsub_tend
  exact hsub_tend.congr fun n ↦ sub_sub_cancel (v U) (v (C n))

/-- **Remark 2.6 (second part)**: upper continuity does not imply lower continuity for submodular
capacities, witnessed by `v(A) = μ(A) + 1` (for `A ≠ ∅`) on `((0, 1], ℬ((0, 1]), volume)`. -/
theorem exists_upperContinuous_not_lowerContinuous_submodular :
    ∃ v : Set (Set.Ioc (0 : ℝ) 1) → ℝ,
      IsSubmodularCapacity v ∧ IsUpperContinuous v ∧ ¬ IsLowerContinuous v := by
  classical
  let μ : Measure (Set.Ioc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    have h : μ Set.univ = volume (Set.Ioc (0 : ℝ) 1) := by
      rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hs)
        volume MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    rw [h, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let v : Set (Set.Ioc (0 : ℝ) 1) → ℝ := fun A ↦ if A = ∅ then 0 else μ.real A + 1
  have hv_mono : IsMonotoneCapacity v := by
    refine ⟨by simp [v], fun A B _ _ hAB ↦ ?_⟩
    by_cases hA : A = ∅
    · subst hA
      by_cases hB : B = ∅
      · simp [v, hB]
      · simp only [v, ite_true, ite_false, hB]
        linarith [measureReal_nonneg (μ := μ) (s := B)]
    · have hB : B ≠ ∅ := fun h ↦ hA (Set.subset_empty_iff.mp (h ▸ hAB))
      simp only [v, hA, hB, ite_false]
      linarith [measureReal_mono (μ := μ) hAB]
  have hv_sub : IsSubmodularCapacity v := by
    refine ⟨hv_mono, fun A B _ hB ↦ ?_⟩
    by_cases hA : A = ∅
    · subst hA; simp [v]
    · by_cases hB' : B = ∅
      · subst hB'; simp [v]
      · have hAB : A ∪ B ≠ ∅ := fun h ↦ hA (Set.subset_empty_iff.mp (h ▸ Set.subset_union_left))
        by_cases hI : A ∩ B = ∅
        · simp only [v, hA, hB', hAB, hI, ite_true, ite_false, add_zero]
          have hadd := measureReal_union_add_inter (μ := μ) (s := A) hB
          rw [hI, measureReal_empty, add_zero] at hadd
          linarith
        · simp only [v, hA, hB', hAB, hI, ite_false]
          have hadd := measureReal_union_add_inter (μ := μ) (s := A) hB
          linarith
  have hv_upper : IsUpperContinuous v := by
    rw [isUpperContinuous_iff]
    intro A _ hA_mono
    by_cases hU : (⋃ n, A n) = ∅
    · have hAn : ∀ n, A n = ∅ := fun n ↦
        Set.subset_empty_iff.mp (hU ▸ Set.subset_iUnion A n)
      simp [v, hAn]
    · have hex : ∃ N, A N ≠ ∅ := by
        by_contra h
        push Not at h
        exact hU (Set.iUnion_eq_empty.mpr h)
      rcases hex with ⟨N, hN⟩
      have hAn_ne : ∀ n ≥ N, A n ≠ ∅ := fun n hn h0 ↦
        hN (Set.subset_empty_iff.mp (h0 ▸ hA_mono hn))
      have hμ_tend : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋃ n, A n))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
          (tendsto_measure_iUnion_atTop hA_mono)
      have h1 := hμ_tend.add_const (1 : ℝ)
      simp only [v, hU, ite_false]
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [hAn_ne n hn]
  have hv_not_lower : ¬ IsLowerContinuous v := by
    intro hlower
    rw [isLowerContinuous_iff] at hlower
    let A : ℕ → Set (Set.Ioc (0 : ℝ) 1) := fun n ↦ {x | x.1 ≤ 1 / ((n : ℝ) + 1)}
    have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
      measurableSet_le measurable_subtype_coe measurable_const
    have hA_anti : Antitone A := fun i j hij x hx ↦
      le_trans hx (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (i : ℝ) + 1)
        (by exact_mod_cast Nat.add_le_add_right hij 1))
    have hA_ne : ∀ n, A n ≠ ∅ := fun n ↦ by
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      intro hemp
      have hmem : (⟨1 / ((n : ℝ) + 1), ⟨hpos, hle1⟩⟩ : Set.Ioc (0 : ℝ) 1) ∈ A n := by simp [A]
      rw [hemp] at hmem
      exact hmem
    have hA_inter : (⋂ n, A n) = ∅ := by
      ext ⟨x, hx0, hx1⟩
      simp only [A, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx0
      exact ⟨n, hn⟩
    have htend := hlower A hA_meas hA_anti
    rw [hA_inter, hv_mono.map_empty] at htend
    have hge1 : ∀ n, (1 : ℝ) ≤ v (A n) := fun n ↦ by
      simp only [v, hA_ne n, ite_false]
      linarith [measureReal_nonneg (μ := μ) (s := A n)]
    have h0ge1 : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend hge1
    linarith
  exact ⟨v, hv_sub, hv_upper, hv_not_lower⟩

/-! ### Theorem 2.7 (`\thma{totorder2modularvarrepbigcoreequiv}`) -/

/-- For a continuous submodular capacity `v`, every extremal measure `μ_{v,ℐ}` belongs to the
global lower core `localLowerCore v Set.univ` (Theorem 2.7 `(a) → (b)`). -/
theorem extremalMeasure_mem_localLowerCore_of_submodular
    (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ}
    (hv_cont : IsContinuousCapacity v) (hv_sub : IsSubmodularCapacity v)
    {ℐ : Set (Set Ω)} (hℐ : IsGeneratingChain ℐ) :
    extremalMeasure v hv_cont ℐ hℐ ∈ localLowerCore v Set.univ := by
  let μ := extremalMeasure v hv_cont ℐ hℐ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_extremalMeasure hv_cont hℐ
  obtain ⟨hupper, hlower⟩ := isUpperContinuous_and_isLowerContinuous_of_continuous hX hv_cont
  rw [isUpperContinuous_iff] at hupper
  rw [isLowerContinuous_iff] at hlower
  rw [mem_localLowerCore]
  refine ⟨hfin, by simp, extremalMeasure_real_univ hv_cont hℐ, fun B hB _ ↦ ?_⟩
  let ℳ : Set (Set Ω) := {s | MeasurableSet s ∧ μ.real s ≤ v s}
  have hgen : mΩ = MeasurableSpace.generateFrom (generateSetAlgebra ℐ) := by
    rw [generateFrom_generateSetAlgebra_eq, hℐ.generateFrom_eq]
  have hB' : MeasurableSet[MeasurableSpace.generateFrom (generateSetAlgebra ℐ)] B := hgen ▸ hB
  have hsub : generateSetAlgebra ℐ ⊆ ℳ := fun J hJ ↦ by
    have hJm : MeasurableSet J := hgen.symm ▸ MeasurableSpace.measurableSet_generateFrom hJ
    refine ⟨hJm, ?_⟩
    rw [extremalMeasure_real_of_mem_algebra hv_cont hℐ hJ]
    exact chainPreMeasureReal_le_of_submodular hℐ hv_sub hJ
  have hinc : ∀ A : ℕ → Set Ω, (∀ n, A n ∈ ℳ) → Monotone A → (⋃ n, A n) ∈ ℳ := by
    intro A hA hmono
    have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ (hA n).1
    refine ⟨MeasurableSet.iUnion hAm, ?_⟩
    have hμt : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋃ n, A n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
        (tendsto_measure_iUnion_atTop hmono)
    exact le_of_tendsto_of_tendsto' hμt (hupper A hAm hmono) (fun n ↦ (hA n).2)
  have hdec : ∀ A : ℕ → Set Ω, (∀ n, A n ∈ ℳ) → Antitone A → (⋂ n, A n) ∈ ℳ := by
    intro A hA hanti
    have hAm : ∀ n, MeasurableSet (A n) := fun n ↦ (hA n).1
    refine ⟨MeasurableSet.iInter hAm, ?_⟩
    have hμt : Tendsto (fun n ↦ μ.real (A n)) atTop (𝓝 (μ.real (⋂ n, A n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
        (tendsto_measure_iInter_atTop (fun n ↦ (hAm n).nullMeasurableSet) hanti
          ⟨0, measure_ne_top μ (A 0)⟩)
    exact le_of_tendsto_of_tendsto' hμt (hlower A hAm hanti) (fun n ↦ (hA n).2)
  exact (monotoneClass_of_isSetAlgebra isSetAlgebra_generateSetAlgebra hsub hinc hdec B hB').2

/-- **Theorem 2.7** (`\thma{totorder2modularvarrepbigcoreequiv}`): for a measurable space with
nonempty `generatingChains Ω` and a continuous capacity `v`, the four conditions (a) submodularity,
(b) extremal measures lie in `localLowerCore v Set.univ`, (c) `v` is the supremum of its extremal
measures, and (d) local core supremum representation for all `B ⊆ A`, are equivalent. -/
theorem submodular_tfae (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ}
    (hv : IsContinuousCapacity v) :
    List.TFAE
      [ IsSubmodularCapacity v,
        ∀ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
          extremalMeasure v hv ℐ hℐ ∈ localLowerCore v Set.univ,
        ∀ A : Set Ω, MeasurableSet A →
          v A = sSup {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
            r = (extremalMeasure v hv ℐ hℐ).real A},
        ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B → B ⊆ A →
          v B = sSup {r : ℝ | ∃ μ ∈ localLowerCore v A, r = μ.real B} ] := by
  tfae_have 1 → 2 := fun hsub _ hℐ ↦
    extremalMeasure_mem_localLowerCore_of_submodular hX hv hsub hℐ
  tfae_have 2 → 3 := by
    intro hcore A hA
    obtain ⟨ℐ₀, hℐ₀⟩ := hX
    rw [mem_generatingChains] at hℐ₀
    let S : Set ℝ := {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      r = (extremalMeasure v hv ℐ hℐ).real A}
    have hbdd : BddAbove S := by
      refine ⟨v A, ?_⟩
      rintro r ⟨ℐ, hℐ, rfl⟩
      exact (mem_localLowerCore.mp (hcore ℐ hℐ)).2.2.2 A hA (Set.subset_univ A)
    have hmem : v A ∈ S := by
      refine ⟨insertSet ℐ₀ A, isGeneratingChain_insertSet hℐ₀ hA, ?_⟩
      exact (extremalMeasure_real_of_mem_chain hv (isGeneratingChain_insertSet hℐ₀ hA)
        (mem_insertSet_self hℐ₀ A)).symm
    exact le_antisymm (le_csSup hbdd hmem)
      (csSup_le ⟨v A, hmem⟩ fun r ⟨ℐ, hℐ, hr⟩ ↦
        hr ▸ (mem_localLowerCore.mp (hcore ℐ hℐ)).2.2.2 A hA (Set.subset_univ A))
  tfae_have 3 → 4 := by
    intro hrep A B hA hB hBA
    obtain ⟨ℐ₀, hℐ₀⟩ := hX
    rw [mem_generatingChains] at hℐ₀
    let S : Set ℝ := {r : ℝ | ∃ μ ∈ localLowerCore v A, r = μ.real B}
    have hbdd : BddAbove S :=
      ⟨v B, by rintro r ⟨μ, hμ, rfl⟩; exact (mem_localLowerCore.mp hμ).2.2.2 B hB hBA⟩
    let ℐ₁ := insertSet (insertSet ℐ₀ A) B
    have hℐ₁ : IsGeneratingChain ℐ₁ :=
      isGeneratingChain_insertSet (isGeneratingChain_insertSet hℐ₀ hA) hB
    have hAB_mem := mem_insertSet_insertSet_of_subset hℐ₀ hBA
    let μ₀ := (extremalMeasure v hv ℐ₁ hℐ₁).restrict A
    have := isFiniteMeasure_extremalMeasure hv hℐ₁
    have hμ₀_mem : μ₀ ∈ localLowerCore v A := by
      rw [mem_localLowerCore]
      refine ⟨inferInstance, ?_, ?_, ?_⟩
      · rw [Measure.restrict_apply hA.compl, Set.compl_inter_self, measure_empty]
      · rw [Measure.real_def, Measure.restrict_apply hA, Set.inter_self]
        exact extremalMeasure_real_of_mem_chain hv hℐ₁ hAB_mem.1
      · intro C hC hCA
        rw [Measure.real_def, Measure.restrict_apply hC, Set.inter_eq_left.mpr hCA,
          ← Measure.real_def, hrep C hC]
        have hS_bdd : BddAbove {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
            r = (extremalMeasure v hv ℐ hℐ).real C} := by
          refine ⟨v Set.univ, ?_⟩
          rintro r ⟨ℐ, hℐ, rfl⟩
          have := isFiniteMeasure_extremalMeasure hv hℐ
          rw [← extremalMeasure_real_univ hv hℐ]
          exact measureReal_mono (Set.subset_univ C)
        exact le_csSup hS_bdd ⟨ℐ₁, hℐ₁, rfl⟩
    have hμ₀_B : μ₀.real B = v B := by
      rw [Measure.real_def, Measure.restrict_apply hB, Set.inter_eq_left.mpr hBA]
      exact extremalMeasure_real_of_mem_chain hv hℐ₁ hAB_mem.2
    have hmem : v B ∈ S := ⟨μ₀, hμ₀_mem, hμ₀_B.symm⟩
    exact le_antisymm (le_csSup hbdd hmem)
      (csSup_le ⟨v B, hmem⟩ fun r ⟨μ, hμ, hr⟩ ↦
        hr ▸ (mem_localLowerCore.mp hμ).2.2.2 B hB hBA)
  tfae_have 4 → 1 := by
    intro hlocal
    refine ⟨hv.isMonotoneCapacity, fun A B hA hB ↦ ?_⟩
    have hU := hA.union hB
    have hI := hA.inter hB
    by_cases hne : (localLowerCore v (A ∪ B)).Nonempty
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hrepI := hlocal (A ∪ B) (A ∩ B) hU hI (Set.inter_subset_left.trans Set.subset_union_left)
      let S := {r : ℝ | ∃ μ ∈ localLowerCore v (A ∪ B), r = μ.real (A ∩ B)}
      have hSne : S.Nonempty := by
        obtain ⟨μ, hμ⟩ := hne
        exact ⟨μ.real (A ∩ B), μ, hμ, rfl⟩
      have hlt : v (A ∩ B) - ε < sSup S := by rw [← hrepI]; linarith
      obtain ⟨r, ⟨μ, hμ, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSne hlt
      have hμ' := mem_localLowerCore.mp hμ
      have := hμ'.1
      have hμA : μ.real A ≤ v A := hμ'.2.2.2 A hA Set.subset_union_left
      have hμB : μ.real B ≤ v B := hμ'.2.2.2 B hB Set.subset_union_right
      have hμU : μ.real (A ∪ B) = v (A ∪ B) := hμ'.2.2.1
      have hadd := measureReal_union_add_inter (μ := μ) (s := A) hB
      linarith
    · have hrepU := hlocal (A ∪ B) (A ∪ B) hU hU Subset.rfl
      have hemp : {r : ℝ | ∃ μ ∈ localLowerCore v (A ∪ B), r = μ.real (A ∪ B)} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro μ hμ _; exact hne ⟨μ, hμ⟩
      rw [hemp, Real.sSup_empty] at hrepU
      have hvA : v A = 0 :=
        le_antisymm (hrepU ▸ hv.isMonotoneCapacity.mono hA hU Set.subset_union_left)
          (hv.isMonotoneCapacity.nonneg hA)
      have hvB : v B = 0 :=
        le_antisymm (hrepU ▸ hv.isMonotoneCapacity.mono hB hU Set.subset_union_right)
          (hv.isMonotoneCapacity.nonneg hB)
      have hvI : v (A ∩ B) = 0 := le_antisymm
        (hrepU ▸ hv.isMonotoneCapacity.mono hI hU
          (Set.inter_subset_left.trans Set.subset_union_left))
        (hv.isMonotoneCapacity.nonneg hI)
      linarith
  tfae_finish

/-! ### Duality and Corollary 2.8 (`\cora{totorder2modularvarrepbigcoreequiv}`) -/

/-- `dualCapacity` of a monotone capacity is monotone. -/
theorem isMonotoneCapacity_dualCapacity {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v) :
    IsMonotoneCapacity (dualCapacity v) := by
  refine ⟨by simp [dualCapacity_apply, hv.map_empty], fun A B hA hB hAB ↦ ?_⟩
  simp only [dualCapacity_apply, hv.map_empty, add_zero]
  linarith [hv.mono hB.compl hA.compl (Set.compl_subset_compl.mpr hAB)]

/-- Duality involution for monotone capacities (`v ∅ = 0`). -/
theorem dualCapacity_dualCapacity {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v) (A : Set Ω) :
    dualCapacity (dualCapacity v) A = v A := by
  simp [dualCapacity_apply, hv.map_empty]

/-- `dualCapacity` exchanges submodularity and supermodularity. -/
theorem isSubmodularCapacity_dualCapacity_iff {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v) :
    IsSubmodularCapacity (dualCapacity v) ↔ IsSupermodularCapacity v := by
  rw [isSupermodularCapacity_iff]
  constructor
  · intro hsub
    refine ⟨hv, fun A B hA hB ↦ ?_⟩
    have h := hsub.submodular hA.compl hB.compl
    simp only [dualCapacity_apply, hv.map_empty, add_zero, ← Set.compl_inter, ← Set.compl_union,
      compl_compl] at h
    linarith
  · intro hsup
    refine ⟨isMonotoneCapacity_dualCapacity hv, fun A B hA hB ↦ ?_⟩
    have h := hsup.2 hA.compl hB.compl
    simp only [dualCapacity_apply, hv.map_empty, add_zero, Set.compl_union, Set.compl_inter]
    linarith

/-- For a continuous capacity `v`, `dualCapacity v` is also continuous. -/
theorem isContinuousCapacity_dualCapacity {v : Set Ω → ℝ} (hv : IsContinuousCapacity v) :
    IsContinuousCapacity (dualCapacity v) := by
  have hdm : IsMonotoneCapacity (dualCapacity v) :=
    isMonotoneCapacity_dualCapacity hv.isMonotoneCapacity
  rw [isContinuousCapacity_iff_tendsto_zero hdm]
  intro ℐ hℐ s hs hanti hinter
  have hℐc : IsGeneratingChain (complChain ℐ) := isGeneratingChain_complChain hℐ
  let μ := extremalMeasure v hv (complChain ℐ) hℐc
  have := isFiniteMeasure_extremalMeasure hv hℐc
  have hμ_agree : ∀ I ∈ ℐ, μ.real I = dualCapacity v I := fun I hI ↦ by
    have hIc : Iᶜ ∈ complChain ℐ := mem_complChain.mpr ⟨I, hI, rfl⟩
    have hIm : MeasurableSet I := hℐ.measurableSet hI
    have hcomp := measureReal_compl (μ := μ) hIm.compl
    rw [compl_compl] at hcomp
    rw [hcomp, extremalMeasure_real_univ hv hℐc,
      extremalMeasure_real_of_mem_chain hv hℐc hIc, dualCapacity_apply,
      hv.isMonotoneCapacity.map_empty, add_zero]
  have hμ_alg : ∀ J ∈ generateSetAlgebra ℐ,
      chainPreMeasureReal (dualCapacity v) ℐ J = μ.real J := by
    intro J hJ
    rw [← chainAlgebraRep_eq_generateSetAlgebra hℐ, mem_chainAlgebraRep] at hJ
    rcases hJ with ⟨d⟩
    rw [chainPreMeasureReal_eq_sum hℐ (dualCapacity v) d]
    have hdisj : Pairwise (Disjoint on fun i : Fin d.n ↦ d.C i \ d.D i) := by
      intro i j hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hxi.2 (d.C_subset_D hij hxj.1)
      · exact hxj.2 (d.C_subset_D hji hxi.1)
    have hmeas_piece : ∀ i : Fin d.n, MeasurableSet (d.C i \ d.D i) := fun i ↦
      (hℐ.measurableSet (d.C_mem i)).diff (hℐ.measurableSet (d.D_mem i))
    conv_rhs => rw [← d.union_eq]
    rw [measureReal_iUnion_fintype hdisj hmeas_piece]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [measureReal_sdiff (μ := μ) (d.D_subset_C i) (hℐ.measurableSet (d.D_mem i)),
      hμ_agree _ (d.C_mem i), hμ_agree _ (d.D_mem i)]
  have hmeas_s : ∀ n, MeasurableSet (s n) := fun n ↦ by
    rw [← hℐ.generateFrom_eq, ← generateFrom_generateSetAlgebra_eq]
    exact MeasurableSpace.measurableSet_generateFrom (hs n)
  have htend : Tendsto (fun n ↦ μ.real (s n)) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
      (tendsto_measure_iInter_atTop (fun n ↦ (hmeas_s n).nullMeasurableSet) hanti
        ⟨0, measure_ne_top μ (s 0)⟩)
    rwa [hinter, measure_empty, ENNReal.toReal_zero] at h
  exact htend.congr fun n ↦ (hμ_alg (s n) (hs n)).symm

/-- Agreement of the extremal measure of `dualCapacity v` on `complChain ℐ` with the extremal
measure of `v` on `ℐ`. -/
theorem extremalMeasure_dualCapacity_complChain {v : Set Ω → ℝ} (hv : IsContinuousCapacity v)
    {ℐ : Set (Set Ω)} (hℐ : IsGeneratingChain ℐ) :
    extremalMeasure (dualCapacity v) (isContinuousCapacity_dualCapacity hv)
      (complChain ℐ) (isGeneratingChain_complChain hℐ) = extremalMeasure v hv ℐ hℐ := by
  have := isFiniteMeasure_extremalMeasure hv hℐ
  symm
  refine eq_extremalMeasure_of_real_eq (isContinuousCapacity_dualCapacity hv)
    (isGeneratingChain_complChain hℐ) ?_
  intro s hs
  rcases mem_complChain.mp hs with ⟨I, hI, rfl⟩
  rw [measureReal_compl (hℐ.measurableSet hI), extremalMeasure_real_univ hv hℐ,
    extremalMeasure_real_of_mem_chain hv hℐ hI, dualCapacity_apply, compl_compl,
    hv.isMonotoneCapacity.map_empty, add_zero]

/-- **Corollary 2.8** (`\cora{totorder2modularvarrepbigcoreequiv}`): convex-game (supermodular)
version of Theorem 2.7. -/
theorem supermodular_tfae (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ}
    (hv : IsContinuousCapacity v) :
    List.TFAE
      [ IsSupermodularCapacity v,
        ∀ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
          extremalMeasure v hv ℐ hℐ ∈ localUpperCore v Set.univ,
        ∀ A : Set Ω, MeasurableSet A →
          v A = sInf {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
            r = (extremalMeasure v hv ℐ hℐ).real A},
        ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B → B ⊆ A →
          v B = sInf {r : ℝ | ∃ μ ∈ localUpperCore v A, r = μ.real B} ] := by
  tfae_have 1 → 2 := by
    intro hsup ℐ hℐ
    have hd_sub : IsSubmodularCapacity (dualCapacity v) :=
      (isSubmodularCapacity_dualCapacity_iff hv.isMonotoneCapacity).mpr hsup
    have hd_cont : IsContinuousCapacity (dualCapacity v) :=
      isContinuousCapacity_dualCapacity hv
    have hd_core := extremalMeasure_mem_localLowerCore_of_submodular hX hd_cont hd_sub
      (isGeneratingChain_complChain hℐ)
    rw [extremalMeasure_dualCapacity_complChain hv hℐ, mem_localLowerCore] at hd_core
    have := isFiniteMeasure_extremalMeasure hv hℐ
    rw [mem_localUpperCore]
    refine ⟨inferInstance, by simp, extremalMeasure_real_univ hv hℐ, fun B hB _ ↦ ?_⟩
    have hle := hd_core.2.2.2 Bᶜ hB.compl (Set.subset_univ Bᶜ)
    rw [measureReal_compl hB, extremalMeasure_real_univ hv hℐ, dualCapacity_apply,
      compl_compl, hv.isMonotoneCapacity.map_empty, add_zero] at hle
    linarith
  tfae_have 2 → 3 := by
    intro hcore A hA
    obtain ⟨ℐ₀, hℐ₀⟩ := hX
    rw [mem_generatingChains] at hℐ₀
    let S : Set ℝ := {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      r = (extremalMeasure v hv ℐ hℐ).real A}
    have hbdd : BddBelow S := by
      refine ⟨v A, ?_⟩
      rintro r ⟨ℐ, hℐ, rfl⟩
      exact (mem_localUpperCore.mp (hcore ℐ hℐ)).2.2.2 A hA (Set.subset_univ A)
    have hmem : v A ∈ S :=
      ⟨insertSet ℐ₀ A, isGeneratingChain_insertSet hℐ₀ hA,
        (extremalMeasure_real_of_mem_chain hv (isGeneratingChain_insertSet hℐ₀ hA)
          (mem_insertSet_self hℐ₀ A)).symm⟩
    exact le_antisymm
      (le_csInf ⟨v A, hmem⟩ fun r ⟨ℐ, hℐ, hr⟩ ↦
        hr ▸ (mem_localUpperCore.mp (hcore ℐ hℐ)).2.2.2 A hA (Set.subset_univ A))
      (csInf_le hbdd hmem)
  tfae_have 3 → 4 := by
    intro hrep A B hA hB hBA
    obtain ⟨ℐ₀, hℐ₀⟩ := hX
    rw [mem_generatingChains] at hℐ₀
    let S : Set ℝ := {r : ℝ | ∃ μ ∈ localUpperCore v A, r = μ.real B}
    have hbdd : BddBelow S :=
      ⟨v B, by rintro r ⟨μ, hμ, rfl⟩; exact (mem_localUpperCore.mp hμ).2.2.2 B hB hBA⟩
    let ℐ₁ := insertSet (insertSet ℐ₀ A) B
    have hℐ₁ : IsGeneratingChain ℐ₁ :=
      isGeneratingChain_insertSet (isGeneratingChain_insertSet hℐ₀ hA) hB
    have hAB_mem := mem_insertSet_insertSet_of_subset hℐ₀ hBA
    let μ₀ := (extremalMeasure v hv ℐ₁ hℐ₁).restrict A
    have := isFiniteMeasure_extremalMeasure hv hℐ₁
    have hμ₀_mem : μ₀ ∈ localUpperCore v A := by
      rw [mem_localUpperCore]
      refine ⟨inferInstance, ?_, ?_, ?_⟩
      · rw [Measure.restrict_apply hA.compl, Set.compl_inter_self, measure_empty]
      · rw [Measure.real_def, Measure.restrict_apply hA, Set.inter_self]
        exact extremalMeasure_real_of_mem_chain hv hℐ₁ hAB_mem.1
      · intro C hC hCA
        rw [Measure.real_def, Measure.restrict_apply hC, Set.inter_eq_left.mpr hCA,
          ← Measure.real_def, hrep C hC]
        have hS_bdd : BddBelow {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
            r = (extremalMeasure v hv ℐ hℐ).real C} :=
          ⟨0, by rintro r ⟨ℐ, hℐ, rfl⟩; exact measureReal_nonneg⟩
        exact csInf_le hS_bdd ⟨ℐ₁, hℐ₁, rfl⟩
    have hμ₀_B : μ₀.real B = v B := by
      rw [Measure.real_def, Measure.restrict_apply hB, Set.inter_eq_left.mpr hBA]
      exact extremalMeasure_real_of_mem_chain hv hℐ₁ hAB_mem.2
    have hmem : v B ∈ S := ⟨μ₀, hμ₀_mem, hμ₀_B.symm⟩
    exact le_antisymm
      (le_csInf ⟨v B, hmem⟩ fun r ⟨μ, hμ, hr⟩ ↦
        hr ▸ (mem_localUpperCore.mp hμ).2.2.2 B hB hBA)
      (csInf_le hbdd hmem)
  tfae_have 4 → 1 := by
    intro hlocal
    rw [isSupermodularCapacity_iff]
    refine ⟨hv.isMonotoneCapacity, fun A B hA hB ↦ ?_⟩
    have hU := hA.union hB
    have hI := hA.inter hB
    by_cases hne : (localUpperCore v (A ∪ B)).Nonempty
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hrepI := hlocal (A ∪ B) (A ∩ B) hU hI (Set.inter_subset_left.trans Set.subset_union_left)
      let S := {r : ℝ | ∃ μ ∈ localUpperCore v (A ∪ B), r = μ.real (A ∩ B)}
      have hSne : S.Nonempty := by
        obtain ⟨μ, hμ⟩ := hne
        exact ⟨μ.real (A ∩ B), μ, hμ, rfl⟩
      have hlt : sInf S < v (A ∩ B) + ε := by rw [← hrepI]; linarith
      obtain ⟨r, ⟨μ, hμ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hSne hlt
      have hμ' := mem_localUpperCore.mp hμ
      have := hμ'.1
      have hμA : v A ≤ μ.real A := hμ'.2.2.2 A hA Set.subset_union_left
      have hμB : v B ≤ μ.real B := hμ'.2.2.2 B hB Set.subset_union_right
      have hμU : μ.real (A ∪ B) = v (A ∪ B) := hμ'.2.2.1
      have hadd := measureReal_union_add_inter (μ := μ) (s := A) hB
      linarith
    · have hrepU := hlocal (A ∪ B) (A ∪ B) hU hU Subset.rfl
      have hemp : {r : ℝ | ∃ μ ∈ localUpperCore v (A ∪ B), r = μ.real (A ∪ B)} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro μ hμ _; exact hne ⟨μ, hμ⟩
      rw [hemp, Real.sInf_empty] at hrepU
      have hvA : v A = 0 :=
        le_antisymm (hrepU ▸ hv.isMonotoneCapacity.mono hA hU Set.subset_union_left)
          (hv.isMonotoneCapacity.nonneg hA)
      have hvB : v B = 0 :=
        le_antisymm (hrepU ▸ hv.isMonotoneCapacity.mono hB hU Set.subset_union_right)
          (hv.isMonotoneCapacity.nonneg hB)
      have hvI : v (A ∩ B) = 0 := le_antisymm
        (hrepU ▸ hv.isMonotoneCapacity.mono hI hU
          (Set.inter_subset_left.trans Set.subset_union_left))
        (hv.isMonotoneCapacity.nonneg hI)
      linarith
  tfae_finish

end Section2

end Papers.arxiv_2509_11033
