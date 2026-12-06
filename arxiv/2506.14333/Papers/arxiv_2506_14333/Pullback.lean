module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Boundedness of
   Hausdorff-type operators with two-variable kernels on Lebesgue spaces", arXiv:2506.14333v1,
   https://arxiv.org/abs/2506.14333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14333.Defs

/-!
# Pullback Integral and `L^q` Inequalities for Weakly Agreeing Families

Formalization of Lemma 2.3 (Lemma 3, `Bdd_Lq_Lp_arXiv.tex:140-145`, Eq. (4)) and its Bochner `L¹`,
`L^q` (`0 < q < ∞`), and `L^∞` companions from A. R. Mirotin, *Boundedness of Hausdorff-type
operators with two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`).

## Main declarations

* `Papers.arxiv_2506_14333.lintegral_comp_le_of_agreesWeaklyWith`: extended nonnegative pullback
  inequality for `g : S' → ℝ≥0∞`.
* `Papers.arxiv_2506_14333.integral_comp_le_of_agreesWeaklyWith`: Bochner `L¹` pullback
  inequality for nonnegative `ν'`-integrable functions.
* `Papers.arxiv_2506_14333.eLpNorm_comp_le_of_agreesWeaklyWith` and
  `Papers.arxiv_2506_14333.memLp_comp_of_agreesWeaklyWith`: `L^q` (`0 < q < ∞`) seminorm bound
  and membership preservation.
* `Papers.arxiv_2506_14333.eLpNorm_top_comp_le_of_agreesWeaklyWith` and
  `Papers.arxiv_2506_14333.memLp_top_comp_of_agreesWeaklyWith`: `L^∞` seminorm bound and
  membership preservation for measurable sections `A u`.

## Source correspondence

* Section 2, Lemma 2.3 (Lemma 3, `Bdd_Lq_Lp_arXiv.tex:140-145`, Eq. (4)):
  `lintegral_comp_le_of_agreesWeaklyWith`, `integral_comp_le_of_agreesWeaklyWith`,
  `memLp_comp_of_agreesWeaklyWith`, `eLpNorm_comp_le_of_agreesWeaklyWith`,
  `eLpNorm_top_comp_le_of_agreesWeaklyWith`, and `memLp_top_comp_of_agreesWeaklyWith`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped ENNReal NNReal

section PullbackLemmas

variable {Ω S S' : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
  {A : Ω → S → S'} {μ : Measure Ω} {ν : Measure S} {ν' : Measure S'} {m : Ω → ℝ}

/-- Extended nonnegative pullback inequality for a weakly agreeing family `A`: if `g : S' → ℝ≥0∞`
is measurable with `∫⁻ x', g x' ∂ν' < ⊤`, then `x ↦ g (A u x)` is measurable and
`∫⁻ x, g (A u x) ∂ν ≤ ENNReal.ofReal (m u)⁻¹ * ∫⁻ x', g x' ∂ν'`. -/
theorem lintegral_comp_le_of_agreesWeaklyWith (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω)
    {g : S' → ℝ≥0∞} (hg : Measurable g) (hg_fin : ∫⁻ x', g x' ∂ν' < ⊤) :
    Measurable (fun x ↦ g (A u x)) ∧
      ∫⁻ x, g (A u x) ∂ν ≤ ENNReal.ofReal (m u)⁻¹ * ∫⁻ x', g x' ∂ν' := by
  classical
  let s : ℕ → SimpleFunc S' ℝ≥0∞ := SimpleFunc.eapprox g
  have hpre_meas (n : ℕ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ∈ (s n).range) :
      MeasurableSet (A u ⁻¹' ((s n) ⁻¹' {c})) ∧
        ν (A u ⁻¹' ((s n) ⁻¹' {c})) ≤ ENNReal.ofReal (m u)⁻¹ * ν' ((s n) ⁻¹' {c}) := by
    have hE_meas : MeasurableSet ((s n) ⁻¹' {c}) := (s n).measurableSet_preimage {c}
    have hmul_le : c * ν' ((s n) ⁻¹' {c}) ≤ (s n).lintegral ν' := by
      simpa [SimpleFunc.lintegral] using
        Finset.single_le_sum (f := fun y ↦ y * ν' ((s n) ⁻¹' {y}))
          (fun y _ ↦ zero_le) hc
    have hmul_lt : c * ν' ((s n) ⁻¹' {c}) < ⊤ :=
      (hmul_le.trans (lintegral_eapprox_le_lintegral hg n)).trans_lt hg_fin
    have hE_fin : ν' ((s n) ⁻¹' {c}) < ⊤ := by
      by_contra htop
      have htop' : ν' ((s n) ⁻¹' {c}) = ⊤ := top_le_iff.mp (not_lt.mp htop)
      rw [htop', ENNReal.mul_top hc0] at hmul_lt
      exact lt_irrefl ⊤ hmul_lt
    exact ⟨h.measurable_preimage u hE_meas hE_fin, h.measure_preimage_le u hE_meas hE_fin⟩
  have hsing_meas (n : ℕ) (c : ℝ≥0∞) :
      MeasurableSet ((fun x ↦ s n (A u x)) ⁻¹' {c}) := by
    by_cases hc : c ∈ (s n).range
    · by_cases hc0 : c = 0
      · subst hc0
        have heq : (fun x ↦ s n (A u x)) ⁻¹' {0} =
            (⋃ y ∈ (s n).range.erase 0, A u ⁻¹' ((s n) ⁻¹' {y}))ᶜ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
            Set.mem_iUnion, Finset.mem_erase, ne_eq, exists_prop, not_exists, not_and]
          constructor
          · intro hx y hy hxy
            exact hy.1 (hxy.symm.trans hx)
          · intro hne
            by_contra hx0
            exact hne (s n (A u x)) ⟨hx0, (s n).mem_range_self (A u x)⟩ rfl
        rw [heq]
        refine MeasurableSet.compl (Finset.measurableSet_biUnion _ fun y hy ↦ ?_)
        rw [Finset.mem_erase] at hy
        exact (hpre_meas n hy.1 hy.2).1
      · exact (hpre_meas n hc0 hc).1
    · have heq : (fun x ↦ s n (A u x)) ⁻¹' {c} = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hxc
        exact hc (hxc ▸ (s n).mem_range_self (A u x))
      rw [heq]
      exact MeasurableSet.empty
  have hs_meas (n : ℕ) : Measurable (fun x ↦ s n (A u x)) := by
    intro B _
    have heq : (fun x ↦ s n (A u x)) ⁻¹' B =
        ⋃ c ∈ (s n).range.filter (· ∈ B), (fun x ↦ s n (A u x)) ⁻¹' {c} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
        Set.mem_singleton_iff, exists_prop]
      constructor
      · intro hx
        exact ⟨s n (A u x), ⟨(s n).mem_range_self (A u x), hx⟩, rfl⟩
      · rintro ⟨c, ⟨_, hcB⟩, hxc⟩
        rwa [hxc]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun c _ ↦ hsing_meas n c
  have hg_comp_eq : (fun x ↦ g (A u x)) = fun x ↦ ⨆ n, s n (A u x) := by
    ext x
    exact (SimpleFunc.iSup_eapprox_apply hg (A u x)).symm
  have hg_comp_meas : Measurable (fun x ↦ g (A u x)) := by
    rw [hg_comp_eq]
    exact Measurable.iSup hs_meas
  refine ⟨hg_comp_meas, ?_⟩
  rw [hg_comp_eq,
    lintegral_iSup hs_meas (fun i j hij x ↦ SimpleFunc.monotone_eapprox g hij (A u x))]
  refine iSup_le fun n ↦ ?_
  have hs_sum : (fun x ↦ s n (A u x)) =
      fun x ↦ ∑ c ∈ (s n).range.erase 0, (A u ⁻¹' ((s n) ⁻¹' {c})).indicator (fun _ ↦ c) x := by
    ext x
    by_cases h0 : s n (A u x) = 0
    · rw [h0]
      symm
      refine Finset.sum_eq_zero fun c hc ↦ ?_
      rw [Finset.mem_erase] at hc
      rw [Set.indicator_of_notMem]
      simp [h0, Ne.symm hc.1]
    · rw [Finset.sum_eq_single (s n (A u x))]
      · rw [Set.indicator_of_mem rfl]
      · intro c hc hne
        rw [Set.indicator_of_notMem]
        simp [Ne.symm hne]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_erase.mpr ⟨h0, (s n).mem_range_self (A u x)⟩)
  rw [hs_sum, lintegral_finsetSum _ fun c hc ↦ ?_]
  · calc
      ∑ c ∈ (s n).range.erase 0, ∫⁻ x, (A u ⁻¹' ((s n) ⁻¹' {c})).indicator (fun _ ↦ c) x ∂ν
          = ∑ c ∈ (s n).range.erase 0, c * ν (A u ⁻¹' ((s n) ⁻¹' {c})) := by
            refine Finset.sum_congr rfl fun c hc ↦ ?_
            rw [Finset.mem_erase] at hc
            rw [lintegral_indicator (hpre_meas n hc.1 hc.2).1, lintegral_const,
              Measure.restrict_apply_univ]
      _ ≤ ∑ c ∈ (s n).range.erase 0, c * (ENNReal.ofReal (m u)⁻¹ * ν' ((s n) ⁻¹' {c})) := by
            refine Finset.sum_le_sum fun c hc ↦ ?_
            rw [Finset.mem_erase] at hc
            gcongr
            exact (hpre_meas n hc.1 hc.2).2
      _ = ENNReal.ofReal (m u)⁻¹ * ∑ c ∈ (s n).range.erase 0, c * ν' ((s n) ⁻¹' {c}) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ ≤ ENNReal.ofReal (m u)⁻¹ * (s n).lintegral ν' := by
            gcongr
            simp only [SimpleFunc.lintegral]
            exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      _ ≤ ENNReal.ofReal (m u)⁻¹ * ∫⁻ x', g x' ∂ν' := by
            gcongr
            exact lintegral_eapprox_le_lintegral hg n
  · rw [Finset.mem_erase] at hc
    exact measurable_const.indicator (hpre_meas n hc.1 hc.2).1

/-- Bochner `L¹` pullback inequality for a nonnegative integrable function under a weakly agreeing
family `A`. -/
theorem integral_comp_le_of_agreesWeaklyWith (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω)
    {g : S' → ℝ} (hg : Integrable g ν') (hg_nn : ∀ᵐ x' ∂ν', 0 ≤ g x') :
    Integrable (fun x ↦ g (A u x)) ν ∧
      ∫ x, g (A u x) ∂ν ≤ (m u)⁻¹ * ∫ x', g x' ∂ν' := by
  let g' : S' → ℝ := hg.aestronglyMeasurable.mk g
  have hg_eq : g =ᵐ[ν'] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.measurable_mk
  let gpos : S' → ℝ≥0∞ := fun x' ↦ ENNReal.ofReal (g' x')
  have hgpos_meas : Measurable gpos := ENNReal.measurable_ofReal.comp hg'_meas
  have hgpos_ae : ∀ᵐ x' ∂ν', gpos x' = ‖g x'‖ₑ := by
    filter_upwards [hg_eq, hg_nn] with x' hx' hnn
    dsimp only [gpos]
    rw [← hx', Real.eNorm_of_nonneg hnn]
  have hgpos_int_eq : ∫⁻ x', gpos x' ∂ν' = ∫⁻ x', ‖g x'‖ₑ ∂ν' :=
    lintegral_congr_ae hgpos_ae
  have hgpos_fin : ∫⁻ x', gpos x' ∂ν' < ⊤ := by
    rw [hgpos_int_eq]
    exact hg.hasFiniteIntegral
  obtain ⟨hgpos_comp_meas, hgpos_comp_le⟩ :=
    lintegral_comp_le_of_agreesWeaklyWith h u hgpos_meas hgpos_fin
  let N' : Set S' := {x' | g x' ≠ g' x' ∨ g x' < 0}
  have hN'_null : ν' N' = 0 := by
    have hsub : N' ⊆ {x' | ¬ (g x' = g' x' ∧ 0 ≤ g x')} := by
      intro x' hx'
      simp only [N', Set.mem_ofPred_eq, not_and, not_le] at hx' ⊢
      rcases hx' with hne | hlt
      · intro heq
        exact absurd heq hne
      · intro _
        exact hlt
    exact measure_mono_null hsub (ae_iff.mp (hg_eq.and hg_nn))
  have hNu_null : ν (A u ⁻¹' N') = 0 := h.measure_preimage_eq_zero u hN'_null
  have hNu_ae : ∀ᵐ x ∂ν, g (A u x) = g' (A u x) ∧ 0 ≤ g (A u x) := by
    have hsub : {x | ¬ (g (A u x) = g' (A u x) ∧ 0 ≤ g (A u x))} ⊆ A u ⁻¹' N' := by
      intro x hx
      simp only [Set.mem_preimage, N', Set.mem_ofPred_eq, not_and, not_le] at hx ⊢
      by_cases h1 : g (A u x) = g' (A u x)
      · exact Or.inr (hx h1)
      · exact Or.inl h1
    exact ae_iff.mpr (measure_mono_null hsub hNu_null)
  have hcomp_ae : (fun x ↦ g (A u x)) =ᵐ[ν] fun x ↦ (gpos (A u x)).toReal := by
    filter_upwards [hNu_ae] with x ⟨hx1, hx2⟩
    simp [gpos, ← hx1, ENNReal.toReal_ofReal hx2]
  have hcomp_nn : ∀ᵐ x ∂ν, 0 ≤ g (A u x) := hNu_ae.mono fun _ h ↦ h.2
  have hcomp_asm : AEStronglyMeasurable (fun x ↦ g (A u x)) ν :=
    hgpos_comp_meas.ennreal_toReal.aestronglyMeasurable.congr hcomp_ae.symm
  have hcomp_enorm_ae : (fun x ↦ ‖g (A u x)‖ₑ) =ᵐ[ν] fun x ↦ gpos (A u x) := by
    filter_upwards [hcomp_nn, hcomp_ae] with x hx_nn hx_eq
    rw [Real.eNorm_of_nonneg hx_nn, hx_eq, ENNReal.ofReal_toReal (ENNReal.ofReal_lt_top.ne)]
  have hcomp_hfi : HasFiniteIntegral (fun x ↦ g (A u x)) ν := by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hcomp_enorm_ae]
    exact hgpos_comp_le.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgpos_fin)
  have hcomp_int : Integrable (fun x ↦ g (A u x)) ν := ⟨hcomp_asm, hcomp_hfi⟩
  refine ⟨hcomp_int, ?_⟩
  have h_rhs_nonneg : 0 ≤ (m u)⁻¹ * ∫ x', g x' ∂ν' :=
    mul_nonneg (inv_nonneg.mpr (h.pos u).le) (integral_nonneg_of_ae hg_nn)
  rw [← ENNReal.ofReal_le_ofReal_iff h_rhs_nonneg,
    ofReal_integral_eq_lintegral_ofReal hcomp_int hcomp_nn,
    ENNReal.ofReal_mul (inv_nonneg.mpr (h.pos u).le),
    ofReal_integral_eq_lintegral_ofReal hg hg_nn]
  have h_lhs_eq : ∫⁻ x, ENNReal.ofReal (g (A u x)) ∂ν = ∫⁻ x, gpos (A u x) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hcomp_nn, hcomp_ae] with x hx_nn hx_eq
    rw [hx_eq, ENNReal.ofReal_toReal ENNReal.ofReal_lt_top.ne]
  have h_rhs_eq : ∫⁻ x', ENNReal.ofReal (g x') ∂ν' = ∫⁻ x', gpos x' ∂ν' := by
    refine lintegral_congr_ae ?_
    filter_upwards [hg_eq] with x' hx'
    simp [gpos, hx']
  rw [h_lhs_eq, h_rhs_eq]
  exact hgpos_comp_le

/-- Helper proving `AEStronglyMeasurable (fun x ↦ f (A u x)) ν` when `MemLp f q ν'` with
`0 < q < ∞`. -/
private theorem aestronglyMeasurable_comp_of_memLp {V : Type*} [NormedAddCommGroup V]
    (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {f : S' → V} (hf : MemLp f q ν') :
    AEStronglyMeasurable (fun x ↦ f (A u x)) ν := by
  classical
  borelize V
  let f' : S' → V := hf.aestronglyMeasurable.mk f
  have hf_eq : f =ᵐ[ν'] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf'_meas : Measurable f' := hf.aestronglyMeasurable.measurable_mk
  have hf'_mem : MemLp f' q ν' := hf.ae_eq hf_eq
  have : TopologicalSpace.SeparableSpace (Set.range f' ∪ {0} : Set V) :=
    hf'_sm.separableSpace_range_union_singleton
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  let s : ℕ → SimpleFunc S' V := SimpleFunc.approxOn f' hf'_meas (Set.range f' ∪ {0}) 0 (by simp)
  have hs_sm (n : ℕ) : StronglyMeasurable (fun x ↦ s n (A u x)) := by
    have hs_mem : MemLp (s n) q ν' := SimpleFunc.memLp_approxOn_range hf'_meas hf'_mem n
    have hs_int_fin : ∫⁻ x', ‖s n x'‖ₑ ^ q.toReal ∂ν' < ⊤ :=
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq hs_mem
    have hpre_meas {v : V} (hv0 : v ≠ 0) (hv : v ∈ (s n).range) :
        MeasurableSet (A u ⁻¹' ((s n) ⁻¹' {v})) := by
      have hE_meas : MeasurableSet ((s n) ⁻¹' {v}) := (s n).measurableSet_preimage {v}
      have hv_pos : (0 : ℝ≥0∞) < ‖v‖ₑ ^ q.toReal :=
        ENNReal.rpow_pos (eNorm_pos.mpr hv0) eNorm_ne_top
      have hmul_le : ‖v‖ₑ ^ q.toReal * ν' ((s n) ⁻¹' {v}) ≤
          ∫⁻ x', ‖s n x'‖ₑ ^ q.toReal ∂ν' := by
        calc
          ‖v‖ₑ ^ q.toReal * ν' ((s n) ⁻¹' {v})
              = ∫⁻ x' in (s n) ⁻¹' {v}, ‖v‖ₑ ^ q.toReal ∂ν' := by
                rw [setLIntegral_const]
          _ = ∫⁻ x' in (s n) ⁻¹' {v}, ‖s n x'‖ₑ ^ q.toReal ∂ν' := by
                refine setLIntegral_congr_fun hE_meas fun x' hx' ↦ ?_
                simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx'
                rw [hx']
          _ ≤ ∫⁻ x', ‖s n x'‖ₑ ^ q.toReal ∂ν' := setLIntegral_le_lintegral _ _
      have hE_fin : ν' ((s n) ⁻¹' {v}) < ⊤ := by
        have hmul_lt := hmul_le.trans_lt hs_int_fin
        by_contra htop
        have htop' : ν' ((s n) ⁻¹' {v}) = ⊤ := top_le_iff.mp (not_lt.mp htop)
        rw [htop', ENNReal.mul_top hv_pos.ne'] at hmul_lt
        exact lt_irrefl ⊤ hmul_lt
      exact h.measurable_preimage u hE_meas hE_fin
    have hs_eq_sum : (fun x ↦ s n (A u x)) =
        fun x ↦ ∑ v ∈ (s n).range.erase 0, (A u ⁻¹' ((s n) ⁻¹' {v})).indicator (fun _ ↦ v) x := by
      ext x
      by_cases h0 : s n (A u x) = 0
      · rw [h0]
        symm
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [Finset.mem_erase] at hv
        rw [Set.indicator_of_notMem]
        simp [h0, Ne.symm hv.1]
      · rw [Finset.sum_eq_single (s n (A u x))]
        · rw [Set.indicator_of_mem rfl]
        · intro v hv hne
          rw [Set.indicator_of_notMem]
          simp [Ne.symm hne]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_erase.mpr ⟨h0, (s n).mem_range_self (A u x)⟩)
    rw [hs_eq_sum]
    refine Finset.stronglyMeasurable_fun_sum ((s n).range.erase 0) fun v hv ↦ ?_
    rw [Finset.mem_erase] at hv
    exact stronglyMeasurable_const.indicator (hpre_meas hv.1 hv.2)
  have hf'_comp_sm : StronglyMeasurable (fun x ↦ f' (A u x)) := by
    refine stronglyMeasurable_of_tendsto Filter.atTop hs_sm (tendsto_pi_nhds.mpr fun x ↦ ?_)
    exact SimpleFunc.tendsto_approxOn hf'_meas (y₀ := (0 : V)) (by simp)
      (subset_closure (Set.mem_union_left {0} (Set.mem_range_self (A u x))))
  have hNu_null : ν (A u ⁻¹' {x' | f x' ≠ f' x'}) = 0 :=
    h.measure_preimage_eq_zero u (ae_iff.mp hf_eq)
  have hcomp_ae : (fun x ↦ f (A u x)) =ᵐ[ν] fun x ↦ f' (A u x) := by
    rw [Filter.EventuallyEq, ae_iff]
    exact hNu_null
  exact hf'_comp_sm.aestronglyMeasurable.congr hcomp_ae.symm

/-- `L^q` seminorm pullback inequality for `0 < q < ∞` under a weakly agreeing family `A`:
`eLpNorm (fun x ↦ f (A u x)) q ν ≤ ENNReal.ofReal (m u ^ (-(1 / q.toReal))) * eLpNorm f q ν'`. -/
theorem eLpNorm_comp_le_of_agreesWeaklyWith {V : Type*} [NormedAddCommGroup V]
    (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {f : S' → V} :
    eLpNorm (fun x ↦ f (A u x)) q ν ≤
      ENNReal.ofReal (m u ^ (-(1 / q.toReal))) * eLpNorm f q ν' := by
  by_cases hf : MemLp f q ν'
  · borelize V
    have hcomp_asm : AEStronglyMeasurable (fun x ↦ f (A u x)) ν :=
      aestronglyMeasurable_comp_of_memLp h u hq0 hq hf
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    let f' : S' → V := hf.aestronglyMeasurable.mk f
    have hf_eq : f =ᵐ[ν'] f' := hf.aestronglyMeasurable.ae_eq_mk
    have hf'_meas : Measurable f' := hf.aestronglyMeasurable.measurable_mk
    have hf'_mem : MemLp f' q ν' := hf.ae_eq hf_eq
    have hg_meas : Measurable (fun x' ↦ ‖f' x'‖ₑ ^ q.toReal) :=
      (hf'_meas.eNorm).pow_const q.toReal
    have hg_fin : ∫⁻ x', ‖f' x'‖ₑ ^ q.toReal ∂ν' < ⊤ :=
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hq0 hq hf'_mem
    obtain ⟨_, hg_le⟩ := lintegral_comp_le_of_agreesWeaklyWith h u hg_meas hg_fin
    have hNu_null : ν (A u ⁻¹' {x' | f x' ≠ f' x'}) = 0 :=
      h.measure_preimage_eq_zero u (ae_iff.mp hf_eq)
    have hcomp_ae : (fun x ↦ f (A u x)) =ᵐ[ν] fun x ↦ f' (A u x) := by
      rw [Filter.EventuallyEq, ae_iff]
      exact hNu_null
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hcomp_asm,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hf.aestronglyMeasurable]
    have h_lhs : ∫⁻ x, ‖f (A u x)‖ₑ ^ q.toReal ∂ν = ∫⁻ x, ‖f' (A u x)‖ₑ ^ q.toReal ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hcomp_ae] with x hx
      rw [hx]
    have h_rhs : ∫⁻ x', ‖f x'‖ₑ ^ q.toReal ∂ν' = ∫⁻ x', ‖f' x'‖ₑ ^ q.toReal ∂ν' := by
      refine lintegral_congr_ae ?_
      filter_upwards [hf_eq] with x' hx'
      rw [hx']
    rw [h_lhs, h_rhs]
    calc
      (∫⁻ x, ‖f' (A u x)‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal)
          ≤ (ENNReal.ofReal (m u)⁻¹ * ∫⁻ x', ‖f' x'‖ₑ ^ q.toReal ∂ν') ^ (1 / q.toReal) :=
            ENNReal.rpow_le_rpow hg_le (by positivity)
      _ = (ENNReal.ofReal (m u)⁻¹) ^ (1 / q.toReal) *
            (∫⁻ x', ‖f' x'‖ₑ ^ q.toReal ∂ν') ^ (1 / q.toReal) :=
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (m u ^ (-(1 / q.toReal))) *
            (∫⁻ x', ‖f' x'‖ₑ ^ q.toReal ∂ν') ^ (1 / q.toReal) := by
            congr 1
            rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (h.pos u).le) (by positivity),
              Real.inv_rpow (h.pos u).le, Real.rpow_neg (h.pos u).le]
  · have htop : eLpNorm f q ν' = ⊤ := by
      by_contra hne
      exact hf (lt_top_iff_ne_top.mpr hne)
    have hpow_pos : 0 < m u ^ (-(1 / q.toReal)) := Real.rpow_pos_of_pos (h.pos u) _
    have hcoeff_ne : ENNReal.ofReal (m u ^ (-(1 / q.toReal))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr hpow_pos).ne'
    rw [htop, ENNReal.mul_top hcoeff_ne]
    exact le_top

/-- Precomposition by `A u` preserves `L^q` membership for `0 < q < ∞` when `A` agrees weakly
with `ν` and `ν'`. -/
theorem memLp_comp_of_agreesWeaklyWith {V : Type*} [NormedAddCommGroup V]
    (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    {f : S' → V} (hf : MemLp f q ν') :
    MemLp (fun x ↦ f (A u x)) q ν :=
  (eLpNorm_comp_le_of_agreesWeaklyWith h u hq0 hq).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- `L^∞` seminorm pullback inequality for a measurable map `A u` belonging to a weakly agreeing
family. -/
theorem eLpNorm_top_comp_le_of_agreesWeaklyWith {V : Type*} [TopologicalSpace V] [ENorm V]
    (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) (hA : Measurable (A u)) {f : S' → V} :
    eLpNorm (fun x ↦ f (A u x)) ∞ ν ≤ eLpNorm f ∞ ν' := by
  change eLpNorm (f ∘ A u) ∞ ν ≤ eLpNorm f ∞ ν'
  by_cases hf : AEStronglyMeasurable f ν'
  · have hqmp : QuasiMeasurePreserving (A u) ν ν' := h.quasiMeasurePreserving u hA
    rw [eLpNorm_exponent_top (hf.comp_quasiMeasurePreserving hqmp), eLpNorm_exponent_top hf]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (hqmp.ae ae_le_eLpNormEssSup)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

/-- Precomposition by a measurable map `A u` from a weakly agreeing family preserves `L^∞`
membership. -/
theorem memLp_top_comp_of_agreesWeaklyWith {V : Type*} [TopologicalSpace V] [ENorm V]
    (h : AgreesWeaklyWith A μ ν ν' m) (u : Ω) (hA : Measurable (A u)) {f : S' → V}
    (hf : MemLp f ∞ ν') :
    MemLp (fun x ↦ f (A u x)) ∞ ν :=
  (eLpNorm_top_comp_le_of_agreesWeaklyWith h u hA).trans_lt hf

end PullbackLemmas

end Papers.arxiv_2506_14333
