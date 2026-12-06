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

public import PaperLib.MeasureTheory.Group.BraconnierModulus
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2506_14333.Boundedness

/-!
# Counterexamples for Non-`σ`-Finite Index Measures `μ`

Compiling counterexamples on `AddCircle (1 : ℝ)` demonstrating the necessity of `[SigmaFinite μ]`
in Theorem 2.4 (Theorem 4, `Bdd_Lq_Lp_arXiv.tex:174-239`) and Corollary 2.7 (Corollary 7,
`Bdd_Lq_Lp_arXiv.tex:280-286`) of A. R. Mirotin, *Boundedness of Hausdorff-type operators with
two-variable kernels on Lebesgue spaces* (`arXiv:2506.14333v1`):

* Take `G = AddCircle (1 : ℝ)` with normalized Haar probability measure
  `ν = AddCircle.haarAddCircle`, index space `(Ω, μ) = (AddCircle (1 : ℝ), Measure.count)` (which
  is not `σ`-finite), diagonal kernel `diagKernel u x = 1_{u = x}`, and identity automorphism
  family `idAutFamily u = 1` (with modulus `1`). For every `1 ≤ p ≤ q ≤ ∞` with `p ≠ ∞`, the mixed
  norm vanishes while `hausdorffOp` sends `1` to `1`, violating the `L^q → L^p` norm bound.
* At `p = q = ∞`, replacing `idAutFamily` by the measure-preserving shift
  `shiftAutFamily u x = x - u` and taking the `ν`-a.e. zero function `originIndicator` gives mixed
  norm `1`, input `L^∞` norm `0`, and output `1`, violating both the norm bound and descent to
  `L^∞` equivalence classes.

## Main declarations

* `Papers.arxiv_2506_14333.not_sigmaFinite_count_unitAddCircle`: counting measure on
  `AddCircle (1 : ℝ)` is not `σ`-finite.
* `Papers.arxiv_2506_14333.diagKernel`, `Papers.arxiv_2506_14333.measurable_diagKernel`,
  `Papers.arxiv_2506_14333.idAutFamily`, `Papers.arxiv_2506_14333.measurable_idAutFamily`,
  `Papers.arxiv_2506_14333.agreesWeaklyWith_idAutFamily`,
  `Papers.arxiv_2506_14333.counterexample_theorem24_without_sigmaFinite`.
* `Papers.arxiv_2506_14333.shiftAutFamily`, `Papers.arxiv_2506_14333.originIndicator`,
  `Papers.arxiv_2506_14333.counterexample_theorem24_top_top_without_sigmaFinite`.

## Source correspondence

* Section 2, Theorem 2.4 (`Bdd_Lq_Lp_arXiv.tex:174-239`) and Corollary 2.7
  (`Bdd_Lq_Lp_arXiv.tex:280-286`): `counterexample_theorem24_without_sigmaFinite`,
  `counterexample_theorem24_top_top_without_sigmaFinite`.
-/

public section

namespace Papers.arxiv_2506_14333

open MeasureTheory
open scoped Braconnier ENNReal NNReal Function

section NonSigmaFiniteCounterexample

private lemma haarAddCircle_singleton (x : AddCircle (1 : ℝ)) :
    (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) {x} = 0 := by
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) {x} = 0 := by
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 (measurableSet_singleton x)]
    have hsub : QuotientAddGroup.mk ⁻¹' ({x} : Set (AddCircle (1 : ℝ))) ∩
        Set.Ioc (0 : ℝ) (0 + 1) ⊆ {(AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)} := by
      intro t ⟨htx, htm⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at htx ⊢
      have hcoe : ((t : ℝ) : AddCircle (1 : ℝ)) =
          ((AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_equivIoc]
        exact htx
      have hmem : (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ) ∈ Set.Ioc (0 : ℝ) (0 + 1) :=
        (AddCircle.equivIoc (1 : ℝ) 0 x).2
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc htm hmem).mp hcoe
    exact measure_mono_null hsub Real.volume_singleton
  have hrel := congrArg (fun μ : Measure (AddCircle (1 : ℝ)) ↦ μ {x})
    (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))
  simp

private lemma not_countable_unitAddCircle : ¬ Countable (AddCircle (1 : ℝ)) := by
  intro hcnt
  have huniv_cnt : (Set.univ : Set (AddCircle (1 : ℝ))).Countable := Set.countable_univ
  have hzero : (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) Set.univ = 0 := by
    rw [← Set.biUnion_of_singleton (Set.univ : Set (AddCircle (1 : ℝ)))]
    exact (measure_biUnion_null_iff huniv_cnt).mpr fun x _ ↦ haarAddCircle_singleton x
  have hone : (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) Set.univ = 1 :=
    measure_univ
  rw [hzero] at hone
  exact zero_ne_one hone

/-- Counting measure on `AddCircle (1 : ℝ)` is not `σ`-finite because `AddCircle (1 : ℝ)` is
uncountable. -/
theorem not_sigmaFinite_count_unitAddCircle :
    ¬ SigmaFinite (Measure.count : Measure (AddCircle (1 : ℝ))) := by
  intro hσ
  have hfin : ∀ n : ℕ,
      (spanningSets (Measure.count : Measure (AddCircle (1 : ℝ))) n).Finite :=
    fun n ↦ Measure.count_apply_lt_top.mp (measure_spanningSets_lt_top _ n)
  have hcnt_union :
      (⋃ n : ℕ, spanningSets (Measure.count : Measure (AddCircle (1 : ℝ))) n).Countable :=
    Set.countable_iUnion fun n ↦ (hfin n).countable
  rw [iUnion_spanningSets] at hcnt_union
  exact not_countable_unitAddCircle (Set.countable_univ_iff.mp hcnt_union)

/-- Diagonal indicator kernel `(u, x) ↦ 1_{u = x}` on `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def diagKernel (u x : AddCircle (1 : ℝ)) : ℂ :=
  if u = x then 1 else 0

/-- Definitional unfolding of `diagKernel`. -/
theorem diagKernel_def :
    diagKernel = fun u x ↦ if u = x then (1 : ℂ) else 0 := by
  rfl

/-- Evaluation of `diagKernel`. -/
@[simp, grind =]
theorem diagKernel_apply (u x : AddCircle (1 : ℝ)) :
    diagKernel u x = if u = x then 1 else 0 := by
  rfl

/-- The uncurried diagonal kernel `Function.uncurry diagKernel` is Borel measurable on
`AddCircle (1 : ℝ) × AddCircle (1 : ℝ)`. -/
theorem measurable_diagKernel : Measurable (Function.uncurry diagKernel) := by
  have heq : Function.uncurry diagKernel =
      (Set.diagonal (AddCircle (1 : ℝ))).indicator (fun _ ↦ (1 : ℂ)) := by
    ext ⟨u, x⟩
    simp [Set.indicator]
  rw [heq]
  exact measurable_const.indicator isClosed_diagonal.measurableSet

/-- Constant identity automorphism family `u ↦ 1` on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
def idAutFamily : AddCircle (1 : ℝ) → (AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) :=
  fun _ ↦ 1

/-- Definitional unfolding of `idAutFamily`. -/
theorem idAutFamily_def :
    idAutFamily = fun _ ↦ (1 : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) := by
  rfl

/-- Evaluation of `idAutFamily`. -/
@[simp, grind =]
theorem idAutFamily_apply (u : AddCircle (1 : ℝ)) :
    idAutFamily u = 1 := by
  rfl

/-- The constant identity automorphism family `idAutFamily` is measurable into the Braconnier
Borel space. -/
theorem measurable_idAutFamily : Measurable idAutFamily :=
  measurable_const

/-- The identity automorphism family agrees weakly with counting measure and normalized Haar measure
on `AddCircle (1 : ℝ)` via the Haar modulus function. -/
theorem agreesWeaklyWith_idAutFamily :
    AgreesWeaklyWith (fun u x ↦ idAutFamily u x) Measure.count AddCircle.haarAddCircle
      AddCircle.haarAddCircle (fun u ↦ (addEquivAddHaarChar (idAutFamily u) : ℝ)) := by
  rw [agreesWeaklyWith_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hm : (fun u : AddCircle (1 : ℝ) ↦ (addEquivAddHaarChar (idAutFamily u) : ℝ)) =
        fun _ ↦ 1 := by
      ext u
      simp [addEquivAddHaarChar_one]
    rw [hm]
    exact measurable_const
  · intro u
    simp [addEquivAddHaarChar_one]
  · intro u E hE _
    have hid : (fun x : AddCircle (1 : ℝ) ↦ idAutFamily u x) ⁻¹' E = E := by
      ext x
      simp
    rw [hid, idAutFamily_apply, addEquivAddHaarChar_one, NNReal.coe_one, inv_one,
      ENNReal.ofReal_one, one_mul]
    exact ⟨hE, le_rfl⟩

private lemma eLpNorm_diagKernel_section_eq_zero (u : AddCircle (1 : ℝ)) (r : ℝ≥0∞) :
    eLpNorm (diagKernel u) r AddCircle.haarAddCircle = 0 := by
  have hae : diagKernel u =ᵐ[AddCircle.haarAddCircle] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : AddCircle (1 : ℝ) | diagKernel u x ≠ 0} ⊆ {u} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, diagKernel_apply, ne_eq] at hx
      by_contra hne
      have hne' : u ≠ x := fun h ↦ hne h.symm
      simp [hne'] at hx
    exact measure_mono_null hsub (haarAddCircle_singleton u)
  rw [eLpNorm_congr_ae hae, eLpNorm_zero]

private lemma eLpNorm_const_one_unitAddCircle {r : ℝ≥0∞} (hr : r ≠ 0) :
    eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) r AddCircle.haarAddCircle = 1 := by
  rw [eLpNorm_const (1 : ℂ) hr (IsProbabilityMeasure.ne_zero AddCircle.haarAddCircle),
    eNorm_one, one_mul, measure_univ, ENNReal.one_rpow]

private lemma hausdorffMixedNorm_diagKernel_count_eq_zero {p q : ℝ≥0∞} (hq_or : q ≠ ∞ ∨ p ≠ ∞) :
    hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle (fun _ ↦ 1) p q = 0 := by
  rcases eq_or_ne q ∞ with rfl | hq
  · have hptop : p ≠ ∞ := hq_or.resolve_left (by simp)
    rw [hausdorffMixedNorm_top_right _ _ _ _ hptop]
    simp_rw [eLpNorm_diagKernel_section_eq_zero _ p]
    exact lintegral_zero
  · rw [hausdorffMixedNorm_of_ne_top _ _ _ _ hq]
    simp_rw [eLpNorm_diagKernel_section_eq_zero _ (p * hausdorffExponentR p q), zero_mul]
    exact lintegral_zero

/-- Without `σ`-finiteness of `μ`, the mixed-norm boundedness theorem and its locally compact
group specialization fail for every `1 ≤ p ≤ q ≤ ∞` with `p ≠ ∞` on `G = AddCircle (1 : ℝ)`. -/
theorem counterexample_theorem24_without_sigmaFinite {p q : ℝ≥0∞}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hptop : p ≠ ∞) :
    CompactSpace (AddCircle (1 : ℝ)) ∧
      T2Space (AddCircle (1 : ℝ)) ∧
      SigmaCompactSpace (AddCircle (1 : ℝ)) ∧
      SecondCountableTopology (AddCircle (1 : ℝ)) ∧
      IsProbabilityMeasure (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) ∧
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).IsAddHaarMeasure ∧
      (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))).Regular ∧
      SigmaFinite (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) ∧
      ¬ SigmaFinite (Measure.count : Measure (AddCircle (1 : ℝ))) ∧
      Measurable (Function.uncurry diagKernel) ∧
      Measurable idAutFamily ∧
      Measurable (Function.uncurry fun u x ↦ idAutFamily u x) ∧
      AgreesWeaklyWith (fun u x ↦ idAutFamily u x) Measure.count AddCircle.haarAddCircle
        AddCircle.haarAddCircle (fun u ↦ (addEquivAddHaarChar (idAutFamily u) : ℝ)) ∧
      (fun u ↦ (addEquivAddHaarChar (idAutFamily u) : ℝ)) = (fun _ ↦ 1) ∧
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle (fun _ ↦ 1) p q = 0 ∧
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle
        (fun u ↦ (addEquivAddHaarChar (idAutFamily u) : ℝ)) p q = 0 ∧
      MemLp (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) q AddCircle.haarAddCircle ∧
      eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) q AddCircle.haarAddCircle = 1 ∧
      (∀ x : AddCircle (1 : ℝ),
        Integrable (fun u ↦ diagKernel u x *
            (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) (idAutFamily u x)) Measure.count ∧
          hausdorffOp diagKernel (fun u x ↦ idAutFamily u x) Measure.count
            (fun _ ↦ (1 : ℂ)) x = 1) ∧
      eLpNorm (hausdorffOp diagKernel (fun u x ↦ idAutFamily u x) Measure.count
        (fun _ ↦ (1 : ℂ))) p AddCircle.haarAddCircle = 1 ∧
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle (fun _ ↦ 1) p q *
          eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) q AddCircle.haarAddCircle <
        eLpNorm (hausdorffOp diagKernel (fun u x ↦ idAutFamily u x) Measure.count
          (fun _ ↦ (1 : ℂ))) p AddCircle.haarAddCircle := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  have hm_eq : (fun u : AddCircle (1 : ℝ) ↦ (addEquivAddHaarChar (idAutFamily u) : ℝ)) =
      fun _ ↦ 1 := by
    ext u
    simp [addEquivAddHaarChar_one]
  have hmix :
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle (fun _ ↦ 1) p q = 0 :=
    hausdorffMixedNorm_diagKernel_count_eq_zero (Or.inr hptop)
  have hmix_mod :
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle
        (fun u ↦ (addEquivAddHaarChar (idAutFamily u) : ℝ)) p q = 0 := by
    rwa [hm_eq]
  have hf_mem : MemLp (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) q AddCircle.haarAddCircle :=
    memLp_const 1
  have hf_norm : eLpNorm (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) q AddCircle.haarAddCircle = 1 :=
    eLpNorm_const_one_unitAddCircle hq0
  have hpoint : ∀ x : AddCircle (1 : ℝ),
      Integrable (fun u ↦ diagKernel u x *
          (fun _ : AddCircle (1 : ℝ) ↦ (1 : ℂ)) (idAutFamily u x)) Measure.count ∧
        hausdorffOp diagKernel (fun u x ↦ idAutFamily u x) Measure.count
          (fun _ ↦ (1 : ℂ)) x = 1 := by
    intro x
    have heq : (fun u : AddCircle (1 : ℝ) ↦ diagKernel u x * (1 : ℂ)) =
        ({x} : Set (AddCircle (1 : ℝ))).indicator (fun _ ↦ (1 : ℂ)) := by
      ext u
      by_cases hux : u = x
      · subst hux
        simp
      · simp [hux]
    have hint : Integrable (fun u ↦ diagKernel u x * (1 : ℂ)) Measure.count := by
      rw [heq, integrable_indicator_iff (measurableSet_singleton x)]
      exact integrableOn_const (by simp)
    refine ⟨hint, ?_⟩
    rw [hausdorffOp_apply]
    simp_rw [smul_eq_mul, heq, integral_indicator (measurableSet_singleton x), setIntegral_const,
      measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hop_eq : hausdorffOp diagKernel (fun u x ↦ idAutFamily u x) Measure.count
      (fun _ ↦ (1 : ℂ)) = fun _ ↦ 1 := by
    ext x
    exact (hpoint x).2
  have hop_norm : eLpNorm (hausdorffOp diagKernel (fun u x ↦ idAutFamily u x) Measure.count
      (fun _ ↦ (1 : ℂ))) p AddCircle.haarAddCircle = 1 := by
    rw [hop_eq]
    exact eLpNorm_const_one_unitAddCircle hp0
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, not_sigmaFinite_count_unitAddCircle,
    measurable_diagKernel, measurable_idAutFamily,
    measurable_uncurry_add_eval_of_measurable measurable_idAutFamily, agreesWeaklyWith_idAutFamily,
    hm_eq, hmix, hmix_mod, hf_mem, hf_norm, hpoint, hop_norm, ?_⟩
  rw [hmix, hf_norm, hop_norm, zero_mul]
  exact zero_lt_one

/-- Measure-preserving translation family `(u, x) ↦ x - u` on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftAutFamily (u x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  x - u

/-- Definitional unfolding of `shiftAutFamily`. -/
theorem shiftAutFamily_def :
    shiftAutFamily = fun u x ↦ x - u := by
  rfl

/-- Evaluation of `shiftAutFamily`. -/
@[simp, grind =]
theorem shiftAutFamily_apply (u x : AddCircle (1 : ℝ)) :
    shiftAutFamily u x = x - u := by
  rfl

/-- Indicator of the identity `0` on `AddCircle (1 : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def originIndicator (x : AddCircle (1 : ℝ)) : ℂ :=
  if x = 0 then 1 else 0

/-- Definitional unfolding of `originIndicator`. -/
theorem originIndicator_def :
    originIndicator = fun x ↦ if x = 0 then (1 : ℂ) else 0 := by
  rfl

/-- Evaluation of `originIndicator`. -/
@[simp, grind =]
theorem originIndicator_apply (x : AddCircle (1 : ℝ)) :
    originIndicator x = if x = 0 then 1 else 0 := by
  rfl

/-- At the endpoint `p = q = ∞`, omitting `σ`-finiteness of `μ` violates both the `L^∞ → L^∞`
bound and well-definedness on `L^∞` equivalence classes. -/
theorem counterexample_theorem24_top_top_without_sigmaFinite :
    ¬ SigmaFinite (Measure.count : Measure (AddCircle (1 : ℝ))) ∧
      Measurable (Function.uncurry diagKernel) ∧
      Measurable (Function.uncurry shiftAutFamily) ∧
      (∀ u : AddCircle (1 : ℝ),
        MeasurePreserving (shiftAutFamily u) AddCircle.haarAddCircle AddCircle.haarAddCircle) ∧
      AgreesWeaklyWith shiftAutFamily Measure.count AddCircle.haarAddCircle
        AddCircle.haarAddCircle (fun _ ↦ 1) ∧
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle (fun _ ↦ 1) ∞ ∞ = 1 ∧
      MemLp originIndicator ∞ AddCircle.haarAddCircle ∧
      originIndicator =ᵐ[AddCircle.haarAddCircle] 0 ∧
      eLpNorm originIndicator ∞ AddCircle.haarAddCircle = 0 ∧
      (∀ x : AddCircle (1 : ℝ),
        Integrable (fun u ↦ diagKernel u x * originIndicator (shiftAutFamily u x))
          Measure.count ∧
          hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator x = 1) ∧
      eLpNorm (hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator) ∞
        AddCircle.haarAddCircle = 1 ∧
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle (fun _ ↦ 1) ∞ ∞ *
          eLpNorm originIndicator ∞ AddCircle.haarAddCircle <
        eLpNorm (hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator) ∞
          AddCircle.haarAddCircle ∧
      ¬ (hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator =ᵐ[
          AddCircle.haarAddCircle]
        hausdorffOp diagKernel shiftAutFamily Measure.count (0 : AddCircle (1 : ℝ) → ℂ)) := by
  have hshift_meas : Measurable (Function.uncurry shiftAutFamily) :=
    (continuous_snd.sub continuous_fst).measurable
  have hshift_mp : ∀ u : AddCircle (1 : ℝ),
       MeasurePreserving (shiftAutFamily u) AddCircle.haarAddCircle AddCircle.haarAddCircle := by
    intro u
    have hfun : shiftAutFamily u = fun x : AddCircle (1 : ℝ) ↦ -u + x := by
      ext x
      simp [sub_eq_neg_add]
    rw [hfun]
    exact measurePreserving_add_left (AddCircle.haarAddCircle : Measure (AddCircle (1 : ℝ))) (-u)
  have hshift_agree : AgreesWeaklyWith shiftAutFamily Measure.count AddCircle.haarAddCircle
      AddCircle.haarAddCircle (fun _ ↦ 1) := by
    rw [agreesWeaklyWith_iff]
    refine ⟨measurable_const, fun _ ↦ zero_lt_one, fun u E hE _ ↦ ?_⟩
    have hmp := hshift_mp u
    refine ⟨hE.preimage hmp.measurable, ?_⟩
    rw [inv_one, ENNReal.ofReal_one, one_mul, hmp.measure_preimage hE.nullMeasurableSet]
  have hmix :
      hausdorffMixedNorm diagKernel Measure.count AddCircle.haarAddCircle (fun _ ↦ 1) ∞ ∞ = 1 := by
    rw [hausdorffMixedNorm_top_top]
    have hsec : ∀ x : AddCircle (1 : ℝ), ∫⁻ u, ‖diagKernel u x‖ₑ ∂Measure.count = 1 := by
      intro x
      have heq : (fun u : AddCircle (1 : ℝ) ↦ ‖diagKernel u x‖ₑ) =
          ({x} : Set (AddCircle (1 : ℝ))).indicator (fun _ ↦ 1) := by
        ext u
        by_cases hux : u = x
        · subst hux; simp
        · simp [hux]
      rw [heq, lintegral_indicator (measurableSet_singleton x), lintegral_const,
        Measure.restrict_apply_univ, Measure.count_singleton, mul_one]
    simp_rw [hsec]
    rw [eLpNormEssSup_const (1 : ℝ≥0∞) (IsProbabilityMeasure.ne_zero AddCircle.haarAddCircle)]
    simp
  have hf_ae : originIndicator =ᵐ[AddCircle.haarAddCircle] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : AddCircle (1 : ℝ) | originIndicator x ≠ 0} ⊆ {0} := by
      intro x hx
      simp only [Set.mem_ofPred_eq, originIndicator_apply, ne_eq] at hx
      by_contra hne
      rw [Set.mem_singleton_iff] at hne
      simp [hne] at hx
    exact measure_mono_null hsub (haarAddCircle_singleton 0)
  have hf_norm : eLpNorm originIndicator ∞ AddCircle.haarAddCircle = 0 := by
    rw [eLpNorm_congr_ae hf_ae, eLpNorm_zero]
  have hf_mem : MemLp originIndicator ∞ AddCircle.haarAddCircle := by
    rw [memLp_iff, hf_norm]
    exact ENNReal.zero_lt_top
  have hpoint : ∀ x : AddCircle (1 : ℝ),
      Integrable (fun u ↦ diagKernel u x * originIndicator (shiftAutFamily u x))
        Measure.count ∧
        hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator x = 1 := by
    intro x
    have heq : (fun u : AddCircle (1 : ℝ) ↦
          diagKernel u x * originIndicator (shiftAutFamily u x)) =
        ({x} : Set (AddCircle (1 : ℝ))).indicator (fun _ ↦ (1 : ℂ)) := by
      ext u
      by_cases hux : u = x
      · subst hux; simp
      · simp [hux]
    have hint : Integrable (fun u ↦ diagKernel u x * originIndicator (shiftAutFamily u x))
        Measure.count := by
      rw [heq, integrable_indicator_iff (measurableSet_singleton x)]
      exact integrableOn_const (by simp)
    refine ⟨hint, ?_⟩
    rw [hausdorffOp_apply]
    simp_rw [smul_eq_mul, heq, integral_indicator (measurableSet_singleton x), setIntegral_const,
      measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hop_eq : hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator =
      fun _ ↦ 1 := by
    ext x
    exact (hpoint x).2
  have hop_norm :
      eLpNorm (hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator) ∞
        AddCircle.haarAddCircle = 1 := by
    rw [hop_eq]
    exact eLpNorm_const_one_unitAddCircle ENNReal.top_ne_zero
  have hnot_ae : ¬ (hausdorffOp diagKernel shiftAutFamily Measure.count originIndicator =ᵐ[
      AddCircle.haarAddCircle]
      hausdorffOp diagKernel shiftAutFamily Measure.count (0 : AddCircle (1 : ℝ) → ℂ)) := by
    intro h
    have h0 : hausdorffOp diagKernel shiftAutFamily Measure.count (0 : AddCircle (1 : ℝ) → ℂ) =
        0 := by
      ext x
      simp [hausdorffOp_apply]
    rw [hop_eq, h0] at h
    have hfalse : ∀ᵐ x : AddCircle (1 : ℝ) ∂AddCircle.haarAddCircle, False := by
      filter_upwards [h] with x hx
      exact one_ne_zero hx
    rw [ae_iff] at hfalse
    have huniv : ({x : AddCircle (1 : ℝ) | ¬False} : Set (AddCircle (1 : ℝ))) = Set.univ := by
      ext x; simp
    rw [huniv, measure_univ] at hfalse
    exact one_ne_zero hfalse
  refine ⟨not_sigmaFinite_count_unitAddCircle, measurable_diagKernel, hshift_meas, hshift_mp,
    hshift_agree, hmix, hf_mem, hf_ae, hf_norm, hpoint, hop_norm, ?_, hnot_ae⟩
  rw [hmix, hf_norm, hop_norm, mul_zero]
  exact zero_lt_one

end NonSigmaFiniteCounterexample

end Papers.arxiv_2506_14333
