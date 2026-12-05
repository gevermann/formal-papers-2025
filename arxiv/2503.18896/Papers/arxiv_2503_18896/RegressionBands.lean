module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Delong, Selim Gatti, Mario V.
   Wüthrich, "Calibration Bands for Mean Estimates within the Exponential Dispersion Family",
   arXiv:2503.18896, https://arxiv.org/abs/2503.18896. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2503_18896.CalibrationBands
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Conditional EDF Regression Modeling and Calibration Bands
Conditional Exponential Dispersion Family (EDF) regression modeling and simultaneous finite-sample
regression calibration bands on a measurable feature space `X` for `arXiv:2503.18896` under
standard Lean axioms.
## Main declarations
* `ExponentialDispersionFamily.trueMeanFun`, `edfKernel`, `HasCondEDFLaw`,
  `trueMeanFun_ae_eq_condExp`: true regression mean `μ*(x) = κ'(θ(x))`, conditional EDF Markov
  kernel, and `P`-a.s. conditional expectation identity.
* `ExponentialDispersionFamily.IsRankingVersion`, `IsRegularCondProb`,
  `isRegularCondProb_condDistrib`, `ExponentialDispersionFamily.ae_condProb_sample_disintegration`:
  ranking versions, regular conditional probabilities, and sample disintegration.
* `sortingPerm`, `ExponentialDispersionFamily.regressionLowerBand`, `regressionUpperBand`,
  `regressionBand_condCoverage`, `regressionBand_coverage`, `regressionBand_ae_trueMean_coverage`,
  `exists_regressionBand_coverage_counterexample`: regression calibration bands, `1 - α` coverage
  (everywhere for range-bounded `μ_ver` and `μX`-a.e. for `trueMeanFun`), and sharpness witness.
## Source correspondence
* Section 6.1, `\label{mean function}`, `\label{true mean function}` (lines 635–657):
  `trueMeanFun`, `trueMeanFun_mem_meanSpace`, `trueMeanFun_le_iff`, `edfKernel`, `HasCondEDFLaw`,
  `integrable_resp_of_hasCondEDFLaw`, `trueMeanFun_ae_eq_condExp`.
* Section 6.2, `\label{ranking pi}`, `\label{ass reg cond prob}`, `\label{tower prop integral}`
  (lines 665–715): `IsRankingVersion`, `isRankingVersion_trueMeanFun`,
  `IsRankingVersion.affine_pos`, `isRankingVersion_iff_exists_monotoneOn`,
  `IsRankingVersion.measurable_comap`, `IsRegularCondProb`,
  `IsRegularCondProb.measure_eq_lintegral`,
  `IsRegularCondProb.measureReal_eq_integral`, `isRegularCondProb_condDistrib`,
  `ae_condProb_sample_disintegration`.
* Section 6.2 & Appendix, `\label{permutation p}`, `\label{cor calibration bands}`,
  `\label{prob bound Q_x}`, `\label{NEW}` (lines 717–768, 1916–1940): `sortingPerm`,
  `regressionLowerBand`, `regressionUpperBand`, `forall_mem_regressionBand_iff_sample`,
  `regressionBand_condCoverage`, `regressionBand_coverage`, `regressionBand_ae_trueMean_coverage`.
## Formalization notes
* Theorem 6.3 (`Manuscript_ArXiv.tex`, lines 744, 765, 1931–1935): simultaneous coverage at every
  `x ∈ X` requires `μ_ver(x) ∈ [inf κ'(Θ°), sup κ'(Θ°)]` (`regressionBand_condCoverage`,
  `regressionBand_coverage`), whereas `μX`-a.e. coverage of `trueMeanFun` holds without extra range
  bounds (`regressionBand_ae_trueMean_coverage`); see
  `exists_regressionBand_coverage_counterexample`.
-/

public section
namespace Papers.arxiv_2503_18896
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
private lemma measurable_toEReal : Measurable Real.toEReal := Monotone.measurable fun _ _ h ↦
    EReal.coe_le_coe_iff.mpr h
private lemma measurable_comp_of_continuousOn {X : Type*} [MeasurableSpace X] {f : ℝ → ℝ} {s : Set
    ℝ} (hf : ContinuousOn f s) (hs : MeasurableSet s) {θ : X → ℝ} (hθ_m : Measurable θ) (hθ : ∀ x, θ
    x ∈ s) : Measurable fun x ↦ f (θ x) := by
  classical
  exact (show (fun x ↦ f (θ x)) = s.piecewise f 0 ∘ θ from funext fun x ↦
    (piecewise_eq_of_mem _ _ _ (hθ x)).symm) ▸
    (hf.measurable_piecewise continuousOn_const hs).comp hθ_m
private lemma measurableSet_of_isLowerSet_real {s : Set ℝ} (hs : IsLowerSet s) : MeasurableSet s :=
    by
  classical
  have hm : Antitone (s.indicator fun _ ↦ (1 : ℝ)) := fun a b hab ↦ by
    by_cases hb : b ∈ s <;> [simp [hb, hs hab hb]; simp [hb, indicator_nonneg fun _ _ ↦
      zero_le_one]]
  exact (show (s.indicator fun _ ↦ (1 : ℝ)) ⁻¹' {1} = s by
    ext x; by_cases hx : x ∈ s <;> simp [hx]) ▸ hm.measurable (measurableSet_singleton (1 : ℝ))
private lemma measurable_of_fintype_partition {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace
    β] [Countable ι] {sel : α → ι} (hsel : ∀ i : ι, MeasurableSet {a | sel a = i}) {g : ι → α → β}
    (hg : ∀ i : ι, Measurable (g i)) : Measurable fun a ↦ g (sel a) a := fun s hs ↦ (show (fun a ↦ g
    (sel a) a) ⁻¹' s = ⋃ i : ι, {a | sel a = i} ∩ g i ⁻¹' s by
    ext a; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨sel a, rfl, h⟩, fun ⟨_, hi, h⟩ ↦ hi ▸ h⟩) ▸ .iUnion fun i ↦ (hsel i).inter (hg i
      hs)
private lemma measurable_finset_sup_ereal {α ι : Type*} [MeasurableSpace α] (s : Finset ι) {g : ι →
    α → EReal} (hg : ∀ i ∈ s, Measurable (g i)) : Measurable fun a ↦ s.sup fun i ↦ g i a := by
  classical induction s using Finset.cons_induction with
  | empty => simp [measurable_const]
  | cons i t _ ih => simpa [Finset.sup_cons] using
      (hg i (Finset.mem_cons_self i t)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))
private lemma measurable_finset_inf_ereal {α ι : Type*} [MeasurableSpace α] (s : Finset ι) {g : ι →
    α → EReal} (hg : ∀ i ∈ s, Measurable (g i)) : Measurable fun a ↦ s.inf fun i ↦ g i a := by
  classical induction s using Finset.cons_induction with
  | empty => simp [measurable_const]
  | cons i t _ ih => simpa [Finset.inf_cons] using
      (hg i (Finset.mem_cons_self i t)).min (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))
private lemma filter_sup_eq_sup_ite {ι : Type*} (J : Finset ι) (P : ι → Prop) [DecidablePred P] (f :
    ι → EReal) : (J.filter P).sup f = J.sup fun p ↦ if P p then f p else ⊥ := by
  rw [Finset.sup_ite]; exact (sup_eq_left.mpr (Finset.sup_le fun _ _ ↦ bot_le)).symm
private lemma filter_inf_eq_inf_ite {ι : Type*} (J : Finset ι) (P : ι → Prop) [DecidablePred P] (f :
    ι → EReal) : (J.filter P).inf f = J.inf fun p ↦ if P p then f p else ⊤ := by
  rw [Finset.inf_ite]; exact (inf_eq_left.mpr (Finset.le_inf fun _ _ ↦ le_top)).symm
private lemma measureReal_mono_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : Ω → Prop} {B E : Set Ω} (hp : ∀ᵐ ω ∂μ, p ω) (hsub : ∀ ω, p ω → ω ∈ B →
    ω ∈ E) : μ.real B ≤ μ.real E := by
  classical
  refine ENNReal.toReal_mono (measure_ne_top μ E) ((measure_mono fun ω hB ↦ ?_).trans
    ((measure_union_le E {ω | ¬ p ω}).trans_eq (by rw [ae_iff.mp hp, add_zero])))
  exact Decidable.byCases (fun h : p ω ↦ Or.inl (hsub ω h hB)) Or.inr
namespace ExponentialDispersionFamily
/-! ### Conditional EDF Law and True Mean Function -/
section ConditionalEDF
variable (F : ExponentialDispersionFamily)
/-- True regression mean function `μ*(x) = κ'(θ(x))` induced by canonical parameter map `θ`. -/
noncomputable def trueMeanFun {X : Type*} (θ : X → ℝ) (x : X) : ℝ := deriv F.cumulant (θ x)
lemma trueMeanFun_def {X : Type*} (θ : X → ℝ) (x : X) :
    F.trueMeanFun θ x = deriv F.cumulant (θ x) := by rfl
/-- When `θ x ∈ interior F.domain`, `F.trueMeanFun θ x` lies in `F.meanSpace`. -/
theorem trueMeanFun_mem_meanSpace {X : Type*} {θ : X → ℝ} {x : X} (hθ : θ x ∈ interior F.domain) :
    F.trueMeanFun θ x ∈ F.meanSpace := F.mem_meanSpace_iff.mpr ⟨θ x, hθ, rfl⟩
/-- Every real number in `closure F.meanSpace` lies between `F.meanInf` and `F.meanSup`. -/
theorem meanInf_le_and_le_meanSup_of_mem_closure_meanSpace {μ : ℝ} (hμ : μ ∈ closure F.meanSpace) :
    F.meanInf ≤ (μ : EReal) ∧ (μ : EReal) ≤ F.meanSup := closure_minimal (t := Real.toEReal ⁻¹' Icc
    F.meanInf F.meanSup) (fun _ hy ↦ ⟨F.meanInf_le_coe hy, F.coe_le_meanSup hy⟩)
    (isClosed_Icc.preimage continuous_coe_real_ereal) hμ
/-- Order-embedding equivalence (`≤`) between `θ` and `F.trueMeanFun θ` under non-degeneracy. -/
theorem trueMeanFun_le_iff (hnd : F.IsNondegenerate) {X : Type*} {θ : X → ℝ} {x₁ x₂ : X} (h₁ : θ x₁
    ∈ interior F.domain) (h₂ : θ x₂ ∈ interior F.domain) : F.trueMeanFun θ x₁ ≤ F.trueMeanFun θ x₂ ↔
    θ x₁ ≤ θ x₂ := (F.strictMonoOn_deriv_cumulant hnd).le_iff_le h₁ h₂
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
/-- Measurability of `F.trueMeanFun θ` when `θ` is measurable into `interior F.domain`. -/
theorem measurable_trueMeanFun {θ : X → ℝ} (hθ_m : Measurable θ) (hθ : ∀ x, θ x ∈ interior F.domain)
    : Measurable (F.trueMeanFun θ) := measurable_comp_of_continuousOn F.continuousOn_deriv_cumulant
    isOpen_interior.measurableSet hθ_m hθ
/-- Conditional EDF Markov kernel `x ↦ F.edfMeasure (θ x) v φ` on a measurable feature space `X`. -/
noncomputable def edfKernel (θ : X → ℝ) (v φ : ℝ) (hθ_m : Measurable θ) (hθ : ∀ x, θ x ∈ interior
    F.domain) (hw : v / φ ∈ F.indexSet) : Kernel X ℝ where
  toFun x := F.edfMeasure (θ x) v φ
  measurable' := by
    have := F.sigmaFinite_baseMeasure hw
    have hκ := measurable_comp_of_continuousOn F.analyticOnNhd_cumulant.continuousOn
      isOpen_interior.measurableSet hθ_m hθ
    have hdens : Measurable fun p : X × ℝ ↦ ENNReal.ofReal (F.edfDensityReal (θ p.1) v φ p.2) := by
      simp_rw [edfDensityReal_def]
      exact ((((measurable_snd.mul (hθ_m.comp measurable_fst)).sub (hκ.comp
        measurable_fst)).div_const (φ / v)).add ((F.measurable_normalizer hw).comp
        measurable_snd)).exp.ennreal_ofReal
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have heq : (fun x ↦ F.edfMeasure (θ x) v φ s) = fun x ↦ ∫⁻ y, (univ ×ˢ s).indicator (fun p : X ×
      ℝ ↦ ENNReal.ofReal (F.edfDensityReal (θ p.1) v φ p.2)) (x, y) ∂(F.baseMeasure (v / φ)) := by
      ext x; rw [edfMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs]
      exact lintegral_congr fun y ↦ by by_cases hy : y ∈ s <;> simp [hy]
    exact heq ▸ (hdens.indicator (MeasurableSet.univ.prod hs)).lintegral_prod_right'
@[simp, grind =] lemma edfKernel_apply (θ : X → ℝ) (v φ : ℝ) (hθ_m : Measurable θ) (hθ : ∀ x, θ x ∈
    interior F.domain) (hw : v / φ ∈ F.indexSet) (x : X) :
    F.edfKernel θ v φ hθ_m hθ hw x = F.edfMeasure (θ x) v φ := by rfl
/-- The conditional EDF kernel `F.edfKernel θ v φ hθ_m hθ hw` is a Markov kernel. -/
instance isMarkovKernel_edfKernel (θ : X → ℝ) (v φ : ℝ) (hθ_m : Measurable θ) (hθ : ∀ x, θ x ∈
    interior F.domain) (hw : v / φ ∈ F.indexSet) : IsMarkovKernel (F.edfKernel θ v φ hθ_m hθ hw) :=
    ⟨fun x ↦ F.isProbabilityMeasure_edfMeasure hw (interior_subset (hθ x))⟩
/-- `(feat, resp)` has conditional EDF law `EDF(θ(x), v, φ, κ)` under `P`. -/
def HasCondEDFLaw (θ : X → ℝ) (v φ : ℝ) (feat : Ω → X) (resp : Ω → ℝ) (P : Measure Ω) : Prop :=
    AEMeasurable feat P ∧ AEMeasurable resp P ∧ ∃ (hθ_m : Measurable θ) (hθ : ∀ x, θ x ∈ interior
    F.domain) (hw : v / φ ∈ F.indexSet), P.map (fun ω ↦ (feat ω, resp ω)) = (P.map feat) ⊗ₘ
    F.edfKernel θ v φ hθ_m hθ hw
@[simp, grind =] lemma hasCondEDFLaw_iff {θ : X → ℝ} {v φ : ℝ} {feat : Ω → X} {resp : Ω → ℝ} {P :
    Measure Ω} : F.HasCondEDFLaw θ v φ feat resp P ↔ AEMeasurable feat P ∧ AEMeasurable resp P ∧ ∃
    (hθ_m : Measurable θ) (hθ : ∀ x, θ x ∈ interior F.domain) (hw : v / φ ∈ F.indexSet),
          P.map (fun ω ↦ (feat ω, resp ω)) = (P.map feat) ⊗ₘ F.edfKernel θ v φ hθ_m hθ hw := by rfl
/-- `Integrable resp P` under `HasCondEDFLaw` when conditional `L¹` norms are integrable. -/
theorem integrable_resp_of_hasCondEDFLaw {P : Measure Ω} [IsProbabilityMeasure P] {θ : X → ℝ} {v φ :
    ℝ} {feat : Ω → X} {resp : Ω → ℝ} (hcond : F.HasCondEDFLaw θ v φ feat resp P) (hl1 : Integrable
    (fun x ↦ ∫ y, |y| ∂(F.edfMeasure (θ x) v φ)) (P.map feat)) : Integrable resp P := by
  obtain ⟨hfeat, hresp, hθ_m, hθ, hw, hmap⟩ := hcond
  have : IsProbabilityMeasure (P.map feat) := (Measure.isProbabilityMeasure_map_iff hfeat).mpr
    inferInstance
  exact (integrable_map_measure measurable_snd.aestronglyMeasurable (hfeat.prodMk hresp)).mp <|
    hmap.symm ▸ (Measure.integrable_compProd_iff measurable_snd.aestronglyMeasurable).mpr ⟨ae_of_all
    _ fun x ↦ F.integrable_id_edfMeasure hw (hθ x),
        by simpa only [edfKernel_apply, Real.norm_eq_abs] using hl1⟩
/-- Conditional expectation identity `F.trueMeanFun θ ∘ feat =ᵐ[P] P[resp | σ(feat)]`. -/
theorem trueMeanFun_ae_eq_condExp {P : Measure Ω} [IsProbabilityMeasure P] {θ : X → ℝ} {v φ : ℝ}
    {feat : Ω → X} {resp : Ω → ℝ} (hfeat : Measurable feat) (hcond : F.HasCondEDFLaw θ v φ feat resp
    P) (hresp : Integrable resp P) : (fun ω ↦ F.trueMeanFun θ (feat ω)) =ᵐ[P] P[resp |
    MeasurableSpace.comap feat ‹MeasurableSpace X›] := by
  obtain ⟨_, hresp_ae, hθ_m, hθ, hw, hmap⟩ := hcond
  have : IsProbabilityMeasure (P.map feat) := (Measure.isProbabilityMeasure_map_iff
    hfeat.aemeasurable).mpr inferInstance
  have : IsFiniteMeasure (P.trim hfeat.comap_le) := isFiniteMeasure_trim hfeat.comap_le
  set κ := F.edfKernel θ v φ hθ_m hθ hw
  have hpair : AEMeasurable (fun ω ↦ (feat ω, resp ω)) P := hfeat.aemeasurable.prodMk hresp_ae
  have hprod_int : Integrable (Prod.snd : X × ℝ → ℝ) ((P.map feat) ⊗ₘ κ) := hmap ▸
    (integrable_map_measure measurable_snd.aestronglyMeasurable hpair).mpr hresp
  have hμ_m : Measurable (F.trueMeanFun θ) := F.measurable_trueMeanFun hθ_m hθ
  have hμ_int : Integrable (fun ω ↦ F.trueMeanFun θ (feat ω)) P := (integrable_map_measure
    hμ_m.aestronglyMeasurable hfeat.aemeasurable).mp (hprod_int.integral_compProd.congr <| ae_of_all
    _ fun x ↦ by
        simp [κ, F.integral_id_edfMeasure hw (hθ x), trueMeanFun_def])
  refine ae_eq_condExp_of_forall_setIntegral_eq hfeat.comap_le hresp (fun _ _ _ ↦
    hμ_int.integrableOn) (fun _ ⟨t, ht, hs_eq⟩ _ ↦ hs_eq ▸ ?_) ((hμ_m.comp (Measurable.of_comap_le
    le_rfl)).stronglyMeasurable.aestronglyMeasurable)
  have hind : (feat ⁻¹' t).indicator resp = fun ω ↦ (t ×ˢ univ).indicator (Prod.snd : X × ℝ → ℝ)
    (feat ω, resp ω) := by
    ext ω; by_cases hω : feat ω ∈ t <;> simp [hω]
  refine (setIntegral_map ht hμ_m.aestronglyMeasurable hfeat.aemeasurable).symm.trans ?_
  symm; rw [← integral_indicator (hfeat ht), hind, ← integral_map hpair (measurable_snd.indicator
    (ht.prod .univ)).aestronglyMeasurable, hmap, integral_indicator (ht.prod .univ),
    Measure.setIntegral_compProd ht .univ hprod_int.integrableOn]
  exact setIntegral_congr_ae ht (ae_of_all _ fun x _ ↦ by
    rw [Measure.restrict_univ, edfKernel_apply, F.integral_id_edfMeasure hw (hθ x),
      trueMeanFun_def])
end ConditionalEDF

/-! ### Ranking Functions and Monotone Factorizations -/
section Ranking
variable (F : ExponentialDispersionFamily) {X : Type*} [MeasurableSpace X] {θ π μ_ver : X → ℝ} {μX :
    Measure X}
/-- Measurable ranking function `π` with `μX`-a.e. monotone version `μ_ver` of `F.trueMeanFun θ`. -/
def IsRankingVersion (θ π μ_ver : X → ℝ) (μX : Measure X) : Prop := Measurable π ∧ (μ_ver =ᵐ[μX]
    F.trueMeanFun θ) ∧ ∀ ⦃x x' : X⦄, π x ≤ π x' → μ_ver x ≤ μ_ver x'
@[simp, grind =] lemma isRankingVersion_iff : F.IsRankingVersion θ π μ_ver μX ↔ Measurable π ∧
    (μ_ver =ᵐ[μX] F.trueMeanFun θ) ∧
      ∀ ⦃x x' : X⦄, π x ≤ π x' → μ_ver x ≤ μ_ver x' := by rfl
/-- Under `F.IsRankingVersion θ π μ_ver μX`, `μ_ver` is `σ(π)`-measurable. -/
theorem IsRankingVersion.measurable_comap (h : F.IsRankingVersion θ π μ_ver μX) :
    Measurable[MeasurableSpace.comap π inferInstance] μ_ver := by
  refine Measurable.mono ?_ le_rfl (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)).le
  refine @measurable_generateFrom _ _ (MeasurableSpace.comap π inferInstance) _ _ fun _ ⟨a, ha⟩ ↦ ha
    ▸ ⟨{r : ℝ | ∃ x : X, μ_ver x ≤ a ∧ r ≤ π x}, measurableSet_of_isLowerSet_real fun _ _ hr ⟨x, h₁,
    h₂⟩ ↦ ⟨x, h₁, hr.trans h₂⟩, Set.ext fun x' ↦ ⟨fun ⟨_, hx, hπ⟩ ↦ (h.2.2 hπ).trans hx, fun hx ↦
    ⟨x', hx, le_rfl⟩⟩⟩
/-- Under `F.IsRankingVersion θ π μ_ver μX`, `μ_ver` is Borel measurable on `X`. -/
theorem IsRankingVersion.measurable_version (h : F.IsRankingVersion θ π μ_ver μX) : Measurable μ_ver
    := h.measurable_comap.mono h.1.comap_le le_rfl
/-- Canonical ranking function `π = μ_ver = F.trueMeanFun θ` when `θ` is measurable into `Θ°`. -/
theorem isRankingVersion_trueMeanFun (hθ_m : Measurable θ) (hθ : ∀ x, θ x ∈ interior F.domain) (μX :
    Measure X) : F.IsRankingVersion θ (F.trueMeanFun θ) (F.trueMeanFun θ) μX :=
    ⟨F.measurable_trueMeanFun hθ_m hθ, EventuallyEq.rfl, fun _ _ h ↦ h⟩
/-- Closure of `F.IsRankingVersion` under positive affine maps `x ↦ a * π x + b` (`0 < a`). -/
theorem IsRankingVersion.affine_pos (h : F.IsRankingVersion θ π μ_ver μX) {a b : ℝ} (ha : 0 < a) :
    F.IsRankingVersion θ (fun x ↦ a * π x + b) μ_ver μX := ⟨(h.1.const_mul a).add_const b, h.2.1,
    fun _ _ hle ↦ h.2.2 (le_of_mul_le_mul_left (by linarith) ha)⟩
/-- Equivalence of `F.IsRankingVersion` to monotone factorization `G (π x) = μ_ver x`. -/
theorem isRankingVersion_iff_exists_monotoneOn : F.IsRankingVersion θ π μ_ver μX ↔ Measurable π ∧
    (μ_ver =ᵐ[μX] F.trueMeanFun θ) ∧ ∃ G : ℝ → ℝ, MonotoneOn G (range π) ∧ ∀ x, G (π x) = μ_ver x :=
    by
  classical
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hmono ↦ ?_, fun ⟨G, hG, heq⟩ x x' hle
    ↦ heq x ▸ heq x' ▸ hG (mem_range_self x) (mem_range_self x') hle⟩
  let G : ℝ → ℝ := fun r ↦ if h : r ∈ range π then μ_ver h.choose else 0
  have hG_eq : ∀ x, G (π x) = μ_ver x := fun x ↦ by
    have hr : π x ∈ range π := mem_range_self x; simp only [G, hr, ↓reduceDIte]
    exact le_antisymm (hmono hr.choose_spec.le) (hmono hr.choose_spec.ge)
  exact ⟨G, fun _ ⟨x, hx⟩ _ ⟨x', hx'⟩ hle ↦ hx ▸ hx' ▸ hG_eq x ▸ hG_eq x' ▸ hmono (hx ▸ hx' ▸ hle),
    hG_eq⟩
end Ranking
end ExponentialDispersionFamily

/-! ### Regular Conditional Probabilities and Sample Disintegration -/
section RegularCondProb
variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {Q : Kernel α Ω} {Z : Ω → α} {P :
    Measure Ω}
/-- Regular conditional probability kernel `Q` of `P` given `Z : Ω → α`. -/
def IsRegularCondProb (Q : Kernel α Ω) (Z : Ω → α) (P : Measure Ω) : Prop := IsMarkovKernel Q ∧
    AEMeasurable Z P ∧ (P.map Z) ⊗ₘ Q = P.map (fun ω ↦ (Z ω, ω))
@[simp, grind =] lemma isRegularCondProb_iff : IsRegularCondProb Q Z P ↔
    IsMarkovKernel Q ∧ AEMeasurable Z P ∧ (P.map Z) ⊗ₘ Q = P.map (fun ω ↦ (Z ω, ω)) := by rfl
/-- Tower Lebesgue-integral identity `P A = ∫⁻ z, Q z A ∂(P.map Z)`. -/
theorem IsRegularCondProb.measure_eq_lintegral [IsProbabilityMeasure P] (hQ : IsRegularCondProb Q Z
    P) {A : Set Ω} (hA : MeasurableSet A) : P A = ∫⁻ z, Q z A ∂(P.map Z) := by
  have := hQ.1
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hQ.2.1).mpr
    inferInstance
  have h1 := congrArg (fun m ↦ m (univ ×ˢ A)) hQ.2.2
  have hpair : AEMeasurable (fun ω ↦ (Z ω, ω)) P := hQ.2.1.prodMk aemeasurable_id
  rw [Measure.compProd_apply_prod .univ hA, Measure.restrict_univ, Measure.map_apply_of_aemeasurable
    hpair (MeasurableSet.univ.prod hA),
    show (fun ω ↦ (Z ω, ω)) ⁻¹' (univ ×ˢ A) = A by ext; simp] at h1
  exact h1.symm
/-- Real-valued tower integral identity `P.real A = ∫ z, (Q z).real A ∂(P.map Z)`. -/
theorem IsRegularCondProb.measureReal_eq_integral [IsProbabilityMeasure P] (hQ : IsRegularCondProb Q
    Z P) {A : Set Ω} (hA : MeasurableSet A) : P.real A = ∫ z, (Q z).real A ∂(P.map Z) := by
  have := hQ.1
  simp only [measureReal_def, hQ.measure_eq_lintegral hA, integral_toReal (Kernel.measurable_coe Q
    hA).aemeasurable (ae_of_all _ fun z ↦ measure_lt_top (Q z) A)]
/-- Lower-bound integration: if `c ≤ (Q z).real A` for `(P.map Z)`-a.e. `z`, then `c ≤ P.real A`. -/
theorem IsRegularCondProb.measureReal_ge_of_ae_ge [IsProbabilityMeasure P] (hQ : IsRegularCondProb Q
    Z P) {A : Set Ω} (hA : MeasurableSet A) {c : ℝ} (hc : ∀ᵐ z ∂(P.map Z), c ≤ (Q z).real A) : c ≤
    P.real A := by
  have := hQ.1
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hQ.2.1).mpr
    inferInstance
  have hint : Integrable (fun z ↦ (Q z).real A) (P.map Z) := Integrable.of_mem_Icc 0 1
    (Kernel.measurable_coe Q hA).ennreal_toReal.aemeasurable (ae_of_all _ fun _ ↦
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩)
  simpa [integral_const, probReal_univ, hQ.measureReal_eq_integral hA] using integral_mono_ae
    (integrable_const c) hint hc
/-- Concrete instantiation of `IsRegularCondProb` on any nonempty standard Borel space `Ω`. -/
theorem isRegularCondProb_condDistrib [StandardBorelSpace Ω] [Nonempty Ω] [IsProbabilityMeasure P]
    (hZ : AEMeasurable Z P) : IsRegularCondProb (condDistrib id Z P) Z P := ⟨inferInstance, hZ,
    compProd_map_condDistrib hZ aemeasurable_id⟩
private lemma IsRegularCondProb.ae_ae [IsProbabilityMeasure P] (hQ : IsRegularCondProb Q Z P) {p : Ω
    → Prop} (hp : ∀ᵐ ω ∂P, p ω) : ∀ᵐ z ∂(P.map Z), ∀ᵐ ω ∂(Q z), p ω := by
  have h := hQ.measure_eq_lintegral (measurableSet_toMeasurable P {ω | ¬ p ω})
  rw [measure_toMeasurable, ae_iff.mp hp, eq_comm, lintegral_eq_zero_iff (Kernel.measurable_coe Q
    (measurableSet_toMeasurable P _))] at h
  exact h.mono fun _ hz ↦ ae_iff.mpr (measure_mono_null (subset_toMeasurable P _) hz)
private lemma IsRegularCondProb.congr_ae {Z' : Ω → α} (hQ : IsRegularCondProb Q Z P) (hZ' :
    AEMeasurable Z' P) (hae : Z =ᵐ[P] Z') : IsRegularCondProb Q Z' P := ⟨hQ.1, hZ', by
    rw [← Measure.map_congr hae, hQ.2.2]; exact Measure.map_congr (hae.mono fun _ h ↦ by simp [h])⟩
end RegularCondProb
private lemma ae_condProb_fiber_eq_of_measurable {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [BorelSpace β] [MeasurableSingletonClass β] {Q : Kernel α Ω} {Z : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hQ : IsRegularCondProb Q Z P) (hZ : Measurable Z) {g : α → β} (hg :
    Measurable g) : ∀ᵐ z ∂(P.map Z), ∀ᵐ ω ∂(Q z), g (Z ω) = g z := by
  have := hQ.1
  have : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff
    hZ.aemeasurable).mpr inferInstance
  have h₁ : (P.map Z) ⊗ₘ Q.map (g ∘ Z) = P.map (fun ω ↦ (Z ω, g (Z ω))) := (Measure.compProd_map
    (hg.comp hZ)).trans (hQ.2.2 ▸ Measure.map_map (measurable_id.prodMap (hg.comp hZ)) (hZ.prodMk
    measurable_id))
  have h₂ : (P.map Z) ⊗ₘ Kernel.deterministic g hg = P.map (fun ω ↦ (Z ω, g (Z ω))) :=
    (Measure.compProd_deterministic hg).trans (Measure.map_map (measurable_id.prodMk hg) hZ)
  filter_upwards [Kernel.ae_eq_of_compProd_eq (h₁.trans h₂.symm)] with z hz
  rw [Kernel.map_apply Q (hg.comp hZ), Kernel.deterministic_apply] at hz
  rw [ae_iff, show {ω | ¬ g (Z ω) = g z} = (g ∘ Z) ⁻¹' ({g z}ᶜ) by ext; simp,
    ← Measure.map_apply (hg.comp hZ) (measurableSet_singleton (g z)).compl, hz]
  simp [Measure.dirac_apply' _ (measurableSet_singleton (g z)).compl]
namespace ExponentialDispersionFamily
/-- Conditional disintegration of an independent EDF regression sample under `Q`. -/
theorem ae_condProb_sample_disintegration (F : ExponentialDispersionFamily) {n : ℕ} {X Ω : Type*}
    [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {θ π : X → ℝ}
    {v : Fin n → ℝ} {φ : ℝ} {feat : Fin n → Ω → X} {resp : Fin n → Ω → ℝ} {Q : Kernel (Fin n → X) Ω}
    (hπ : Measurable π) (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P) (hcond : ∀ i : Fin
    n, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P) (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω)
    P) : ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω), (∀ᵐ ω ∂(Q x), ∀ i : Fin n, π (feat i ω) = π (x i)) ∧
    iIndepFun resp (Q x) ∧ ∀ i, HasLaw (resp i) (F.edfMeasure (θ (x i)) (v i) φ) (Q x) := by
  have := hQ.1; let feat' : Fin n → Ω → X := fun i ↦ ((hcond i).1).mk (feat i)
  let resp' : Fin n → Ω → ℝ := fun i ↦ ((hcond i).2.1).mk (resp i)
  have hfm : ∀ i, Measurable (feat' i) := fun i ↦ ((hcond i).1).measurable_mk
  have hrm : ∀ i, Measurable (resp' i) := fun i ↦ ((hcond i).2.1).measurable_mk
  have hfae : ∀ i, feat i =ᵐ[P] feat' i := fun i ↦ ((hcond i).1).ae_eq_mk
  have hrae : ∀ i, resp i =ᵐ[P] resp' i := fun i ↦ ((hcond i).2.1).ae_eq_mk
  set Z' : Ω → Fin n → X := fun ω i ↦ feat' i ω; set Ψ : Ω → Fin n → ℝ := fun ω i ↦ resp' i ω
  have hZ' : Measurable Z' := Measurable.of_eval hfm
  have hΨ : Measurable Ψ := Measurable.of_eval hrm
  have hZ_ae : (fun ω i ↦ feat i ω) =ᵐ[P] Z' := (ae_all_iff.mpr hfae).mono fun _ h ↦ funext h
  have hmapZ : P.map (fun ω i ↦ feat i ω) = P.map Z' := Measure.map_congr hZ_ae
  have hQ' : IsRegularCondProb Q Z' P := hQ.congr_ae hZ'.aemeasurable hZ_ae
  have : IsProbabilityMeasure (P.map Z') := (Measure.isProbabilityMeasure_map_iff
    hZ'.aemeasurable).mpr inferInstance
  have hindep' : iIndepFun (fun i ω ↦ (feat' i ω, resp' i ω)) P := (iIndepFun_congr fun i ↦ (hfae
    i).prodMk (hrae i)).mp hindep
  have hfiber := ae_condProb_fiber_eq_of_measurable hQ' hZ' (g := fun (x : Fin n → X) i ↦ π (x i))
    (Measurable.of_eval fun i ↦ hπ.comp (measurable_pi_apply i))
  choose hθ_m hθ hw hlaw_orig using fun i ↦ (hcond i).2.2
  let κ : Fin n → Kernel X ℝ := fun i ↦ F.edfKernel θ (v i) φ (hθ_m i) (hθ i) (hw i)
  have hlaw_i : ∀ i, P.map (fun ω ↦ (feat' i ω, resp' i ω)) = (P.map (feat' i)) ⊗ₘ κ i := fun i ↦
    (Measure.map_congr (((hfae i).prodMk (hrae i)).symm)).trans ((hlaw_orig i).trans (congrArg (· ⊗ₘ
    κ i) (Measure.map_congr (hfae i))))
  let ν_c : ∀ i : Fin n, (Fin n → X) → ProbabilityMeasure ℝ := fun i x ↦ ⟨κ i (x i), inferInstance⟩
  let η : Kernel (Fin n → X) (Fin n → ℝ) :=
    { toFun x := (ProbabilityMeasure.pi fun i ↦ ν_c i x).toMeasure
      measurable' := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν_c
        fun i ↦ ((κ i).measurable.comp (measurable_pi_apply i)).subtype_mk }
  have : IsMarkovKernel η := ⟨fun x ↦ (ProbabilityMeasure.pi fun i ↦ ν_c i x).2⟩
  have hcomp₁ : (P.map Z') ⊗ₘ Q.map Ψ = P.map (fun ω ↦ (Z' ω, Ψ ω)) := (Measure.compProd_map
    hΨ).trans (hQ'.2.2 ▸ Measure.map_map (measurable_id.prodMap hΨ) (hZ'.prodMk measurable_id))
  have hcomp₂ : (P.map Z') ⊗ₘ η = P.map (fun ω ↦ (Z' ω, Ψ ω)) := by
    refine Measure.ext_prod_pi fun S hS C hC ↦ ?_
    have hEval : ∀ (μ : Measure ((Fin n → X) × (Fin n → ℝ))) (T : Set (Fin n → X)), MeasurableSet T
      → (μ.restrict (univ ×ˢ univ.pi C)).fst T = μ (T ×ˢ univ.pi C) := fun μ T hT ↦ by
        rw [Measure.fst_apply hT, Measure.restrict_apply (measurable_fst hT)]
        congr 1; ext ⟨_, _⟩; simp
    suffices (((P.map Z') ⊗ₘ η).restrict (univ ×ˢ univ.pi C)).fst = ((P.map fun ω ↦ (Z' ω, Ψ
      ω)).restrict (univ ×ˢ univ.pi C)).fst by
      simpa only [hEval _ S hS] using congrArg (fun m ↦ m S) this
    refine Measure.ext_pi fun A hA ↦ ?_
    rw [hEval _ _ (.univ_pi hA), hEval _ _ (.univ_pi hA), Measure.compProd_apply_prod (.univ_pi hA)
      (.univ_pi hC), ← lintegral_indicator (.univ_pi hA)]
    let g : Fin n → X → ℝ≥0∞ := fun i ↦ (A i).indicator fun w ↦ F.edfMeasure (θ w) (v i) φ (C i)
    have hg : ∀ i, Measurable (g i) := fun i ↦ (Kernel.measurable_coe (κ i) (hC i)).indicator (hA i)
    have hbox (x : Fin n → X) : (univ.pi A).indicator (fun u ↦ η u (univ.pi C)) x = ∏ i, g i (x i)
      := by
      by_cases hx : x ∈ univ.pi A
      · rw [indicator_of_mem hx]; change (ProbabilityMeasure.pi fun i ↦ ν_c i x).toMeasure _ = _
        rw [ProbabilityMeasure.toMeasure_pi, Measure.pi_pi]
        exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hx i (mem_univ i)) fun w ↦
          F.edfMeasure (θ w) (v i) φ (C i)).symm
      · rw [indicator_of_notMem hx]; rw [Set.mem_pi] at hx; push Not at hx; obtain ⟨i, -, hxi⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hxi _)).symm
    simp_rw [hbox]; rw [lintegral_map (Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp
      (measurable_pi_apply i) : Measurable fun a : Fin n → X ↦ ∏ i, g i (a i)) hZ']
    change ∫⁻ ω, ∏ i ∈ Finset.univ, g i (feat' i ω) ∂P = _
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ (fun i ω ↦ g i (feat' i ω))
      (hindep'.comp (fun i p ↦ g i p.1) fun i ↦ (hg i).comp measurable_fst) fun i ↦ (hg i).comp (hfm
      i)]
    have hterm (i : Fin n) : ∫⁻ ω, g i (feat' i ω) ∂P = P ((fun ω ↦ (feat' i ω, resp' i ω)) ⁻¹' (A i
      ×ˢ C i)) := by
      rw [← lintegral_map (hg i) (hfm i), lintegral_indicator (hA i)]
      have hc := Measure.compProd_apply_prod (μ := P.map (feat' i)) (κ := κ i) (hA i) (hC i)
      simp only [κ, edfKernel_apply] at hc
      rw [← hc, ← hlaw_i i, Measure.map_apply ((hfm i).prodMk (hrm i)) ((hA i).prod (hC i))]
    simp_rw [hterm, ← (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep') Finset.univ (sets :=
      fun i ↦ A i ×ˢ C i) (fun i _ ↦ (hA i).prod (hC i)), Measure.map_apply (hZ'.prodMk hΨ)
      ((MeasurableSet.univ_pi hA).prod (.univ_pi hC))]
    congr 1; ext ω; simp [Z', Ψ, Set.mem_pi, forall_and]
  have hmod_qx := hQ.ae_ae (ae_all_iff.mpr fun i ↦ (hfae i).and (hrae i))
  rw [hmapZ] at hmod_qx ⊢
  filter_upwards [hfiber, Kernel.ae_eq_of_compProd_eq (hcomp₁.trans hcomp₂.symm), hmod_qx] with x
    hx₁ hx₂ hae_qx
  rw [Kernel.map_apply Q hΨ, show η x = Measure.pi fun i ↦ F.edfMeasure (θ (x i)) (v i) φ by
    change (ProbabilityMeasure.pi fun i ↦ ν_c i x).toMeasure = _
    rw [ProbabilityMeasure.toMeasure_pi]; rfl] at hx₂
  have : ∀ i, IsProbabilityMeasure (F.edfMeasure (θ (x i)) (v i) φ) := fun i ↦
    F.isProbabilityMeasure_edfMeasure (hw i) (interior_subset (hθ i (x i)))
  have hresp_qx : ∀ i, resp' i =ᵐ[Q x] resp i := fun i ↦ hae_qx.mono fun _ hω ↦ (hω i).2.symm
  have hlaw' : ∀ i, HasLaw (resp' i) (F.edfMeasure (θ (x i)) (v i) φ) (Q x) := fun i ↦ ⟨(hrm
    i).aemeasurable, by
      change (Q x).map ((fun u : Fin n → ℝ ↦ u i) ∘ Ψ) = _
      rw [← Measure.map_map (measurable_pi_apply i) hΨ, hx₂, (measurePreserving_eval _ i).map_eq]⟩
  refine ⟨?_, (iIndepFun_congr hresp_qx).mp ?_, fun i ↦ ⟨(hlaw' i).aemeasurable.congr (hresp_qx i),
    (Measure.map_congr (hresp_qx i)).symm.trans (hlaw' i).map_eq⟩⟩
  · filter_upwards [hx₁, hae_qx] with ω h₁ h₂; intro i; rw [(h₂ i).1, congrFun h₁ i]
  · rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hrm i).aemeasurable]
    simpa only [Ψ, (hlaw' _).map_eq] using hx₂
end ExponentialDispersionFamily

/-! ### Sorting Permutations and Regression Calibration Bands -/

/-- Canonical sorting permutation `sortingPerm π x = Tuple.sort (fun i ↦ π (x i))`. -/
noncomputable def sortingPerm {n : ℕ} {X : Type*} (π : X → ℝ) (x : Fin n → X) : Equiv.Perm (Fin n)
    := Tuple.sort (fun i ↦ π (x i))
lemma sortingPerm_def {n : ℕ} {X : Type*} (π : X → ℝ) (x : Fin n → X) :
    sortingPerm π x = Tuple.sort (fun i ↦ π (x i)) := by rfl
/-- `i ↦ π (x (sortingPerm π x i))` is monotone on `Fin n`. -/
theorem monotone_comp_sortingPerm {n : ℕ} {X : Type*} (π : X → ℝ) (x : Fin n → X) : Monotone fun i ↦
    π (x (sortingPerm π x i)) := Tuple.monotone_sort (fun i ↦ π (x i))
/-- Every fiber `{r : Fin n → ℝ | Tuple.sort r = σ}` of `Tuple.sort` is Borel measurable. -/
theorem measurableSet_tupleSort_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurableSet {r : Fin n → ℝ |
    Tuple.sort r = σ} := by
  have heq : {r : Fin n → ℝ | Tuple.sort r = σ} = (⋂ p : Fin n × Fin n, if p.1 ≤ p.2 then {r | r (σ
    p.1) ≤ r (σ p.2)} else univ) ∩ (⋂ p : Fin n × Fin n, if σ⁻¹ p.1 ≤ σ⁻¹ p.2 ∧ p.2 < p.1 then {r :
    Fin n → ℝ | r p.1 = r p.2}ᶜ else univ) := by
    ext r; simp only [mem_ofPred_eq, eq_comm (a := Tuple.sort r), Tuple.eq_sort_iff,
      Tuple.isStable_iff_imp, Monotone, Function.comp_apply, mem_inter_iff, mem_iInter, Prod.forall]
    refine ⟨fun ⟨hm, hst⟩ ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩,
      fun ⟨hm, hst⟩ ↦ ⟨fun i j hij ↦ by simpa [hij] using hm i j, fun i j heq_r hij ↦ ?_⟩⟩
    · split_ifs with hij <;> [exact hm hij; exact trivial]
    · split_ifs with hij <;> [exact fun heq_r ↦ hij.2.not_ge (hst heq_r hij.1); exact trivial]
    · by_contra! hlt; have h := hst i j
      simp only [hij, hlt, and_self, ↓reduceIte, mem_compl_iff, mem_ofPred_eq] at h; exact h heq_r
  rw [heq]; refine (MeasurableSet.iInter fun p ↦ ?_).inter (MeasurableSet.iInter fun p ↦ ?_)
  · split_ifs <;> [exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _);
      exact .univ]
  · split_ifs <;> [exact (measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ) p.1)
      (measurable_pi_apply p.2)).compl; exact .univ]
/-- Every fiber `{x : Fin n → X | sortingPerm π x = σ}` is measurable when `π` is measurable. -/
theorem measurableSet_sortingPerm_eq {n : ℕ} {X : Type*} [MeasurableSpace X] {π : X → ℝ} (hπ :
    Measurable π) (σ : Equiv.Perm (Fin n)) : MeasurableSet {x : Fin n → X | sortingPerm π x = σ} :=
    (measurableSet_tupleSort_eq σ).preimage (Measurable.of_eval fun i ↦ hπ.comp (measurable_pi_apply
    i))
namespace ExponentialDispersionFamily
section RegressionBandsAlg
variable (F : ExponentialDispersionFamily) {n : ℕ} {X : Type*}
section Defs
variable (J : Finset (Fin n × Fin n)) (π : X → ℝ) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (x : Fin
    n → X) (y : Fin n → ℝ) (φ α : ℝ)
/-- Regression lower calibration band at `u : X` for a given index permutation `σ`. -/
noncomputable def regressionLowerBandOfPerm (u : X) : EReal := F.meanInf ⊔ (J.filter fun p ↦ π (x (σ
    p.2)) ≤ π u).sup fun p ↦ F.singleLowerBound (α / (2 * (J.card : ℝ))) (weightedPartialMean (v ∘
    σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ
lemma regressionLowerBandOfPerm_def (u : X) : F.regressionLowerBandOfPerm J π σ v x y φ α u =
    F.meanInf ⊔ (J.filter fun p ↦ π (x (σ p.2)) ≤ π u).sup fun p ↦ F.singleLowerBound (α / (2 *
    (J.card : ℝ))) (weightedPartialMean (v ∘ σ) (y ∘ σ) p.1 p.2)
        (aggVolume (v ∘ σ) p.1 p.2) φ := by rfl
/-- Regression upper calibration band at `u : X` for a given index permutation `σ`. -/
noncomputable def regressionUpperBandOfPerm (u : X) : EReal := F.meanSup ⊓ (J.filter fun p ↦ π u ≤ π
    (x (σ p.1))).inf fun p ↦ F.singleUpperBound (α / (2 * (J.card : ℝ))) (weightedPartialMean (v ∘
    σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ
lemma regressionUpperBandOfPerm_def (u : X) : F.regressionUpperBandOfPerm J π σ v x y φ α u =
    F.meanSup ⊓ (J.filter fun p ↦ π u ≤ π (x (σ p.1))).inf fun p ↦ F.singleUpperBound (α / (2 *
    (J.card : ℝ))) (weightedPartialMean (v ∘ σ) (y ∘ σ) p.1 p.2)
        (aggVolume (v ∘ σ) p.1 p.2) φ := by rfl
/-- Regression lower calibration band `L^α_{π, (Y, X)}(u)` using `sortingPerm π x`. -/
noncomputable def regressionLowerBand (u : X) : EReal := F.regressionLowerBandOfPerm J π
    (sortingPerm π x) v x y φ α u
lemma regressionLowerBand_def (u : X) : F.regressionLowerBand J π v x y φ α u =
    F.regressionLowerBandOfPerm J π (sortingPerm π x) v x y φ α u := by rfl
/-- Regression upper calibration band `U^α_{π, (Y, X)}(u)` using `sortingPerm π x`. -/
noncomputable def regressionUpperBand (u : X) : EReal := F.regressionUpperBandOfPerm J π
    (sortingPerm π x) v x y φ α u
lemma regressionUpperBand_def (u : X) : F.regressionUpperBand J π v x y φ α u =
    F.regressionUpperBandOfPerm J π (sortingPerm π x) v x y φ α u := by rfl
/-- Algebraic agreement of `regressionLowerBandOfPerm` at `x l` with `calibrationLowerBand`. -/
theorem regressionLowerBandOfPerm_eq_calibrationLowerBand (l : Fin n) : F.regressionLowerBandOfPerm
    J π σ v x y φ α (x l) = F.calibrationLowerBand J (fun i ↦ π (x (σ i))) (v ∘ σ) (y ∘ σ) φ α
    (σ.symm l) := by
  simp [regressionLowerBandOfPerm, calibrationLowerBand_def, lowerBandAtDelta_def]
/-- Algebraic agreement of `regressionUpperBandOfPerm` at `x l` with `calibrationUpperBand`. -/
theorem regressionUpperBandOfPerm_eq_calibrationUpperBand (l : Fin n) : F.regressionUpperBandOfPerm
    J π σ v x y φ α (x l) = F.calibrationUpperBand J (fun i ↦ π (x (σ i))) (v ∘ σ) (y ∘ σ) φ α
    (σ.symm l) := by
  simp [regressionUpperBandOfPerm, calibrationUpperBand_def, upperBandAtDelta_def]
end Defs
/-- Indicator-piecewise `Finset.sup` representation of `regressionLowerBandOfPerm`. -/
theorem regressionLowerBandOfPerm_eq_sup_of_nonempty (hne_dom : (interior F.domain).Nonempty) {J :
    Finset (Fin n × Fin n)} (hJ : J.Nonempty) (π : X → ℝ) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (φ α : ℝ) (u : X) : F.regressionLowerBandOfPerm J π σ v x y φ α
    u = J.sup fun p ↦ if π (x (σ p.2)) ≤ π u then F.singleLowerBound (α / (2 * (J.card : ℝ)))
    (weightedPartialMean (v ∘ σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ else F.meanInf := by
  classical
  let f (p : Fin n × Fin n) := F.singleLowerBound (α / (2 * (J.card : ℝ))) (weightedPartialMean (v ∘
    σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ
  rw [Finset.sup_ite, regressionLowerBandOfPerm, sup_comm]
  rcases (J.filter fun p ↦ ¬ π (x (σ p.2)) ≤ π u).eq_empty_or_nonempty with he | hne
  · obtain ⟨p₀, hp₀⟩ := hJ; rw [he, Finset.sup_empty, sup_bot_eq]
    exact sup_eq_left.mpr <| le_trans (F.meanInf_le_singleLowerBound hne_dom _ _ _ φ) (Finset.le_sup
      (f := f) (Finset.mem_filter.mpr
        ⟨hp₀, by simpa using Finset.filter_eq_empty_iff.mp he hp₀⟩))
  · rw [Finset.sup_const hne]
/-- Indicator-piecewise `Finset.inf` representation of `regressionUpperBandOfPerm`. -/
theorem regressionUpperBandOfPerm_eq_inf_of_nonempty (hne_dom : (interior F.domain).Nonempty) {J :
    Finset (Fin n × Fin n)} (hJ : J.Nonempty) (π : X → ℝ) (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (φ α : ℝ) (u : X) : F.regressionUpperBandOfPerm J π σ v x y φ α
    u = J.inf fun p ↦ if π u ≤ π (x (σ p.1)) then F.singleUpperBound (α / (2 * (J.card : ℝ)))
    (weightedPartialMean (v ∘ σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ else F.meanSup := by
  classical
  let f (p : Fin n × Fin n) := F.singleUpperBound (α / (2 * (J.card : ℝ))) (weightedPartialMean (v ∘
    σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ
  rw [Finset.inf_ite, regressionUpperBandOfPerm, inf_comm]
  rcases (J.filter fun p ↦ ¬ π u ≤ π (x (σ p.1))).eq_empty_or_nonempty with he | hne
  · obtain ⟨p₀, hp₀⟩ := hJ; rw [he, Finset.inf_empty, inf_top_eq]
    exact inf_eq_left.mpr <| le_trans (Finset.inf_le (f := f) (Finset.mem_filter.mpr
        ⟨hp₀, by simpa using Finset.filter_eq_empty_iff.mp he hp₀⟩))
      (F.singleUpperBound_le_meanSup hne_dom _ _ _ φ)
  · rw [Finset.inf_const hne]
/-- Equivalence between coverage on sample points `x l` and coverage at all `u ∈ S`. -/
theorem forall_mem_regressionBandOfPerm_on_iff_sample (J : Finset (Fin n × Fin n)) (π μ_ver : X → ℝ)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (x : Fin n → X) (y : Fin n → ℝ) (φ α : ℝ) {S : Set X}
    (hxS : ∀ i, x i ∈ S) (hmono : ∀ ⦃a b : X⦄, a ∈ S → b ∈ S → π a ≤ π b → μ_ver a ≤ μ_ver b)
    (hrange : ∀ u ∈ S, F.meanInf ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤ F.meanSup) : (∀ u ∈ S,
    F.regressionLowerBandOfPerm J π σ v x y φ α u ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤
    F.regressionUpperBandOfPerm J π σ v x y φ α u) ↔ (∀ l, F.regressionLowerBandOfPerm J π σ v x y φ
    α (x l) ≤ (μ_ver (x l) : EReal) ∧ (μ_ver (x l) : EReal) ≤ F.regressionUpperBandOfPerm J π σ v x
    y φ α (x l)) := by
  let gL (p : Fin n × Fin n) := F.singleLowerBound (α / (2 * (J.card : ℝ))) (weightedPartialMean (v
    ∘ σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ
  let gU (p : Fin n × Fin n) := F.singleUpperBound (α / (2 * (J.card : ℝ))) (weightedPartialMean (v
    ∘ σ) (y ∘ σ) p.1 p.2) (aggVolume (v ∘ σ) p.1 p.2) φ
  refine ⟨fun h l ↦ h (x l) (hxS l), fun h u hu ↦ ⟨sup_le (hrange u hu).1 (Finset.sup_le fun p hp ↦
    ?_), le_inf (hrange u hu).2 (Finset.le_inf fun p hp ↦ ?_)⟩⟩
  · obtain ⟨hpJ, hrp⟩ := Finset.mem_filter.mp hp
    have hl : gL p ≤ F.regressionLowerBandOfPerm J π σ v x y φ α (x (σ p.2)) := le_sup_of_le_right
      (Finset.le_sup (f := gL) (Finset.mem_filter.mpr ⟨hpJ, le_rfl⟩))
    exact (hl.trans (h (σ p.2)).1).trans (EReal.coe_le_coe_iff.mpr (hmono (hxS (σ p.2)) hu hrp))
  · obtain ⟨hpJ, hrp⟩ := Finset.mem_filter.mp hp
    have hu_le : F.regressionUpperBandOfPerm J π σ v x y φ α (x (σ p.1)) ≤ gU p :=
      inf_le_of_right_le (Finset.inf_le (f := gU) (Finset.mem_filter.mpr ⟨hpJ, le_rfl⟩))
    exact (EReal.coe_le_coe_iff.mpr (hmono hu (hxS (σ p.1)) hrp)).trans ((h (σ p.1)).2.trans hu_le)
/-- Set-equality equivalence `A = B` on `X` under `π`-monotonicity and range bounds on `μ_ver`. -/
theorem forall_mem_regressionBand_iff_sample (J : Finset (Fin n × Fin n)) (π μ_ver : X → ℝ) (v : Fin
    n → ℝ) (x : Fin n → X) (y : Fin n → ℝ) (φ α : ℝ) (hmono : ∀ ⦃a b : X⦄, π a ≤ π b → μ_ver a ≤
    μ_ver b) (hrange : ∀ u : X, F.meanInf ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤ F.meanSup) : (∀
    u, F.regressionLowerBand J π v x y φ α u ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤
    F.regressionUpperBand J π v x y φ α u) ↔ (∀ l, F.regressionLowerBand J π v x y φ α (x l) ≤
    (μ_ver (x l) : EReal) ∧ (μ_ver (x l) : EReal) ≤ F.regressionUpperBand J π v x y φ α (x l)) := by
  simpa [regressionLowerBand, regressionUpperBand] using
    F.forall_mem_regressionBandOfPerm_on_iff_sample J π μ_ver (sortingPerm π x) v x y φ α (S :=
    univ) (fun _ ↦ trivial) (fun _ _ _ _ hab ↦ hmono hab) (fun u _ ↦ hrange u)
end RegressionBandsAlg
private lemma measurable_partMean_triple {n : ℕ} (X : Type*) [MeasurableSpace X] (σ : Equiv.Perm
    (Fin n)) (v : Fin n → ℝ) (p : Fin n × Fin n) : Measurable fun q : (Fin n → X) × (Fin n → ℝ) × X
    ↦ weightedPartialMean (v ∘ σ) (q.2.1 ∘ σ) p.1 p.2 := (measurable_weightedPartialMean (v ∘ σ) p.1
    p.2).comp (Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp (measurable_fst.comp
    measurable_snd))
private lemma measurable_of_perm_triple {n : ℕ} {X : Type*} [MeasurableSpace X] {π : X → ℝ} (hπ :
    Measurable π) {τ : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hτ : ∀ σ, MeasurableSet {r : Fin n → ℝ | τ
    r = σ}) {g : Equiv.Perm (Fin n) → (Fin n → X) × (Fin n → ℝ) × X → EReal} (hg : ∀ σ, Measurable
    (g σ)) : Measurable fun q : (Fin n → X) × (Fin n → ℝ) × X ↦ g (τ fun i ↦ π (q.1 i)) q :=
    measurable_of_fintype_partition (fun σ ↦ (hτ σ).preimage (Measurable.of_eval fun i ↦ hπ.comp
    ((measurable_pi_apply i).comp measurable_fst))) hg
section RegressionBandsMeas
variable (F : ExponentialDispersionFamily) {n : ℕ} {X : Type*} [MeasurableSpace X]
/-- Joint measurability of `(x, y, u) ↦ regressionLowerBandOfPerm ... (τ (π ∘ x))`. -/
theorem measurable_regressionLowerBandOfPerm {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J)
    {π : X → ℝ} (hπ : Measurable π) {τ : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hτ_meas : ∀ σ,
    MeasurableSet {r : Fin n → ℝ | τ r = σ}) {v : Fin n → ℝ} {φ : ℝ} (hw : ∀ i, v i / φ ∈
    F.indexSet) (α : ℝ) : Measurable fun q : (Fin n → X) × (Fin n → ℝ) × X ↦
    F.regressionLowerBandOfPerm J π (τ (fun i ↦ π (q.1 i))) v q.1 q.2.1 φ α q.2.2 := by
  classical
  refine measurable_of_perm_triple hπ hτ_meas (g := fun σ q ↦ F.regressionLowerBandOfPerm J π σ v
    q.1 q.2.1 φ α q.2.2) fun σ ↦ ?_
  simp_rw [regressionLowerBandOfPerm, filter_sup_eq_sup_ite]
  exact measurable_const.max <| measurable_finset_sup_ereal J fun p hp ↦ Measurable.ite
    (measurableSet_le (hπ.comp ((measurable_pi_apply (σ p.2)).comp measurable_fst)) (hπ.comp
    (measurable_snd.comp measurable_snd))) ((F.measurable_singleLowerBound_y
    (F.aggVolume_div_mem_indexSet (isOrderedPairSet_iff.mp hJ p hp) fun m _ ↦ hw (σ m)) _).comp
    (measurable_partMean_triple X σ v p)) measurable_const
/-- Joint measurability of `(x, y, u) ↦ regressionUpperBandOfPerm ... (τ (π ∘ x))`. -/
theorem measurable_regressionUpperBandOfPerm (J : Finset (Fin n × Fin n)) {π : X → ℝ} (hπ :
    Measurable π) {τ : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hτ_meas : ∀ σ, MeasurableSet {r : Fin n →
    ℝ | τ r = σ}) (v : Fin n → ℝ) (φ α : ℝ) : Measurable fun q : (Fin n → X) × (Fin n → ℝ) × X ↦
    F.regressionUpperBandOfPerm J π (τ (fun i ↦ π (q.1 i))) v q.1 q.2.1 φ α q.2.2 := by
  classical
  refine measurable_of_perm_triple hπ hτ_meas (g := fun σ q ↦ F.regressionUpperBandOfPerm J π σ v
    q.1 q.2.1 φ α q.2.2) fun σ ↦ ?_
  simp_rw [regressionUpperBandOfPerm, filter_inf_eq_inf_ite]
  exact measurable_const.min <| measurable_finset_inf_ereal J fun p _ ↦ Measurable.ite
    (measurableSet_le (hπ.comp (measurable_snd.comp measurable_snd)) (hπ.comp ((measurable_pi_apply
    (σ p.1)).comp measurable_fst))) ((F.measurable_singleUpperBound_y _ _ φ).comp
    (measurable_partMean_triple X σ v p)) measurable_const
end RegressionBandsMeas

/-! #### Conditional and Unconditional Coverage Theorems -/

private def InBandPerm (F : ExponentialDispersionFamily) {n : ℕ} {X : Type*} (J : Finset (Fin n ×
    Fin n)) (π : X → ℝ) (τ : (Fin n → ℝ) → Equiv.Perm (Fin n)) (v : Fin n → ℝ) (φ α : ℝ) (μ_tar : X
    → ℝ) (fx : Fin n → X) (ry : Fin n → ℝ) (u : X) : Prop := F.regressionLowerBandOfPerm J π (τ (fun
    i ↦ π (fx i))) v fx ry φ α u ≤ (μ_tar u : EReal) ∧ (μ_tar u : EReal) ≤
    F.regressionUpperBandOfPerm J π (τ (fun i ↦ π (fx i))) v fx ry φ α u
section CoverageCore
variable (F : ExponentialDispersionFamily) {n : ℕ} {X Ω : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset (Fin n × Fin n)} {θ π
    μ_ver : X → ℝ} {v : Fin n → ℝ} {φ α : ℝ} {feat : Fin n → Ω → X} {resp : Fin n → Ω → ℝ} {μX :
    Measure X} {Q : Kernel (Fin n → X) Ω}
private lemma subset_coverage_core (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) {μ_tar : X →
    ℝ} {τ : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hτ_mono : ∀ r, Monotone (r ∘ τ r)) (hφ : 0 < φ) (hα :
    1 - α ∈ Ioo 0 1) {S : Set X} (hS_meas : MeasurableSet S) (hS_ae : S ∈ ae μX) (hμ_tar_m :
    Measurable μ_tar) (hμ_tar_eq : ∀ u ∈ S, μ_tar u = μ_ver u) (hrange_S : ∀ u ∈ S, F.meanInf ≤
    (μ_tar u : EReal) ∧ (μ_tar u : EReal) ≤ F.meanSup) (hX_law : ∀ i, P.map (feat i) = μX) (hrank :
    F.IsRankingVersion θ π μ_ver μX) (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P) (hcond
    : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P) (hQ : IsRegularCondProb Q (fun ω i ↦ feat
    i ω) P) : (∀ᵐ x ∂(P.map fun ω i ↦ feat i ω), 1 - α ≤ (Q x).real {ω | ∀ u ∈ S, InBandPerm F J π τ
    v φ α μ_tar (fun i ↦ feat i ω) (fun i ↦ resp i ω) u}) ∧ ((∀ σ, MeasurableSet {r : Fin n → ℝ | τ
    r = σ}) → 1 - α ≤ P.real {ω | ∀ u ∈ S, InBandPerm F J π τ v φ α μ_tar (fun i ↦ feat i ω) (fun i
    ↦ resp i ω) u}) := by
  classical
  have := hQ.1; rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hJ0 := Finset.eq_empty_of_isEmpty J; subst hJ0
    have huniv : {ω : Ω | ∀ u ∈ S, InBandPerm F ∅ π τ v φ α μ_tar (fun i ↦ feat i ω) (fun i ↦ resp i
      ω) u} = univ := eq_univ_of_forall fun _ u hu ↦ by
        simpa [InBandPerm, regressionLowerBandOfPerm, regressionUpperBandOfPerm] using hrange_S u hu
    simp [huniv, probReal_univ, hα.2.le]
  · obtain ⟨_, _, hθ_m, hθ, _, _⟩ := hcond ⟨0, hn⟩
    have hw : ∀ i, v i / φ ∈ F.indexSet := fun i ↦ (hcond i).2.2.2.2.choose
    let feat' : Fin n → Ω → X := fun i ↦ ((hcond i).1).mk (feat i)
    let resp' : Fin n → Ω → ℝ := fun i ↦ ((hcond i).2.1).mk (resp i)
    have hfm : ∀ i, Measurable (feat' i) := fun i ↦ ((hcond i).1).measurable_mk
    have hrm : ∀ i, Measurable (resp' i) := fun i ↦ ((hcond i).2.1).measurable_mk
    have hmod_ae : ∀ᵐ ω ∂P, ∀ i, feat i ω = feat' i ω ∧ resp i ω = resp' i ω := ae_all_iff.mpr fun i
      ↦ ((hcond i).1.ae_eq_mk).and ((hcond i).2.1.ae_eq_mk)
    set Z : Ω → Fin n → X := fun ω i ↦ feat i ω; set Z' : Ω → Fin n → X := fun ω i ↦ feat' i ω
    have hZ_ae : Z =ᵐ[P] Z' := hmod_ae.mono fun _ h ↦ funext fun i ↦ (h i).1
    have hQ' : IsRegularCondProb Q Z' P := hQ.congr_ae (Measurable.of_eval hfm).aemeasurable hZ_ae
    let S₀ : Set X := S ∩ {u | μ_ver u = F.trueMeanFun θ u}
    have hS₀_meas : MeasurableSet S₀ := hS_meas.inter (measurableSet_eq_fun hrank.measurable_version
      (F.measurable_trueMeanFun hθ_m hθ))
    have hS₀_ae : ∀ᵐ x ∂(P.map Z), ∀ i, x i ∈ S₀ := by
      rw [ae_all_iff]; intro i
      have hproj : (P.map Z).map (fun x : Fin n → X ↦ x i) = μX :=
        (AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hQ.2.1).trans
        (hX_law i)
      rw [ae_iff, show {x : Fin n → X | x i ∉ S₀} = (fun x : Fin n → X ↦ x i) ⁻¹' S₀ᶜ by rfl,
        ← Measure.map_apply (measurable_pi_apply i) hS₀_meas.compl, hproj]
      exact ae_iff.mp (Filter.inter_mem hS_ae hrank.2.1)
    have hmono_tar : ∀ ⦃a b : X⦄, a ∈ S → b ∈ S → π a ≤ π b → μ_tar a ≤ μ_tar b :=
      fun a b ha hb hab ↦ by rw [hμ_tar_eq a ha, hμ_tar_eq b hb]; exact hrank.2.2 hab
    let E : Set Ω := (⋂ i, feat' i ⁻¹' S) ∩ ⋂ l, {ω | InBandPerm F J π τ v φ α μ_tar (Z' ω) (fun i ↦
      resp' i ω) (feat' l ω)}
    set B_S : Set Ω := {ω | ∀ u ∈ S, InBandPerm F J π τ v φ α μ_tar (Z ω) (fun i ↦ resp i ω) u}
    have hEB : ∀ ω, (∀ i, feat i ω = feat' i ω ∧ resp i ω = resp' i ω) → ω ∈ E → ω ∈ B_S := by
      rintro ω hω_eq ⟨hωS, hωI⟩; have hfeq : Z ω = Z' ω := funext fun i ↦ (hω_eq i).1
      have hreq : (fun i ↦ resp i ω) = fun i ↦ resp' i ω := funext fun i ↦ (hω_eq i).2
      rw [mem_ofPred_eq]; simp_rw [hfeq, hreq]
      exact (F.forall_mem_regressionBandOfPerm_on_iff_sample J π μ_tar (τ (fun i ↦ π (Z' ω i))) v
        (Z' ω) (fun i ↦ resp' i ω) φ α (fun i ↦ mem_iInter.mp hωS i) hmono_tar hrange_S).mpr fun l ↦
        mem_iInter.mp hωI l
    have hfib := ae_condProb_fiber_eq_of_measurable hQ' (Measurable.of_eval hfm) (g := fun (x : Fin
      n → X) i ↦ S.indicator (1 : X → ℝ) (x i)) (Measurable.of_eval fun i ↦
      (measurable_const.indicator hS_meas).comp (measurable_pi_apply i))
    rw [← Measure.map_congr hZ_ae] at hfib
    have hcond_E : ∀ᵐ x ∂(P.map Z), 1 - α ≤ (Q x).real E := by
      filter_upwards [hS₀_ae, F.ae_condProb_sample_disintegration hrank.1 hindep hcond hQ, hQ.ae_ae
        hmod_ae, hfib] with x hxS₀ ⟨hπ_qx, hindep_qx, hlaw_qx⟩ hmod_qx hfib_x
      set σ := τ (fun i ↦ π (x i))
      have hcompat : ∀ ⦃a b : Fin n⦄, π (x (σ a)) ≤ π (x (σ b)) → θ (x (σ a)) ≤ θ (x (σ b)) := by
        intro a b hab; have hμ := hrank.2.2 hab; rw [(hxS₀ (σ a)).2, (hxS₀ (σ b)).2] at hμ
        exact (F.trueMeanFun_le_iff hnd (hθ (x (σ a))) (hθ (x (σ b)))).mp hμ
      have hlaw_σ : ∀ i, HasLaw (resp (σ i)) (F.edfMeasure (θ (x (σ i))) (v (σ i)) φ) (Q x) := fun i
        ↦ hlaw_qx (σ i)
      have hcov := F.calibrationBand_coverage_of_ranking hnd hJ hφ hα (v := v ∘ σ) (r := fun i ↦ π
        (x (σ i))) (θ := fun i ↦ θ (x (σ i))) (fun i ↦ hw (σ i)) (fun i ↦ hθ (x (σ i))) (fun _ _ hab
        ↦ hcompat (hτ_mono (fun i ↦ π (x i)) hab)) hcompat ((iIndepFun_precomp_of_bijective
        σ.bijective).mpr hindep_qx) hlaw_σ
      simp_rw [fun i ↦ F.integral_of_hasLaw_edfMeasure (hlaw_σ i) (hw (σ i)) (hθ (x (σ i)))] at hcov
      refine hcov.trans (measureReal_mono_of_ae (hπ_qx.and (hmod_qx.and (hfib_x.mono fun _ h i ↦
        congrFun h i))) fun ω ⟨hω_π, hω_eq, hωF⟩ hω_cal ↦ ?_)
      have hx'S : ∀ i, feat' i ω ∈ S := fun i ↦ by
        have hdi := hωF i; rw [indicator_of_mem (hxS₀ i).1] at hdi
        by_contra hnot; rw [indicator_of_notMem hnot] at hdi; norm_num at hdi
      have hπ' : ∀ i, π (feat' i ω) = π (x i) := fun i ↦ (hω_eq i).1 ▸ hω_π i
      have hτ_eq : τ (fun i ↦ π (feat' i ω)) = σ := congrArg τ (funext hπ')
      have hreq : (fun i ↦ resp' i ω) = fun i ↦ resp i ω := funext fun i ↦ (hω_eq i).2.symm
      refine ⟨mem_iInter.mpr hx'S, mem_iInter.mpr fun l ↦ ?_⟩
      have hμ_eq : μ_tar (feat' l ω) = F.trueMeanFun θ (x l) := by
        rw [hμ_tar_eq _ (hx'S l), le_antisymm (hrank.2.2 (hπ' l).le) (hrank.2.2 (hπ' l).ge), (hxS₀
          l).2]
      have hcal_l : F.regressionLowerBandOfPerm J π σ v x (fun i ↦ resp i ω) φ α (x l) ≤
        (F.trueMeanFun θ (x l) : EReal) ∧ (F.trueMeanFun θ (x l) : EReal) ≤
        F.regressionUpperBandOfPerm J π σ v x (fun i ↦ resp i ω) φ α (x l) := by
        rw [trueMeanFun_def, F.regressionLowerBandOfPerm_eq_calibrationLowerBand,
          F.regressionUpperBandOfPerm_eq_calibrationUpperBand]
        simpa only [Function.comp_def, Equiv.apply_symm_apply] using hω_cal (σ.symm l)
      simpa only [mem_ofPred_eq, InBandPerm, Z', hτ_eq, hreq, hμ_eq, regressionLowerBandOfPerm,
        regressionUpperBandOfPerm, hπ'] using hcal_l
    refine ⟨?_, fun hτ_meas ↦ ?_⟩
    · filter_upwards [hcond_E, hQ.ae_ae hmod_ae] with x hx hmod_qx
      exact hx.trans (measureReal_mono_of_ae hmod_qx hEB)
    · have hE_meas : MeasurableSet E := by
        refine (MeasurableSet.iInter fun i ↦ (hfm i) hS_meas).inter (.iInter fun l ↦ ?_)
        have htr : Measurable fun ω ↦ (Z' ω, (fun i ↦ resp' i ω), feat' l ω) := (Measurable.of_eval
          hfm).prodMk ((Measurable.of_eval hrm).prodMk (hfm l))
        have hμ_l : Measurable fun ω ↦ (μ_tar (feat' l ω) : EReal) := measurable_toEReal.comp
          (hμ_tar_m.comp (hfm l))
        exact (measurableSet_le ((F.measurable_regressionLowerBandOfPerm hJ hrank.1 hτ_meas hw
          α).comp htr) hμ_l).inter (measurableSet_le hμ_l ((F.measurable_regressionUpperBandOfPerm J
          hrank.1 hτ_meas v φ α).comp htr))
      exact (hQ.measureReal_ge_of_ae_ge hE_meas hcond_E).trans (measureReal_mono_of_ae hmod_ae hEB)
private lemma ae_trueMean_pair (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα
    : 1 - α ∈ Ioo 0 1) (hX_law : ∀ i, P.map (feat i) = μX) (hrank : F.IsRankingVersion θ π μ_ver μX)
    (hindep : iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P) (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ
    (feat i) (resp i) P) (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P) (hθ_m : Measurable θ) (hθ
    : ∀ u, θ u ∈ interior F.domain) : (∀ᵐ x ∂(P.map fun ω i ↦ feat i ω), 1 - α ≤ (Q x).real {ω | ∀ᵐ
    u ∂μX, F.regressionLowerBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u ≤ (F.trueMeanFun
    θ u : EReal) ∧ (F.trueMeanFun θ u : EReal) ≤ F.regressionUpperBand J π v (fun i ↦ feat i ω) (fun
    i ↦ resp i ω) φ α u}) ∧ 1 - α ≤ P.real {ω | ∀ᵐ u ∂μX, F.regressionLowerBand J π v (fun i ↦ feat
    i ω) (fun i ↦ resp i ω) φ α u ≤ (F.trueMeanFun θ u : EReal) ∧ (F.trueMeanFun θ u : EReal) ≤
    F.regressionUpperBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u} := by
  have := hQ.1
  have hc := F.subset_coverage_core hnd hJ Tuple.monotone_sort hφ hα (measurableSet_eq_fun
    hrank.measurable_version (F.measurable_trueMeanFun hθ_m hθ)) hrank.2.1 (F.measurable_trueMeanFun
    hθ_m hθ) (fun _ hu ↦ hu.symm) (fun u _ ↦ ⟨F.meanInf_le_coe (F.trueMeanFun_mem_meanSpace (hθ u)),
    F.coe_le_meanSup (F.trueMeanFun_mem_meanSpace (hθ u))⟩) hX_law hrank hindep hcond hQ
  exact ⟨hc.1.mono fun _ hx ↦ hx.trans (measureReal_mono fun _ hω ↦ hrank.2.1.mono fun u ↦ hω u),
    (hc.2 measurableSet_tupleSort_eq).trans (measureReal_mono fun _ hω ↦ hrank.2.1.mono fun u ↦ hω
    u)⟩
variable (hnd : F.IsNondegenerate) (hJ : IsOrderedPairSet J) (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1)
    (hX_law : ∀ i, P.map (feat i) = μX) (hrank : F.IsRankingVersion θ π μ_ver μX) (hindep :
    iIndepFun (fun i ω ↦ (feat i ω, resp i ω)) P) (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i)
    (resp i) P) (hQ : IsRegularCondProb Q (fun ω i ↦ feat i ω) P)
include hnd hJ hφ hα hX_law hrank hindep hcond hQ
/-- Conditional `1 - α` simultaneous regression band coverage on `X` for sorting selector `τ`. -/
theorem regressionBandOfPerm_condCoverage {τ : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hτ_mono : ∀ r,
    Monotone (r ∘ τ r)) (hrange : ∀ u, F.meanInf ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤
    F.meanSup) : ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω), 1 - α ≤ (Q x).real {ω | ∀ u : X,
    F.regressionLowerBandOfPerm J π (τ (fun i ↦ π (feat i ω))) v (fun i ↦ feat i ω) (fun i ↦ resp i
    ω) φ α u ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤ F.regressionUpperBandOfPerm J π (τ (fun i ↦ π
    (feat i ω))) v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u} := by
  simpa [InBandPerm] using (F.subset_coverage_core hnd hJ hτ_mono hφ hα .univ univ_mem
    hrank.measurable_version (fun _ _ ↦ rfl) (fun u _ ↦ hrange u) hX_law hrank hindep hcond hQ).1
/-- Conditional `1 - α` simultaneous regression band coverage on `X` using `sortingPerm π`. -/
theorem regressionBand_condCoverage (hrange : ∀ u, F.meanInf ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal)
    ≤ F.meanSup) : ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω), 1 - α ≤ (Q x).real {ω | ∀ u : X,
    F.regressionLowerBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u ≤ (μ_ver u : EReal) ∧
    (μ_ver u : EReal) ≤ F.regressionUpperBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u} :=
    F.regressionBandOfPerm_condCoverage hnd hJ hφ hα hX_law hrank hindep hcond hQ
    Tuple.monotone_sort hrange
/-- Unconditional `1 - α` simultaneous regression band coverage on `X` for sorting selector `τ`. -/
theorem regressionBandOfPerm_coverage {τ : (Fin n → ℝ) → Equiv.Perm (Fin n)} (hτ_mono : ∀ r,
    Monotone (r ∘ τ r)) (hτ_meas : ∀ σ, MeasurableSet {r : Fin n → ℝ | τ r = σ}) (hrange : ∀ u,
    F.meanInf ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤ F.meanSup) : 1 - α ≤ P.real {ω | ∀ u : X,
    F.regressionLowerBandOfPerm J π (τ (fun i ↦ π (feat i ω))) v (fun i ↦ feat i ω) (fun i ↦ resp i
    ω) φ α u ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤ F.regressionUpperBandOfPerm J π (τ (fun i ↦ π
    (feat i ω))) v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u} := by
  simpa [InBandPerm] using (F.subset_coverage_core hnd hJ hτ_mono hφ hα .univ univ_mem
    hrank.measurable_version (fun _ _ ↦ rfl) (fun u _ ↦ hrange u) hX_law hrank hindep hcond hQ).2
    hτ_meas
/-- Unconditional `1 - α` simultaneous regression band coverage on `X` using `sortingPerm π`. -/
theorem regressionBand_coverage (hrange : ∀ u, F.meanInf ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤
    F.meanSup) : 1 - α ≤ P.real {ω | ∀ u : X, F.regressionLowerBand J π v (fun i ↦ feat i ω) (fun i
    ↦ resp i ω) φ α u ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤ F.regressionUpperBand J π v (fun i ↦
    feat i ω) (fun i ↦ resp i ω) φ α u} := F.regressionBandOfPerm_coverage hnd hJ hφ hα hX_law hrank
    hindep hcond hQ Tuple.monotone_sort measurableSet_tupleSort_eq hrange
/-- Conditional `1 - α` simultaneous `μX`-a.e. coverage of `F.trueMeanFun θ` under `Q x`. -/
theorem regressionBand_ae_trueMean_condCoverage (hθ_m : Measurable θ) (hθ : ∀ u, θ u ∈ interior
    F.domain) : ∀ᵐ x ∂(P.map fun ω i ↦ feat i ω), 1 - α ≤ (Q x).real {ω | ∀ᵐ u ∂μX,
    F.regressionLowerBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u ≤ (F.trueMeanFun θ u :
    EReal) ∧ (F.trueMeanFun θ u : EReal) ≤ F.regressionUpperBand J π v (fun i ↦ feat i ω) (fun i ↦
    resp i ω) φ α u} := (F.ae_trueMean_pair hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ).1
/-- Unconditional `1 - α` simultaneous `μX`-a.e. coverage of `F.trueMeanFun θ`. -/
theorem regressionBand_ae_trueMean_coverage (hθ_m : Measurable θ) (hθ : ∀ u, θ u ∈ interior
    F.domain) : 1 - α ≤ P.real {ω | ∀ᵐ u ∂μX, F.regressionLowerBand J π v (fun i ↦ feat i ω) (fun i
    ↦ resp i ω) φ α u ≤ (F.trueMeanFun θ u : EReal) ∧ (F.trueMeanFun θ u : EReal) ≤
    F.regressionUpperBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u} := (F.ae_trueMean_pair
    hnd hJ hφ hα hX_law hrank hindep hcond hQ hθ_m hθ).2
end CoverageCore
/-- Specialization of `regressionBand_ae_trueMean_coverage` to `μX = P.map (feat 0)` (`n ≥ 1`). -/
theorem regressionBand_ae_trueMean_coverage_of_identDistrib (F : ExponentialDispersionFamily) (hnd :
    F.IsNondegenerate) {n : ℕ} [NeZero n] {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {P :
    Measure Ω} [IsProbabilityMeasure P] {J : Finset (Fin n × Fin n)} (hJ : IsOrderedPairSet J) {θ π
    μ_ver : X → ℝ} {v : Fin n → ℝ} {φ α : ℝ} (hφ : 0 < φ) (hα : 1 - α ∈ Ioo 0 1) {feat : Fin n → Ω →
    X} {resp : Fin n → Ω → ℝ} {Q : Kernel (Fin n → X) Ω} (hident : ∀ i, IdentDistrib (feat i) (feat
    0) P P) (hrank : F.IsRankingVersion θ π μ_ver (P.map (feat 0))) (hindep : iIndepFun (fun i ω ↦
    (feat i ω, resp i ω)) P) (hcond : ∀ i, F.HasCondEDFLaw θ (v i) φ (feat i) (resp i) P) (hQ :
    IsRegularCondProb Q (fun ω i ↦ feat i ω) P) : 1 - α ≤ P.real {ω | ∀ᵐ u ∂(P.map (feat 0)),
    F.regressionLowerBand J π v (fun i ↦ feat i ω) (fun i ↦ resp i ω) φ α u ≤ (F.trueMeanFun θ u :
    EReal) ∧ (F.trueMeanFun θ u : EReal) ≤ F.regressionUpperBand J π v (fun i ↦ feat i ω) (fun i ↦
    resp i ω) φ α u} := by
  obtain ⟨_, _, hθ_m, hθ, _, _⟩ := hcond 0
  exact F.regressionBand_ae_trueMean_coverage hnd hJ hφ hα (fun i ↦ (hident i).map_eq) hrank hindep
    hcond hQ hθ_m hθ
/-- Sharpness witness for `μ_ver(x) ∈ [F.meanInf, F.meanSup]` in everywhere coverage: for any
non-degenerate EDF with `F.meanSup < ⊤` and `n ≥ 1`, all standing assumptions hold on `X = ℝ` with
`μX = volume.restrict (Ioo 0 1)` while the everywhere-in-`ℝ` coverage event is empty. -/
theorem exists_regressionBand_coverage_counterexample (F : ExponentialDispersionFamily) (hnd :
    F.IsNondegenerate) (hsup : F.meanSup < ⊤) {n : ℕ} [NeZero n] : ∃ (P : Measure (Fin n → ℝ × ℝ))
    (_ : IsProbabilityMeasure P) (θ μ_ver : ℝ → ℝ) (v : Fin n → ℝ) (feat : Fin n → (Fin n → ℝ × ℝ) →
    ℝ) (resp : Fin n → (Fin n → ℝ × ℝ) → ℝ) (Q : Kernel (Fin n → ℝ) (Fin n → ℝ × ℝ)), (∀ x, θ x ∈
    interior F.domain) ∧ (∀ i, 0 < v i ∧ v i / 1 ∈ F.indexSet) ∧ iIndepFun (fun i ω ↦ (feat i ω,
    resp i ω)) P ∧ (∀ i, IdentDistrib (feat i) (feat 0) P P) ∧ (∀ i, F.HasCondEDFLaw θ (v i) 1 (feat
    i) (resp i) P) ∧ F.IsRankingVersion θ id μ_ver (P.map (feat 0)) ∧ IsRegularCondProb Q (fun ω i ↦
    feat i ω) P ∧ ∀ (J : Finset (Fin n × Fin n)) (α : ℝ), {ω | ∀ u : ℝ, F.regressionLowerBand J id v
    (fun i ↦ feat i ω) (fun i ↦ resp i ω) 1 α u ≤ (μ_ver u : EReal) ∧ (μ_ver u : EReal) ≤
    F.regressionUpperBand J id v (fun i ↦ feat i ω) (fun i ↦ resp i ω) 1 α u} = ∅ := by
  obtain ⟨⟨θ₀, hθ₀⟩, _⟩ := F.isNondegenerate_iff.mp hnd; obtain ⟨w₀, hw₀⟩ := F.indexSet_nonempty
  have hw₀_div : w₀ / 1 ∈ F.indexSet := by simpa using hw₀
  let μX : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1); have : IsProbabilityMeasure μX := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩
  let ν₀ : Measure ℝ := F.edfMeasure θ₀ w₀ 1
  have : IsProbabilityMeasure ν₀ := F.isProbabilityMeasure_edfMeasure hw₀_div (interior_subset hθ₀)
  let P : Measure (Fin n → ℝ × ℝ) := Measure.pi fun _ : Fin n ↦ μX.prod ν₀
  let feat : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
  let resp : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hfm : ∀ i, Measurable (feat i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hrm : ∀ i, Measurable (resp i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hmap_pair : ∀ i, P.map (fun ω ↦ (feat i ω, resp i ω)) = μX.prod ν₀ := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ μX.prod ν₀) i).map_eq
  have hmap_feat : ∀ i, P.map (feat i) = μX := fun i ↦ by
    change P.map (Prod.fst ∘ fun ω ↦ (feat i ω, resp i ω)) = μX
    rw [← Measure.map_map measurable_fst ((hfm i).prodMk (hrm i)), hmap_pair i]
    exact Measure.fst_prod
  let μ₀ := deriv F.cumulant θ₀
  have hμ₀_le := F.coe_le_meanSup (F.mem_meanSpace_iff.mpr ⟨θ₀, hθ₀, rfl⟩)
  let M := F.meanSup.toReal
  have hsup_coe : (M : EReal) = F.meanSup := EReal.coe_toReal hsup.ne (ne_of_gt ((EReal.bot_lt_coe
    μ₀).trans_le hμ₀_le))
  have hμ₀_real : μ₀ ≤ M := EReal.coe_le_coe_iff.mp (hsup_coe.symm ▸ hμ₀_le)
  let μ_ver : ℝ → ℝ := fun x ↦ if x < 1 then μ₀ else M + 1
  refine ⟨P, inferInstance, fun _ ↦ θ₀, μ_ver, fun _ ↦ w₀, feat, resp, condDistrib id (fun ω i ↦
    feat i ω) P, fun _ ↦ hθ₀, fun _ ↦ ⟨F.indexSet_pos hw₀, hw₀_div⟩, iIndepFun_pi fun _ ↦
    aemeasurable_id,
    fun i ↦ ⟨(hfm i).aemeasurable, (hfm 0).aemeasurable, by rw [hmap_feat i, hmap_feat 0]⟩,
    fun i ↦ ⟨(hfm i).aemeasurable, (hrm i).aemeasurable, measurable_const, fun _ ↦ hθ₀, hw₀_div,
      ?_⟩,
    ⟨measurable_id, ?_, fun a b hab ↦ ?_⟩,
    isRegularCondProb_condDistrib (Measurable.of_eval hfm).aemeasurable,
    fun J α ↦ eq_empty_iff_forall_notMem.mpr fun ω hω ↦ ?_⟩
  · rw [hmap_pair i, hmap_feat i, show F.edfKernel (fun _ ↦ θ₀) w₀ 1 measurable_const
      (fun _ ↦ hθ₀) hw₀_div = Kernel.const ℝ ν₀ by ext _ _ _; rfl, Measure.compProd_const]
  · rw [hmap_feat 0]; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [μ_ver, hx.2, trueMeanFun_def, μ₀]
  · dsimp only [id_eq] at hab; dsimp only [μ_ver]; split_ifs <;> linarith
  · have hgt : F.meanSup < (μ_ver 1 : EReal) := by
      rw [show μ_ver 1 = M + 1 by simp [μ_ver], ← hsup_coe, EReal.coe_lt_coe_iff]; linarith
    exact not_le_of_gt hgt ((hω 1).2.trans inf_le_left)
end ExponentialDispersionFamily
end Papers.arxiv_2503_18896
