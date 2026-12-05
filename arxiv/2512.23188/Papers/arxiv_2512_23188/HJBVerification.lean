module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Junke Yang, Soren L. Larsen,
   Pamela P. Martinez, Gokce Dayanikli, "Incorporating Authority Perception, Economic Status,
   and Behavioral Response in Infectious Disease Control", arXiv:2512.23188,
   https://arxiv.org/abs/2512.23188. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23188.SIRHamiltonian

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2512_23188.SurveyCalibration
import TauCeti.Analysis.Matrix.Normed

/-!
# Value Functions, HJB Verification, and Coupled SIR FBODE Equilibrium Theorem

Value functions `u_t^k(e)`, dynamic programming verification along Carathéodory Markov evolutions,
coupled forward-backward ODE equilibrium characterization, interior
unclipped formula agreement, and explicit non-vacuity witnesses from Huaning Liu, Junke Yang,
Soren L. Larsen, Pamela P. Martinez, and Gökçe Dayanıklı, *Incorporating Authority Perception,
Economic Status, and Behavioral Response in Infectious Disease Control* (`arXiv:2512.23188`,
main text lines 282--332 and SI Section 2 lines 507--592).

## Main declarations

* `costImage`, `valueFun`, `boundedValueFun`, `nonempty_valueFun_image`, `bddBelow_valueFun_image`,
  `nonempty_boundedValueFun_image`, `bddBelow_boundedValueFun_image`: representative-agent value
  functions and domain nonemptiness / lower-boundedness guards.
* `hjb_verification_bounded_le`, `hjb_verification_bounded_eq`, `boundedValueFun_eq_of_hjb`,
  `isBoundedBestResponseControl_of_hjb`: single-group bounded dynamic programming verification.
* `hjb_verification_unbounded_le`, `hjb_verification_unbounded_eq`, `valueFun_eq_of_hjb`,
  `isBestResponseControl_of_hjb`: single-group unbounded dynamic programming verification.
* `sirFBODE_bounded_verification`, `sirFBODE_unbounded_verification`,
  `sirFBODE_bounded_verification_of_boundedPolicy`,
  `sirFBODE_unbounded_verification_of_boundedPolicy`, `sirFBODE_interior_unclipped`:
  coupled multi-population FBODE Nash equilibrium verification and
  interior unclipped equivalence.
* `exists_isSIRFBODESolution_and_isBoundedSIRFBODESolution`: explicit coupled FBODE witness.

## Source correspondence

* Main text Equilibrium Characterization (lines 282--332), Assumption `\label{assu:fbode}`
  (lines 502--505 with `\bar{\lambda} ≤ 1`), & SI Section 2 (`\label{the:fbode_sir}`,
  `\eqref{eq:alphaS}`--`\eqref{eq:FBODE}`, lines 507--592) of `arXiv:2512.23188`: `valueFun`,
  `boundedValueFun`, `sirFBODE_bounded_verification`, `sirFBODE_unbounded_verification`,
  `sirFBODE_bounded_verification_of_boundedPolicy`, `sirFBODE_interior_unclipped`.

## Formalization Notes

In SI Section 2 (`\label{the:fbode_sir}`, lines 511--514), the equilibrium socialization and
vaccination controls are displayed using unconstrained first-order formulas without projection onto
`[0, 1]` and `[0, V]` / `[0, ∞)`; `sirFBODE_bounded_verification` and
`sirFBODE_unbounded_verification` prove the characterization using box-projected controls, while
`sirFBODE_interior_unclipped` recovers the unclipped expressions when they lie in the feasible box
(boundary exit counterexample in `ErrataCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2512_23188

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

private lemma contOn_proj {T : ℝ} {u : ℝ → StateVec} (hc : ContinuousOn u (Icc 0 T))
    (e : SIRState) : ContinuousOn (fun t ↦ u t e) (Icc 0 T) :=
  (EuclideanSpace.proj (𝕜 := ℝ) e).continuous.comp_continuousOn hc

private lemma cont_projIcc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    Continuous fun t ↦ f (projIcc 0 T hT t) :=
  hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc 0 T hT t).2

/-! ### 1. Value functions, HJB verification, and coupled FBODE characterization -/

section ValueAndHJB
/-- Image of a control set `S` under `expectedCostFrom P lam k T z · · t e`. -/
noncomputable def costImage (P : EpidemicParams) (lam : Policy) (k : PopulationGroup) (T : ℝ)
    (z : ℝ → ℝ) (t : ℝ) (e : SIRState) (S : Set ((SIRState → ℝ → ℝ) × (ℝ → ℝ))) : Set ℝ :=
  (fun c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) ↦ expectedCostFrom P lam k T z c.1 c.2 t e) '' S
lemma costImage_def (P : EpidemicParams) (lam : Policy) (k : PopulationGroup) (T : ℝ) (z : ℝ → ℝ)
    (t : ℝ) (e : SIRState) (S : Set ((SIRState → ℝ → ℝ) × (ℝ → ℝ))) :
    costImage P lam k T z t e S =
      (fun c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) ↦
        expectedCostFrom P lam k T z c.1 c.2 t e) '' S := by rfl

/-- Optimal value function over admissible SIR controls starting from `(t, e)`. -/
noncomputable def valueFun (P : EpidemicParams) (lam : Policy) (k : PopulationGroup) (T : ℝ)
    (z : ℝ → ℝ) (t : ℝ) (e : SIRState) : ℝ :=
  sInf (costImage P lam k T z t e {c | IsAdmissibleSIRControl T c.1 c.2})
lemma valueFun_def (P : EpidemicParams) (lam : Policy) (k : PopulationGroup) (T : ℝ) (z : ℝ → ℝ)
    (t : ℝ) (e : SIRState) : valueFun P lam k T z t e =
      sInf ((fun c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) ↦ expectedCostFrom P lam k T z c.1 c.2 t e) ''
        {c | IsAdmissibleSIRControl T c.1 c.2}) := by rfl

/-- Optimal value function over `V`-bounded SIR controls starting from `(t, e)`. -/
noncomputable def boundedValueFun (P : EpidemicParams) (lam : Policy) (k : PopulationGroup)
    (T V : ℝ) (z : ℝ → ℝ) (t : ℝ) (e : SIRState) : ℝ :=
  sInf (costImage P lam k T z t e {c | IsBoundedSIRControl T V c.1 c.2})
lemma boundedValueFun_def (P : EpidemicParams) (lam : Policy) (k : PopulationGroup) (T V : ℝ)
    (z : ℝ → ℝ) (t : ℝ) (e : SIRState) : boundedValueFun P lam k T V z t e =
      sInf ((fun c : (SIRState → ℝ → ℝ) × (ℝ → ℝ) ↦ expectedCostFrom P lam k T z c.1 c.2 t e) ''
        {c | IsBoundedSIRControl T V c.1 c.2}) := by rfl

section CoreHJB
variable {P : EpidemicParams} {hP : IsAdmissibleParams P} {lam : Policy} {k : PopulationGroup}
  {T : ℝ} {hT : 0 ≤ T} {z : ℝ → ℝ} {hc_z : ContinuousOn z (Icc 0 T)}
  {hz_nn : ∀ s ∈ Icc 0 T, 0 ≤ z s}

private lemma locIntGen_of_contOn_z (hP : IsAdmissibleParams P) (k : PopulationGroup) {T : ℝ}
    (hT : 0 ≤ T) {z : ℝ → ℝ} (hc_z : ContinuousOn z (Icc 0 T)) (hz_nn : ∀ t ∈ Icc 0 T, 0 ≤ z t)
    {a : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} (hctrl : IsAdmissibleSIRControl T a nu) :
    Matrix.IsLocallyIntegrableGenerator (controlledSIRGeneratorPath P k T z (a .S) nu) := by
  let zProj : ℝ → ℝ := fun t ↦ z (projIcc 0 T hT t)
  have hz_cont := cont_projIcc hT hc_z
  have heq : controlledSIRGeneratorPath P k T z (a .S) nu =
      controlledSIRGeneratorPath P k T zProj (a .S) nu := by
    ext t e e'; by_cases ht : t ∈ Icc 0 T
    · simp only [controlledSIRGeneratorPath_of_mem _ _ _ _ _ _ ht, zProj, projIcc_of_mem hT ht]
    · simp only [controlledSIRGeneratorPath_of_notMem _ _ _ _ _ _ ht]
  rw [heq]; exact isLocallyIntegrableGenerator_controlledSIRGeneratorPath hP k hz_cont.measurable
    hz_cont.continuousOn.integrableOn_Icc
    (fun t ht ↦ by simpa only [zProj, projIcc_of_mem hT ht] using hz_nn t ht) hctrl

/-- Admissible-control cost image is nonempty (zero control witness). -/
theorem nonempty_valueFun_image (P : EpidemicParams) (lam : Policy) (k : PopulationGroup) (T : ℝ)
    (z : ℝ → ℝ) (t : ℝ) (e : SIRState) :
    (costImage P lam k T z t e {c | IsAdmissibleSIRControl T c.1 c.2}).Nonempty :=
  ⟨_, ⟨(fun _ _ ↦ 0, fun _ ↦ 0), ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    measurable_const, fun _ _ ↦ le_rfl,
    integrableOn_const (C := (0 : ℝ) ^ 2) (hs := measure_Icc_lt_top.ne)⟩, rfl⟩⟩

/-- Bounded-control cost image is nonempty when `0 ≤ V` (zero control witness). -/
theorem nonempty_boundedValueFun_image (P : EpidemicParams) (lam : Policy) (k : PopulationGroup)
    (T : ℝ) {V : ℝ} (hV : 0 ≤ V) (z : ℝ → ℝ) (t : ℝ) (e : SIRState) :
    (costImage P lam k T z t e {c | IsBoundedSIRControl T V c.1 c.2}).Nonempty :=
  ⟨_, ⟨(fun _ _ ↦ 0, fun _ ↦ 0), ⟨fun _ ↦ measurable_const, fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    measurable_const, fun _ _ ↦ ⟨le_rfl, hV⟩⟩, rfl⟩⟩

/-- Admissible-control cost image is bounded below by `0` on `[0, T]`. -/
theorem bddBelow_valueFun_image (hP : IsAdmissibleParams P) (lam : Policy) (k : PopulationGroup)
    {T : ℝ} (hT : 0 ≤ T) {z : ℝ → ℝ} (hc_z : ContinuousOn z (Icc 0 T))
    (hz_nn : ∀ s ∈ Icc 0 T, 0 ≤ z s) {t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) (e : SIRState) :
    BddBelow (costImage P lam k T z t e {c | IsAdmissibleSIRControl T c.1 c.2}) :=
  ⟨0, fun _ ⟨_, hc, hce⟩ ↦ hce ▸ expectedCostFrom_nonneg hP lam
    (locIntGen_of_contOn_z hP k hT hc_z hz_nn hc) ht htT e⟩

/-- Bounded-control cost image is bounded below by `0` on `[0, T]`. -/
theorem bddBelow_boundedValueFun_image (hP : IsAdmissibleParams P) (lam : Policy)
    (k : PopulationGroup) {T : ℝ} (hT : 0 ≤ T) (V : ℝ) {z : ℝ → ℝ}
    (hc_z : ContinuousOn z (Icc 0 T)) (hz_nn : ∀ s ∈ Icc 0 T, 0 ≤ z s) {t : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) (e : SIRState) :
    BddBelow (costImage P lam k T z t e {c | IsBoundedSIRControl T V c.1 c.2}) :=
  ⟨0, fun _ ⟨_, hc, hce⟩ ↦ hce ▸ expectedCostFrom_nonneg hP lam
    (locIntGen_of_contOn_z hP k hT hc_z hz_nn hc.toAdmissible) ht htT e⟩

section MatrixEntryBridge
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
private def matCLM (e e' : SIRState) : Matrix SIRState SIRState ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M e e', map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply e e' }
private lemma ac_ae_deriv_of_contOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f F : ℝ → E} {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ s ∈ Ioo 0 T, HasDerivAt f (F s) s) : AbsolutelyContinuousOnInterval f t T ∧
      ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt f (F s) s := by
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral htT
    ((hF.mono (Icc_subset_Icc ht le_rfl)).integrableOn_Icc)).mpr fun r hr ↦ ?_
  have hsub : Icc t r ⊆ Icc 0 T := Icc_subset_Icc ht hr.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hf.mono hsub)
    (fun s hs ↦ hd s ⟨ht.trans_lt hs.1, hs.2.trans_le hr.2⟩)
    ((hF.mono hsub).intervalIntegrable_of_Icc hr.1), add_sub_cancel]

section WithU
variable {u F : ℝ → StateVec} {hu_cont : ContinuousOn u (Icc 0 T)} {hu_T : u T = 0}
  {hF_cont : ContinuousOn F (Icc 0 T)} {hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (F s) s}
include hP hT hc_z hz_nn hu_cont hu_T hF_cont hu_deriv
private lemma hjb_core {a : SIRState → ℝ → ℝ} {nu : ℝ → ℝ} (hctrl : IsAdmissibleSIRControl T a nu)
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) :
    let q := agentStateFlowFrom P k T z (a .S) nu t e; let Φ := fun s ↦ ∑ e', q s e' * u s e'
    AbsolutelyContinuousOnInterval Φ t T ∧
    (∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt Φ (∑ j, q s j *
      (sirHamiltonian P lam k s (z s) j (a j s) (nu s) (u s) + F s j -
        runningCost P lam k s j (a j s) (nu s))) s) ∧ u t e = ∫ s in t..T, (-deriv Φ s) := by
  intro q Φ; have hgen := locIntGen_of_contOn_z hP k hT hc_z hz_nn hctrl
  obtain ⟨hu_ac, hu_ae⟩ := ac_ae_deriv_of_contOn ht.1 ht.2 hu_cont hF_cont hu_deriv
  let G := controlledSIRGeneratorPath P k T z (a .S) nu
  let qM : ℝ → SIRState → ℝ := fun r e' ↦ Matrix.markovEvolution G t r e e'
  have hΦ_eq : Φ = fun s ↦ ∑ e', qM s e' * u s e' :=
    funext fun s ↦ Finset.sum_congr rfl fun e' _ ↦
      congrArg (· * u s e') (agentStateFlowFrom_apply P k T z (a .S) nu t e s e')
  have hq_ac := Matrix.absolutelyContinuousOnInterval_markovEvolution hgen ht.1 ht.2
  have hterm_ac (e' : SIRState) : AbsolutelyContinuousOnInterval (fun s ↦ qM s e' * u s e') t T :=
    ((matCLM e e').lipschitzWith.comp_absolutelyContinuousOnInterval hq_ac).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) e').lipschitzWith.comp_absolutelyContinuousOnInterval hu_ac)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t T := by
    rw [hΦ_eq, show (fun s ↦ ∑ e', qM s e' * u s e') =
      fun s ↦ qM s .S * u s .S + qM s .I * u s .I + qM s .R * u s .R from funext fun _ ↦
        sum_SIRState _]
    exact ((hterm_ac .S).add (hterm_ac .I)).add (hterm_ac .R)
  have hΦ_ae : ∀ᵐ s ∂volume.restrict (Icc t T), HasDerivAt Φ (∑ j, q s j *
      (sirHamiltonian P lam k s (z s) j (a j s) (nu s) (u s) + F s j -
        runningCost P lam k s j (a j s) (nu s))) s := by
    rw [hΦ_eq]; filter_upwards [Matrix.ae_hasDerivAt_markovEvolution hgen ht.1 ht.2, hu_ae,
      ae_restrict_mem measurableSet_Icc] with s hdq hdu hs
    have htd (e' : SIRState) : HasDerivAt (fun r ↦ qM r e' * u r e')
        ((Matrix.markovEvolution G t s * G s) e e' * u s e' + qM s e' * F s e') s :=
      ((matCLM e e').hasFDerivAt.comp_hasDerivAt s hdq).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) e').hasFDerivAt.comp_hasDerivAt s hdu)
    refine (HasDerivAt.fun_sum fun e' _ ↦ htd e').congr_deriv ?_
    have hGs := controlledSIRGeneratorPath_of_mem P k T z (a .S) nu
      (Icc_subset_Icc ht.1 le_rfl hs)
    have hswap : (∑ e', (Matrix.markovEvolution G t s * G s) e e' * u s e') = ∑ j, q s j *
        ∑ e', controlledSIRGenerator P k (z s) (a .S s) (nu s) j e' * u s e' := by
      simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]; dsimp only [qM, G]
      rw [hGs, ← agentStateFlowFrom_apply]
    have hham (j : SIRState) : (∑ e', controlledSIRGenerator P k (z s) (a .S s) (nu s) j e' *
        u s e') = sirHamiltonian P lam k s (z s) j (a j s) (nu s) (u s) -
          runningCost P lam k s j (a j s) (nu s) := by
      rw [sirHamiltonian_def]; cases j <;> simp [sum_SIRState]
    have hq_eq : (∑ e', qM s e' * F s e') = ∑ j, q s j * F s j :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [qM]; rw [← agentStateFlowFrom_apply]
    rw [Finset.sum_add_distrib, hswap, hq_eq]; simp_rw [hham]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hΦ_T : Φ T = 0 := by change ∑ e', q T e' * u T e' = 0; rw [hu_T]; simp
  have hΦ_t : Φ t = u t e := by
    change ∑ e', q t e' * u t e' = u t e; simp [q, agentStateFlowFrom_self, sirBasisVec_apply]
  refine ⟨hΦ_ac, hΦ_ae, ?_⟩
  rw [intervalIntegral.integral_neg, hΦ_ac.integral_deriv_eq_sub, hΦ_T, hΦ_t]; ring

private lemma hjb_le_expectedCostFrom (hlam : IsContinuousPolicy lam T) {a : SIRState → ℝ → ℝ}
    {nu : ℝ → ℝ} (hctrl : IsAdmissibleSIRControl T a nu) (hineq : ∀ s ∈ Icc 0 T, ∀ j,
      0 ≤ sirHamiltonian P lam k s (z s) j (a j s) (nu s) (u s) + F s j) {t : ℝ}
    (ht : t ∈ Icc 0 T) (e : SIRState) : u t e ≤ expectedCostFrom P lam k T z a nu t e := by
  obtain ⟨hΦ_ac, hΦ_ae, hut⟩ := hjb_core (hP := hP) (hT := hT) (hc_z := hc_z) (hz_nn := hz_nn)
    (hu_cont := hu_cont) (hu_T := hu_T) (hF_cont := hF_cont) (hu_deriv := hu_deriv) hctrl ht e
  have hgen := locIntGen_of_contOn_z hP k hT hc_z hz_nn hctrl
  have hg := integrableOn_expectedCostFrom_integrand P k (hlam.continuousOn k) hgen hctrl ht.1 ht.2
    e
  rw [hut, expectedCostFrom_def]
  refine intervalIntegral.integral_mono_ae_restrict ht.2 hΦ_ac.intervalIntegrable_deriv.neg
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr hg) ?_
  filter_upwards [hΦ_ae, ae_restrict_mem measurableSet_Icc] with s hds hs
  rw [hds.deriv, neg_le_iff_add_nonneg, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [show _ * _ + _ * (_ + _ - _) = agentStateFlowFrom P k T z (a .S) nu t e s j *
    (sirHamiltonian P lam k s (z s) j (a j s) (nu s) (u s) + F s j) by ring]
  exact mul_nonneg ((agentStateFlowFrom_mem_massSimplex hgen ht.1 hs.1 e).1 j)
    (hineq s (Icc_subset_Icc ht.1 le_rfl hs) j)

private lemma hjb_eq_expectedCostFrom {a : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hctrl : IsAdmissibleSIRControl T a nu) (heq : ∀ s ∈ Icc 0 T, ∀ j,
      sirHamiltonian P lam k s (z s) j (a j s) (nu s) (u s) + F s j = 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) (e : SIRState) : u t e = expectedCostFrom P lam k T z a nu t e := by
  obtain ⟨_, hΦ_ae, hut⟩ := hjb_core (hP := hP) (hT := hT) (hc_z := hc_z) (hz_nn := hz_nn)
    (hu_cont := hu_cont) (hu_T := hu_T) (hF_cont := hF_cont) (hu_deriv := hu_deriv) hctrl ht e
  rw [hut, expectedCostFrom_def]; refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂volume.restrict (Icc t T), -deriv (fun r ↦ ∑ e',
      agentStateFlowFrom P k T z (a .S) nu t e r e' * u r e') s = ∑ j,
        agentStateFlowFrom P k T z (a .S) nu t e s j * runningCost P lam k s j (a j s) (nu s) := by
    filter_upwards [hΦ_ae, ae_restrict_mem measurableSet_Icc] with s hds hs
    rw [hds.deriv, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [heq s (Icc_subset_Icc ht.1 le_rfl hs) j, zero_sub, mul_neg, neg_neg]
  rw [ae_restrict_iff' measurableSet_Icc] at hae; filter_upwards [hae] with s hs hs_ioc
  rw [uIoc_of_le ht.2] at hs_ioc; exact hs (Ioc_subset_Icc_self hs_ioc)
end WithU
end MatrixEntryBridge
end CoreHJB

private lemma sInf_eq_of_hjb {P : EpidemicParams} {lam : Policy} {k : PopulationGroup} {T : ℝ}
    {z : ℝ → ℝ} {u : ℝ → StateVec} {S : Set ((SIRState → ℝ → ℝ) × (ℝ → ℝ))} {t : ℝ} {e : SIRState}
    (himg : (costImage P lam k T z t e S).Nonempty)
    (hbdd : BddBelow (costImage P lam k T z t e S)) {a0 : SIRState → ℝ → ℝ} {n0 : ℝ → ℝ}
    (h0 : (a0, n0) ∈ S) (heq : u t e = expectedCostFrom P lam k T z a0 n0 t e)
    (hle : ∀ c ∈ S, u t e ≤ expectedCostFrom P lam k T z c.1 c.2 t e) :
    sInf (costImage P lam k T z t e S) = u t e :=
  le_antisymm ((csInf_le hbdd ⟨(a0, n0), h0, rfl⟩).trans_eq heq.symm)
    (le_csInf himg fun _ ⟨c, hc, hce⟩ ↦ hce ▸ hle c hc)

private lemma bestResponse_of_hjb_aux {P : EpidemicParams} {hP : IsAdmissibleParams P}
    {lam : Policy} {k : PopulationGroup} {T : ℝ} {hT : 0 ≤ T} {hlam : IsContinuousPolicy lam T}
    {z : ℝ → ℝ} {hc_z : ContinuousOn z (Icc 0 T)} {hz_nn : ∀ s ∈ Icc 0 T, 0 ≤ z s}
    {u : ℝ → StateVec} {a0 a' : SIRState → ℝ → ℝ} {n0 n' : ℝ → ℝ}
    (h0 : IsAdmissibleSIRControl T a0 n0) (h' : IsAdmissibleSIRControl T a' n')
    (heq : ∀ e, u 0 e = expectedCostFrom P lam k T z a0 n0 0 e)
    (hle : ∀ e, u 0 e ≤ expectedCostFrom P lam k T z a' n' 0 e) :
    expectedCost P lam k T z a0 n0 ≤ expectedCost P lam k T z a' n' := by
  rw [expectedCost_eq_sum_expectedCostFrom P k hT (hlam.continuousOn k)
      (locIntGen_of_contOn_z hP k hT hc_z hz_nn h0) h0,
    expectedCost_eq_sum_expectedCostFrom P k hT (hlam.continuousOn k)
      (locIntGen_of_contOn_z hP k hT hc_z hz_nn h') h']
  exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (heq e ▸ hle e) ((hP.p0_mem k).1 e)

section SingleGroupHJB
variable {P : EpidemicParams} (hP : IsAdmissibleParams P) {lam : Policy} (k : PopulationGroup)
  {T : ℝ} (hT : 0 ≤ T) (hlam : IsContinuousPolicy lam T) {z : ℝ → ℝ}
  (hc_z : ContinuousOn z (Icc 0 T)) (hz_nn : ∀ s ∈ Icc 0 T, 0 ≤ z s) {u : ℝ → StateVec}
  (hu_cont : ContinuousOn u (Icc 0 T)) (hu_T : u T = 0)
include hP hT hlam hc_z hz_nn hu_cont hu_T

private lemma hjb_le_of (nuOpt : StateVec → ℝ)
    (hc_nu : ContinuousOn (fun t ↦ nuOpt (u t)) (Icc 0 T))
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftOf P lam k nuOpt s (z s) (u s)) s)
    {a' : SIRState → ℝ → ℝ} {nu' : ℝ → ℝ} (hadm : IsAdmissibleSIRControl T a' nu')
    (hmin : ∀ s ∈ Icc 0 T, ∀ j, sirHamiltonian P lam k s (z s) j
      (optAlpha P lam k s (z s) (u s) j) (nuOpt (u s)) (u s) ≤
      sirHamiltonian P lam k s (z s) j (a' j s) (nu' s) (u s))
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) : u t e ≤ expectedCostFrom P lam k T z a' nu' t e :=
  hjb_le_expectedCostFrom (hP := hP) (hT := hT) (hc_z := hc_z) (hz_nn := hz_nn)
    (hu_cont := hu_cont) (hu_T := hu_T) (hF_cont := continuousOn_sirHJBDriftOf P lam k hlam hc_z
      hu_cont hc_nu) (hu_deriv := hu_deriv) hlam hadm (fun s hs j ↦ by
      have hsum : sirHamiltonian P lam k s (z s) j (a' j s) (nu' s) (u s) +
          sirHJBDriftOf P lam k nuOpt s (z s) (u s) j =
          sirHamiltonian P lam k s (z s) j (a' j s) (nu' s) (u s) -
          sirHamiltonian P lam k s (z s) j (optAlpha P lam k s (z s) (u s) j) (nuOpt (u s)) (u s) :=
        sub_eq_add_neg _ _ |>.symm
      linarith [hmin s hs j, hsum]) ht e

private lemma hjb_eq_of (nuOpt : StateVec → ℝ) (nuCtrl : ℝ → ℝ)
    (hnu_mem : ∀ s ∈ Icc 0 T, nuCtrl s = nuOpt (u s))
    (hc_nu : ContinuousOn (fun t ↦ nuOpt (u t)) (Icc 0 T))
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftOf P lam k nuOpt s (z s) (u s)) s)
    (hctrl : IsAdmissibleSIRControl T (optAlphaControl P lam k hT z u) nuCtrl)
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) :
    u t e = expectedCostFrom P lam k T z (optAlphaControl P lam k hT z u) nuCtrl t e :=
  hjb_eq_expectedCostFrom (hP := hP) (hT := hT) (hc_z := hc_z) (hz_nn := hz_nn)
    (hu_cont := hu_cont) (hu_T := hu_T) (hF_cont := continuousOn_sirHJBDriftOf P lam k hlam hc_z
      hu_cont hc_nu) (hu_deriv := hu_deriv) hctrl (fun s hs j ↦ by
      rw [optAlphaControl_of_mem _ _ _ _ _ _ _ hs, hnu_mem s hs]
      exact add_neg_cancel _) ht e

/-- Verification lower bound for bounded controls against a bounded HJB solution. -/
theorem hjb_verification_bounded_le {V : ℝ} (hV : 0 ≤ V)
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftBounded P lam k hV s (z s) (u s)) s)
    {a' : SIRState → ℝ → ℝ} {nu' : ℝ → ℝ} (hbdd : IsBoundedSIRControl T V a' nu')
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) : u t e ≤ expectedCostFrom P lam k T z a' nu' t e :=
  hjb_le_of hP k hT hlam hc_z hz_nn hu_cont hu_T (optNuBounded P k hV)
    (continuousOn_optNuBounded P k hV hu_cont) hu_deriv hbdd.toAdmissible
    (fun s hs j ↦ sirHamiltonian_optBounded_le lam k hP hV s (z s) (u s) j
      (hbdd.2.1 j s hs) (hbdd.2.2.2 s hs)) ht e

/-- Verification attainment for the bounded optimal feedback controls. -/
theorem hjb_verification_bounded_eq {V : ℝ} (hV : 0 ≤ V)
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftBounded P lam k hV s (z s) (u s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) : u t e = expectedCostFrom P lam k T z
      (optAlphaControl P lam k hT z u) (optNuBoundedControl P k hT hV u) t e :=
  hjb_eq_of hP k hT hlam hc_z hz_nn hu_cont hu_T (optNuBounded P k hV)
    (optNuBoundedControl P k hT hV u) (fun _ hs ↦ optNuBoundedControl_of_mem _ _ _ _ _ hs)
    (continuousOn_optNuBounded P k hV hu_cont) hu_deriv
    (isBoundedSIRControl_optControlsBounded hP k hT hV hlam hc_z hu_cont).toAdmissible ht e

/-- Identification `boundedValueFun P lam k T V z t e = u t e` on `[0, T]`. -/
theorem boundedValueFun_eq_of_hjb {V : ℝ} (hV : 0 ≤ V)
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftBounded P lam k hV s (z s) (u s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) : boundedValueFun P lam k T V z t e = u t e :=
  sInf_eq_of_hjb (nonempty_boundedValueFun_image P lam k T hV z t e)
    (bddBelow_boundedValueFun_image hP lam k hT V hc_z hz_nn ht.1 ht.2 e)
    (isBoundedSIRControl_optControlsBounded hP k hT hV hlam hc_z hu_cont)
    (hjb_verification_bounded_eq hP k hT hlam hc_z hz_nn hu_cont hu_T hV hu_deriv ht e)
    (fun _ hc ↦
      hjb_verification_bounded_le hP k hT hlam hc_z hz_nn hu_cont hu_T hV hu_deriv hc ht e)

/-- Single-group bounded best-response optimality from the HJB ODE. -/
theorem isBoundedBestResponseControl_of_hjb {V : ℝ} (hV : 0 ≤ V)
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftBounded P lam k hV s (z s) (u s)) s) :
    IsBoundedBestResponseControl P lam k T V z (optAlphaControl P lam k hT z u)
      (optNuBoundedControl P k hT hV u) :=
  let hopt := isBoundedSIRControl_optControlsBounded hP k hT hV hlam hc_z hu_cont
  ⟨hopt, fun _ _ hbdd' ↦ bestResponse_of_hjb_aux (hP := hP) (hT := hT) (hlam := hlam)
    (hc_z := hc_z) (hz_nn := hz_nn) hopt.toAdmissible hbdd'.toAdmissible
    (hjb_verification_bounded_eq hP k hT hlam hc_z hz_nn hu_cont hu_T hV hu_deriv
      (left_mem_Icc.mpr hT))
    (hjb_verification_bounded_le hP k hT hlam hc_z hz_nn hu_cont hu_T hV hu_deriv hbdd'
      (left_mem_Icc.mpr hT))⟩

/-- Verification lower bound for unbounded admissible controls against an HJB solution. -/
theorem hjb_verification_unbounded_le
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftUnbounded P lam k s (z s) (u s)) s)
    {a' : SIRState → ℝ → ℝ} {nu' : ℝ → ℝ} (hadm : IsAdmissibleSIRControl T a' nu')
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) : u t e ≤ expectedCostFrom P lam k T z a' nu' t e :=
  hjb_le_of hP k hT hlam hc_z hz_nn hu_cont hu_T (optNuUnbounded P k)
    (continuousOn_optNuUnbounded P k hu_cont) hu_deriv hadm
    (fun s hs j ↦ sirHamiltonian_optUnbounded_le lam k hP s (z s) (u s) j
      (hadm.2.1 j s hs) (hadm.2.2.2.1 s hs)) ht e

/-- Verification attainment for the unbounded optimal feedback controls. -/
theorem hjb_verification_unbounded_eq
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftUnbounded P lam k s (z s) (u s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) : u t e = expectedCostFrom P lam k T z
      (optAlphaControl P lam k hT z u) (optNuUnboundedControl P k hT u) t e :=
  hjb_eq_of hP k hT hlam hc_z hz_nn hu_cont hu_T (optNuUnbounded P k)
    (optNuUnboundedControl P k hT u) (fun _ hs ↦ optNuUnboundedControl_of_mem _ _ _ _ hs)
    (continuousOn_optNuUnbounded P k hu_cont) hu_deriv
    (isAdmissibleSIRControl_optControlsUnbounded hP k hT hlam hc_z hu_cont) ht e

/-- Identification `valueFun P lam k T z t e = u t e` on `[0, T]`. -/
theorem valueFun_eq_of_hjb
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftUnbounded P lam k s (z s) (u s)) s)
    {t : ℝ} (ht : t ∈ Icc 0 T) (e : SIRState) : valueFun P lam k T z t e = u t e :=
  sInf_eq_of_hjb (nonempty_valueFun_image P lam k T z t e)
    (bddBelow_valueFun_image hP lam k hT hc_z hz_nn ht.1 ht.2 e)
    (isAdmissibleSIRControl_optControlsUnbounded hP k hT hlam hc_z hu_cont)
    (hjb_verification_unbounded_eq hP k hT hlam hc_z hz_nn hu_cont hu_T hu_deriv ht e)
    (fun _ hc ↦
      hjb_verification_unbounded_le hP k hT hlam hc_z hz_nn hu_cont hu_T hu_deriv hc ht e)

/-- Single-group unbounded best-response optimality from the HJB ODE. -/
theorem isBestResponseControl_of_hjb
    (hu_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt u (sirHJBDriftUnbounded P lam k s (z s) (u s)) s) :
    IsBestResponseControl P lam k T z (optAlphaControl P lam k hT z u)
      (optNuUnboundedControl P k hT u) :=
  let hopt := isAdmissibleSIRControl_optControlsUnbounded hP k hT hlam hc_z hu_cont
  ⟨hopt, fun _ _ hadm' ↦ bestResponse_of_hjb_aux (hP := hP) (hT := hT) (hlam := hlam)
    (hc_z := hc_z) (hz_nn := hz_nn) hopt hadm'
    (hjb_verification_unbounded_eq hP k hT hlam hc_z hz_nn hu_cont hu_T hu_deriv
      (left_mem_Icc.mpr hT))
    (hjb_verification_unbounded_le hP k hT hlam hc_z hz_nn hu_cont hu_T hu_deriv hadm'
      (left_mem_Icc.mpr hT))⟩
end SingleGroupHJB

private lemma eqOn_flow_of_fbode {P : EpidemicParams} {hP : IsAdmissibleParams P}
    {k : PopulationGroup} {T : ℝ} {hT : 0 ≤ T} {z : ℝ → ℝ} {hc_z : ContinuousOn z (Icc 0 T)}
    {hz_nn : ∀ s ∈ Icc 0 T, 0 ≤ z s} {p : ℝ → StateVec} (hp_cont : ContinuousOn p (Icc 0 T))
    (hp0 : p 0 = P.p0 k) {a : SIRState → ℝ → ℝ} {nu : ℝ → ℝ}
    (hctrl : IsAdmissibleSIRControl T a nu) (hc_aS : ContinuousOn (a .S) (Icc 0 T))
    (hc_nu : ContinuousOn nu (Icc 0 T)) (hp_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt p
      (controlledSIRDrift P k (z t) (a .S t) (nu t) (p t)) t) :
    EqOn p (agentStateFlow P k T z (a .S) nu (P.p0 k)) (Icc 0 T) := by
  let G : ℝ → StateVec := fun t ↦ controlledSIRDrift P k (z t) (a .S t) (nu t) (p t)
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (PiLp.continuous_toLp 2 (fun _ : SIRState ↦ ℝ)).comp_continuousOn (continuousOn_pi.mpr fun e ↦
      match e with
      | .S => ((((continuousOn_const.mul hc_aS).mul hc_z).neg.mul (contOn_proj hp_cont .S)).sub
          ((continuousOn_const.mul hc_nu).mul (contOn_proj hp_cont .S))).add
          (continuousOn_const.mul (contOn_proj hp_cont .R))
      | .I => (((continuousOn_const.mul hc_aS).mul hc_z).mul (contOn_proj hp_cont .S)).sub
          (continuousOn_const.mul (contOn_proj hp_cont .I))
      | .R => ((continuousOn_const.mul (contOn_proj hp_cont .I)).add
          ((continuousOn_const.mul hc_nu).mul (contOn_proj hp_cont .S))).sub
          (continuousOn_const.mul (contOn_proj hp_cont .R)))
  obtain ⟨hp_ac, hp_ae⟩ := ac_ae_deriv_of_contOn le_rfl hT hp_cont hG_cont hp_deriv
  have hgen := locIntGen_of_contOn_z hP k hT hc_z hz_nn hctrl
  refine eqOn_agentStateFlow_of_ac hgen hT hp_ac hp0 ?_
  filter_upwards [hp_ae] with t hdt
  have hd (e : SIRState) : HasDerivAt (fun s ↦ p s e) (G t e) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) e).hasFDerivAt.comp_hasDerivAt t hdt
  exact ⟨hd .S, hd .I, hd .R⟩

private lemma hz_reg_of_fbode {P : EpidemicParams} (hP : IsAdmissibleParams P) {lam : Policy}
    {T : ℝ} (hlam : IsContinuousPolicy lam T) {nu : PopulationGroup → StateVec → ℝ}
    {drift : PopulationGroup → ℝ → ℝ → StateVec → StateVec} {p u : PopulationGroup → ℝ → StateVec}
    {z : PopulationGroup → ℝ → ℝ} (hsol : sirFBODESolProp P lam nu drift T p u z)
    (k : PopulationGroup) : ContinuousOn (z k) (Icc 0 T) ∧ ∀ t ∈ Icc 0 T, 0 ≤ z k t :=
  ⟨(continuousOn_aggregateInfectedSocialization P k
      (fun l ↦ continuousOn_desiredSocialization (P := P) hlam l .I) hsol.1).congr
      (hsol.2.2.2.2.2.2.2 k), fun t ht ↦ hsol.2.2.2.2.2.2.2 k t ht ▸
      aggregateInfectedSocialization_nonneg hP
        (fun l ↦ (desiredSocialization_mem_Icc hP hlam l .I ht).1)
        fun l ↦ (hsol.2.2.2.2.1 l t ht).1 .I⟩

private lemma fbode_verif_of {P : EpidemicParams} {hP : IsAdmissibleParams P} {lam : Policy}
    {T : ℝ} {hT : 0 ≤ T} {hlam : IsContinuousPolicy lam T} {p u : PopulationGroup → ℝ → StateVec}
    {z : PopulationGroup → ℝ → ℝ} (nuOpt : PopulationGroup → StateVec → ℝ)
    (nuCtrl : PopulationGroup → ℝ → ℝ)
    (hsol : sirFBODESolProp P lam nuOpt (fun k ↦ sirHJBDriftOf P lam k (nuOpt k)) T p u z)
    (hnu_mem : ∀ k, ∀ s ∈ Icc 0 T, nuCtrl k s = nuOpt k (u k s))
    (hc_nu : ∀ k, ContinuousOn (fun t ↦ nuOpt k (u k t)) (Icc 0 T))
    (hctrl : ∀ k, IsAdmissibleSIRControl T (optAlphaControl P lam k hT (z k) (u k)) (nuCtrl k)) :
    (∀ k, ∀ t ∈ Icc 0 T, z k t = aggregateInfectedSocialization P
      (fun l s ↦ optAlphaControl P lam l hT (z l) (u l) .I s)
      (fun l ↦ agentStateFlow P l T (z l) (optAlphaControl P lam l hT (z l) (u l) .S)
        (nuCtrl l) (P.p0 l)) k t) ∧
    (∀ k, EqOn (p k) (agentStateFlow P k T (z k) (optAlphaControl P lam k hT (z k) (u k) .S)
      (nuCtrl k) (P.p0 k)) (Icc 0 T)) := by
  have hz_reg := hz_reg_of_fbode hP hlam hsol
  rcases hsol with ⟨hp_cont, hu_cont, hp0, _, _, hp_deriv, _, hz_eq⟩
  have hflow (k : PopulationGroup) : EqOn (p k) (agentStateFlow P k T (z k)
      (optAlphaControl P lam k hT (z k) (u k) .S) (nuCtrl k) (P.p0 k)) (Icc 0 T) :=
    eqOn_flow_of_fbode (hP := hP) (hT := hT) (hc_z := (hz_reg k).1) (hz_nn := (hz_reg k).2)
      (hp_cont k) (hp0 k) (hctrl k) ((continuousOn_optAlpha P k hlam (hz_reg k).1 (hu_cont k) .S
        ).congr fun s hs ↦ optAlphaControl_of_mem _ _ _ _ _ _ _ hs)
      ((hc_nu k).congr (hnu_mem k)) fun t ht ↦ by
        have ht0 := Ioo_subset_Icc_self ht
        rw [optAlphaControl_of_mem _ _ _ _ _ _ _ ht0, hnu_mem k t ht0]; exact hp_deriv k t ht
  refine ⟨fun k t ht ↦ ?_, hflow⟩
  rw [hz_eq k t ht, aggregateInfectedSocialization_def, aggregateInfectedSocialization_def]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [optAlphaControl_of_mem _ _ _ _ _ _ _ ht, optAlpha_I, ← hflow l ht]

/-- **Coupled FBODE verification theorem (bounded vaccination regime)**. -/
theorem sirFBODE_bounded_verification {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V) (hlam : IsContinuousPolicy lam T)
    {p u : PopulationGroup → ℝ → StateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsBoundedSIRFBODESolution P lam T V hV p u z) :
    let hatAlpha := fun k ↦ optAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ optNuBoundedControl P k hT hV (u k)
    IsBoundedMFGNashEquilibrium P lam T V z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, boundedValueFun P lam k T V (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k)
        (agentStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0 k)) (Icc 0 T)) := by
  intro hatAlpha hatNu; have hz_reg := hz_reg_of_fbode hP hlam hsol
  obtain ⟨hz_fp, hflow⟩ := fbode_verif_of (hP := hP) (hT := hT) (hlam := hlam)
    (fun k ↦ optNuBounded P k hV) hatNu hsol
    (fun k _ hs ↦ optNuBoundedControl_of_mem _ _ _ _ _ hs)
    (fun k ↦ continuousOn_optNuBounded P k hV (hsol.2.1 k))
    fun k ↦ (isBoundedSIRControl_optControlsBounded hP k hT hV hlam
      (hz_reg k).1 (hsol.2.1 k)).toAdmissible
  exact ⟨⟨fun k ↦ isBoundedBestResponseControl_of_hjb hP k hT hlam (hz_reg k).1 (hz_reg k).2
      (hsol.2.1 k) (hsol.2.2.2.1 k) hV (hsol.2.2.2.2.2.2.1 k), hz_fp⟩,
    fun k t ht e ↦ boundedValueFun_eq_of_hjb hP k hT hlam (hz_reg k).1 (hz_reg k).2
      (hsol.2.1 k) (hsol.2.2.2.1 k) hV (hsol.2.2.2.2.2.2.1 k) ht e, hflow⟩

/-- **Coupled FBODE verification theorem (unbounded vaccination regime)**. -/
theorem sirFBODE_unbounded_verification {P : EpidemicParams} (hP : IsAdmissibleParams P)
    {lam : Policy} {T : ℝ} (hT : 0 ≤ T) (hlam : IsContinuousPolicy lam T)
    {p u : PopulationGroup → ℝ → StateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsSIRFBODESolution P lam T p u z) :
    let hatAlpha := fun k ↦ optAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ optNuUnboundedControl P k hT (u k)
    IsMFGNashEquilibrium P lam T z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, valueFun P lam k T (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k)
        (agentStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0 k)) (Icc 0 T)) := by
  intro hatAlpha hatNu; have hz_reg := hz_reg_of_fbode hP hlam hsol
  obtain ⟨hz_fp, hflow⟩ := fbode_verif_of (hP := hP) (hT := hT) (hlam := hlam)
    (fun k ↦ optNuUnbounded P k) hatNu hsol
    (fun k _ hs ↦ optNuUnboundedControl_of_mem _ _ _ _ hs)
    (fun k ↦ continuousOn_optNuUnbounded P k (hsol.2.1 k))
    fun k ↦ isAdmissibleSIRControl_optControlsUnbounded hP k hT hlam (hz_reg k).1 (hsol.2.1 k)
  exact ⟨⟨fun k ↦ isBestResponseControl_of_hjb hP k hT hlam (hz_reg k).1 (hz_reg k).2
      (hsol.2.1 k) (hsol.2.2.2.1 k) (hsol.2.2.2.2.2.2.1 k), hz_fp⟩,
    fun k t ht e ↦ valueFun_eq_of_hjb hP k hT hlam (hz_reg k).1 (hz_reg k).2
      (hsol.2.1 k) (hsol.2.2.2.1 k) (hsol.2.2.2.2.2.2.1 k) ht e, hflow⟩

/-- Coupled bounded FBODE verification theorem under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem sirFBODE_bounded_verification_of_boundedPolicy {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T V barLam : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1)
    {p u : PopulationGroup → ℝ → StateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsBoundedSIRFBODESolution P lam T V hV p u z) :
    let hatAlpha := fun k ↦ optAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ optNuBoundedControl P k hT hV (u k)
    IsBoundedMFGNashEquilibrium P lam T V z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, boundedValueFun P lam k T V (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k)
        (agentStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0 k)) (Icc 0 T)) :=
  sirFBODE_bounded_verification hP hT hV (hlam.toContinuous hbar) hsol

/-- Coupled unbounded FBODE verification theorem under a bounded continuous policy
`IsBoundedContinuousPolicy lam T barLam` with `barLam ≤ 1`. -/
theorem sirFBODE_unbounded_verification_of_boundedPolicy {P : EpidemicParams}
    (hP : IsAdmissibleParams P) {lam : Policy} {T barLam : ℝ} (hT : 0 ≤ T)
    (hlam : IsBoundedContinuousPolicy lam T barLam) (hbar : barLam ≤ 1)
    {p u : PopulationGroup → ℝ → StateVec} {z : PopulationGroup → ℝ → ℝ}
    (hsol : IsSIRFBODESolution P lam T p u z) :
    let hatAlpha := fun k ↦ optAlphaControl P lam k hT (z k) (u k)
    let hatNu := fun k ↦ optNuUnboundedControl P k hT (u k)
    IsMFGNashEquilibrium P lam T z hatAlpha hatNu ∧
      (∀ k, ∀ t ∈ Icc 0 T, ∀ e, valueFun P lam k T (z k) t e = u k t e) ∧
      (∀ k, EqOn (p k)
        (agentStateFlow P k T (z k) (hatAlpha k .S) (hatNu k) (P.p0 k)) (Icc 0 T)) :=
  sirFBODE_unbounded_verification hP hT (hlam.toContinuous hbar) hsol

/-- **Interior unclipped equivalence**: when unclipped controls lie in their feasible boxes, the
equilibrium feedback controls agree verbatim with the unclipped closed-form expressions. -/
theorem sirFBODE_interior_unclipped {P : EpidemicParams} (hP : IsAdmissibleParams P)
    (lam : Policy) (k : PopulationGroup) {T V : ℝ} (hT : 0 ≤ T) (hV : 0 ≤ V)
    (z : PopulationGroup → ℝ → ℝ) (u : PopulationGroup → ℝ → StateVec) {t : ℝ} (ht : t ∈ Icc 0 T)
    (ha : unclippedAlphaS P lam k t (z k t) (u k t) ∈ Icc (0 : ℝ) 1) :
    optAlphaControl P lam k hT (z k) (u k) .S t = unclippedAlphaS P lam k t (z k t) (u k t) ∧
    optAlphaControl P lam k hT (z k) (u k) .I t = desiredSocialization P lam k .I t ∧
    optAlphaControl P lam k hT (z k) (u k) .R t = desiredSocialization P lam k .R t ∧
    (unclippedNu P k (u k t) ∈ Icc (0 : ℝ) V →
      optNuBoundedControl P k hT hV (u k) t = unclippedNu P k (u k t)) ∧
    (0 ≤ unclippedNu P k (u k t) →
      optNuUnboundedControl P k hT (u k) t = unclippedNu P k (u k t)) :=
  ⟨by rw [optAlphaControl_of_mem _ _ _ _ _ _ _ ht, optAlpha_S]
      exact optAlphaS_eq_unclippedAlphaS hP lam k t (z k t) (u k t) ha,
   by rw [optAlphaControl_of_mem _ _ _ _ _ _ _ ht, optAlpha_I],
   by rw [optAlphaControl_of_mem _ _ _ _ _ _ _ ht, optAlpha_R],
   fun hnuV ↦ optNuBoundedControl_of_mem P k hT hV (u k) ht ▸
     optNuBounded_eq_unclippedNu hP k hV (u k t) hnuV,
   fun hnu0 ↦ optNuUnboundedControl_of_mem P k hT (u k) ht ▸
     optNuUnbounded_eq_unclippedNu P k (u k t) hnu0⟩
end ValueAndHJB

/-! ### 2. Non-vacuity witness -/

/-- Non-vacuity witness: an explicit solution satisfying both `IsSIRFBODESolution` and
`IsBoundedSIRFBODESolution` on `[0, 1]` with `strictPolicy`, `V = 1`, `p = sirBasisVec .S`,
`z = 0`, and `u = 0` under zero infection cost `cI = 0`. -/
theorem exists_isSIRFBODESolution_and_isBoundedSIRFBODESolution :
    ∃ (P : EpidemicParams) (lam : Policy) (T V : ℝ) (hV : 0 ≤ V)
      (p u : PopulationGroup → ℝ → StateVec) (z : PopulationGroup → ℝ → ℝ),
      0 < T ∧ 0 < V ∧ IsAdmissibleParams P ∧ IsContinuousPolicy lam T ∧
      IsSIRFBODESolution P lam T p u z ∧ IsBoundedSIRFBODESolution P lam T V hV p u z := by
  let P : EpidemicParams :=
    { calibratedSIRParams with cI := fun _ ↦ 0, p0 := fun _ ↦ sirBasisVec .S }
  have h0 := isAdmissibleParams_calibratedSIRParams
  have hP : IsAdmissibleParams P := by
    rw [isAdmissibleParams_def] at h0 ⊢
    exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1,
      h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1, fun _ ↦ le_rfl, h0.2.2.2.2.2.2.2.2.2.2.1,
      fun _ ↦ sirBasisVec_mem_massSimplex .S⟩
  have hlam := isContinuousPolicy_strictPolicy 1
  let p : PopulationGroup → ℝ → StateVec := fun _ _ ↦ sirBasisVec .S
  let u : PopulationGroup → ℝ → StateVec := fun _ _ ↦ 0
  let z : PopulationGroup → ℝ → ℝ := fun _ _ ↦ 0
  have ha_S (k : PopulationGroup) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      optAlphaS P strictPolicy k t 0 0 = desiredSocialization P strictPolicy k .S t := by
    rw [optAlphaS_def]; simp only [PiLp.zero_apply, sub_zero, mul_zero, add_zero]
    have hdes := desiredSocialization_mem_Icc hP hlam k .S ht
    rw [show P.cLam k = 1 from calibratedSIRParams_cLam k]
    exact (Dynamics.quadControlMinimizer_eq_div_of_mem zero_le_one one_pos
      ⟨by linarith [hdes.1], by linarith [hdes.2]⟩).trans (by ring)
  have hsol_of (nu : PopulationGroup → StateVec → ℝ) (hnu0 : ∀ k, nu k 0 = 0) :
      sirFBODESolProp P strictPolicy nu
        (fun k ↦ sirHJBDriftOf P strictPolicy k (nu k)) 1 p u z := by
    refine ⟨fun _ ↦ continuousOn_const, fun _ ↦ continuousOn_const, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ _ ↦ sirBasisVec_mem_massSimplex .S, fun k t _ ↦ ?_, fun k t ht ↦ ?_, fun k _ _ ↦ ?_⟩
    · rw [hnu0, show controlledSIRDrift P k 0 _ 0 (sirBasisVec .S) = 0 from by
        ext e; cases e <;> simp [sirBasisVec_apply]]
      exact hasDerivAt_const t (sirBasisVec .S)
    · dsimp only
      rw [show sirHJBDriftOf P strictPolicy k (nu k) t 0 0 = 0 from by
        ext e; cases e
        · change -sirHamiltonian P strictPolicy k t 0 .S _ _ 0 = 0
          rw [optAlpha_S, ha_S k t (Ioo_subset_Icc_self ht), hnu0]; simp
        · change -sirHamiltonian P strictPolicy k t 0 .I _ _ 0 = 0; simp [P]
        · change -sirHamiltonian P strictPolicy k t 0 .R _ _ 0 = 0; simp]
      exact hasDerivAt_const t 0
    · rw [aggregateInfectedSocialization_def]; symm
      exact Finset.sum_eq_zero fun l _ ↦ by simp [p, sirBasisVec_apply]
  exact ⟨P, strictPolicy, 1, 1, zero_le_one, p, u, z, zero_lt_one, zero_lt_one, hP, hlam,
    hsol_of _ fun k ↦ by simp [optNuUnbounded_def],
    hsol_of _ fun k ↦ by simp [optNuBounded_def]⟩

end Papers.arxiv_2512_23188
