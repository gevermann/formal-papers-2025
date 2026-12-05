module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.CompetingExponentials
public import Papers.arxiv_2501_13086.ReversedPercolation

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Volterra Integral Equation for Reversed Cut First-Passage Survival

This module proves the boundary-cut Volterra integral equation for `auxCutSurvProb` in the
reversed auxiliary percolation graph $G'$ of Section III of Maranzatto, Srivastava, and Ulukus,
*"Information Degradation and Misinformation in Gossip Networks"* (`arXiv:2501.13086v1`):

1. `auxCutSurvProb_split_pi_eq`: product-measure decomposition of `auxWeightMeasure G rate` across
   the outgoing boundary `cutOutEdges G S` and its complement.
2. `map_update_zero_auxOutMeasure`: pushforward of `auxOutMeasure` under setting the winning edge
   clock to `0` equals `competingExpResidualLaw`.
3. `auxCutSurvProb_volterra`: exact Volterra integral equation for `auxCutSurvProb G rate S hS t`
   derived from `lintegral_competingExp_prod`, `cutPassageTime_eq_add_insert`, and
   `cutPassageTime_eq_of_eq_on_nonEntering`.

## Main declarations

* `Papers.arxiv_2501_13086.mem_cutOutIntEdges_iff_mem_cutOutEdges_snd`
* `Papers.arxiv_2501_13086.auxCutSurvProb_volterra`

## Source correspondence

* Section III (`\label{sec:general_proof}`, lines 166--183):
  `auxCutSurvProb_volterra`.

## Formalization notes

None in this boundary-cut calculation.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

section AuxCutVolterra

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def cutSplitCombine (S : Finset V)
    (ω₁ : ↥(cutOutEdges G S) → ℝ)
    (ω₂ : ↥((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S) → ℝ)
    (e : AuxEdge G) : ℝ :=
  if he : e ∈ cutOutEdges G S then ω₁ ⟨e, he⟩
  else ω₂ ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩

private lemma measurable_cutSplitCombine (S : Finset V) :
    Measurable (Function.uncurry (cutSplitCombine G S)) := by
  refine measurable_pi_iff.mpr fun e ↦ ?_
  by_cases he : e ∈ cutOutEdges G S
  · have hfn : (fun p : (↥(cutOutEdges G S) → ℝ) ×
        (↥((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S) → ℝ) ↦
          cutSplitCombine G S p.1 p.2 e) = fun p ↦ p.1 ⟨e, he⟩ := by
      funext p; exact dite_eq_left he
    rw [Function.uncurry_def, hfn]
    exact (measurable_pi_apply _).comp measurable_fst
  · have hfn : (fun p : (↥(cutOutEdges G S) → ℝ) ×
        (↥((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S) → ℝ) ↦
          cutSplitCombine G S p.1 p.2 e) =
        fun p ↦ p.2 ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩ := by
      funext p; exact dite_eq_right he
    rw [Function.uncurry_def, hfn]
    exact (measurable_pi_apply _).comp measurable_snd

private noncomputable def auxOutMeasure (rate : ℝ) (S : Finset V) :
    Measure (↥(cutOutEdges G S) → ℝ) :=
  Measure.pi fun e ↦ expMeasure (auxEdgeRate G rate e.1)

private noncomputable def auxRemMeasure (rate : ℝ) (S : Finset V) :
    Measure (↥((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S) → ℝ) :=
  Measure.pi fun e ↦ expMeasure (auxEdgeRate G rate e.1)

private lemma isProbabilityMeasure_auxOutMeasure {rate : ℝ} (hrate : 0 < rate) (S : Finset V) :
    IsProbabilityMeasure (auxOutMeasure G rate S) := by
  have : ∀ e : ↥(cutOutEdges G S), IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e.1)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e.1)
  rw [auxOutMeasure]
  infer_instance

private lemma isProbabilityMeasure_auxRemMeasure {rate : ℝ} (hrate : 0 < rate) (S : Finset V) :
    IsProbabilityMeasure (auxRemMeasure G rate S) := by
  have : ∀ e : ↥((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S),
      IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e.1)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e.1)
  rw [auxRemMeasure]
  infer_instance

private lemma auxCutSurvProb_split_pi_eq {rate : ℝ} (hrate : 0 < rate) (S : Finset V) :
    ((auxOutMeasure G rate S).prod (auxRemMeasure G rate S)).map
        (Function.uncurry (cutSplitCombine G S)) =
      auxWeightMeasure G rate := by
  have : IsProbabilityMeasure (auxOutMeasure G rate S) :=
    isProbabilityMeasure_auxOutMeasure G hrate S
  have : IsProbabilityMeasure (auxRemMeasure G rate S) :=
    isProbabilityMeasure_auxRemMeasure G hrate S
  have : ∀ e : AuxEdge G, IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e)
  rw [auxWeightMeasure_def]
  symm
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply (measurable_cutSplitCombine G S) (MeasurableSet.univ_pi hA)]
  have hpre :
      Function.uncurry (cutSplitCombine G S) ⁻¹' (Set.univ.pi A) =
        (Set.univ.pi fun e : ↥(cutOutEdges G S) ↦ A e.1) ×ˢ
          (Set.univ.pi
            fun e : ↥((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S) ↦ A e.1) := by
    ext ⟨ω₁, ω₂⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod,
      Function.uncurry_apply_pair, cutSplitCombine]
    constructor
    · intro h
      refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
      · simpa [dite_eq_left e.2] using h e.1
      · have hnot : e.1 ∉ cutOutEdges G S := (Finset.mem_sdiff.mp e.2).2
        simpa [dite_eq_right hnot] using h e.1
    · rintro ⟨h1, h2⟩ e
      by_cases he : e ∈ cutOutEdges G S
      · simpa [dite_eq_left he] using h1 ⟨e, he⟩
      · simpa [dite_eq_right he] using h2 ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩
  rw [hpre, Measure.prod_prod, auxOutMeasure, auxRemMeasure, Measure.pi_pi, Measure.pi_pi,
    Finset.prod_coe_sort (cutOutEdges G S) (fun e ↦ expMeasure (auxEdgeRate G rate e) (A e)),
    Finset.prod_coe_sort ((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S)
      (fun e ↦ expMeasure (auxEdgeRate G rate e) (A e)),
    mul_comm, Finset.prod_sdiff (Finset.subset_univ (cutOutEdges G S))]

private lemma map_update_zero_auxOutMeasure {rate : ℝ} (hrate : 0 < rate) (S : Finset V)
    (e₀ : ↥(cutOutEdges G S)) :
    (auxOutMeasure G rate S).map (fun ω₁ ↦ Function.update ω₁ e₀ 0) =
      competingExpResidualLaw (fun e : ↥(cutOutEdges G S) ↦ auxEdgeRate G rate e.1) e₀ := by
  classical
  have : IsProbabilityMeasure (auxOutMeasure G rate S) :=
    isProbabilityMeasure_auxOutMeasure G hrate S
  let r : ↥(cutOutEdges G S) → ℝ := fun e ↦ auxEdgeRate G rate e.1
  have hr : ∀ e, 0 < r e := fun e ↦ auxEdgeRate_pos G hrate e.1
  let μ_res : ↥(cutOutEdges G S) → Measure ℝ := fun e ↦
    if e = e₀ then Measure.dirac (0 : ℝ) else expMeasure (r e)
  have : ∀ e, IsProbabilityMeasure (μ_res e) := fun e ↦ by
    dsimp only [μ_res]
    split_ifs <;> [infer_instance; exact isProbabilityMeasure_expMeasure (hr e)]
  have hm_upd : Measurable (fun ω₁ : ↥(cutOutEdges G S) → ℝ ↦ Function.update ω₁ e₀ 0) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    by_cases hj : j = e₀
    · subst hj; simp [Function.update_self]
    · simpa [Function.update_of_ne hj] using measurable_pi_apply j
  have hcomp_eq :
      competingExpResidualLaw (fun e : ↥(cutOutEdges G S) ↦ auxEdgeRate G rate e.1) e₀ =
        Measure.pi μ_res := by
    rw [competingExpResidualLaw_def]
    dsimp only
    congr 1; funext j; dsimp only [μ_res, r]
    by_cases hj : j = e₀
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
  rw [hcomp_eq]
  symm
  refine Measure.pi_eq fun A hA ↦ ?_
  rw [Measure.map_apply hm_upd (MeasurableSet.univ_pi hA)]
  have hpre : (fun ω₁ : ↥(cutOutEdges G S) → ℝ ↦ Function.update ω₁ e₀ 0) ⁻¹' (Set.univ.pi A) =
      Set.univ.pi fun j ↦ if j = e₀ then (if (0 : ℝ) ∈ A e₀ then Set.univ else ∅) else A j := by
    ext ω₁
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j
      split_ifs with hj h0
      · trivial
      · exact False.elim (h0 (by simpa [Function.update_self] using h e₀))
      · simpa [Function.update_of_ne hj] using h j
    · intro h j
      by_cases hj : j = e₀
      · subst hj
        have h' := h j
        simp only [↓reduceIte] at h'
        split_ifs at h' with h0
        · simpa [Function.update_self] using h0
        · exact False.elim h'
      · have h' := h j
        simp only [ite_eq_right hj] at h'
        simpa [Function.update_of_ne hj] using h'
  have : ∀ e : ↥(cutOutEdges G S), IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e.1)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e.1)
  rw [hpre, auxOutMeasure, Measure.pi_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [μ_res]
  by_cases hj : j = e₀
  · subst hj
    by_cases h0 : (0 : ℝ) ∈ A j
    · simp [h0, Measure.dirac_apply' _ (hA j)]
    · simp [h0, Measure.dirac_apply' _ (hA j)]
  · simp [hj, r]

lemma mem_cutOutIntEdges_iff_mem_cutOutEdges_snd {S : Finset V} (e : AuxEdge G) :
    e ∈ cutOutIntEdges G S ↔ e ∈ cutOutEdges G S ∧ e.val.2 ≠ none := by
  rw [mem_cutOutIntEdges_iff, mem_cutOutEdges_iff]
  constructor
  · rintro ⟨hu, v, hvS, hv⟩
    refine ⟨⟨hu, fun z hz hval ↦ hvS (Option.some.inj (hv.symm.trans hval) ▸ hz)⟩, ?_⟩
    simp [hv]
  · rintro ⟨⟨hu, hnot⟩, hne⟩
    cases hval2 : e.val.2 with
    | none => exact False.elim (hne hval2)
    | some v => exact ⟨hu, v, fun hvS ↦ hnot v hvS hval2, rfl⟩

/-- **Volterra Integral Equation for `auxCutSurvProb`**:
for every nonempty `S : Finset V`, `rate > 0`, and `t ≥ 0`,
$$\mathbb{P}(t < T(S, n_0)) = e^{-R_S t} + \sum_{e \in \partial_{\mathrm{int}}(S)} r_e
  \int_0^t e^{-R_S x}\, \mathbb{P}(t - x < T(S \cup \{\mathrm{head}(e)\}, n_0))\,dx.$$ -/
theorem auxCutSurvProb_volterra {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (hS : S.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    auxCutSurvProb G rate S hS t =
      Real.exp (-(cutTotalRate G rate S * t)) +
        ∑ e ∈ cutOutIntEdges G S,
          auxEdgeRate G rate e *
            ∫ x in (0 : ℝ)..t,
              Real.exp (-(cutTotalRate G rate S * x)) *
                (match e.val.2 with
                 | none => 0
                 | some v =>
                     auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S) (t - x)) := by
  classical
  let ι₁ := ↥(cutOutEdges G S)
  let ι₂ := ↥((Finset.univ : Finset (AuxEdge G)) \ cutOutEdges G S)
  have : Nonempty ι₁ := (cutOutEdges_nonempty G hS).to_subtype
  let P₁ : Measure (ι₁ → ℝ) := auxOutMeasure G rate S
  let P₂ : Measure (ι₂ → ℝ) := auxRemMeasure G rate S
  let P : Measure ((ι₁ → ℝ) × (ι₂ → ℝ)) := P₁.prod P₂
  have hP₁ : IsProbabilityMeasure P₁ := isProbabilityMeasure_auxOutMeasure G hrate S
  have hP₂ : IsProbabilityMeasure P₂ := isProbabilityMeasure_auxRemMeasure G hrate S
  have hP : IsProbabilityMeasure P := inferInstance
  have hP_aux : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  let r : ι₁ → ℝ := fun e ↦ auxEdgeRate G rate e.1
  have hr : ∀ e : ι₁, 0 < r e := fun e ↦ auxEdgeRate_pos G hrate e.1
  have hμ₁_prob : ∀ e : ι₁, IsProbabilityMeasure (expMeasure (r e)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (hr e)
  have hμ₂_prob : ∀ e : ι₂, IsProbabilityMeasure (expMeasure (auxEdgeRate G rate e.1)) :=
    fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e.1)
  have hRS_eq : ∑ e : ι₁, r e = cutTotalRate G rate S := by
    rw [cutTotalRate_def]
    exact Finset.sum_coe_sort (cutOutEdges G S) (fun e ↦ auxEdgeRate G rate e)
  have hRS_pos : 0 < cutTotalRate G rate S := cutTotalRate_pos G hrate hS
  let W : ι₁ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun e p ↦ p.1 e
  let Z : (ι₁ → ℝ) × (ι₂ → ℝ) → (ι₂ → ℝ) := fun p ↦ p.2
  have hZ : Measurable Z := measurable_snd
  have hW_meas : ∀ e : ι₁, Measurable (W e) := fun e ↦ (measurable_pi_apply e).comp measurable_fst
  have hmeas_argmin : ∀ e₀ : ι₁, MeasurableSet {p | expArgmin W p = e₀} := fun e₀ ↦
    @measurable_expArgmin _ ι₁ _ ⊤ _ _ W hW_meas {e₀} trivial
  have hW_indep : iIndepFun W P := by
    have h1 : iIndepFun (fun (e : ι₁) (ω₁ : ι₁ → ℝ) ↦ ω₁ e) P₁ := by
      dsimp only [P₁, auxOutMeasure]
      exact iIndepFun_pi (fun _ ↦ aemeasurable_id)
    exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun s {sets} hs ↦ by
      have hpre : (⋂ e ∈ s, W e ⁻¹' sets e) =
          (⋂ e ∈ s, (fun ω₁ : ι₁ → ℝ ↦ ω₁ e) ⁻¹' sets e) ×ˢ (Set.univ : Set (ι₂ → ℝ)) := by
        ext ⟨ω₁, ω₂⟩; simp [W]
      have hfac : ∀ e ∈ s, P (W e ⁻¹' sets e) =
          P₁ ((fun ω₁ : ι₁ → ℝ ↦ ω₁ e) ⁻¹' sets e) := fun e _ ↦ by
        have he : W e ⁻¹' sets e =
            ((fun ω₁ : ι₁ → ℝ ↦ ω₁ e) ⁻¹' sets e) ×ˢ (Set.univ : Set (ι₂ → ℝ)) := by
          ext ⟨ω₁, ω₂⟩; simp [W]
        rw [he, Measure.prod_prod, measure_univ, mul_one]
      rw [hpre, Measure.prod_prod, measure_univ, mul_one, Finset.prod_congr rfl hfac]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp h1) s hs)
  have hW_law : ∀ e : ι₁, HasLaw (W e) (expMeasure (r e)) P := fun e ↦ by
    have hfst : MeasurePreserving (Prod.fst : (ι₁ → ℝ) × (ι₂ → ℝ) → ι₁ → ℝ) P P₁ :=
      measurePreserving_fst
    have hev : MeasurePreserving (fun ω₁ : ι₁ → ℝ ↦ ω₁ e) P₁ (expMeasure (r e)) := by
      dsimp only [P₁, auxOutMeasure]
      exact measurePreserving_eval (fun e' : ι₁ ↦ expMeasure (r e')) e
    refine ⟨(hW_meas e).aemeasurable, ?_⟩
    change Measure.map ((fun ω₁ : ι₁ → ℝ ↦ ω₁ e) ∘ Prod.fst) P = expMeasure (r e)
    rw [← Measure.map_map (measurable_pi_apply e) measurable_fst, hfst.map_eq, hev.map_eq]
  have hindZ : IndepFun (fun p e ↦ W e p) Z P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hpre : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ fun e ↦ W e p) ⁻¹' A ∩ Z ⁻¹' B = A ×ˢ B := by
      ext ⟨ω₁, ω₂⟩; simp [W, Z]
    have hpreA : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ fun e ↦ W e p) ⁻¹' A = A ×ˢ Set.univ := by
      ext ⟨ω₁, ω₂⟩; simp [W]
    have hpreB : Z ⁻¹' B = Set.univ ×ˢ B := by
      ext ⟨ω₁, ω₂⟩; simp [Z]
    rw [hpre, hpreA, hpreB, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  have hP_pos_ae : ∀ᵐ p ∂P, (∀ e : ι₁, 0 < p.1 e) ∧ (∀ e : ι₂, 0 < p.2 e) := by
    have h1 : ∀ᵐ p ∂P, ∀ e : ι₁, 0 < p.1 e := by
      rw [ae_all_iff]; intro e
      exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hW_law e)
    have h2 : ∀ᵐ p ∂P, ∀ e : ι₂, 0 < p.2 e := by
      rw [ae_all_iff]; intro e
      have hsnd : MeasurePreserving (Prod.snd : (ι₁ → ℝ) × (ι₂ → ℝ) → ι₂ → ℝ) P P₂ :=
        measurePreserving_snd
      have hev : MeasurePreserving (fun ω₂ : ι₂ → ℝ ↦ ω₂ e) P₂
          (expMeasure (auxEdgeRate G rate e.1)) := by
        dsimp only [P₂, auxRemMeasure]
        exact measurePreserving_eval (fun e' : ι₂ ↦ expMeasure (auxEdgeRate G rate e'.1)) e
      have hlaw2 : HasLaw (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ p.2 e)
          (expMeasure (auxEdgeRate G rate e.1)) P := by
        refine ⟨((measurable_pi_apply e).comp measurable_snd).aemeasurable, ?_⟩
        change Measure.map ((fun ω₂ : ι₂ → ℝ ↦ ω₂ e) ∘ Prod.snd) P =
          expMeasure (auxEdgeRate G rate e.1)
        rw [← Measure.map_map (measurable_pi_apply e) measurable_snd, hsnd.map_eq, hev.map_eq]
      exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw2
    exact h1.and h2
  have hprob_sum :
      ENNReal.ofReal (auxCutSurvProb G rate S hS t) =
        ∑ e₀ : ι₁, ∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ({p : (ι₁ → ℝ) × (ι₂ → ℝ) |
            t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator 1 p ∂P := by
    have hmeas_evt : MeasurableSet {ω : AuxEdge G → ℝ | t < cutPassageTime G S hS ω} :=
      measurableSet_lt measurable_const (measurable_cutPassageTime G S hS)
    rw [auxCutSurvProb_def, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← auxCutSurvProb_split_pi_eq G hrate S,
      Measure.map_apply (measurable_cutSplitCombine G S) hmeas_evt]
    have hpart : (Function.uncurry (cutSplitCombine G S) ⁻¹'
        {ω : AuxEdge G → ℝ | t < cutPassageTime G S hS ω}) =
        ⋃ e₀ : ι₁, {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀} ∩
          {p : (ι₁ → ℝ) × (ι₂ → ℝ) |
            t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)} := by
      ext p
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨expArgmin W p, rfl, h⟩
      · rintro ⟨e₀, _, h⟩; exact h
    have hdisj : Pairwise fun e₁ e₂ : ι₁ ↦
        Disjoint ({p | expArgmin W p = e₁} ∩
            {p | t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)})
          ({p | expArgmin W p = e₂} ∩
            {p | t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}) := by
      intro e₁ e₂ hne
      rw [Set.disjoint_left]
      rintro p ⟨h1, _⟩ ⟨h2, _⟩
      exact hne (h1.symm.trans h2)
    have hmeas_part : ∀ e₀ : ι₁, MeasurableSet
        ({p | expArgmin W p = e₀} ∩
          {p | t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}) := by
      intro e₀
      refine (hmeas_argmin e₀).inter ?_
      exact measurableSet_lt measurable_const
        ((measurable_cutPassageTime G S hS).comp (measurable_cutSplitCombine G S))
    rw [hpart, measure_iUnion hdisj hmeas_part, tsum_fintype]
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    have hmeas_b : MeasurableSet
        {p : (ι₁ → ℝ) × (ι₂ → ℝ) |
          t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)} :=
      measurableSet_lt measurable_const
        ((measurable_cutPassageTime G S hS).comp (measurable_cutSplitCombine G S))
    rw [lintegral_indicator_one hmeas_b, Measure.restrict_apply hmeas_b, Set.inter_comm]
  have hterm : ∀ e₀ : ι₁,
      (∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ({p : (ι₁ → ℝ) × (ι₂ → ℝ) |
            t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator 1 p ∂P).toReal =
        (r e₀ / cutTotalRate G rate S) * Real.exp (-(cutTotalRate G rate S * t)) +
          r e₀ * ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) *
            (match e₀.1.val.2 with
             | none => 0
             | some v =>
                 auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S) (t - x)) := by
    intro e₀
    cases hval2 : e₀.1.val.2 with
    | none =>
      have hae : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          ({p | t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator
            (1 : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ≥0∞) p) =ᵐ[P.restrict {p | expArgmin W p = e₀}]
          fun p ↦ if t < expMin W p then (1 : ℝ≥0∞) else 0 := by
        have h1 : ∀ᵐ p ∂(P.restrict {p | expArgmin W p = e₀}),
            expArgmin W p = e₀ ∧ (∀ e : ι₁, 0 < p.1 e) ∧ (∀ e : ι₂, 0 < p.2 e) := by
          refine (ae_restrict_mem (hmeas_argmin e₀)).and ?_
          exact ae_restrict_of_ae hP_pos_ae
        filter_upwards [h1] with ⟨ω₁, ω₂⟩ ⟨harg, hpos1, hpos2⟩
        have hω_nn : ∀ e : AuxEdge G, 0 ≤ cutSplitCombine G S ω₁ ω₂ e := fun e ↦ by
          dsimp only [cutSplitCombine]; split_ifs
          · exact (hpos1 _).le
          · exact (hpos2 _).le
        have hmin_le : ∀ e ∈ cutOutEdges G S,
            cutSplitCombine G S ω₁ ω₂ e₀.1 ≤ cutSplitCombine G S ω₁ ω₂ e := by
          intro e he
          have h1 : cutSplitCombine G S ω₁ ω₂ e₀.1 = expMin W (ω₁, ω₂) := by
            rw [cutSplitCombine, dite_eq_left e₀.2, expMin_eq_apply_expArgmin, harg]
          have h2 : cutSplitCombine G S ω₁ ω₂ e = W ⟨e, he⟩ (ω₁, ω₂) := by
            rw [cutSplitCombine, dite_eq_left he]
          rw [h1, h2]
          exact expMin_le W (ω₁, ω₂) ⟨e, he⟩
        have hstep := cutPassageTime_eq_add_insert G hS hω_nn e₀.2 hmin_le
        rw [hval2] at hstep
        have hmin_eq : cutSplitCombine G S ω₁ ω₂ e₀.1 = expMin W (ω₁, ω₂) := by
          rw [cutSplitCombine, dite_eq_left e₀.2, expMin_eq_apply_expArgmin, harg]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        rw [hstep, hmin_eq]
      rw [lintegral_congr_ae hae]
      let f_none : ℝ → (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ≥0∞ := fun x _ _ ↦ if t < x then 1 else 0
      have hf_none : Measurable (fun p : (ℝ × (ι₁ → ℝ)) × (ι₂ → ℝ) ↦ f_none p.1.1 p.1.2 p.2) :=
        Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
          measurable_const measurable_const
      have hdis := lintegral_competingExp_prod hr hW_indep hW_law e₀ hZ hindZ hf_none
      dsimp only [f_none] at hdis
      rw [hRS_eq] at hdis
      have hconst1 : ∀ x : ℝ,
          (∫⁻ _ : ι₁ → ℝ, ∫⁻ _ : ι₂ → ℝ, (if t < x then (1 : ℝ≥0∞) else 0) ∂(P.map Z)
            ∂(competingExpResidualLaw r e₀)) =
          if t < x then 1 else 0 := by
        intro x
        have : IsProbabilityMeasure (P.map Z) :=
          (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
        have : IsProbabilityMeasure (competingExpResidualLaw r e₀) :=
          isProbabilityMeasure_competingExpResidualLaw hr e₀
        simp
      simp_rw [hconst1] at hdis
      have hexp_int :
          (∫⁻ x : ℝ, (if t < x then (1 : ℝ≥0∞) else 0) ∂(expMeasure (cutTotalRate G rate S))) =
            ENNReal.ofReal (Real.exp (-(cutTotalRate G rate S * t))) := by
        have hset : (fun x : ℝ ↦ if t < x then (1 : ℝ≥0∞) else 0) =
            (Ioi t).indicator 1 := by
          ext x; simp [Set.indicator_apply]
        rw [hset, lintegral_indicator_one measurableSet_Ioi,
          TauCeti.Probability.measure_Ioi_expMeasure hRS_pos t, ite_eq_left ht]
      rw [hdis, hexp_int, ENNReal.toReal_mul, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (hr e₀).le, ENNReal.toReal_ofReal hRS_pos.le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le]
      simp
    | some v =>
      have hae : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
          ({p | t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator
            (1 : (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ≥0∞) p) =ᵐ[P.restrict {p | expArgmin W p = e₀}]
          fun p ↦
            if t < expMin W p +
                cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                  (cutSplitCombine G S (fun j ↦ W j p - expMin W p) (Z p)) then
              (1 : ℝ≥0∞)
            else 0 := by
        have h1 : ∀ᵐ p ∂(P.restrict {p | expArgmin W p = e₀}),
            expArgmin W p = e₀ ∧ (∀ e : ι₁, 0 < p.1 e) ∧ (∀ e : ι₂, 0 < p.2 e) := by
          refine (ae_restrict_mem (hmeas_argmin e₀)).and ?_
          exact ae_restrict_of_ae hP_pos_ae
        filter_upwards [h1] with ⟨ω₁, ω₂⟩ ⟨harg, hpos1, hpos2⟩
        have hω_nn : ∀ e : AuxEdge G, 0 ≤ cutSplitCombine G S ω₁ ω₂ e := fun e ↦ by
          dsimp only [cutSplitCombine]; split_ifs
          · exact (hpos1 _).le
          · exact (hpos2 _).le
        have hmin_le : ∀ e ∈ cutOutEdges G S,
            cutSplitCombine G S ω₁ ω₂ e₀.1 ≤ cutSplitCombine G S ω₁ ω₂ e := by
          intro e he
          have h1 : cutSplitCombine G S ω₁ ω₂ e₀.1 = expMin W (ω₁, ω₂) := by
            rw [cutSplitCombine, dite_eq_left e₀.2, expMin_eq_apply_expArgmin, harg]
          have h2 : cutSplitCombine G S ω₁ ω₂ e = W ⟨e, he⟩ (ω₁, ω₂) := by
            rw [cutSplitCombine, dite_eq_left he]
          rw [h1, h2]
          exact expMin_le W (ω₁, ω₂) ⟨e, he⟩
        have hstep := cutPassageTime_eq_add_insert G hS hω_nn e₀.2 hmin_le
        rw [hval2] at hstep
        have hmin_eq : cutSplitCombine G S ω₁ ω₂ e₀.1 = expMin W (ω₁, ω₂) := by
          rw [cutSplitCombine, dite_eq_left e₀.2, expMin_eq_apply_expArgmin, harg]
        have hres_nn : ∀ e : AuxEdge G, 0 ≤ cutSplitCombine G S
            (fun j ↦ W j (ω₁, ω₂) - expMin W (ω₁, ω₂)) (Z (ω₁, ω₂)) e := fun e ↦ by
          dsimp only [cutSplitCombine]; split_ifs with he
          · exact sub_nonneg.mpr (expMin_le W (ω₁, ω₂) ⟨e, he⟩)
          · exact (hpos2 _).le
        have hstep_nn : ∀ e : AuxEdge G,
            0 ≤ if e ∈ cutOutEdges G S then
                cutSplitCombine G S ω₁ ω₂ e - cutSplitCombine G S ω₁ ω₂ e₀.1
              else cutSplitCombine G S ω₁ ω₂ e := fun e ↦ by
          split_ifs with he
          · linarith [hmin_le e he]
          · exact hω_nn e
        have hcongr_cut :
            cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                (fun e ↦ if e ∈ cutOutEdges G S then
                    cutSplitCombine G S ω₁ ω₂ e - cutSplitCombine G S ω₁ ω₂ e₀.1
                  else cutSplitCombine G S ω₁ ω₂ e) =
              cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                (cutSplitCombine G S (fun j ↦ W j (ω₁, ω₂) - expMin W (ω₁, ω₂))
                  (Z (ω₁, ω₂))) := by
          refine cutPassageTime_eq_of_eq_on_nonEntering G (insert v S)
            (Finset.insert_nonempty v S) hstep_nn hres_nn fun e _ ↦ ?_
          by_cases he : e ∈ cutOutEdges G S
          · rw [ite_eq_left he]
            have h1 : cutSplitCombine G S ω₁ ω₂ e = W ⟨e, he⟩ (ω₁, ω₂) := by
              simp [cutSplitCombine, he, W]
            have h2 : cutSplitCombine G S (fun j ↦ W j (ω₁, ω₂) - expMin W (ω₁, ω₂))
                (Z (ω₁, ω₂)) e = W ⟨e, he⟩ (ω₁, ω₂) - expMin W (ω₁, ω₂) := by
              simp [cutSplitCombine, he]
            rw [h1, h2, hmin_eq]
          · rw [ite_eq_right he]
            simp [cutSplitCombine, he, Z]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
        rw [hstep, hcongr_cut, hmin_eq]
      rw [lintegral_congr_ae hae]
      let f_some : ℝ → (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ≥0∞ := fun x z ω₂ ↦
        if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
            (cutSplitCombine G S z ω₂) then
          1
        else 0
      have hf_some : Measurable (fun p : (ℝ × (ι₁ → ℝ)) × (ι₂ → ℝ) ↦ f_some p.1.1 p.1.2 p.2) := by
        have hm_sum : Measurable (fun p : (ℝ × (ι₁ → ℝ)) × (ι₂ → ℝ) ↦
            p.1.1 + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
              (cutSplitCombine G S p.1.2 p.2)) :=
          (measurable_fst.comp measurable_fst).add
            ((measurable_cutPassageTime G (insert v S) (Finset.insert_nonempty v S)).comp
              ((measurable_cutSplitCombine G S).comp
                ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
        exact Measurable.ite (measurableSet_lt measurable_const hm_sum)
          measurable_const measurable_const
      have hdis := lintegral_competingExp_prod hr hW_indep hW_law e₀ hZ hindZ hf_some
      dsimp only [f_some] at hdis
      rw [hRS_eq] at hdis
      have hmapZ : P.map Z = P₂ := measurePreserving_snd.map_eq
      rw [hmapZ] at hdis
      have hinner_x : ∀ x : ℝ,
          (∫⁻ z : ι₁ → ℝ, ∫⁻ ω₂ : ι₂ → ℝ,
              (if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                  (cutSplitCombine G S z ω₂) then (1 : ℝ≥0∞) else 0)
              ∂P₂ ∂(competingExpResidualLaw r e₀)) =
            ENNReal.ofReal
              (auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S) (t - x)) := by
        intro x
        rw [← map_update_zero_auxOutMeasure G hrate S e₀]
        have hm_upd : Measurable (fun ω₁ : ι₁ → ℝ ↦ Function.update ω₁ e₀ 0) := by
          refine measurable_pi_iff.mpr fun j ↦ ?_
          by_cases hj : j = e₀
          · subst hj; simp [Function.update_self]
          · simpa [Function.update_of_ne hj] using measurable_pi_apply j
        have hm_outer : Measurable (fun z : ι₁ → ℝ ↦ ∫⁻ ω₂ : ι₂ → ℝ,
            (if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                (cutSplitCombine G S z ω₂) then (1 : ℝ≥0∞) else 0) ∂P₂) := by
          have hm_joint : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
              if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                  (cutSplitCombine G S p.1 p.2) then (1 : ℝ≥0∞) else 0) :=
            Measurable.ite (measurableSet_lt measurable_const (measurable_const.add
              ((measurable_cutPassageTime G (insert v S) (Finset.insert_nonempty v S)).comp
                (measurable_cutSplitCombine G S)))) measurable_const measurable_const
          exact hm_joint.lintegral_prod_right'
        rw [lintegral_map hm_outer hm_upd]
        have hcongr_outer :
            (fun ω₁ : ι₁ → ℝ ↦ ∫⁻ ω₂ : ι₂ → ℝ,
                (if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                    (cutSplitCombine G S (Function.update ω₁ e₀ 0) ω₂) then (1 : ℝ≥0∞) else 0)
                ∂P₂) =ᵐ[P₁]
              fun ω₁ : ι₁ → ℝ ↦ ∫⁻ ω₂ : ι₂ → ℝ,
                (if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                    (cutSplitCombine G S ω₁ ω₂) then (1 : ℝ≥0∞) else 0) ∂P₂ := by
          have hP₁_pos : ∀ᵐ ω₁ ∂P₁, ∀ j : ι₁, 0 < ω₁ j := by
            rw [ae_all_iff]; intro j
            have hev : MeasurePreserving (fun ω₁ : ι₁ → ℝ ↦ ω₁ j) P₁ (expMeasure (r j)) := by
              dsimp only [P₁, auxOutMeasure]
              exact measurePreserving_eval (fun j' : ι₁ ↦ expMeasure (r j')) j
            exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
              ⟨(measurable_pi_apply j).aemeasurable, hev.map_eq⟩
          filter_upwards [hP₁_pos] with ω₁ hpos1
          have hP₂_pos : ∀ᵐ ω₂ ∂P₂, ∀ j : ι₂, 0 < ω₂ j := by
            rw [ae_all_iff]; intro j
            have hev : MeasurePreserving (fun ω₂ : ι₂ → ℝ ↦ ω₂ j) P₂
                (expMeasure (auxEdgeRate G rate j.1)) := by
              dsimp only [P₂, auxRemMeasure]
              exact measurePreserving_eval (fun j' : ι₂ ↦ expMeasure (auxEdgeRate G rate j'.1)) j
            exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
              ⟨(measurable_pi_apply j).aemeasurable, hev.map_eq⟩
          refine lintegral_congr_ae ?_
          filter_upwards [hP₂_pos] with ω₂ hpos2
          have hnn1 : ∀ e : AuxEdge G,
              0 ≤ cutSplitCombine G S (Function.update ω₁ e₀ 0) ω₂ e := fun e ↦ by
            dsimp only [cutSplitCombine]; split_ifs with he
            · by_cases hj : (⟨e, he⟩ : ι₁) = e₀
              · rw [hj, Function.update_self]
              · rw [Function.update_of_ne hj]; exact (hpos1 _).le
            · exact (hpos2 _).le
          have hnn2 : ∀ e : AuxEdge G, 0 ≤ cutSplitCombine G S ω₁ ω₂ e := fun e ↦ by
            dsimp only [cutSplitCombine]; split_ifs
            · exact (hpos1 _).le
            · exact (hpos2 _).le
          have hcut_eq :
              cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                  (cutSplitCombine G S (Function.update ω₁ e₀ 0) ω₂) =
                cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                  (cutSplitCombine G S ω₁ ω₂) := by
            refine cutPassageTime_eq_of_eq_on_nonEntering G (insert v S)
              (Finset.insert_nonempty v S) hnn1 hnn2 fun e he ↦ ?_
            dsimp only [cutSplitCombine]
            split_ifs with he'
            · have hne : (⟨e, he'⟩ : ι₁) ≠ e₀ := by
                intro heq
                have hval_eq : e.val.2 = e₀.1.val.2 := congrArg (fun x : ι₁ ↦ x.1.val.2) heq
                exact he v (Finset.mem_insert_self v S) (hval_eq.trans hval2)
              rw [Function.update_of_ne hne]
            · rfl
          rw [hcut_eq]
        rw [lintegral_congr_ae hcongr_outer]
        have hm_joint2 : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
            if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                (cutSplitCombine G S p.1 p.2) then (1 : ℝ≥0∞) else 0) :=
          Measurable.ite (measurableSet_lt measurable_const (measurable_const.add
            ((measurable_cutPassageTime G (insert v S) (Finset.insert_nonempty v S)).comp
              (measurable_cutSplitCombine G S)))) measurable_const measurable_const
        rw [← lintegral_prod _ hm_joint2.aemeasurable]
        have hset_ind : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦
            if t < x + cutPassageTime G (insert v S) (Finset.insert_nonempty v S)
                (cutSplitCombine G S p.1 p.2) then (1 : ℝ≥0∞) else 0) =
            (Function.uncurry (cutSplitCombine G S) ⁻¹'
              {ω : AuxEdge G → ℝ |
                t - x < cutPassageTime G (insert v S) (Finset.insert_nonempty v S) ω}).indicator
              1 := by
          ext ⟨ω₁, ω₂⟩
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq,
            Function.uncurry_apply_pair, Pi.one_apply, sub_lt_iff_lt_add']
        have hmeas_cut : MeasurableSet {ω : AuxEdge G → ℝ |
            t - x < cutPassageTime G (insert v S) (Finset.insert_nonempty v S) ω} :=
          measurableSet_lt measurable_const
            (measurable_cutPassageTime G (insert v S) (Finset.insert_nonempty v S))
        rw [hset_ind, lintegral_indicator_one
          ((measurable_cutSplitCombine G S) hmeas_cut),
          ← Measure.map_apply (measurable_cutSplitCombine G S) hmeas_cut,
          auxCutSurvProb_split_pi_eq G hrate S, auxCutSurvProb_def, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hinner_x] at hdis
      have hRS_exp :
          (∫⁻ x : ℝ, ENNReal.ofReal
              (auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S) (t - x))
              ∂(expMeasure (cutTotalRate G rate S))) =
            ENNReal.ofReal (Real.exp (-(cutTotalRate G rate S * t)) +
              cutTotalRate G rate S * ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) *
                auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S) (t - x)) := by
        let g : ℝ → ℝ := fun x ↦
          auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S) (t - x)
        have hg_mem : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦
          auxCutSurvProb_mem_Icc G hrate (insert v S) (Finset.insert_nonempty v S) (t - x)
        have hg_one : ∀ x, t < x → g x = 1 := by
          intro x htx
          dsimp only [g]
          rw [auxCutSurvProb_def]
          have hae_one :
              {ω : AuxEdge G → ℝ |
                t - x < cutPassageTime G (insert v S) (Finset.insert_nonempty v S) ω} =ᵐ[
                  auxWeightMeasure G rate] Set.univ := by
            rw [ae_eq_univ]
            refine measure_mono_null
              (t := {ω : AuxEdge G → ℝ | ¬ ∀ e : AuxEdge G, 0 < ω e})
              (fun ω hω hpos ↦ hω (lt_of_lt_of_le (sub_neg.mpr htx)
                (cutPassageTime_nonneg G (insert v S) (Finset.insert_nonempty v S)
                  (fun e ↦ (hpos e).le))))
              (ae_iff.mp (ae_forall_pos_auxWeightMeasure G hrate))
          rw [measureReal_def, measure_congr hae_one, measure_univ, ENNReal.toReal_one]
        have hg_meas : Measurable g :=
          (measurable_auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S)).comp
            (measurable_const.sub measurable_id)
        have hRS_prob : IsProbabilityMeasure (expMeasure (cutTotalRate G rate S)) :=
          isProbabilityMeasure_expMeasure hRS_pos
        have hg_int : Integrable g (expMeasure (cutTotalRate G rate S)) := by
          refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_of_nonneg (hg_mem x).1]
          exact (hg_mem x).2
        have hg_lint :
            (∫⁻ x : ℝ, ENNReal.ofReal (g x) ∂(expMeasure (cutTotalRate G rate S))) =
              ENNReal.ofReal (∫ x : ℝ, g x ∂(expMeasure (cutTotalRate G rate S))) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ fun x ↦ (hg_mem x).1)).symm
        have hg_int_Ioi :
            IntegrableOn (fun x : ℝ ↦
                cutTotalRate G rate S * Real.exp (-(cutTotalRate G rate S * x)) * g x)
              (Ioi (0 : ℝ)) := by
          simpa only [smul_eq_mul, mul_assoc] using
            (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hRS_pos g).mp hg_int
        have hsplit_Ioi : (Ioi (0 : ℝ)) = Ioc 0 t ∪ Ioi t := (Set.Ioc_union_Ioi_eq_Ioi ht).symm
        have hdisj_Ioi : Disjoint (Ioc (0 : ℝ) t) (Ioi t) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
        have hg_val : (∫ x : ℝ, g x ∂(expMeasure (cutTotalRate G rate S))) =
            Real.exp (-(cutTotalRate G rate S * t)) +
              cutTotalRate G rate S *
                ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) * g x := by
          rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hRS_pos g]
          simp only [smul_eq_mul]
          rw [hsplit_Ioi, setIntegral_union hdisj_Ioi measurableSet_Ioi
            (hg_int_Ioi.mono_set Set.Ioc_subset_Ioi_self)
            (hg_int_Ioi.mono_set (Set.Ioi_subset_Ioi ht))]
          have htail :
              (∫ x in Ioi t,
                  cutTotalRate G rate S * Real.exp (-(cutTotalRate G rate S * x)) * g x) =
                Real.exp (-(cutTotalRate G rate S * t)) := by
            have hcongr : Set.EqOn
                (fun x ↦ cutTotalRate G rate S * Real.exp (-(cutTotalRate G rate S * x)) * g x)
                (fun x ↦ cutTotalRate G rate S * Real.exp (-(cutTotalRate G rate S * x)))
                (Ioi t) := by
              intro x hx
              dsimp only
              rw [hg_one x hx, mul_one]
            have hcongr2 :
                (∫ x in Ioi t, cutTotalRate G rate S * Real.exp (-(cutTotalRate G rate S * x))) =
                  ∫ x in Ioi 0, cutTotalRate G rate S * Real.exp (-(cutTotalRate G rate S * x)) *
                    (Ioi t).indicator (1 : ℝ → ℝ) x := by
              have hsub : Ioi (0 : ℝ) ∩ Ioi t = Ioi t :=
                Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi ht)
              rw [← hsub, ← setIntegral_indicator measurableSet_Ioi, hsub]
              refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
              by_cases hx : x ∈ Ioi t
              · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
              · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
            rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hcongr2]
            have hind_eq :=
              (TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hRS_pos
                ((Ioi t).indicator (1 : ℝ → ℝ))).symm
            simp only [smul_eq_mul] at hind_eq
            rw [hind_eq, integral_indicator_one measurableSet_Ioi,
              TauCeti.Probability.measureReal_Ioi_expMeasure hRS_pos t, ite_eq_left ht]
          have hint_Ioc :
              (∫ x in Ioc 0 t,
                  cutTotalRate G rate S * Real.exp (-(cutTotalRate G rate S * x)) * g x) =
                cutTotalRate G rate S *
                  ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) * g x := by
            simp_rw [mul_assoc]
            rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_const_mul]
          rw [add_comm, htail, hint_Ioc]
        rw [hg_lint, hg_val]
      rw [hdis, hRS_exp, ENNReal.toReal_mul, ENNReal.toReal_div,
        ENNReal.toReal_ofReal (hr e₀).le, ENNReal.toReal_ofReal hRS_pos.le,
        ENNReal.toReal_ofReal]
      · dsimp only
        have hRS_ne : cutTotalRate G rate S ≠ 0 := hRS_pos.ne'
        field_simp
      · refine add_nonneg (Real.exp_pos _).le (mul_nonneg hRS_pos.le ?_)
        refine intervalIntegral.integral_nonneg ht fun x _ ↦ mul_nonneg (Real.exp_pos _).le ?_
        exact (auxCutSurvProb_mem_Icc G hrate (insert v S) (Finset.insert_nonempty v S) (t - x)).1
  have hreal : auxCutSurvProb G rate S hS t =
      ∑ e₀ : ι₁,
        (∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ({p : (ι₁ → ℝ) × (ι₂ → ℝ) |
            t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator 1 p ∂P).toReal := by
    have hfin : ∀ e₀ : ι₁,
        (∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ({p : (ι₁ → ℝ) × (ι₂ → ℝ) |
            t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator 1 p ∂P) ≠ ⊤ := by
      intro e₀
      have hle : (∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ({p : (ι₁ → ℝ) × (ι₂ → ℝ) |
            t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator 1 p ∂P) ≤ 1 := by
        calc (∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
              ({p : (ι₁ → ℝ) × (ι₂ → ℝ) |
                t < cutPassageTime G S hS (cutSplitCombine G S p.1 p.2)}).indicator 1 p ∂P)
            ≤ ∫⁻ _ in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀}, (1 : ℝ≥0∞) ∂P :=
              lintegral_mono fun p ↦ Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
          _ = P {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀} := by simp
          _ ≤ 1 := prob_le_one
      exact (hle.trans_lt ENNReal.one_lt_top).ne
    have hnn := (auxCutSurvProb_mem_Icc G hrate S hS t).1
    have hlhs := congrArg ENNReal.toReal hprob_sum
    rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_sum (fun e₀ _ ↦ hfin e₀)] at hlhs
    exact hlhs
  rw [hreal]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul, ← Finset.sum_div, hRS_eq, div_self hRS_pos.ne', one_mul]
  · rw [Finset.sum_coe_sort (cutOutEdges G S) fun e ↦
      auxEdgeRate G rate e *
        ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) *
          (match e.val.2 with
           | none => 0
           | some v => auxCutSurvProb G rate (insert v S) (Finset.insert_nonempty v S) (t - x))]
    rw [← Finset.sum_sdiff (cutOutIntEdges_subset_cutOutEdges G S)]
    have hzero :
        (∑ e ∈ cutOutEdges G S \ cutOutIntEdges G S,
          auxEdgeRate G rate e *
            ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) *
              (match e.val.2 with
               | none => 0
               | some v =>
                   auxCutSurvProb G rate (insert v S)
                     (Finset.insert_nonempty v S) (t - x))) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      have hnone : e.val.2 = none := by
        by_contra hne
        exact he2 ((mem_cutOutIntEdges_iff_mem_cutOutEdges_snd G e).mpr ⟨he1, hne⟩)
      simp [hnone]
    rw [hzero, zero_add]

end AuxCutVolterra

end Papers.arxiv_2501_13086
