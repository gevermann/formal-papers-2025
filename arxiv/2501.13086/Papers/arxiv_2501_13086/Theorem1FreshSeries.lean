module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jacob Maranzatto, Arunabh
   Srivastava, and Sennur Ulukus, "Information Degradation and Misinformation in Gossip Networks",
   arXiv:2501.13086 (v1), https://arxiv.org/abs/2501.13086. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_13086.DijkstraCoupling
public import Papers.arxiv_2501_13086.PercolationEquivalence
public import Papers.arxiv_2501_13086.Uniformization

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Reversed Uniformized Poisson Expansion for Auxiliary Quality-of-Information

This module develops the reversed boundary-cut uniformized Poisson power-series expansion for the
first-passage percolation quality formula (`\label{thm:general}`, equation (3)) on any finite
graph `G` under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

1. **Subset quality probability and Volterra integral equation**:
   - `auxCutQualityProb`: subset quality expectation under `auxWeightMeasure G rate`.
   - `auxCutQualityProb_volterra`: exact Volterra integral equation derived from competing
     exponentials (`lintegral_competingExp_prod`) and deterministic Dijkstra step equations
     (`cutMinPassageTime_eq_add_insert`, `cutMinHopCount_eq_of_lt_cutOutEdges`).
2. **Reversed uniformized coefficients and backward-induction equivalence**:
   - `revCutDiscreteCoeff`, `revCutDiscreteCoeff_abs_le_one`, `revCutSeries`,
     `revCutSeries_volterra`.
   - `auxCutQualityProb_eq_tsum_poisson`: backward induction on `Fintype.card V - S.card`.
   - `gossipQualityProb_eq_tsum_revCut`: singleton specialization `S = {i}`, `h0 = fun _ ↦ 0`.
-/

public section

namespace Papers.arxiv_2501_13086

open Finset MeasureTheory Set SimpleGraph ProbabilityTheory
open _root_.TauCeti _root_.TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Nat Topology

/-! ### 1. Auxiliary Subset Quality Probability and Volterra Integral Equation -/

section AuxCutQualityVolterra

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} [NeZero k]

/-- Subset quality-of-information probability under `auxWeightMeasure G rate`, evaluating
$\mathbb{E}[1_{T(S, n_0) \le t}\, M_0(H(S, h_0))_s]$. -/
noncomputable def auxCutQualityProb (rate : ℝ) (S : Finset V) (hS : S.Nonempty)
    (h0 : V → ℕ) (M : QualityChain k) (t : ℝ) (s : Fin k) : ℝ :=
  ∫ ω, (if cutMinPassageTime G S hS ω ≤ t then M.qualityDist 0 (cutMinHopCount G S hS h0 ω) s
    else 0) ∂(auxWeightMeasure G rate)

lemma auxCutQualityProb_def (rate : ℝ) (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ)
    (M : QualityChain k) (t : ℝ) (s : Fin k) :
    auxCutQualityProb G rate S hS h0 M t s =
      ∫ ω, (if cutMinPassageTime G S hS ω ≤ t then
        M.qualityDist 0 (cutMinHopCount G S hS h0 ω) s else 0) ∂(auxWeightMeasure G rate) := (rfl)

private lemma cutMinPassageTime_pos {S : Finset V} {hS : S.Nonempty} {ω : AuxEdge G → ℝ}
    (hω : ∀ e, 0 < ω e) : 0 < cutMinPassageTime G S hS ω := by
  rw [cutMinPassageTime_apply, cutPathTime_apply, auxSourcePathTime_eq_darts_sum]
  have hnn : 0 ≤ ((selectMinCutPath G S hS ω).2.1.2.1.darts.map
      fun d : G.Dart ↦ ω (AuxEdge.internal d.adj)).sum :=
    List.sum_nonneg fun x hx ↦ by rcases List.mem_map.mp hx with ⟨d, _, rfl⟩; exact (hω _).le
  linarith [hω (AuxEdge.toSource G (selectMinCutPath G S hS ω).2.1.1)]

private lemma integrable_auxCutQuality (rate : ℝ) (hrate : 0 < rate) (S : Finset V)
    (hS : S.Nonempty) (h0 : V → ℕ) (M : QualityChain k) (t : ℝ) (s : Fin k) :
    Integrable (fun ω : AuxEdge G → ℝ ↦ if cutMinPassageTime G S hS ω ≤ t then
      M.qualityDist 0 (cutMinHopCount G S hS h0 ω) s else 0) (auxWeightMeasure G rate) := by
  have : IsProbabilityMeasure (auxWeightMeasure G rate) :=
    isProbabilityMeasure_auxWeightMeasure G hrate
  refine Integrable.of_bound
    (Measurable.ite (measurableSet_le (measurable_cutMinPassageTime G S hS) measurable_const)
      (measurable_comp_cutMinHopCount G S hS h0 fun m ↦ M.qualityDist 0 m s)
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (M.qualityDist_nonneg 0 _ s)]; exact M.qualityDist_le_one 0 _ s
  · simp

theorem auxCutQualityProb_nonneg (rate : ℝ) (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ)
    (M : QualityChain k) (t : ℝ) (s : Fin k) :
    0 ≤ auxCutQualityProb G rate S hS h0 M t s :=
  integral_nonneg fun _ ↦ by split_ifs <;> [exact M.qualityDist_nonneg 0 _ s; exact le_rfl]

theorem auxCutQualityProb_le_one {rate : ℝ} (hrate : 0 < rate) (S : Finset V) (hS : S.Nonempty)
    (h0 : V → ℕ) (M : QualityChain k) (t : ℝ) (s : Fin k) :
    auxCutQualityProb G rate S hS h0 M t s ≤ 1 := by
  have := isProbabilityMeasure_auxWeightMeasure G hrate
  calc auxCutQualityProb G rate S hS h0 M t s
      ≤ ∫ _, (1 : ℝ) ∂(auxWeightMeasure G rate) :=
        integral_mono (integrable_auxCutQuality G rate hrate S hS h0 M t s) (integrable_const 1)
          fun _ ↦ by split_ifs <;> [exact M.qualityDist_le_one 0 _ s; exact zero_le_one]
    _ = 1 := by simp [Measure.real]

theorem auxCutQualityProb_of_nonpos {rate : ℝ} (hrate : 0 < rate) (S : Finset V)
    (hS : S.Nonempty) (h0 : V → ℕ) (M : QualityChain k) {t : ℝ} (ht : t ≤ 0) (s : Fin k) :
    auxCutQualityProb G rate S hS h0 M t s = 0 := by
  rw [auxCutQualityProb_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_forall_pos_auxWeightMeasure G hrate] with ω hω
  exact ite_eq_right (not_le.mpr (lt_of_le_of_lt ht (cutMinPassageTime_pos G hω)))

theorem monotone_auxCutQualityProb {rate : ℝ} (hrate : 0 < rate) (S : Finset V)
    (hS : S.Nonempty) (h0 : V → ℕ) (M : QualityChain k) (s : Fin k) :
    Monotone (fun t ↦ auxCutQualityProb G rate S hS h0 M t s) := fun t₁ t₂ hle ↦
  integral_mono (integrable_auxCutQuality G rate hrate S hS h0 M t₁ s)
    (integrable_auxCutQuality G rate hrate S hS h0 M t₂ s) fun ω ↦ by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans hle) h2
      · exact M.qualityDist_nonneg 0 _ s
      · exact le_rfl

private lemma lintegral_expMeasure_sub_eq {RS t : ℝ} (hRS : 0 < RS) (ht : 0 ≤ t)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_mem : ∀ y, 0 ≤ g y ∧ g y ≤ 1)
    (hg_neg : ∀ y < 0, g y = 0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (g (t - x)) ∂(expMeasure RS)) =
      ENNReal.ofReal (RS * ∫ x in (0 : ℝ)..t, Real.exp (-(RS * x)) * g (t - x)) := by
  have := isProbabilityMeasure_expMeasure hRS; let h : ℝ → ℝ := fun x ↦ g (t - x)
  have hh_int : Integrable h (expMeasure RS) := Integrable.of_bound
    (hg_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦
      by rw [Real.norm_of_nonneg (hg_mem _).1]; exact (hg_mem _).2)
  have hh_Ioi : IntegrableOn (fun x : ℝ ↦ RS * Real.exp (-(RS * x)) * h x) (Ioi (0 : ℝ)) := by
    simpa only [smul_eq_mul, mul_assoc] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hRS h).mp hh_int
  have hdisj : Disjoint (Ioc (0 : ℝ) t) (Ioi t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2 h1.2
  have htail : (∫ x in Ioi t, RS * Real.exp (-(RS * x)) * h x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp only [h]; rw [hg_neg _ (sub_neg.mpr hx), mul_zero]
  have hval : (∫ x : ℝ, h x ∂(expMeasure RS)) =
      RS * ∫ x in (0 : ℝ)..t, Real.exp (-(RS * x)) * h x := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hRS h]
    simp only [smul_eq_mul]
    rw [(Set.Ioc_union_Ioi_eq_Ioi ht).symm, setIntegral_union hdisj measurableSet_Ioi
      (hh_Ioi.mono_set Set.Ioc_subset_Ioi_self) (hh_Ioi.mono_set (Set.Ioi_subset_Ioi ht)),
      htail, add_zero]
    simp_rw [mul_assoc]; rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_const_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ fun _ ↦ (hg_mem _).1), hval]

private lemma map_update_zero_pi_eq_competing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ j, 0 < r j) (e₀ : ι) :
    (Measure.pi fun j : ι ↦ expMeasure (r j)).map
        (fun ω₁ : ι → ℝ ↦ fun j ↦ if j = e₀ then (0 : ℝ) else ω₁ j) =
      competingExpResidualLaw r e₀ := by
  have := fun j : ι ↦ isProbabilityMeasure_expMeasure (hr j)
  have : ∀ j : ι, SigmaFinite ((expMeasure (r j)).map
      (if j = e₀ then fun _ : ℝ ↦ (0 : ℝ) else id)) := fun j ↦ by
    by_cases hj : j = e₀ <;> simp only [hj, ↓reduceIte]
    · rw [Measure.map_const, measure_univ, one_smul]; infer_instance
    · rw [Measure.map_id]; infer_instance
  rw [show (fun (ω₁ : ι → ℝ) j ↦ if j = e₀ then (0 : ℝ) else ω₁ j) =
      fun ω₁ j ↦ (if j = e₀ then fun _ : ℝ ↦ (0 : ℝ) else id) (ω₁ j) from by
        funext ω₁ j; split_ifs <;> rfl,
    Measure.pi_map_pi (fun j ↦ by split_ifs <;> fun_prop), competingExpResidualLaw_def]
  congr 1; funext j; by_cases hj : j = e₀
  · simp only [hj, ↓reduceIte, Measure.map_const, measure_univ, one_smul]
  · simp only [hj, ↓reduceIte, Measure.map_id]

/-- **Volterra Integral Equation for `auxCutQualityProb`**:
for every nonempty `S : Finset V`, base hop counts `h0 : V → ℕ`, `rate > 0`, and `t ≥ 0`,
`auxCutQualityProb` satisfies the boundary-cut Volterra integral equation. -/
theorem auxCutQualityProb_volterra {rate : ℝ} (hrate : 0 < rate) (S : Finset V) (hS : S.Nonempty)
    (h0 : V → ℕ) (M : QualityChain k) {t : ℝ} (ht : 0 ≤ t) (s : Fin k) :
    auxCutQualityProb G rate S hS h0 M t s =
      ∑ e₀ ∈ cutOutEdges G S, auxEdgeRate G rate e₀ * ∫ x in (0 : ℝ)..t,
        Real.exp (-(cutTotalRate G rate S * x)) * (match e₀.val.2 with
          | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
          | some v => auxCutQualityProb G rate (insert v S) (Finset.insert_nonempty v S)
              (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) M (t - x) s) := by
  classical
  let pCut : AuxEdge G → Prop := fun e ↦ e ∈ cutOutEdges G S
  let ι₁ := {e : AuxEdge G // pCut e}; let ι₂ := {e : AuxEdge G // ¬ pCut e}
  have : Nonempty ι₁ := (cutOutEdges_nonempty G hS).to_subtype
  let r : ι₁ → ℝ := fun e ↦ auxEdgeRate G rate e.1
  have hr : ∀ e : ι₁, 0 < r e := fun e ↦ auxEdgeRate_pos G hrate e.1
  let μ : AuxEdge G → Measure ℝ := fun e ↦ expMeasure (auxEdgeRate G rate e)
  have hpe := fun e ↦ isProbabilityMeasure_expMeasure (auxEdgeRate_pos G hrate e)
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : AuxEdge G ↦ ℝ) pCut
  let P₁ : Measure (ι₁ → ℝ) := Measure.pi fun e : ι₁ ↦ μ e.1
  let P₂ : Measure (ι₂ → ℝ) := Measure.pi fun e : ι₂ ↦ μ e.1
  let P : Measure ((ι₁ → ℝ) × (ι₂ → ℝ)) := P₁.prod P₂
  have hmp : MeasurePreserving eqv.symm P (Measure.pi μ) := by
    have h0' := (measurePreserving_piEquivPiSubtypeProd μ pCut).symm
    convert h0' using 1; dsimp only [P, P₁, P₂]; congr 1; congr 1; exact Subsingleton.elim _ _
  have hP_aux := isProbabilityMeasure_auxWeightMeasure G hrate
  have hRS_eq : ∑ e : ι₁, r e = cutTotalRate G rate S := by
    rw [cutTotalRate_def]; exact Finset.sum_coe_sort _ _
  have hRS_pos : 0 < cutTotalRate G rate S := cutTotalRate_pos G hrate hS
  let W : ι₁ → (ι₁ → ℝ) × (ι₂ → ℝ) → ℝ := fun e p ↦ p.1 e
  let Z : (ι₁ → ℝ) × (ι₂ → ℝ) → (ι₂ → ℝ) := fun p ↦ p.2
  have hZ : Measurable Z := measurable_snd
  have hW_meas : ∀ e : ι₁, Measurable (W e) := fun e ↦ (measurable_pi_apply e).comp measurable_fst
  have hmeas_argmin : ∀ e₀ : ι₁, MeasurableSet {p | expArgmin W p = e₀} := fun e₀ ↦
    @measurable_expArgmin _ ι₁ _ ⊤ _ _ W hW_meas {e₀} trivial
  have hW_law : ∀ e : ι₁, HasLaw (W e) (expMeasure (r e)) P := fun e ↦
    ⟨(hW_meas e).aemeasurable, by
      change Measure.map ((fun ω₁ : ι₁ → ℝ ↦ ω₁ e) ∘ Prod.fst) P = μ e.1
      rw [← Measure.map_map (measurable_pi_apply e) measurable_fst, measurePreserving_fst.map_eq]
      exact (measurePreserving_eval (fun e' : ι₁ ↦ μ e'.1) e).map_eq⟩
  have hW_indep : iIndepFun W P := (iIndepFun_iff_map_fun_eq_pi_map
    (fun e ↦ (hW_meas e).aemeasurable)).mpr (by
      simp_rw [(hW_law _).map_eq]; exact measurePreserving_fst.map_eq)
  have hindZ : IndepFun (fun p e ↦ W e p) Z P := (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_iff.mpr hW_meas).aemeasurable hZ.aemeasurable).mpr
    (by change Measure.map id P = (Measure.map Prod.fst P).prod (Measure.map Prod.snd P)
        rw [Measure.map_id, measurePreserving_fst.map_eq, measurePreserving_snd.map_eq])
  have hP_pos_ae : ∀ᵐ p ∂P, (∀ e : AuxEdge G, 0 ≤ eqv.symm p e) ∧
      (∀ p₁ p₂ : CutSourcePath G S, p₁ ≠ p₂ →
        cutPathTime (eqv.symm p) p₁ ≠ cutPathTime (eqv.symm p) p₂) := by
    have hjoint := ((ae_forall_pos_auxWeightMeasure G hrate).mono fun ω h e ↦ (h e).le).and
      (ae_pairwise_ne_cutPathTime G hrate S)
    rw [auxWeightMeasure_def, ← hmp.map_eq] at hjoint
    exact ae_of_ae_map eqv.symm.measurable.aemeasurable hjoint
  let obs : (AuxEdge G → ℝ) → ℝ := fun ω ↦
    if cutMinPassageTime G S hS ω ≤ t then M.qualityDist 0 (cutMinHopCount G S hS h0 ω) s else 0
  have hm_obs : Measurable fun ω ↦ ENNReal.ofReal (obs ω) := ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_le (measurable_cutMinPassageTime G S hS) measurable_const)
      (measurable_comp_cutMinHopCount G S hS h0 fun m ↦ M.qualityDist 0 m s) measurable_const)
  have h_int_eq : ENNReal.ofReal (auxCutQualityProb G rate S hS h0 M t s) =
      ∑ e₀ : ι₁, ∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
        ENNReal.ofReal (obs (eqv.symm p)) ∂P := by
    rw [auxCutQualityProb_def, ofReal_integral_eq_lintegral_ofReal
        (integrable_auxCutQuality G rate hrate S hS h0 M t s) (ae_of_all _ fun _ ↦ by
          dsimp only [obs]; split_ifs <;> [exact M.qualityDist_nonneg 0 _ s; exact le_rfl]),
      auxWeightMeasure_def, ← hmp.map_eq, lintegral_map hm_obs eqv.symm.measurable,
      ← setLIntegral_univ, show (Set.univ : Set ((ι₁ → ℝ) × (ι₂ → ℝ))) =
        ⋃ e₀ : ι₁, {p | expArgmin W p = e₀} from by ext p; simp,
      lintegral_iUnion hmeas_argmin (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (h1.symm.trans h2)), tsum_fintype]
  have hterm : ∀ e₀ : ι₁,
      (∫⁻ p in {p : (ι₁ → ℝ) × (ι₂ → ℝ) | expArgmin W p = e₀},
          ENNReal.ofReal (obs (eqv.symm p)) ∂P) =
        ENNReal.ofReal (auxEdgeRate G rate e₀.1 * ∫ x in (0 : ℝ)..t,
          Real.exp (-(cutTotalRate G rate S * x)) * (match e₀.1.val.2 with
            | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀.1) + 1) s
            | some v => auxCutQualityProb G rate (insert v S) (Finset.insert_nonempty v S)
                (Function.update h0 v (h0 (auxEdgeSrcVertex e₀.1) + 1)) M (t - x) s)) := by
    intro e₀
    have hae_min := ((ae_restrict_mem (hmeas_argmin e₀)).and (ae_restrict_of_ae
      ((ae_expArgmin_eq_iff hr hW_indep hW_law e₀).mono fun p hp ↦ by
        simpa only [Set.mem_ofPred_eq] using hp))).and (ae_restrict_of_ae hP_pos_ae)
    have := isProbabilityMeasure_expMeasure (hRS_eq ▸ hRS_pos)
    have := isProbabilityMeasure_competingExpResidualLaw hr e₀
    have := (Measure.isProbabilityMeasure_map_iff (μ := P) hZ.aemeasurable).mpr inferInstance
    have hlt_cut : ∀ (p : (ι₁ → ℝ) × (ι₂ → ℝ)), (∀ j ≠ e₀, W e₀ p < W j p) →
        ∀ e ∈ cutOutEdges G S, e ≠ e₀.1 → eqv.symm p e₀.1 < eqv.symm p e :=
      fun p hlt_w e he hne ↦ by
        simpa [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, e₀.2, he, W] using
          hlt_w ⟨e, he⟩ (fun h ↦ hne (congrArg Subtype.val h))
    cases hval2 : e₀.1.val.2 with
    | none =>
      let c := M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀.1) + 1) s
      have hc0 : 0 ≤ c := M.qualityDist_nonneg 0 _ s
      have hc1 : c ≤ 1 := M.qualityDist_le_one 0 _ s
      have hae : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ ENNReal.ofReal (obs (eqv.symm p)))
          =ᵐ[P.restrict {p | expArgmin W p = e₀}]
          fun p ↦ ENNReal.ofReal (if expMin W p ≤ t then c else 0) := by
        filter_upwards [hae_min] with p ⟨⟨hp, hiff⟩, hnn, huniq⟩
        have hlt_w := hiff.mp hp
        have hT := cutMinPassageTime_eq_add_insert G hS hnn huniq e₀.2 (hlt_cut p hlt_w)
        have hH := cutMinHopCount_eq_of_lt_cutOutEdges G hS h0 hnn huniq e₀.2 (hlt_cut p hlt_w)
        rw [hval2] at hT hH
        have hmin : eqv.symm p e₀.1 = expMin W p := by
          rw [expMin_eq_apply_expArgmin, expArgmin_eq_of_lt hlt_w]
          simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, e₀.2, W]
        dsimp only [obs]; rw [hT, hH, hmin]
      have hdis := lintegral_competingExp_prod hr hW_indep hW_law e₀ hZ hindZ
        (f := fun x _ _ ↦ ENNReal.ofReal (if x ≤ t then c else 0))
        (ENNReal.measurable_ofReal.comp (Measurable.ite
          (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
          measurable_const measurable_const))
      simp only [lintegral_const, measure_univ, mul_one] at hdis
      let g : ℝ → ℝ := fun y ↦ if 0 ≤ y then c else 0
      have hsub_eq : (fun x : ℝ ↦ ENNReal.ofReal (if x ≤ t then c else 0)) =
          fun x ↦ ENNReal.ofReal (g (t - x)) := funext fun x ↦ by simp [g, sub_nonneg]
      have hg_int : (∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) * g (t - x)) =
          ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) * c :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le ht] at hx; simp [g, sub_nonneg.mpr hx.2]
      rw [lintegral_congr_ae hae, hdis, hRS_eq, hsub_eq, lintegral_expMeasure_sub_eq hRS_pos ht
        (Measurable.ite measurableSet_Ici measurable_const measurable_const)
        (fun y ↦ by split_ifs <;> exact ⟨by linarith, by linarith⟩)
        (fun y hy ↦ by simp [not_le.mpr hy]), hg_int, ← ENNReal.ofReal_div_of_pos hRS_pos,
        ← ENNReal.ofReal_mul (div_nonneg (hr e₀).le hRS_pos.le)]
      congr 1; dsimp only [r, c]; field_simp [hRS_pos.ne']
      simp_rw [mul_comm (Real.exp _)]
    | some v =>
      let S' := insert v S; let hS' := Finset.insert_nonempty v S
      let h0' := Function.update h0 v (h0 (auxEdgeSrcVertex e₀.1) + 1)
      have hae : (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ ENNReal.ofReal (obs (eqv.symm p)))
          =ᵐ[P.restrict {p | expArgmin W p = e₀}]
          fun p ↦ ENNReal.ofReal (if expMin W p +
              cutMinPassageTime G S' hS' (eqv.symm (fun j ↦ W j p - expMin W p, Z p)) ≤ t then
            M.qualityDist 0 (cutMinHopCount G S' hS' h0'
              (eqv.symm (fun j ↦ W j p - expMin W p, Z p))) s else 0) := by
        filter_upwards [hae_min] with p ⟨⟨hp, hiff⟩, hnn, huniq⟩
        have hlt_w := hiff.mp hp
        have hT := cutMinPassageTime_eq_add_insert G hS hnn huniq e₀.2 (hlt_cut p hlt_w)
        have hH := cutMinHopCount_eq_of_lt_cutOutEdges G hS h0 hnn huniq e₀.2 (hlt_cut p hlt_w)
        rw [hval2] at hT hH
        have hmin : eqv.symm p e₀.1 = expMin W p := by
          rw [expMin_eq_apply_expArgmin, expArgmin_eq_of_lt hlt_w]
          simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, e₀.2, W]
        have hnon : ∀ e : AuxEdge G, (∀ z ∈ S', e.val.2 ≠ some z) →
            (if e ∈ cutOutEdges G S then eqv.symm p e - eqv.symm p e₀.1 else eqv.symm p e) =
              eqv.symm (fun j ↦ W j p - expMin W p, Z p) e := fun e _ ↦ by
          by_cases he : e ∈ cutOutEdges G S
          · rw [ite_eq_left he, hmin]
            simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, he, W]
          · rw [ite_eq_right he]
            simp [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut, he, Z]
        dsimp only [obs]
        rw [hT, hH, cutMinPassageTime_eq_of_eq_on_nonEntering G S' hS' hnon,
          cutMinHopCount_eq_of_eq_on_nonEntering G S' hS' h0' hnon, hmin]
      let fn : ℝ → (ι₁ → ℝ) → (ι₂ → ℝ) → ℝ≥0∞ := fun x z ω₂ ↦
        ENNReal.ofReal (if x + cutMinPassageTime G S' hS' (eqv.symm (z, ω₂)) ≤ t then
          M.qualityDist 0 (cutMinHopCount G S' hS' h0' (eqv.symm (z, ω₂))) s else 0)
      have hm_eqv : Measurable (fun p : (ℝ × (ι₁ → ℝ)) × (ι₂ → ℝ) ↦ eqv.symm (p.1.2, p.2)) :=
        eqv.symm.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      have hdis := lintegral_competingExp_prod hr hW_indep hW_law e₀ hZ hindZ (f := fn)
        (ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le
          ((measurable_fst.comp measurable_fst).add ((measurable_cutMinPassageTime G S' hS').comp
            hm_eqv)) measurable_const) ((measurable_comp_cutMinHopCount G S' hS' h0'
              (fun m ↦ M.qualityDist 0 m s)).comp hm_eqv) measurable_const))
      rw [measurePreserving_snd.map_eq, hRS_eq] at hdis
      have hinner : ∀ x : ℝ, (∫⁻ z : ι₁ → ℝ, ∫⁻ ω₂ : ι₂ → ℝ, fn x z ω₂ ∂P₂
          ∂(competingExpResidualLaw r e₀)) =
          ENNReal.ofReal (auxCutQualityProb G rate S' hS' h0' M (t - x) s) := fun x ↦ by
        let upd : (ι₁ → ℝ) → (ι₁ → ℝ) := fun ω₁ j ↦ if j = e₀ then 0 else ω₁ j
        have hm_upd : Measurable upd := measurable_pi_iff.mpr fun j ↦ by
          by_cases hj : j = e₀ <;> [simp [upd, hj]; simpa [upd, hj] using measurable_pi_apply j]
        have hm_joint : Measurable (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ fn x p.1 p.2) :=
          ENNReal.measurable_ofReal.comp (Measurable.ite (measurableSet_le (measurable_const.add
            ((measurable_cutMinPassageTime G S' hS').comp eqv.symm.measurable)) measurable_const)
            ((measurable_comp_cutMinHopCount G S' hS' h0' (fun m ↦ M.qualityDist 0 m s)).comp
              eqv.symm.measurable) measurable_const)
        have hcongr_out : ∀ ω₁ : ι₁ → ℝ, (∫⁻ ω₂ : ι₂ → ℝ, fn x (upd ω₁) ω₂ ∂P₂) =
            ∫⁻ ω₂ : ι₂ → ℝ, fn x ω₁ ω₂ ∂P₂ := fun ω₁ ↦
          lintegral_congr_ae (ae_of_all P₂ fun ω₂ ↦ by
            have hnon : ∀ e : AuxEdge G, (∀ z ∈ S', e.val.2 ≠ some z) →
                eqv.symm (upd ω₁, ω₂) e = eqv.symm (ω₁, ω₂) e := fun e he ↦ by
              simp only [eqv, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, pCut]
              split_ifs with he'
              · exact ite_eq_right fun heq ↦ he v (Finset.mem_insert_self v S)
                  ((congrArg (fun x : ι₁ ↦ x.1.val.2) heq).trans hval2)
              · rfl
            dsimp only [fn]; rw [cutMinPassageTime_eq_of_eq_on_nonEntering G S' hS' hnon,
              cutMinHopCount_eq_of_eq_on_nonEntering G S' hS' h0' hnon])
        let obs' : (AuxEdge G → ℝ) → ℝ := fun ω ↦ if cutMinPassageTime G S' hS' ω ≤ t - x then
          M.qualityDist 0 (cutMinHopCount G S' hS' h0' ω) s else 0
        have hm_obs' : Measurable fun ω ↦ ENNReal.ofReal (obs' ω) :=
          ENNReal.measurable_ofReal.comp (Measurable.ite
            (measurableSet_le (measurable_cutMinPassageTime G S' hS') measurable_const)
            (measurable_comp_cutMinHopCount G S' hS' h0' fun m ↦ M.qualityDist 0 m s)
            measurable_const)
        rw [← map_update_zero_pi_eq_competing r hr e₀,
          lintegral_map hm_joint.lintegral_prod_right' hm_upd]
        simp_rw [hcongr_out]
        rw [← lintegral_prod _ hm_joint.aemeasurable,
          show (Measure.pi fun j ↦ expMeasure (r j)) = P₁ from rfl,
          show (fun p : (ι₁ → ℝ) × (ι₂ → ℝ) ↦ fn x p.1 p.2) = fun p ↦ ENNReal.ofReal
            (obs' (eqv.symm p)) from funext fun ⟨_, _⟩ ↦ by
              dsimp only [fn, obs']; simp_rw [← le_sub_iff_add_le'],
          ← lintegral_map hm_obs' eqv.symm.measurable, hmp.map_eq,
          ← auxWeightMeasure_def, ← ofReal_integral_eq_lintegral_ofReal
            (integrable_auxCutQuality G rate hrate S' hS' h0' M (t - x) s) (ae_of_all _ fun _ ↦
              by dsimp only [obs']; split_ifs <;> [exact M.qualityDist_nonneg 0 _ s; exact le_rfl]),
          auxCutQualityProb_def]
      simp_rw [hinner] at hdis
      rw [lintegral_congr_ae hae, hdis, lintegral_expMeasure_sub_eq hRS_pos ht
        (monotone_auxCutQualityProb G hrate S' hS' h0' M s).measurable
        (fun y ↦ ⟨auxCutQualityProb_nonneg G rate S' hS' h0' M y s,
          auxCutQualityProb_le_one G hrate S' hS' h0' M y s⟩)
        (fun y hy ↦ auxCutQualityProb_of_nonpos G hrate S' hS' h0' M hy.le s),
        ← ENNReal.ofReal_div_of_pos hRS_pos,
          ← ENNReal.ofReal_mul (div_nonneg (hr e₀).le hRS_pos.le)]
      congr 1; dsimp only [r, S', hS', h0']; field_simp [hRS_pos.ne']
  have hrhs_nn : ∀ e₀ ∈ cutOutEdges G S, 0 ≤ auxEdgeRate G rate e₀ *
      ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) * (match e₀.val.2 with
        | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
        | some v => auxCutQualityProb G rate (insert v S) (Finset.insert_nonempty v S)
            (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) M (t - x) s) :=
    fun e₀ _ ↦ mul_nonneg (auxEdgeRate_pos G hrate e₀).le (intervalIntegral.integral_nonneg ht
      fun x _ ↦ mul_nonneg (Real.exp_pos _).le (by
        cases e₀.val.2 <;> [exact M.qualityDist_nonneg 0 _ s;
          exact auxCutQualityProb_nonneg G rate _ _ _ M _ s]))
  refine (ENNReal.ofReal_eq_ofReal_iff (auxCutQualityProb_nonneg G rate S hS h0 M t s)
    (Finset.sum_nonneg hrhs_nn)).mp ?_
  rw [h_int_eq, ENNReal.ofReal_sum_of_nonneg hrhs_nn]; simp_rw [hterm]
  dsimp only [ι₁, pCut]
  exact Finset.sum_coe_sort (cutOutEdges G S) fun e₀ ↦ ENNReal.ofReal (auxEdgeRate G rate e₀ *
    ∫ x in (0 : ℝ)..t, Real.exp (-(cutTotalRate G rate S * x)) * (match e₀.val.2 with
      | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
      | some v => auxCutQualityProb G rate (insert v S) (Finset.insert_nonempty v S)
          (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) M (t - x) s))

end AuxCutQualityVolterra

/-! ### 2. Reversed Uniformized Poisson Series and Backward-Induction Equivalence -/

section ReversedSeries

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {k : ℕ} [NeZero k]

/-- Discrete uniformized boundary-cut coefficients for the reversed quality-of-information
Poisson power series. -/
noncomputable def revCutDiscreteCoeff (rate : ℝ) (M : QualityChain k) (S : Finset V)
    (h0 : V → ℕ) (s : Fin k) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
      let R := fwdTotalRate G rate; let RS := cutTotalRate G rate S
      ((R - RS) / R) * revCutDiscreteCoeff rate M S h0 s m +
        ∑ e₀ ∈ cutOutEdges G S, (auxEdgeRate G rate e₀ / R) * (match e₀.val.2 with
          | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
          | some v => revCutDiscreteCoeff rate M (insert v S)
              (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) s m)

@[simp, grind =]
lemma revCutDiscreteCoeff_zero (rate : ℝ) (M : QualityChain k) (S : Finset V) (h0 : V → ℕ)
    (s : Fin k) : revCutDiscreteCoeff G rate M S h0 s 0 = 0 := by rw [revCutDiscreteCoeff]

lemma revCutDiscreteCoeff_succ (rate : ℝ) (M : QualityChain k) (S : Finset V) (h0 : V → ℕ)
    (s : Fin k) (m : ℕ) :
    revCutDiscreteCoeff G rate M S h0 s (m + 1) =
      ((fwdTotalRate G rate - cutTotalRate G rate S) / fwdTotalRate G rate) *
          revCutDiscreteCoeff G rate M S h0 s m +
        ∑ e₀ ∈ cutOutEdges G S, (auxEdgeRate G rate e₀ / fwdTotalRate G rate) *
          (match e₀.val.2 with
           | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
           | some v => revCutDiscreteCoeff G rate M (insert v S)
               (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) s m) := by
  rw [revCutDiscreteCoeff]

private lemma cutTotalRate_le_fwdTotalRate {rate : ℝ} (hrate : 0 < rate) (S : Finset V) :
    cutTotalRate G rate S ≤ fwdTotalRate G rate := by
  rw [cutTotalRate_def, fwdTotalRate_def, Fintype.sum_equiv (fwdToAux G) _
    (fun a ↦ auxEdgeRate G rate a) (fun e ↦ fwdEdgeRate_eq_auxEdgeRate G rate e)]
  exact Finset.sum_le_univ_sum_of_nonneg fun e ↦ (auxEdgeRate_pos G hrate e).le

theorem revCutDiscreteCoeff_nonneg_and_le_one {rate : ℝ} (hrate : 0 < rate) (M : QualityChain k)
    (S : Finset V) (h0 : V → ℕ) (s : Fin k) (m : ℕ) :
    0 ≤ revCutDiscreteCoeff G rate M S h0 s m ∧ revCutDiscreteCoeff G rate M S h0 s m ≤ 1 := by
  induction m generalizing S h0 with
  | zero => simp
  | succ m ih =>
    by_cases hV : Nonempty V
    · let R := fwdTotalRate G rate; let RS := cutTotalRate G rate S
      have hR_pos : 0 < R := fwdTotalRate_pos G hrate
      have hsub : 0 ≤ (R - RS) / R :=
        div_nonneg (sub_nonneg.mpr (cutTotalRate_le_fwdTotalRate G hrate S)) hR_pos.le
      rw [revCutDiscreteCoeff_succ]
      refine ⟨add_nonneg (mul_nonneg hsub (ih S h0).1) (Finset.sum_nonneg fun e₀ _ ↦
        mul_nonneg (div_nonneg (auxEdgeRate_pos G hrate e₀).le hR_pos.le) (by
          cases e₀.val.2 <;> [exact M.qualityDist_nonneg 0 _ s; exact (ih _ _).1])), ?_⟩
      have h1 : ((R - RS) / R) * revCutDiscreteCoeff G rate M S h0 s m ≤ (R - RS) / R :=
        mul_le_of_le_one_right hsub (ih S h0).2
      have h2 : (∑ e₀ ∈ cutOutEdges G S, (auxEdgeRate G rate e₀ / R) * (match e₀.val.2 with
          | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
          | some v => revCutDiscreteCoeff G rate M (insert v S)
              (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) s m)) ≤ RS / R := by
        calc _ ≤ ∑ e₀ ∈ cutOutEdges G S, (auxEdgeRate G rate e₀ / R) * 1 :=
              Finset.sum_le_sum fun e₀ _ ↦ mul_le_mul_of_nonneg_left (by
                cases e₀.val.2 <;> [exact M.qualityDist_le_one 0 _ s; exact (ih _ _).2])
                (div_nonneg (auxEdgeRate_pos G hrate e₀).le hR_pos.le)
          _ = RS / R := by simp_rw [mul_one, ← Finset.sum_div, ← cutTotalRate_def]; rfl
      calc _ ≤ (R - RS) / R + RS / R := add_le_add h1 h2
        _ = 1 := by field_simp [hR_pos.ne']; ring
    · have : IsEmpty V := not_nonempty_iff.mp hV
      have : IsEmpty (AuxEdge G) := ⟨fun e ↦ IsEmpty.false (auxEdgeSrcVertex e)⟩
      have : IsEmpty (FwdEdge G) := ⟨fun e ↦ IsEmpty.false (fwdToAux G e)⟩
      have hR0 : fwdTotalRate G rate = 0 := by rw [fwdTotalRate_def]; simp
      rw [revCutDiscreteCoeff_succ, Finset.eq_empty_of_isEmpty (cutOutEdges G S), hR0]; simp

theorem revCutDiscreteCoeff_abs_le_one {rate : ℝ} (hrate : 0 < rate) (M : QualityChain k)
    (S : Finset V) (h0 : V → ℕ) (s : Fin k) (m : ℕ) :
    |revCutDiscreteCoeff G rate M S h0 s m| ≤ 1 := by
  have h := revCutDiscreteCoeff_nonneg_and_le_one G hrate M S h0 s m
  rw [abs_of_nonneg h.1]; exact h.2

/-- Convergent Poisson power series with coefficients `revCutDiscreteCoeff`. -/
noncomputable def revCutSeries (rate : ℝ) (M : QualityChain k) (S : Finset V) (h0 : V → ℕ)
    (s : Fin k) (t : ℝ) : ℝ :=
  ∑' m : ℕ, Real.exp (-(fwdTotalRate G rate * t)) *
    ((fwdTotalRate G rate * t) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s m

private lemma revCutSeries_zero (rate : ℝ) (M : QualityChain k) (S : Finset V) (h0 : V → ℕ)
    (s : Fin k) : revCutSeries G rate M S h0 s 0 = 0 := by
  have hz : ∀ m : ℕ, Real.exp (-(fwdTotalRate G rate * 0)) *
      ((fwdTotalRate G rate * 0) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s m = 0 :=
    fun m ↦ by cases m <;> simp
  dsimp only [revCutSeries]; simp_rw [hz]; simp

private lemma hasDerivAt_revCutExpSeries [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (S : Finset V) (h0 : V → ℕ) (s : Fin k) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ∑' m : ℕ, ((fwdTotalRate G rate * y) ^ m / (m ! : ℝ)) *
        revCutDiscreteCoeff G rate M S h0 s m)
      (∑' m : ℕ, fwdTotalRate G rate * ((fwdTotalRate G rate * t) ^ m / (m ! : ℝ)) *
        revCutDiscreteCoeff G rate M S h0 s (m + 1)) t := by
  let R := fwdTotalRate G rate; have hR_pos : 0 < R := fwdTotalRate_pos G hrate
  let T : ℝ := |t| + 1; have hT_pos : 0 < T := by positivity
  let dom : Set ℝ := Set.Ioo (-T) T
  have ht_mem : t ∈ dom := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h0_mem : (0 : ℝ) ∈ dom := ⟨by linarith, by linarith⟩
  let g : ℕ → ℝ → ℝ := fun m y ↦ ((R * y) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s m
  let g' : ℕ → ℝ → ℝ := fun m y ↦ match m with
    | 0 => 0
    | n + 1 => R * ((R * y) ^ n / (n ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s (n + 1)
  let u : ℕ → ℝ := fun m ↦ match m with | 0 => 0 | n + 1 => R * ((R * T) ^ n / (n ! : ℝ))
  have hu : Summable u := (summable_nat_add_iff 1).mp (by
    simpa [u] using (Real.summable_pow_div_factorial (R * T)).mul_left R)
  have hg : ∀ m y, y ∈ dom → HasDerivAt (g m) (g' m y) y := fun m y _ ↦ by
    cases m with
    | zero => simpa [g, g'] using hasDerivAt_const y _
    | succ n =>
      have hp := ((hasDerivAt_id y).const_mul R).pow (n + 1)
      refine ((hp.div_const (((n + 1) ! : ℝ))).mul_const _).congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfac : (((n + 1) ! : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n ! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      dsimp only [g']; rw [hfac]; simp only [id_eq, Nat.add_sub_cancel, mul_one, Nat.cast_add,
        Nat.cast_one]; field_simp [hn1]
  have hg' : ∀ m y, y ∈ dom → ‖g' m y‖ ≤ u m := fun m y hy ↦ by
    cases m with
    | zero => simp [g', u]
    | succ n =>
      simp only [g', u, Real.norm_eq_abs]
      have hy_abs : |y| ≤ T := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hpow : |R * y| ^ n ≤ (R * T) ^ n := by
        rw [abs_mul, abs_of_pos hR_pos]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy_abs hR_pos.le) n
      rw [abs_mul, abs_mul, abs_of_pos hR_pos, abs_div, abs_pow,
        abs_of_nonneg (a := (n ! : ℝ)) (Nat.cast_nonneg _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow
        (Nat.cast_nonneg _)) hR_pos.le) (revCutDiscreteCoeff_abs_le_one G hrate M S h0 s _)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hg0 : Summable fun m ↦ g m 0 :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by cases m <;> simp_all [g]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' h0_mem hg0
    ht_mem
  have hsumm : Summable fun n : ℕ ↦
      R * ((R * t) ^ n / (n ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s (n + 1) :=
    Summable.of_norm_bounded (g := fun n ↦ R * ((R * T) ^ n / (n ! : ℝ)))
      ((Real.summable_pow_div_factorial (R * T)).mul_left R) fun n ↦ by
        simpa [g', u, Real.norm_eq_abs] using hg' (n + 1) t ht_mem
  have htsum_eq : (∑' m : ℕ, g' m t) = ∑' n : ℕ,
      R * ((R * t) ^ n / (n ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s (n + 1) := by
    rw [((summable_nat_add_iff 1).mp (by simpa [g'] using hsumm)).tsum_eq_zero_add]; simp [g']
  simpa only [g, htsum_eq] using hd

private lemma hasDerivAt_revCutSeries [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (S : Finset V) (h0 : V → ℕ) (s : Fin k) (t : ℝ) :
    HasDerivAt (revCutSeries G rate M S h0 s)
      (-cutTotalRate G rate S * revCutSeries G rate M S h0 s t +
        ∑ e₀ ∈ cutOutEdges G S, auxEdgeRate G rate e₀ * (match e₀.val.2 with
          | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
          | some v => revCutSeries G rate M (insert v S)
              (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) s t)) t := by
  let R := fwdTotalRate G rate; have hR_pos : 0 < R := fwdTotalRate_pos G hrate
  let g : Finset V → (V → ℕ) → ℝ → ℝ := fun A hA y ↦
    ∑' m : ℕ, ((R * y) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M A hA s m
  have hsumm_g : ∀ A hA y, Summable fun m : ℕ ↦
      ((R * y) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M A hA s m := fun A hA y ↦
    Summable.of_norm_bounded (g := fun m ↦ (R * |y|) ^ m / (m ! : ℝ))
      (Real.summable_pow_div_factorial (R * |y|)) fun m ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_pos hR_pos,
          abs_of_nonneg (a := (m ! : ℝ)) (Nat.cast_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (revCutDiscreteCoeff_abs_le_one G hrate M A hA s m)
          (by positivity)).trans_eq (mul_one _)
  have hcongr : ∀ A hA, revCutSeries G rate M A hA s = fun y ↦ Real.exp (-(R * y)) * g A hA y :=
    fun A hA ↦ funext fun y ↦ by
      dsimp only [revCutSeries, g]; rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring
  rw [hcongr S h0]
  have hexp_d : HasDerivAt (fun y ↦ Real.exp (-(R * y))) (-R * Real.exp (-(R * t))) t := by
    simpa [mul_comm, neg_mul] using ((hasDerivAt_id t).const_mul (-R)).exp
  refine (hexp_d.mul (hasDerivAt_revCutExpSeries G hrate M S h0 s t)).congr_deriv ?_
  have hexp_tsum : (∑' m : ℕ, (R * t) ^ m / (m ! : ℝ)) = Real.exp (R * t) := by
    simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (R * t)).tsum_eq
  have hexp_cancel : Real.exp (-(R * t)) * Real.exp (R * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  let term : AuxEdge G → ℕ → ℝ := fun e₀ m ↦ match e₀.val.2 with
    | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
    | some v => revCutDiscreteCoeff G rate M (insert v S)
        (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) s m
  have hterm_eq : ∀ m : ℕ,
      R * ((R * t) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s (m + 1) =
        (R - cutTotalRate G rate S) *
          (((R * t) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s m) +
          ∑ e₀ ∈ cutOutEdges G S, auxEdgeRate G rate e₀ *
            (((R * t) ^ m / (m ! : ℝ)) * term e₀ m) := fun m ↦ by
    have hmulR : R * revCutDiscreteCoeff G rate M S h0 s (m + 1) =
        (R - cutTotalRate G rate S) * revCutDiscreteCoeff G rate M S h0 s m +
          ∑ e₀ ∈ cutOutEdges G S, auxEdgeRate G rate e₀ * term e₀ m := by
      rw [revCutDiscreteCoeff_succ G rate M S h0 s m, mul_add, Finset.mul_sum]; congr 1
      · change R * (((R - cutTotalRate G rate S) / R) * _) = _; field_simp [hR_pos.ne']
      · refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
        change R * ((auxEdgeRate G rate e₀ / R) * _) = _; field_simp [hR_pos.ne']; rfl
    calc _ = ((R * t) ^ m / (m ! : ℝ)) * (R * revCutDiscreteCoeff G rate M S h0 s (m + 1)) := by
            ring
      _ = _ := by
        rw [hmulR, mul_add, Finset.mul_sum]; congr 1
        · ring
        · refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1 : Summable fun m : ℕ ↦ (R - cutTotalRate G rate S) *
      (((R * t) ^ m / (m ! : ℝ)) * revCutDiscreteCoeff G rate M S h0 s m) :=
    (hsumm_g S h0 t).mul_left _
  have hs2_e : ∀ e₀ ∈ cutOutEdges G S, Summable fun m : ℕ ↦ auxEdgeRate G rate e₀ *
      (((R * t) ^ m / (m ! : ℝ)) * term e₀ m) := fun e₀ _ ↦ by
    cases hval : e₀.val.2 with
    | none => simp only [term, hval]; exact ((Real.summable_pow_div_factorial (R * t)).mul_right
        _).mul_left _
    | some v => simp only [term, hval]; exact (hsumm_g (insert v S) _ t).mul_left _
  have hsum_succ : (∑' m : ℕ, R * ((R * t) ^ m / (m ! : ℝ)) *
      revCutDiscreteCoeff G rate M S h0 s (m + 1)) =
      (R - cutTotalRate G rate S) * g S h0 t + ∑ e₀ ∈ cutOutEdges G S, auxEdgeRate G rate e₀ *
        (match e₀.val.2 with
         | none => Real.exp (R * t) * M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
         | some v => g (insert v S) (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) t) := by
    simp_rw [hterm_eq]
    rw [hs1.tsum_add (summable_sum hs2_e), tsum_mul_left, Summable.tsum_finsetSum hs2_e]
    congr 1; refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    cases hval : e₀.val.2 with
    | none => simp only [term, hval, tsum_mul_left, tsum_mul_right, hexp_tsum]
    | some v => simp only [term, hval, tsum_mul_left]; rfl
  rw [hsum_succ, mul_add, Finset.mul_sum]; simp_rw [hcongr]
  have hsum_canc : (∑ e₀ ∈ cutOutEdges G S, Real.exp (-(R * t)) * (auxEdgeRate G rate e₀ *
      match e₀.val.2 with
      | none => Real.exp (R * t) * M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
      | some v => g (insert v S) (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) t)) =
      ∑ e₀ ∈ cutOutEdges G S, auxEdgeRate G rate e₀ * match e₀.val.2 with
        | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
        | some v => Real.exp (-(R * t)) *
            g (insert v S) (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) t := by
    refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
    cases e₀.val.2 with
    | none =>
      dsimp only
      calc Real.exp (-(R * t)) * (auxEdgeRate G rate e₀ *
              (Real.exp (R * t) * M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s))
          = (Real.exp (-(R * t)) * Real.exp (R * t)) *
              (auxEdgeRate G rate e₀ * M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s) := by ring
        _ = _ := by rw [hexp_cancel, one_mul]
    | some v => dsimp only; ring
  rw [hsum_canc]; ring

private lemma revCutSeries_volterra [Nonempty V] {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (S : Finset V) (h0 : V → ℕ) (s : Fin k) (t : ℝ) :
    revCutSeries G rate M S h0 s t =
      ∑ e₀ ∈ cutOutEdges G S, auxEdgeRate G rate e₀ * ∫ x in (0 : ℝ)..t,
        Real.exp (-(cutTotalRate G rate S * x)) * (match e₀.val.2 with
          | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
          | some v => revCutSeries G rate M (insert v S)
              (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) s (t - x)) := by
  let RS := cutTotalRate G rate S
  let rhsTerm : AuxEdge G → ℝ → ℝ := fun e₀ y ↦ match e₀.val.2 with
    | none => M.qualityDist 0 (h0 (auxEdgeSrcVertex e₀) + 1) s
    | some v => revCutSeries G rate M (insert v S)
        (Function.update h0 v (h0 (auxEdgeSrcVertex e₀) + 1)) s y
  let phi : ℝ → ℝ := fun y ↦ Real.exp (RS * y) * revCutSeries G rate M S h0 s y
  let f_e : AuxEdge G → ℝ → ℝ :=
    fun e₀ y ↦ Real.exp (RS * y) * (auxEdgeRate G rate e₀ * rhsTerm e₀ y)
  have hderiv : ∀ y : ℝ, HasDerivAt phi (∑ e₀ ∈ cutOutEdges G S, f_e e₀ y) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ Real.exp (RS * z)) (RS * Real.exp (RS * y)) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul RS).exp
    refine (h1.mul (hasDerivAt_revCutSeries G hrate M S h0 s y)).congr_deriv ?_
    simp only [f_e, rhsTerm, ← Finset.mul_sum]; ring
  have hcont_ser : ∀ A hA, Continuous (revCutSeries G rate M A hA s) := fun A hA ↦
    continuous_iff_continuousAt.mpr fun y ↦
      (hasDerivAt_revCutSeries G hrate M A hA s y).continuousAt
  have hcont_fe : ∀ e₀ ∈ cutOutEdges G S, Continuous (f_e e₀) := fun e₀ _ ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_const.mul
      (by cases hval : e₀.val.2 with
          | none => simp only [rhsTerm, hval]; exact continuous_const
          | some v => simp only [rhsTerm, hval]; exact hcont_ser (insert v S) _))
  have hsum_prop : ∀ B : Finset (AuxEdge G), (∀ e₀ ∈ B, Continuous (f_e e₀)) →
      Continuous (fun y ↦ ∑ e₀ ∈ B, f_e e₀ y) ∧
        (∫ y in (0 : ℝ)..t, ∑ e₀ ∈ B, f_e e₀ y) = ∑ e₀ ∈ B, ∫ y in (0 : ℝ)..t, f_e e₀ y := by
    intro B hB
    induction B using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a B ha ih =>
      have ha_c := hB a (Finset.mem_insert_self a B)
      have ih' := ih fun e₀ he₀ ↦ hB e₀ (Finset.mem_insert_of_mem he₀)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_c.add ih'.1, by rw [intervalIntegral.integral_add (ha_c.intervalIntegrable 0 t)
        (ih'.1.intervalIntegrable 0 t), ih'.2]⟩
  have hB_res := hsum_prop (cutOutEdges G S) hcont_fe
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
    (hB_res.1.intervalIntegrable 0 t)
  rw [show phi 0 = 0 from by simp [phi, revCutSeries_zero], sub_zero] at hftc
  have hmul : revCutSeries G rate M S h0 s t =
      Real.exp (-(RS * t)) * ∑ e₀ ∈ cutOutEdges G S, ∫ y in (0 : ℝ)..t, f_e e₀ y := by
    calc revCutSeries G rate M S h0 s t
        = Real.exp (-(RS * t)) * phi t := by
            dsimp only [phi]; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
              one_mul]
      _ = Real.exp (-(RS * t)) * ∫ y in (0 : ℝ)..t, ∑ e₀ ∈ cutOutEdges G S, f_e e₀ y := by
            rw [hftc]
      _ = _ := by rw [hB_res.2]
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  rw [show (fun y ↦ f_e e₀ y) = fun y ↦ auxEdgeRate G rate e₀ * (Real.exp (RS * y) * rhsTerm e₀ y)
      from funext fun _ ↦ by dsimp only [f_e]; ring,
    intervalIntegral.integral_const_mul, mul_left_comm (Real.exp (-(RS * t))),
    ← intervalIntegral.integral_const_mul]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun y : ℝ ↦ Real.exp (-(RS * t)) * (Real.exp (RS * y) * rhsTerm e₀ y)) t (a := 0) (b := t)
  simp only [sub_self, sub_zero] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [rhsTerm]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Reversed Uniformized Poisson Expansion**:
for every nonempty `S : Finset V`, base hop counts `h0 : V → ℕ`, `rate > 0`, and `t ≥ 0`,
`auxCutQualityProb` equals the convergent Poisson series with coefficients `revCutDiscreteCoeff`.
-/
theorem auxCutQualityProb_eq_tsum_poisson {rate : ℝ} (hrate : 0 < rate)
    (S : Finset V) (hS : S.Nonempty) (h0 : V → ℕ) (M : QualityChain k)
    {t : ℝ} (ht : 0 ≤ t) (s : Fin k) :
    auxCutQualityProb G rate S hS h0 M t s =
      ∑' m : ℕ, Real.exp (-(fwdTotalRate G rate * t)) *
        ((fwdTotalRate G rate * t) ^ m / (m ! : ℝ)) *
        revCutDiscreteCoeff G rate M S h0 s m := by
  have : Nonempty V := hS.nonempty
  have hstrong : ∀ d : ℕ, ∀ A : Finset V, (hA : A.Nonempty) →
      Fintype.card V - A.card ≤ d → ∀ hA0 : V → ℕ, ∀ y : ℝ, 0 ≤ y →
      auxCutQualityProb G rate A hA hA0 M y s = revCutSeries G rate M A hA0 s y := by
    intro d
    induction d with
    | zero =>
      intro A hA hd hA0 y hy
      have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by have := A.card_le_univ; omega)
      rw [auxCutQualityProb_volterra G hrate A hA hA0 M hy s,
        revCutSeries_volterra G hrate M A hA0 s y]
      refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
      cases hval2 : e₀.val.2 with
      | none => rfl
      | some v =>
        exact absurd rfl (((mem_cutOutEdges_iff G A e₀).mp he₀).2 v
          (hA_univ ▸ Finset.mem_univ v) ∘ (·.trans hval2))
    | succ d ih =>
      intro A hA hd hA0 y hy
      rw [auxCutQualityProb_volterra G hrate A hA hA0 M hy s,
        revCutSeries_volterra G hrate M A hA0 s y]
      refine Finset.sum_congr rfl fun e₀ he₀ ↦ ?_
      cases hval2 : e₀.val.2 with
      | none => rfl
      | some v =>
        have hv : v ∉ A := fun hvA ↦ ((mem_cutOutEdges_iff G A e₀).mp he₀).2 v hvA hval2
        have hdiff : Fintype.card V - (insert v A).card ≤ d := by
          have := (insert v A).card_le_univ; rw [Finset.card_insert_of_notMem hv]; omega
        congr 1
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hy] at hx; dsimp only
        rw [ih (insert v A) (Finset.insert_nonempty v A) hdiff _ (y - x) (sub_nonneg.mpr hx.2)]
  exact hstrong (Fintype.card V - S.card) S hS le_rfl h0 t ht

/-- **Singleton Specialization for `gossipQualityProb`**:
for any finite graph `G`, `rate > 0`, quality chain `M`, vertex `i`, `t ≥ 0`, and state `s : Fin k`,
`gossipQualityProb G rate M i t (some s)` equals the convergent Poisson series with coefficients
`revCutDiscreteCoeff G rate M {i} (fun _ ↦ 0) s m`. -/
theorem gossipQualityProb_eq_tsum_revCut {rate : ℝ} (hrate : 0 < rate)
    (M : QualityChain k) (i : V) {t : ℝ} (ht : 0 ≤ t) (s : Fin k) :
    gossipQualityProb G rate M i t (some s) =
      ∑' m : ℕ, Real.exp (-(fwdTotalRate G rate * t)) *
        ((fwdTotalRate G rate * t) ^ m / (m ! : ℝ)) *
        revCutDiscreteCoeff G rate M {i} (fun _ ↦ 0) s m := by
  rw [gossipQualityProb_some]
  have hae : (fun ω : AuxEdge G → ℝ ↦
      if auxPassageTime G i ω ≤ t then M.qualityDist 0 (auxHopCount G i ω) s else 0)
      =ᵐ[auxWeightMeasure G rate] fun ω ↦
        if cutMinPassageTime G {i} (Finset.singleton_nonempty i) ω ≤ t then
          M.qualityDist 0 (cutMinHopCount G {i} (Finset.singleton_nonempty i) (fun _ ↦ 0) ω) s
        else 0 := by
    filter_upwards [ae_cutMinHopCount_singleton_eq_auxHopCount G hrate i] with ω hhop
    rw [cutMinPassageTime_singleton_eq_auxPassageTime, hhop]
  rw [integral_congr_ae hae]
  exact auxCutQualityProb_eq_tsum_poisson G hrate {i} (Finset.singleton_nonempty i)
    (fun _ ↦ 0) M ht s

end ReversedSeries

end Papers.arxiv_2501_13086
