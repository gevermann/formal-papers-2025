module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francois Dufour, Tomas Prieto-Rumeau,
   "Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures
   of Deterministic Policies", arXiv:2512.17511v2, https://arxiv.org/abs/2512.17511. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_17511.ChatteringBellman

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.Tactic.Module

/-!
# Sufficiency of Chattering Stationary Policies of Order `d + 1`

This module proves Theorem 5.6 of Dufour–Prieto-Rumeau (`arXiv:2510.04808`), cited in Section 4 of
`arXiv:2512.17511`: for any uniformly `Δ`-absorbing Markov decision process `M` with standard Borel
action space `A` and `d`-dimensional bounded measurable reward `r`, every policy `π ∈ Π` admits a
chattering stationary policy `Φ ∈ ℂ_{d+1}` of order `d + 1` achieving the exact same performance
vector `ℛ(Φ) = ℛ(π)`.

Combining the Bellman system and Carathéodory probability-barycenter representation from
`ChatteringBellman.lean` with Sainte-Beuve–Aumann measurable selection without completeness
(`MeasureTheory.exists_measurable_ae_mem_of_measurableSet_graph` from
`PaperLib.MeasureTheory.Constructions.FilippovSelection`), we inductively construct chattering
stationary policies along the pre-absorption state marginals, glue them on the increasing union of
their Bellman-exact sets, telescope the Bellman equation over finite horizons `N`, and conclude via
uniform tail decay as `N → ∞`.

## Main declarations

- `Papers.arxiv_2512_17511.exists_chatteringPolicy_performanceVec_eq`: Theorem 5.6 of
  `arXiv:2510.04808` (`∀ π : Policy M, ∃ Φ : ChatteringPolicy M (d + 1), ℛ(Φ) = ℛ(π)`).

## Source correspondence

- Section 4: Theorem 5.6 of
  `arXiv:2510.04808`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_17511

section ChatteringSufficiencyProof

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace A] [MeasurableSpace A]
  [BorelSpace A] [CompactSpace A] {d : ℕ}

/-- **Theorem 5.6 of Dufour–Prieto-Rumeau (`arXiv:2510.04808`)**: for any uniformly `Δ`-absorbing
control model `M` with standard Borel action space `A`, every policy `π ∈ Π` admits a chattering
stationary policy `Φ ∈ ℂ_{d+1}` of order `d + 1` with the same `d`-dimensional performance vector
`ℛ(Φ) = ℛ(π)`. -/
theorem exists_chatteringPolicy_performanceVec_eq [StandardBorelSpace A]
    {M : AbsorbingMDP X A d} (hM : IsUniformlyAbsorbing M) (π : Policy M) :
    ∃ Φ : ChatteringPolicy M (d + 1),
      performanceVec hM.1 Φ.toPolicy = performanceVec hM.1 π := by
  classical
  have : Nonempty A := M.nonempty_action
  obtain ⟨_, ⟨φ, rfl⟩, hφ_occ⟩ := (occupancySet_eq_stationary hM.1).symm.subset ⟨π, rfl⟩
  let _ : IsFiniteMeasure (occupancyMeasure M π) := isFiniteMeasure_occupancyMeasure hM.1 π
  let _ : IsFiniteMeasure (occupancyMeasure M φ.toPolicy) :=
    isFiniteMeasure_occupancyMeasure hM.1 φ.toPolicy
  have hφ_perf : performanceVec hM.1 φ.toPolicy = performanceVec hM.1 π := by
    have h_signed : ∀ (h1 : IsFiniteMeasure (occupancyMeasure M φ.toPolicy))
        (h2 : IsFiniteMeasure (occupancyMeasure M π)),
        @Measure.toSignedMeasure _ _ (occupancyMeasure M φ.toPolicy) h1 =
          @Measure.toSignedMeasure _ _ (occupancyMeasure M π) h2 := by
      intro h1 h2
      ext s hs
      rw [Measure.toSignedMeasure_apply, Measure.toSignedMeasure_apply, hφ_occ]
    rw [performanceVec_eq_rewardLinearMap hM.1 φ.toPolicy,
      performanceVec_eq_rewardLinearMap hM.1 π]
    dsimp only
    rw [h_signed _ _]
  obtain ⟨B_rew, h_φ, G, K_good, V_φ, F, hB_pos, hrew_abs, hh_φ_def, hh_φ_meas, hG_meas,
    hG_lt_top, hK_good_meas, hK_good_mem, hV_φ_meas, hV_φ_notMem, hV_φ_abs,
    h_lintegral_G_bound, hinit_V_eq_perf, hF_meas, hF_eq_bellman, hbellman_φ⟩ :=
    exists_stationary_bellman hM.1 φ
  let Q_abs : Kernel (X × A) X := M.transition.restrict M.measurableSet_absorbingSet.compl
  -- Step 4: Measurable selection of chattering policies via Sainte-Beuve–Aumann.
  obtain ⟨s_emb, hs_emb, ⟨e_act⟩⟩ := MeasureTheory.exists_subset_real_measurableEquiv (α := A)
  let _ : IsSuslinSpace s_emb := hs_emb.isSuslinSpace
  obtain ⟨θ, hθ_meas, hθ_adm⟩ := M.exists_measurable_selector
  let θ_det : DeterministicPolicy M := ⟨θ, hθ_meas, hθ_adm⟩
  let Y_sel := (Fin (d + 1) → s_emb) × (Fin (d + 1) → ℝ)
  have : Nonempty s_emb := ⟨e_act (Classical.arbitrary A)⟩
  let Ψ_corr : X → Set Y_sel := fun x ↦
    {y : Y_sel |
      IsSimplexWeight y.2 ∧
      (∀ i : Fin (d + 1), (x, e_act.symm (y.1 i)) ∈ M.admissible) ∧
      (x ∈ G →
        (∀ i : Fin (d + 1), (x, e_act.symm (y.1 i)) ∈ K_good) ∧
        ∑ i : Fin (d + 1), y.2 i • F (x, e_act.symm (y.1 i)) = V_φ x)}
  have hΨ_ne : ∀ x : X, (Ψ_corr x).Nonempty := by
    intro x
    by_cases hxG : x ∈ G
    · obtain ⟨hK1, hF_int, hF_bar⟩ := hbellman_φ hxG
      obtain ⟨a_vec, w, hw_sim, ha_K, hw_eq⟩ :=
        exists_chattering_tuple_of_probability_integral (φ.kernel x) hK1
          (hK_good_meas.preimage measurable_prodMk_left) hF_int
      refine ⟨(fun i ↦ e_act (a_vec i), w), hw_sim, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
      · intro i
        simpa using (hK_good_mem (ha_K i)).1
      · intro i
        simpa using ha_K i
      · simpa [hF_bar] using hw_eq
    · let w₀ : Fin (d + 1) → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
      have hw₀ : IsSimplexWeight w₀ := by
        refine ⟨fun i ↦ by dsimp [w₀]; split_ifs <;> norm_num, ?_⟩
        rw [Finset.sum_eq_single ⟨0, Nat.succ_pos d⟩
          (fun j _ hj ↦ by
            dsimp [w₀]
            split_ifs with h0
            · exact absurd (Fin.ext h0) hj
            · rfl)
          (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
        simp [w₀]
      refine ⟨(fun _ ↦ e_act (θ x), w₀), hw₀, fun _ ↦ ?_, fun hx ↦ absurd hx hxG⟩
      simpa using hθ_adm x
  have hΨ_graph : MeasurableSet (SetValuedMap.graph Ψ_corr) := by
    have hact_meas : ∀ i : Fin (d + 1), Measurable (fun p : X × Y_sel ↦
        (p.1, e_act.symm (p.2.1 i))) := fun i ↦
      measurable_fst.prodMk (e_act.symm.measurable.comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
    have hw_i_meas : ∀ i : Fin (d + 1), Measurable (fun p : X × Y_sel ↦ p.2.2 i) := fun i ↦
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
    have hsim_meas : MeasurableSet {p : X × Y_sel | IsSimplexWeight p.2.2} := by
      have heq : {p : X × Y_sel | IsSimplexWeight p.2.2} =
          (⋂ i : Fin (d + 1), {p : X × Y_sel | 0 ≤ p.2.2 i}) ∩
            {p : X × Y_sel | ∑ i : Fin (d + 1), p.2.2 i = 1} := by
        ext p
        simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
        rfl
      rw [heq]
      refine (MeasurableSet.iInter fun i ↦ measurableSet_Ici.preimage (hw_i_meas i)).inter ?_
      exact (measurableSet_singleton 1).preimage
        (Finset.measurable_sum Finset.univ fun i _ ↦ hw_i_meas i)
    have hadm_all : MeasurableSet
        {p : X × Y_sel | ∀ i : Fin (d + 1), (p.1, e_act.symm (p.2.1 i)) ∈ M.admissible} := by
      rw [show {p : X × Y_sel | ∀ i : Fin (d + 1), (p.1, e_act.symm (p.2.1 i)) ∈ M.admissible} =
          ⋂ i : Fin (d + 1), (fun p : X × Y_sel ↦ (p.1, e_act.symm (p.2.1 i))) ⁻¹' M.admissible
        by ext p; simp]
      exact MeasurableSet.iInter fun i ↦ M.measurableSet_admissible.preimage (hact_meas i)
    have hK_all : MeasurableSet
        {p : X × Y_sel | ∀ i : Fin (d + 1), (p.1, e_act.symm (p.2.1 i)) ∈ K_good} := by
      rw [show {p : X × Y_sel | ∀ i : Fin (d + 1), (p.1, e_act.symm (p.2.1 i)) ∈ K_good} =
          ⋂ i : Fin (d + 1), (fun p : X × Y_sel ↦ (p.1, e_act.symm (p.2.1 i))) ⁻¹' K_good
        by ext p; simp]
      exact MeasurableSet.iInter fun i ↦ hK_good_meas.preimage (hact_meas i)
    have hsum_eq_V : MeasurableSet
        {p : X × Y_sel | ∑ i : Fin (d + 1), p.2.2 i • F (p.1, e_act.symm (p.2.1 i)) = V_φ p.1} := by
      have heq_pi : {p : X × Y_sel |
            ∑ i : Fin (d + 1), p.2.2 i • F (p.1, e_act.symm (p.2.1 i)) = V_φ p.1} =
          ⋂ k : Fin d, {p : X × Y_sel |
            ∑ i : Fin (d + 1), p.2.2 i * F (p.1, e_act.symm (p.2.1 i)) k = V_φ p.1 k} := by
        ext p
        simp [funext_iff]
      rw [heq_pi]
      refine MeasurableSet.iInter fun k ↦ ?_
      refine measurableSet_eq_fun ?_ ((hV_φ_meas k).comp measurable_fst)
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        (hw_i_meas i).mul (((measurable_pi_apply k).comp hF_meas).comp (hact_meas i))
    have hgraph_eq : SetValuedMap.graph Ψ_corr =
        {p : X × Y_sel | IsSimplexWeight p.2.2} ∩
        {p : X × Y_sel | ∀ i : Fin (d + 1), (p.1, e_act.symm (p.2.1 i)) ∈ M.admissible} ∩
        ((Gᶜ ×ˢ Set.univ) ∪
          ({p : X × Y_sel | ∀ i : Fin (d + 1), (p.1, e_act.symm (p.2.1 i)) ∈ K_good} ∩
           {p : X × Y_sel |
             ∑ i : Fin (d + 1), p.2.2 i • F (p.1, e_act.symm (p.2.1 i)) = V_φ p.1})) := by
      ext ⟨x, y⟩
      simp only [SetValuedMap.mem_graph_iff, Ψ_corr, mem_ofPred_eq, mem_inter_iff, mem_union,
        mem_prod, mem_compl_iff, mem_univ, and_true, imp_iff_not_or]
      tauto
    rw [hgraph_eq]
    exact (hsim_meas.inter hadm_all).inter
      ((hG_meas.compl.prod MeasurableSet.univ).union (hK_all.inter hsum_eq_V))
  let E_good : ChatteringPolicy M (d + 1) → Set X := fun Φ ↦
    {x : X | x ∈ G →
      (∀ i : Fin (d + 1), (x, (Φ.selectors i).selector x) ∈ K_good) ∧
      ∑ i : Fin (d + 1), Φ.weights x i • F (x, (Φ.selectors i).selector x) = V_φ x}
  have hE_good_meas : ∀ Φ : ChatteringPolicy M (d + 1), MeasurableSet (E_good Φ) := fun Φ ↦ by
    have hK_Φ : MeasurableSet
        {x : X | ∀ i : Fin (d + 1), (x, (Φ.selectors i).selector x) ∈ K_good} := by
      rw [show {x : X | ∀ i : Fin (d + 1), (x, (Φ.selectors i).selector x) ∈ K_good} =
          ⋂ i : Fin (d + 1), (fun x : X ↦ (x, (Φ.selectors i).selector x)) ⁻¹' K_good
        by ext x; simp]
      exact MeasurableSet.iInter fun i ↦
        hK_good_meas.preimage (measurable_id.prodMk (Φ.selectors i).measurable)
    have hV_Φ : MeasurableSet
        {x : X | ∑ i : Fin (d + 1), Φ.weights x i • F (x, (Φ.selectors i).selector x) = V_φ x} := by
      rw [show {x : X |
            ∑ i : Fin (d + 1), Φ.weights x i • F (x, (Φ.selectors i).selector x) = V_φ x} =
          ⋂ k : Fin d, {x : X |
            ∑ i : Fin (d + 1), Φ.weights x i * F (x, (Φ.selectors i).selector x) k = V_φ x k}
        by ext x; simp [funext_iff]]
      refine MeasurableSet.iInter fun k ↦ measurableSet_eq_fun ?_ (hV_φ_meas k)
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp Φ.measurable_weights).mul
          (((measurable_pi_apply k).comp hF_meas).comp
            (measurable_id.prodMk (Φ.selectors i).measurable))
    have heq : E_good Φ = Gᶜ ∪
        ({x : X | ∀ i : Fin (d + 1), (x, (Φ.selectors i).selector x) ∈ K_good} ∩
         {x : X | ∑ i : Fin (d + 1), Φ.weights x i • F (x, (Φ.selectors i).selector x) = V_φ x}) :=
      by ext x; simp [E_good, imp_iff_not_or]
    rw [heq]
    exact hG_meas.compl.union (hK_Φ.inter hV_Φ)
  -- Patching two chattering policies along a measurable set `S : Set X`.
  let patchChattering : ∀ {S : Set X}, MeasurableSet S →
      ChatteringPolicy M (d + 1) → ChatteringPolicy M (d + 1) → ChatteringPolicy M (d + 1) :=
    fun {S} hS Φ₁ Φ₂ ↦
      { selectors := fun i ↦
          { selector := fun x ↦
              if x ∈ S then (Φ₁.selectors i).selector x else (Φ₂.selectors i).selector x
            measurable := Measurable.ite hS (Φ₁.selectors i).measurable (Φ₂.selectors i).measurable
            admissible := fun x ↦ by
              split_ifs
              · exact (Φ₁.selectors i).admissible x
              · exact (Φ₂.selectors i).admissible x }
        weights := fun x ↦ if x ∈ S then Φ₁.weights x else Φ₂.weights x
        measurable_weights := Measurable.ite hS Φ₁.measurable_weights Φ₂.measurable_weights
        weights_mem_simplex := fun x ↦ by
          split_ifs
          · exact Φ₁.weights_mem_simplex x
          · exact Φ₂.weights_mem_simplex x }
  -- Selection helper for a single finite state measure `μ : Measure X`.
  have hex_select : ∀ (μ : Measure X) [IsFiniteMeasure μ],
      ∃ Φ : ChatteringPolicy M (d + 1), μ (E_good Φ)ᶜ = 0 := by
    intro μ _
    obtain ⟨sel, hsel_meas, hsel_ae⟩ :=
      MeasureTheory.exists_measurable_ae_mem_of_measurableSet_graph μ hΨ_graph
        (ae_of_all μ hΨ_ne)
    let S_ok : Set X := (fun x : X ↦ (x, sel x)) ⁻¹' SetValuedMap.graph Ψ_corr
    have hS_ok_meas : MeasurableSet S_ok := hΨ_graph.preimage (measurable_id.prodMk hsel_meas)
    have hS_ok_compl0 : μ S_okᶜ = 0 := by
      rwa [Filter.Eventually, MeasureTheory.mem_ae_iff] at hsel_ae
    let w_def : Fin (d + 1) → ℝ := fun i ↦ if i.1 = 0 then 1 else 0
    have hw_def : IsSimplexWeight w_def := by
      refine ⟨fun i ↦ by dsimp [w_def]; split_ifs <;> norm_num, ?_⟩
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos d⟩
        (fun j _ hj ↦ by
          dsimp [w_def]
          split_ifs with h0
          · exact absurd (Fin.ext h0) hj
          · rfl)
        (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
      simp [w_def]
    let Φ : ChatteringPolicy M (d + 1) :=
      { selectors := fun i ↦
          { selector := fun x ↦ if x ∈ S_ok then e_act.symm ((sel x).1 i) else θ x
            measurable := Measurable.ite hS_ok_meas
              (e_act.symm.measurable.comp
                ((measurable_pi_apply i).comp (measurable_fst.comp hsel_meas)))
              hθ_meas
            admissible := fun x ↦ by
              split_ifs with hx
              · exact hx.2.1 i
              · exact hθ_adm x }
        weights := fun x ↦ if x ∈ S_ok then (sel x).2 else w_def
        measurable_weights := Measurable.ite hS_ok_meas (measurable_snd.comp hsel_meas)
          measurable_const
        weights_mem_simplex := fun x ↦ by
          split_ifs with hx
          · exact hx.1
          · exact hw_def }
    refine ⟨Φ, ?_⟩
    refine measure_mono_null (compl_subset_compl.mpr fun x hx_ok hxG ↦ ?_) hS_ok_compl0
    have hmem : sel x ∈ Ψ_corr x := hx_ok
    obtain ⟨hK_i, hsum_i⟩ := hmem.2.2 hxG
    simp only [Φ, hx_ok, ↓reduceIte]
    exact ⟨hK_i, hsum_i⟩
  -- Step 5: Inductive construction of `Φ_seq` and glued policy `Φ_star`.
  let stateLawAt : Policy M → ℕ → Measure X := fun π' t ↦
    ((strategicMeasure M π').restrict {ω | (t : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ (ω t).1)
  have hstateLaw_fin : ∀ (π' : Policy M) (t : ℕ), IsFiniteMeasure (stateLawAt π' t) := fun π' t ↦ by
    dsimp [stateLawAt]
    have : Measurable (fun ω : ℕ → X × A ↦ (ω t).1) :=
      measurable_fst.comp (measurable_pi_apply t)
    exact Measure.isFiniteMeasure_map _ _
  let Φ_seq : ℕ → ChatteringPolicy M (d + 1) :=
    Nat.rec
      (by
        let _ : IsFiniteMeasure (stateLawAt θ_det.toPolicy 0) := hstateLaw_fin θ_det.toPolicy 0
        exact (hex_select (stateLawAt θ_det.toPolicy 0)).choose)
      (fun k Φ_k ↦
        let _ : IsFiniteMeasure (stateLawAt Φ_k.toPolicy (k + 1)) :=
          hstateLaw_fin Φ_k.toPolicy (k + 1)
        patchChattering (hE_good_meas Φ_k) Φ_k
          (hex_select (stateLawAt Φ_k.toPolicy (k + 1))).choose)
  have hE_good_mono : ∀ k : ℕ, E_good (Φ_seq k) ⊆ E_good (Φ_seq (k + 1)) := by
    intro k x hx hxG
    have hx' : x ∈ E_good (Φ_seq k) := hx
    simp only [Φ_seq, patchChattering, hx', ↓reduceIte]
    exact hx hxG
  have hE_good_le : ∀ {j k : ℕ}, j ≤ k → E_good (Φ_seq j) ⊆ E_good (Φ_seq k) := by
    intro j k hjk
    induction hjk with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hE_good_mono _)
  have hΦ_seq_agree_step : ∀ (k : ℕ) {x : X}, x ∈ E_good (Φ_seq k) →
      (∀ i : Fin (d + 1),
        ((Φ_seq (k + 1)).selectors i).selector x = ((Φ_seq k).selectors i).selector x) ∧
      (Φ_seq (k + 1)).weights x = (Φ_seq k).weights x := by
    intro k x hx
    simp [Φ_seq, patchChattering, hx]
  have hΦ_seq_agree : ∀ {j k : ℕ} (hjk : j ≤ k) {x : X}, x ∈ E_good (Φ_seq j) →
      (∀ i : Fin (d + 1),
        ((Φ_seq k).selectors i).selector x = ((Φ_seq j).selectors i).selector x) ∧
      (Φ_seq k).weights x = (Φ_seq j).weights x := by
    intro j k hjk
    induction hjk with
    | refl => intros; exact ⟨fun _ ↦ rfl, rfl⟩
    | @step m hjm ih =>
      intro x hx
      obtain ⟨hs1, hw1⟩ := ih hx
      obtain ⟨hs2, hw2⟩ := hΦ_seq_agree_step m (hE_good_le hjm hx)
      exact ⟨fun i ↦ (hs2 i).trans (hs1 i), hw2.trans hw1⟩
  -- Glue `Φ_seq` on `E_inf = ⋃ k, E_good (Φ_seq k)` via minimal index `Nat.find`!
  let E_inf : Set X := ⋃ k : ℕ, E_good (Φ_seq k)
  have hE_inf_meas : MeasurableSet E_inf := MeasurableSet.iUnion fun k ↦ hE_good_meas (Φ_seq k)
  let minIdx : ∀ x : X, x ∈ E_inf → ℕ := fun x hx ↦ Nat.find (mem_iUnion.mp hx)
  have hminIdx_spec : ∀ (x : X) (hx : x ∈ E_inf), x ∈ E_good (Φ_seq (minIdx x hx)) :=
    fun x hx ↦ Nat.find_spec (mem_iUnion.mp hx)
  have hminIdx_le : ∀ (x : X) (hx : x ∈ E_inf) {k : ℕ}, x ∈ E_good (Φ_seq k) → minIdx x hx ≤ k :=
    fun x hx {_} hk ↦ Nat.find_min' (mem_iUnion.mp hx) hk
  have hminIdx_eq_iff : ∀ (x : X) (hx : x ∈ E_inf) (k : ℕ),
      minIdx x hx = k ↔ x ∈ E_good (Φ_seq k) ∧ ∀ j < k, x ∉ E_good (Φ_seq j) := by
    intro x hx k
    exact Nat.find_eq_iff (mem_iUnion.mp hx)
  let layer : ℕ → Set X := fun k ↦
    E_good (Φ_seq k) ∩ ⋂ (j : ℕ) (_hj : j < k), (E_good (Φ_seq j))ᶜ
  have hlayer_meas : ∀ k : ℕ, MeasurableSet (layer k) := fun k ↦
    (hE_good_meas (Φ_seq k)).inter <|
      MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ (hE_good_meas (Φ_seq j)).compl
  let sel_star : Fin (d + 1) → DeterministicPolicy M := fun i ↦
    { selector := fun x ↦
        if hx : x ∈ E_inf then ((Φ_seq (minIdx x hx)).selectors i).selector x
        else ((Φ_seq 0).selectors i).selector x
      measurable := by
        refine fun B hB ↦ ?_
        have heq : (fun x : X ↦
            if hx : x ∈ E_inf then ((Φ_seq (minIdx x hx)).selectors i).selector x
            else ((Φ_seq 0).selectors i).selector x) ⁻¹' B =
            (⋃ k : ℕ, layer k ∩ ((Φ_seq k).selectors i).selector ⁻¹' B) ∪
              (E_infᶜ ∩ ((Φ_seq 0).selectors i).selector ⁻¹' B) := by
          ext x
          by_cases hx : x ∈ E_inf
          · simp only [mem_preimage, hx, ↓reduceDIte, mem_union, mem_iUnion, mem_inter_iff,
              mem_compl_iff, not_true_eq_false, false_and, or_false]
            constructor
            · intro hBx
              refine ⟨minIdx x hx, ?_, hBx⟩
              have hm := (hminIdx_eq_iff x hx (minIdx x hx)).mp rfl
              simpa [layer] using hm
            · rintro ⟨k, hk_layer, hBx⟩
              have hm : minIdx x hx = k :=
                (hminIdx_eq_iff x hx k).mpr (by simpa [layer] using hk_layer)
              rwa [hm]
          · have hnot_layer : ∀ k : ℕ, x ∉ layer k := fun k hk ↦ hx (mem_iUnion.mpr ⟨k, hk.1⟩)
            simp [hx, hnot_layer]
        rw [heq]
        refine (MeasurableSet.iUnion fun k ↦
          (hlayer_meas k).inter (((Φ_seq k).selectors i).measurable hB)).union ?_
        exact hE_inf_meas.compl.inter (((Φ_seq 0).selectors i).measurable hB)
      admissible := fun x ↦ by
        split_ifs with hx
        · exact ((Φ_seq (minIdx x hx)).selectors i).admissible x
        · exact ((Φ_seq 0).selectors i).admissible x }
  let w_star : X → (Fin (d + 1) → ℝ) := fun x ↦
    if hx : x ∈ E_inf then (Φ_seq (minIdx x hx)).weights x else (Φ_seq 0).weights x
  have hw_star_meas : Measurable w_star := by
    refine fun B hB ↦ ?_
    have heq : w_star ⁻¹' B =
        (⋃ k : ℕ, layer k ∩ (Φ_seq k).weights ⁻¹' B) ∪
          (E_infᶜ ∩ (Φ_seq 0).weights ⁻¹' B) := by
      ext x
      by_cases hx : x ∈ E_inf
      · simp only [w_star, mem_preimage, hx, ↓reduceDIte, mem_union, mem_iUnion, mem_inter_iff,
          mem_compl_iff, not_true_eq_false, false_and, or_false]
        constructor
        · intro hBx
          refine ⟨minIdx x hx, ?_, hBx⟩
          have hm := (hminIdx_eq_iff x hx (minIdx x hx)).mp rfl
          simpa [layer] using hm
        · rintro ⟨k, hk_layer, hBx⟩
          have hm : minIdx x hx = k :=
            (hminIdx_eq_iff x hx k).mpr (by simpa [layer] using hk_layer)
          rwa [hm]
      · have hnot_layer : ∀ k : ℕ, x ∉ layer k := fun k hk ↦ hx (mem_iUnion.mpr ⟨k, hk.1⟩)
        simp [w_star, hx, hnot_layer]
    rw [heq]
    refine (MeasurableSet.iUnion fun k ↦
      (hlayer_meas k).inter ((Φ_seq k).measurable_weights hB)).union ?_
    exact hE_inf_meas.compl.inter ((Φ_seq 0).measurable_weights hB)
  let Φ_star : ChatteringPolicy M (d + 1) :=
    { selectors := sel_star
      weights := w_star
      measurable_weights := hw_star_meas
      weights_mem_simplex := fun x ↦ by
        dsimp only [w_star]
        split_ifs with hx
        · exact (Φ_seq (minIdx x hx)).weights_mem_simplex x
        · exact (Φ_seq 0).weights_mem_simplex x }
  have hΦ_star_agree : ∀ (k : ℕ) {x : X}, x ∈ E_good (Φ_seq k) →
      (∀ i : Fin (d + 1), (Φ_star.selectors i).selector x = ((Φ_seq k).selectors i).selector x) ∧
      Φ_star.weights x = (Φ_seq k).weights x ∧
      Φ_star.kernel x = (Φ_seq k).kernel x ∧
      x ∈ E_good Φ_star := by
    intro k x hx
    have hx_inf : x ∈ E_inf := mem_iUnion.mpr ⟨k, hx⟩
    have hle : minIdx x hx_inf ≤ k := hminIdx_le x hx_inf hx
    obtain ⟨hs_eq, hw_eq⟩ := hΦ_seq_agree hle (hminIdx_spec x hx_inf)
    have hsel_eq : ∀ i : Fin (d + 1),
        (Φ_star.selectors i).selector x = ((Φ_seq k).selectors i).selector x := fun i ↦ by
      dsimp only [Φ_star, sel_star]
      simp only [hx_inf, ↓reduceDIte]
      exact (hs_eq i).symm
    have hw_star_eq : Φ_star.weights x = (Φ_seq k).weights x := by
      dsimp only [Φ_star, w_star]
      simp only [hx_inf, ↓reduceDIte]
      exact hw_eq.symm
    have hker_eq : Φ_star.kernel x = (Φ_seq k).kernel x := by
      ext s hs
      rw [Φ_star.kernel_apply x hs, (Φ_seq k).kernel_apply x hs]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsel_eq i, hw_star_eq]
    refine ⟨hsel_eq, hw_star_eq, hker_eq, fun hxG ↦ ?_⟩
    obtain ⟨hK_k, hsum_k⟩ := hx hxG
    refine ⟨fun i ↦ by rw [hsel_eq i]; exact hK_k i, ?_⟩
    simp_rw [hsel_eq, hw_star_eq]
    exact hsum_k
  -- Relate `stateLawAt ψ.toPolicy` to the `stationary_restrict_map_eq_compProd` sequence `α`.
  have hstateLaw_rec : ∀ ψ : StationaryPolicy M,
      stateLawAt ψ.toPolicy 0 = M.initial.restrict M.absorbingSetᶜ ∧
      (∀ t : ℕ, stateLawAt ψ.toPolicy (t + 1) =
        (absorbedStateKernel M ψ) ∘ₘ (stateLawAt ψ.toPolicy t)) ∧
      ∀ t : ℕ, ((strategicMeasure M ψ.toPolicy).restrict
        {ω | (t : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω t) =
        (stateLawAt ψ.toPolicy t) ⊗ₘ ψ.kernel := by
    intro ψ
    obtain ⟨α, hα0, hα_succ, hα_traj⟩ := stationary_restrict_map_eq_compProd M ψ
    have hα_fin : ∀ t : ℕ, IsFiniteMeasure (α t) := by
      intro t
      induction t with
      | zero => rw [hα0]; infer_instance
      | succ r _ => rw [hα_succ r]; infer_instance
    have hstate_eq_α : ∀ t : ℕ, stateLawAt ψ.toPolicy t = α t := by
      intro t
      let _ : IsFiniteMeasure (α t) := hα_fin t
      have hcomp : (fun ω : ℕ → X × A ↦ (ω t).1) = Prod.fst ∘ (fun ω : ℕ → X × A ↦ ω t) := rfl
      dsimp [stateLawAt]
      rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply t), hα_traj t]
      exact Measure.fst_compProd (α t) ψ.kernel
    refine ⟨by rw [hstate_eq_α 0, hα0], fun t ↦ ?_, fun t ↦ ?_⟩
    · let _ : IsFiniteMeasure (α t) := hα_fin t
      rw [hstate_eq_α (t + 1), hstate_eq_α t, absorbedStateKernel_bind, hα_succ t]
    · rw [hstate_eq_α t, hα_traj t]
  have hstateLaw_chat : ∀ Ψ : ChatteringPolicy M (d + 1),
      stateLawAt Ψ.toPolicy 0 = M.initial.restrict M.absorbingSetᶜ ∧
      (∀ t : ℕ, stateLawAt Ψ.toPolicy (t + 1) =
        (absorbedStateKernel M Ψ.toStationaryPolicy) ∘ₘ (stateLawAt Ψ.toPolicy t)) ∧
      ∀ t : ℕ, ((strategicMeasure M Ψ.toPolicy).restrict
        {ω | (t : ℕ∞) < absorbingTime M ω}).map (fun ω ↦ ω t) =
        (stateLawAt Ψ.toPolicy t) ⊗ₘ Ψ.kernel := fun Ψ ↦ by
    simpa [ChatteringPolicy.toPolicy_def, ChatteringPolicy.toStationaryPolicy_def] using
      hstateLaw_rec Ψ.toStationaryPolicy
  -- Prove by strong induction on `t` that `stateLawAt Φ_star.toPolicy t` agrees with
  -- `stateLawAt (Φ_seq m).toPolicy t` for all `m ≥ t` and is supported on `E_good (Φ_seq t)`.
  have hΦ_star_good_all : ∀ t : ℕ,
      (∀ m : ℕ, t ≤ m → stateLawAt Φ_star.toPolicy t = stateLawAt (Φ_seq m).toPolicy t) ∧
      stateLawAt Φ_star.toPolicy t (E_good (Φ_seq t))ᶜ = 0 := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t iht =>
      cases t with
      | zero =>
        have h0_star := (hstateLaw_chat Φ_star).1
        have h0_θ : stateLawAt θ_det.toPolicy 0 = M.initial.restrict M.absorbingSetᶜ := by
          rw [DeterministicPolicy.toPolicy_def]
          exact (hstateLaw_rec θ_det.toStationaryPolicy).1
        refine ⟨fun m _ ↦ h0_star.trans (hstateLaw_chat (Φ_seq m)).1.symm, ?_⟩
        let _ : IsFiniteMeasure (stateLawAt θ_det.toPolicy 0) := hstateLaw_fin θ_det.toPolicy 0
        have hspec0 := (hex_select (stateLawAt θ_det.toPolicy 0)).choose_spec
        have heq_θ : stateLawAt Φ_star.toPolicy 0 = stateLawAt θ_det.toPolicy 0 :=
          h0_star.trans h0_θ.symm
        rw [heq_θ]
        exact hspec0
      | succ k =>
        obtain ⟨heq_k, hnull_k⟩ := iht k (Nat.lt_succ_self k)
        have hstep_m : ∀ m : ℕ, k ≤ m →
            stateLawAt Φ_star.toPolicy (k + 1) = stateLawAt (Φ_seq m).toPolicy (k + 1) := by
          intro m hkm
          let _ : IsFiniteMeasure (stateLawAt Φ_star.toPolicy k) := hstateLaw_fin Φ_star.toPolicy k
          let _ : IsFiniteMeasure (stateLawAt (Φ_seq m).toPolicy k) :=
            hstateLaw_fin (Φ_seq m).toPolicy k
          have hcomp_eq :
              stateLawAt Φ_star.toPolicy k ⊗ₘ Φ_star.toStationaryPolicy.kernel =
                stateLawAt (Φ_seq m).toPolicy k ⊗ₘ (Φ_seq m).toStationaryPolicy.kernel := by
            ext Γ hΓ
            rw [Measure.compProd_apply hΓ, Measure.compProd_apply hΓ, ← heq_k m hkm]
            refine lintegral_congr_ae ?_
            filter_upwards [mem_ae_iff.mpr hnull_k] with x hx
            have hx_m : x ∈ E_good (Φ_seq m) := hE_good_le hkm hx
            have hker := (hΦ_star_agree m hx_m).2.2.1
            change Φ_star.kernel x (Prod.mk x ⁻¹' Γ) = (Φ_seq m).kernel x (Prod.mk x ⁻¹' Γ)
            rw [hker]
          rw [(hstateLaw_chat Φ_star).2.1 k, (hstateLaw_chat (Φ_seq m)).2.1 k,
            absorbedStateKernel_bind, absorbedStateKernel_bind, hcomp_eq]
        refine ⟨fun m hm ↦ hstep_m m (Nat.le_of_succ_le hm), ?_⟩
        rw [hstep_m k le_rfl]
        let μ_next := stateLawAt (Φ_seq k).toPolicy (k + 1)
        let _ : IsFiniteMeasure μ_next := hstateLaw_fin (Φ_seq k).toPolicy (k + 1)
        let Ψ_cand := (hex_select μ_next).choose
        have hcand_spec : μ_next (E_good Ψ_cand)ᶜ = 0 := (hex_select μ_next).choose_spec
        refine measure_mono_null (compl_subset_compl.mpr fun x hx_cand ↦ ?_) hcand_spec
        by_cases hx_k : x ∈ E_good (Φ_seq k)
        · exact hE_good_mono k hx_k
        · intro hxG
          have hc := hx_cand hxG
          have hsel_c : ∀ i : Fin (d + 1),
              ((Φ_seq (k + 1)).selectors i).selector x = (Ψ_cand.selectors i).selector x :=
            fun i ↦ by simp [Φ_seq, patchChattering, hx_k, Ψ_cand, μ_next]
          have hw_c : (Φ_seq (k + 1)).weights x = Ψ_cand.weights x := by
            simp [Φ_seq, patchChattering, hx_k, Ψ_cand, μ_next]
          refine ⟨fun i ↦ by rw [hsel_c i]; exact hc.1 i, ?_⟩
          simp_rw [hsel_c, hw_c]
          exact hc.2
  have hΦ_star_good : ∀ t : ℕ, stateLawAt Φ_star.toPolicy t (E_good Φ_star)ᶜ = 0 := by
    intro t
    refine measure_mono_null (compl_subset_compl.mpr fun x hx ↦ ?_) (hΦ_star_good_all t).2
    exact (hΦ_star_agree t hx).2.2.2
  -- Step 6: Switched-policy bound on `∫⁻ h_φ ∂(stateLawAt Φ_star.toPolicy t)` and Bellman step.
  have hlint_star_eq : ∀ t : ℕ,
      (∫⁻ x, h_φ x ∂(stateLawAt Φ_star.toPolicy t)) =
        ∑' n : ℕ, strategicMeasure M (switchedPolicy M Φ_star.toPolicy φ t)
          {ω | ((t + n : ℕ) : ℕ∞) < absorbingTime M ω} := by
    intro t
    let _ : IsFiniteMeasure (stateLawAt Φ_star.toPolicy t) := hstateLaw_fin Φ_star.toPolicy t
    simp_rw [hh_φ_def]
    rw [lintegral_tsum fun n ↦
      ((absorbedStateKernelPow M φ n).measurable_coe MeasurableSet.univ).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    have hsw := congrArg (fun ξ : Measure (X × A) ↦ ξ Set.univ)
      (switchedPolicy_restrict_map_eq_compProd M Φ_star.toPolicy φ t n)
    rw [Measure.map_apply (measurable_pi_apply (t + n)) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.compProd_apply MeasurableSet.univ] at hsw
    have hbind_u : (((absorbedStateKernelPow M φ n) ∘ₘ stateLawAt Φ_star.toPolicy t) Set.univ) =
        ∫⁻ x, absorbedStateKernelPow M φ n x Set.univ ∂(stateLawAt Φ_star.toPolicy t) :=
      Measure.bind_apply MeasurableSet.univ (absorbedStateKernelPow M φ n).aemeasurable
    simpa [stateLawAt, hbind_u] using hsw.symm
  have hlint_star_lt : ∀ t : ℕ, (∫⁻ x, h_φ x ∂(stateLawAt Φ_star.toPolicy t)) < ⊤ := by
    intro t
    rw [hlint_star_eq t]
    let f_sw : ℕ → ℝ≥0∞ := fun m ↦
      strategicMeasure M (switchedPolicy M Φ_star.toPolicy φ t)
        {ω | (m : ℕ∞) < absorbingTime M ω}
    have hcomm_n : (∑' n : ℕ, f_sw (t + n)) = ∑' n : ℕ, f_sw (n + t) :=
      tsum_congr fun n ↦ by rw [add_comm t n]
    change (∑' n : ℕ, f_sw (t + n)) < ⊤
    rw [hcomm_n]
    have hsplit_sw : (∑ m ∈ Finset.range t, f_sw m) + ∑' n : ℕ, f_sw (n + t) =
        ∑' m : ℕ, f_sw m :=
      Summable.sum_add_tsum_nat_add' (k := t) (f := f_sw) CompleteLattice.summable
    exact lt_of_le_of_lt (le_add_self.trans_eq hsplit_sw)
      (hM.1 (switchedPolicy M Φ_star.toPolicy φ t))
  -- Helper for integrating against `Φ_star.kernel x` (finite weighted sum of Dirac measures).
  have hl_chat : ∀ (x : X) {u : A → ℝ≥0∞} (hu : Measurable u),
      (∫⁻ a, u a ∂(Φ_star.kernel x)) =
        ∑ i : Fin (d + 1),
          ENNReal.ofReal (Φ_star.weights x i) * u ((Φ_star.selectors i).selector x) := by
    intro x u hu
    rw [Φ_star.kernel_def x, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hu]
  have hi_chat_compProd : ∀ (t : ℕ) (k : Fin d),
      (∫ p, M.reward p k ∂(stateLawAt Φ_star.toPolicy t ⊗ₘ Φ_star.kernel)) =
        ∫ x, (∑ i : Fin (d + 1),
          Φ_star.weights x i * M.reward (x, (Φ_star.selectors i).selector x) k)
          ∂(stateLawAt Φ_star.toPolicy t) := by
    intro t k
    let μ_t := stateLawAt Φ_star.toPolicy t
    let _ : IsFiniteMeasure μ_t := hstateLaw_fin Φ_star.toPolicy t
    let _ : IsMarkovKernel Φ_star.kernel := Φ_star.toStationaryPolicy.isMarkovKernel
    have hrk_meas : Measurable (fun p : X × A ↦ M.reward p k) :=
      (measurable_pi_apply k).comp M.measurable_reward
    have hrk_int : Integrable (fun p : X × A ↦ M.reward p k) (μ_t ⊗ₘ Φ_star.kernel) :=
      Integrable.of_bound hrk_meas.aestronglyMeasurable B_rew
        (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hrew_abs p k)
    rw [Measure.integral_compProd hrk_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hx_int : Integrable (fun a ↦ M.reward (x, a) k) (Φ_star.kernel x) :=
      Integrable.of_bound (hrk_meas.comp measurable_prodMk_left).aestronglyMeasurable B_rew
        (ae_of_all _ fun a ↦ by rw [Real.norm_eq_abs]; exact hrew_abs (x, a) k)
    dsimp only
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hx_int,
      hl_chat x (u := fun a ↦ ENNReal.ofReal (M.reward (x, a) k))
        (ENNReal.measurable_ofReal.comp (hrk_meas.comp measurable_prodMk_left)),
      hl_chat x (u := fun a ↦ ENNReal.ofReal (-M.reward (x, a) k))
        (ENNReal.measurable_ofReal.comp (hrk_meas.comp measurable_prodMk_left).neg)]
    have hfin_pos : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
        ENNReal.ofReal (Φ_star.weights x i) *
          ENNReal.ofReal (M.reward (x, (Φ_star.selectors i).selector x) k) ≠ ⊤ :=
      fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hfin_neg : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
        ENNReal.ofReal (Φ_star.weights x i) *
          ENNReal.ofReal (-M.reward (x, (Φ_star.selectors i).selector x) k) ≠ ⊤ :=
      fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_sum hfin_pos, ENNReal.toReal_sum hfin_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw_nn : 0 ≤ Φ_star.weights x i := (Φ_star.weights_mem_simplex x).1 i
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hw_nn, ← mul_sub]
    congr 1
    rcases le_total 0 (M.reward (x, (Φ_star.selectors i).selector x) k) with hge | hle
    · have hneg : -M.reward (x, (Φ_star.selectors i).selector x) k ≤ 0 := by linarith
      rw [ENNReal.toReal_ofReal hge, ENNReal.ofReal_eq_zero.mpr hneg, ENNReal.toReal_zero,
        sub_zero]
    · have hpos : 0 ≤ -M.reward (x, (Φ_star.selectors i).selector x) k := by linarith
      rw [ENNReal.ofReal_eq_zero.mpr hle, ENNReal.toReal_zero, ENNReal.toReal_ofReal hpos,
        zero_sub, neg_neg]
  have hbellman_step_star : ∀ (t : ℕ) (k : Fin d),
      (∫ x, V_φ x k ∂(stateLawAt Φ_star.toPolicy t)) =
        (∫ p, M.reward p k ∂(stateLawAt Φ_star.toPolicy t ⊗ₘ Φ_star.kernel)) +
          ∫ y, V_φ y k ∂(stateLawAt Φ_star.toPolicy (t + 1)) := by
    intro t k
    let μ_t := stateLawAt Φ_star.toPolicy t
    let μ_next := stateLawAt Φ_star.toPolicy (t + 1)
    let _ : IsFiniteMeasure μ_t := hstateLaw_fin Φ_star.toPolicy t
    let _ : IsFiniteMeasure μ_next := hstateLaw_fin Φ_star.toPolicy (t + 1)
    obtain ⟨hGc_t, hV_int_t, _⟩ := h_lintegral_G_bound (hlint_star_lt t)
    obtain ⟨_, hV_int_next, _⟩ := h_lintegral_G_bound (hlint_star_lt (t + 1))
    have hae_G_t : ∀ᵐ x ∂μ_t, x ∈ G := mem_ae_iff.mpr hGc_t
    have hae_E_t : ∀ᵐ x ∂μ_t, x ∈ E_good Φ_star := mem_ae_iff.mpr (hΦ_star_good t)
    have hae_both : ∀ᵐ x ∂μ_t, x ∈ G ∧ x ∈ E_good Φ_star := hae_G_t.and hae_E_t
    -- Express `∫ y, V_φ y k ∂μ_next` via `u_pos` and `u_neg`!
    let u_pos : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (V_φ y k)
    let u_neg : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (-V_φ y k)
    have hu_pos_m : Measurable u_pos := ENNReal.measurable_ofReal.comp (hV_φ_meas k)
    have hu_neg_m : Measurable u_neg := ENNReal.measurable_ofReal.comp (hV_φ_meas k).neg
    have hu_bd : ∀ y : X, u_pos y ≤ ENNReal.ofReal B_rew * h_φ y ∧
        u_neg y ≤ ENNReal.ofReal B_rew * h_φ y := fun y ↦ by
      by_cases hy : y ∈ G
      · have habs := hV_φ_abs y k
        simp only [hy, indicator_of_mem] at habs
        have h1 : V_φ y k ≤ B_rew * (h_φ y).toReal := (le_abs_self _).trans habs
        have h2 : -V_φ y k ≤ B_rew * (h_φ y).toReal := (neg_le_abs _).trans habs
        have hrhs : ENNReal.ofReal (B_rew * (h_φ y).toReal) = ENNReal.ofReal B_rew * h_φ y := by
          rw [ENNReal.ofReal_mul hB_pos.le, ENNReal.ofReal_toReal (hG_lt_top hy).ne]
        exact ⟨hrhs ▸ ENNReal.ofReal_le_ofReal h1, hrhs ▸ ENNReal.ofReal_le_ofReal h2⟩
      · simp [u_pos, u_neg, hV_φ_notMem hy]
    have hnext_u : ∀ {u : X → ℝ≥0∞} (hu_m : Measurable u),
        (∀ y : X, u y ≤ ENNReal.ofReal B_rew * h_φ y) →
        Integrable (fun x : X ↦ ∑ i : Fin (d + 1),
          Φ_star.weights x i *
            (if (x, (Φ_star.selectors i).selector x) ∈ K_good then
              (∫⁻ y, u y ∂(Q_abs (x, (Φ_star.selectors i).selector x))).toReal
            else 0)) μ_t ∧
        (∫⁻ y, u y ∂μ_next).toReal =
          ∫ x, (∑ i : Fin (d + 1),
            Φ_star.weights x i *
              (if (x, (Φ_star.selectors i).selector x) ∈ K_good then
                (∫⁻ y, u y ∂(Q_abs (x, (Φ_star.selectors i).selector x))).toReal
              else 0)) ∂μ_t := by
      intro u hu_m hu_le_h
      have hbind_eq : (∫⁻ y, u y ∂μ_next) =
          ∫⁻ x, (∑ i : Fin (d + 1),
            ENNReal.ofReal (Φ_star.weights x i) *
              ∫⁻ y, u y ∂(Q_abs (x, (Φ_star.selectors i).selector x))) ∂μ_t := by
        change (∫⁻ y, u y ∂(stateLawAt Φ_star.toPolicy (t + 1))) = _
        rw [(hstateLaw_chat Φ_star).2.1 t,
          Measure.lintegral_bind (absorbedStateKernel M Φ_star.toStationaryPolicy).aemeasurable
            hu_m.aemeasurable]
        refine lintegral_congr fun x ↦ ?_
        rw [lintegral_absorbedStateKernel M Φ_star.toStationaryPolicy hu_m x,
          ChatteringPolicy.toStationaryPolicy_def]
        have hQ_eq : ∀ a : A, (∫⁻ y in M.absorbingSetᶜ, u y ∂(M.transition (x, a))) =
            ∫⁻ y, u y ∂(Q_abs (x, a)) := fun a ↦ by simp [Q_abs, Kernel.restrict_apply]
        simp_rw [hQ_eq]
        exact hl_chat x (u := fun a ↦ ∫⁻ y, u y ∂(Q_abs (x, a)))
          ((hu_m.lintegral_kernel (κ := Q_abs)).comp measurable_prodMk_left)
      have hu_next_lt : (∫⁻ y, u y ∂μ_next) < ⊤ :=
        lt_of_le_of_lt
          ((lintegral_mono hu_le_h).trans_eq (lintegral_const_mul _ hh_φ_meas))
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hlint_star_lt (t + 1)))
      let fn : X → ℝ := fun x ↦ ∑ i : Fin (d + 1),
        Φ_star.weights x i *
          (if (x, (Φ_star.selectors i).selector x) ∈ K_good then
            (∫⁻ y, u y ∂(Q_abs (x, (Φ_star.selectors i).selector x))).toReal
          else 0)
      have hfn_meas : Measurable fn := by
        refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
        refine ((measurable_pi_apply i).comp Φ_star.measurable_weights).mul ?_
        have hpair : Measurable (fun x : X ↦ (x, (Φ_star.selectors i).selector x)) :=
          measurable_id.prodMk (Φ_star.selectors i).measurable
        exact Measurable.ite (hK_good_meas.preimage hpair)
          (ENNReal.measurable_toReal.comp ((hu_m.lintegral_kernel (κ := Q_abs)).comp hpair))
          measurable_const
      have hfn_nn : ∀ x : X, 0 ≤ fn x := fun x ↦
        Finset.sum_nonneg fun i _ ↦ mul_nonneg ((Φ_star.weights_mem_simplex x).1 i)
          (by split_ifs <;> positivity)
      have hfn_ofReal_ae : ∀ᵐ x ∂μ_t,
          ENNReal.ofReal (fn x) =
            ∑ i : Fin (d + 1),
              ENNReal.ofReal (Φ_star.weights x i) *
                ∫⁻ y, u y ∂(Q_abs (x, (Φ_star.selectors i).selector x)) := by
        filter_upwards [hae_both] with x ⟨hxG, hxE⟩
        have hK_x := (hxE hxG).1
        dsimp [fn]
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
          mul_nonneg ((Φ_star.weights_mem_simplex x).1 i)
            (by split_ifs <;> positivity)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hiK : (x, (Φ_star.selectors i).selector x) ∈ K_good := hK_x i
        have hlt_i : (∫⁻ y, u y ∂(Q_abs (x, (Φ_star.selectors i).selector x))) < ⊤ :=
          lt_of_le_of_lt
            ((lintegral_mono hu_le_h).trans_eq (lintegral_const_mul _ hh_φ_meas))
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hK_good_mem hiK).2.2)
        simp only [hiK, ↓reduceIte, ENNReal.ofReal_mul ((Φ_star.weights_mem_simplex x).1 i),
          ENNReal.ofReal_toReal hlt_i.ne]
      have hlint_fn_eq : (∫⁻ x, ENNReal.ofReal (fn x) ∂μ_t) = ∫⁻ y, u y ∂μ_next := by
        rw [hbind_eq]
        exact lintegral_congr_ae hfn_ofReal_ae
      have hfn_int : Integrable fn μ_t := by
        refine ⟨hfn_meas.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_def]
        have henorm : ∀ x : X, ‖fn x‖ₑ = ENNReal.ofReal (fn x) := fun x ↦
          Real.eNorm_eq_ofReal (hfn_nn x)
        simp_rw [henorm]
        rw [hlint_fn_eq]
        exact hu_next_lt
      refine ⟨hfn_int, ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hfn_nn) hfn_meas.aestronglyMeasurable,
        hlint_fn_eq]
    obtain ⟨hpos_int_t, hpos_eq_t⟩ := hnext_u hu_pos_m fun y ↦ (hu_bd y).1
    obtain ⟨hneg_int_t, hneg_eq_t⟩ := hnext_u hu_neg_m fun y ↦ (hu_bd y).2
    have hnext_int_eq : (∫ y, V_φ y k ∂μ_next) =
        ∫ x, (∑ i : Fin (d + 1),
          Φ_star.weights x i *
            (if (x, (Φ_star.selectors i).selector x) ∈ K_good then
              ∫ y, V_φ y k ∂(Q_abs (x, (Φ_star.selectors i).selector x))
            else 0)) ∂μ_t := by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hV_int_next k),
        hpos_eq_t, hneg_eq_t, ← integral_sub hpos_int_t hneg_int_t]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub]
      congr 1
      by_cases hiK : (x, (Φ_star.selectors i).selector x) ∈ K_good
      · simp only [hiK, ↓reduceIte]
        exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hF_eq_bellman hiK k).1).symm
      · simp [hiK]
    have hrew_sum_int : Integrable (fun x : X ↦ ∑ i : Fin (d + 1),
        Φ_star.weights x i * M.reward (x, (Φ_star.selectors i).selector x) k) μ_t := by
      have hm_r : Measurable (fun x : X ↦ ∑ i : Fin (d + 1),
          Φ_star.weights x i * M.reward (x, (Φ_star.selectors i).selector x) k) :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply i).comp Φ_star.measurable_weights).mul
            (((measurable_pi_apply k).comp M.measurable_reward).comp
              (measurable_id.prodMk (Φ_star.selectors i).measurable))
      refine Integrable.of_bound hm_r.aestronglyMeasurable B_rew (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      calc
        |∑ i : Fin (d + 1), Φ_star.weights x i * M.reward (x, (Φ_star.selectors i).selector x) k|
          ≤ ∑ i : Fin (d + 1),
              |Φ_star.weights x i * M.reward (x, (Φ_star.selectors i).selector x) k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (d + 1), Φ_star.weights x i * B_rew := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ((Φ_star.weights_mem_simplex x).1 i)]
            exact mul_le_mul_of_nonneg_left (hrew_abs _ k) ((Φ_star.weights_mem_simplex x).1 i)
        _ = (∑ i : Fin (d + 1), Φ_star.weights x i) * B_rew := (Finset.sum_mul _ _ _).symm
        _ = B_rew := by rw [(Φ_star.weights_mem_simplex x).2, one_mul]
    have hnext_sum_int : Integrable (fun x : X ↦ ∑ i : Fin (d + 1),
        Φ_star.weights x i *
          (if (x, (Φ_star.selectors i).selector x) ∈ K_good then
            ∫ y, V_φ y k ∂(Q_abs (x, (Φ_star.selectors i).selector x))
          else 0)) μ_t := by
      have heq_sub := hpos_int_t.sub hneg_int_t
      refine heq_sub.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub]
      congr 1
      by_cases hiK : (x, (Φ_star.selectors i).selector x) ∈ K_good
      · simp only [hiK, ↓reduceIte]
        exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hF_eq_bellman hiK k).1).symm
      · simp [hiK]
    rw [hi_chat_compProd t k, hnext_int_eq, ← integral_add hrew_sum_int hnext_sum_int]
    refine integral_congr_ae ?_
    filter_upwards [hae_both] with x ⟨hxG, hxE⟩
    obtain ⟨hK_x, hV_x⟩ := hxE hxG
    have hV_xk := congrFun hV_x k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hV_xk
    rw [← hV_xk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiK : (x, (Φ_star.selectors i).selector x) ∈ K_good := hK_x i
    simp only [hiK, ↓reduceIte, ← mul_add, (hF_eq_bellman hiK k).2, Q_abs]
  -- Step 7: Telescope Bellman from `0` to `N - 1` and let `N → ∞`.
  have htele : ∀ (N : ℕ) (k : Fin d),
      (∫ x, V_φ x k ∂(stateLawAt Φ_star.toPolicy 0)) =
        (∑ t ∈ Finset.range N,
          ∫ p, M.reward p k ∂(stateLawAt Φ_star.toPolicy t ⊗ₘ Φ_star.kernel)) +
        ∫ y, V_φ y k ∂(stateLawAt Φ_star.toPolicy N) := by
    intro N k
    induction N with
    | zero => simp
    | succ m ihm =>
      rw [ihm, hbellman_step_star m k, Finset.sum_range_succ]
      ring
  refine ⟨Φ_star, ?_⟩
  rw [← hφ_perf]
  ext k
  have hinit_eq : (∫ x, V_φ x k ∂(stateLawAt Φ_star.toPolicy 0)) =
      performanceVec hM.1 φ.toPolicy k := by
    rw [(hstateLaw_chat Φ_star).1]
    exact hinit_V_eq_perf k
  have htail_zero : Tendsto (fun N : ℕ ↦ ∫ y, V_φ y k ∂(stateLawAt Φ_star.toPolicy N))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / (2 * B_rew)) :=
      ENNReal.ofReal_pos.mpr (div_pos hε (by positivity))
    have htend_u := hM.2.eventually (gt_mem_nhds hδ_pos)
    rw [Filter.eventually_atTop] at htend_u
    obtain ⟨N₀, hN₀⟩ := htend_u
    refine ⟨N₀, fun N hN ↦ ?_⟩
    let _ : IsFiniteMeasure (stateLawAt Φ_star.toPolicy N) := hstateLaw_fin Φ_star.toPolicy N
    obtain ⟨_, _, hbd_N⟩ := h_lintegral_G_bound (hlint_star_lt N)
    have hsup_lt : (⨆ π' : Policy M, ∑' t : ℕ,
        strategicMeasure M π' {ω | ((N + t : ℕ) : ℕ∞) < absorbingTime M ω}) <
        ENNReal.ofReal (ε / (2 * B_rew)) := hN₀ N hN
    have hlint_le : (∫⁻ y, h_φ y ∂(stateLawAt Φ_star.toPolicy N)) ≤
        ENNReal.ofReal (ε / (2 * B_rew)) := by
      rw [hlint_star_eq N]
      exact (le_iSup (fun π' : Policy M ↦ ∑' t : ℕ,
        strategicMeasure M π' {ω | ((N + t : ℕ) : ℕ∞) < absorbingTime M ω})
        (switchedPolicy M Φ_star.toPolicy φ N)).trans hsup_lt.le
    have htoR_le : (∫⁻ y, h_φ y ∂(stateLawAt Φ_star.toPolicy N)).toReal ≤ ε / (2 * B_rew) := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
      rwa [ENNReal.toReal_ofReal (div_pos hε (by positivity)).le] at hm
    rw [Real.dist_eq, sub_zero]
    calc
      |∫ y, V_φ y k ∂(stateLawAt Φ_star.toPolicy N)|
        ≤ B_rew * (∫⁻ y, h_φ y ∂(stateLawAt Φ_star.toPolicy N)).toReal := hbd_N k
      _ ≤ B_rew * (ε / (2 * B_rew)) := mul_le_mul_of_nonneg_left htoR_le hB_pos.le
      _ = ε / 2 := by field_simp [hB_pos.ne']
      _ < ε := half_lt_self hε
  have hsum_tend : Tendsto (fun N : ℕ ↦
      ∑ t ∈ Finset.range N,
        ∫ p, M.reward p k ∂(stateLawAt Φ_star.toPolicy t ⊗ₘ Φ_star.kernel))
      atTop (𝓝 (performanceVec hM.1 φ.toPolicy k)) := by
    have heq_fn : (fun N : ℕ ↦
        ∑ t ∈ Finset.range N,
          ∫ p, M.reward p k ∂(stateLawAt Φ_star.toPolicy t ⊗ₘ Φ_star.kernel)) =
        fun N : ℕ ↦
          performanceVec hM.1 φ.toPolicy k -
            ∫ y, V_φ y k ∂(stateLawAt Φ_star.toPolicy N) := by
      ext N
      linarith [htele N k, hinit_eq]
    rw [heq_fn]
    simpa using tendsto_const_nhds.sub htail_zero
  -- Also the partial sums converge to `performanceVec hM.1 Φ_star.toPolicy k`!
  let _ : IsFiniteMeasure (occupancyMeasure M Φ_star.toPolicy) :=
    isFiniteMeasure_occupancyMeasure hM.1 Φ_star.toPolicy
  have hocc_star_sum : occupancyMeasure M Φ_star.toPolicy =
      Measure.sum (fun t : ℕ ↦ stateLawAt Φ_star.toPolicy t ⊗ₘ Φ_star.kernel) := by
    rw [occupancyMeasure_def]
    congr 1
    ext t : 1
    exact (hstateLaw_chat Φ_star).2.2 t
  have hrk_meas : Measurable (fun p : X × A ↦ M.reward p k) :=
    (measurable_pi_apply k).comp M.measurable_reward
  have hrk_int_star : Integrable (fun p : X × A ↦ M.reward p k)
      (occupancyMeasure M Φ_star.toPolicy) :=
    Integrable.of_bound hrk_meas.aestronglyMeasurable B_rew
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hrew_abs p k)
  have hperf_star_hasSum : HasSum (fun t : ℕ ↦
      ∫ p, M.reward p k ∂(stateLawAt Φ_star.toPolicy t ⊗ₘ Φ_star.kernel))
      (performanceVec hM.1 Φ_star.toPolicy k) := by
    have hnn : (0 : SignedMeasure (X × A)) ≤ (occupancyMeasure M Φ_star.toPolicy).toSignedMeasure :=
      signedOccupancy_nonneg (hM := hM.1) ⟨Φ_star.toPolicy, rfl⟩
    have hperf_eq : performanceVec hM.1 Φ_star.toPolicy k =
        ∫ p, M.reward p k ∂(occupancyMeasure M Φ_star.toPolicy) := by
      rw [performanceVec_eq_rewardLinearMap hM.1 Φ_star.toPolicy]
      change signedIntegral (occupancyMeasure M Φ_star.toPolicy).toSignedMeasure
        (fun p ↦ M.reward p k) = _
      rw [signedIntegral_def, toSignedMeasure_posPart_eq_measure,
        jordan_negPart_eq_zero_of_nonneg hnn, integral_zero_measure, sub_zero]
    rw [hperf_eq]
    rw [hocc_star_sum] at hrk_int_star ⊢
    exact hasSum_integral_measure hrk_int_star
  exact tendsto_nhds_unique hperf_star_hasSum.tendsto_sum_nat hsum_tend

end ChatteringSufficiencyProof

end Papers.arxiv_2512_17511
