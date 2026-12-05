module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svante Janson, "A note on Pólya urns: the
   winner may lead all the time", arXiv:2506.14859v1, https://arxiv.org/abs/2506.14859v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_14859.ClockUrn

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Distributional equivalence of the continuous-time Pólya urn embedding

This file proves by induction on the finite sequence of clock-race winners, using the memoryless
and competing-exponentials properties of independent exponential waiting times, that the embedded
pure-birth process `pbUrnState m x₀` under `pbUrnMeasure ι` has the exact discrete-time Pólya urn
path law `polyaUrnLaw m x₀`.

## Main declarations

* `Papers.«arxiv-2506.14859».hasLaw_pbUrnState` — the embedded process `(pbUrnState m x₀ n)` on
  `pbUrnMeasure ι` has law `polyaUrnLaw m x₀` for every positive weight vector `m` and initial
  composition `x₀`.

## Source correspondence

* Continuous-time Markov branching embedding `(B_n, W_n) = (\overline{B}_{τ_n}, \overline{W}_{τ_n})`
  in the proof of the main theorem of `sjN17.tex`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_14859

/-! ### Competing exponentials and split-product lemmas -/

private lemma ext_pi_prod_pi {κ : Type*} [Finite κ] {α β : κ → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {μ ν : Measure ((∀ i, α i) × (∀ i, β i))} [IsFiniteMeasure μ]
    (h : ∀ (s : ∀ i, Set (α i)) (t : ∀ i, Set (β i)),
      (∀ i, MeasurableSet (s i)) → (∀ i, MeasurableSet (t i)) →
      μ (Set.univ.pi s ×ˢ Set.univ.pi t) = ν (Set.univ.pi s ×ˢ Set.univ.pi t)) :
    μ = ν := by
  refine Measure.ext_prod_pi fun S hS t ht ↦ ?_
  have hT : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
  have hfst : (μ.restrict (Set.univ ×ˢ Set.univ.pi t)).fst =
      (ν.restrict (Set.univ ×ˢ Set.univ.pi t)).fst := by
    refine Measure.ext_pi fun s hs ↦ ?_
    have hS_box : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    rw [Measure.fst_apply hS_box, Measure.fst_apply hS_box,
      Measure.restrict_apply (measurable_fst hS_box),
      Measure.restrict_apply (measurable_fst hS_box)]
    have heq : Prod.fst ⁻¹' Set.univ.pi s ∩ (Set.univ ×ˢ Set.univ.pi t) =
        Set.univ.pi s ×ˢ Set.univ.pi t := by
      ext ⟨a, b⟩; simp
    rw [heq]
    exact h s t hs ht
  have hS' := congrArg (fun m : Measure (∀ i, α i) ↦ m S) hfst
  rw [Measure.fst_apply hS, Measure.fst_apply hS, Measure.restrict_apply (measurable_fst hS),
    Measure.restrict_apply (measurable_fst hS)] at hS'
  have heq : Prod.fst ⁻¹' S ∩ (Set.univ ×ˢ Set.univ.pi t) = S ×ˢ Set.univ.pi t := by
    ext ⟨a, b⟩; simp
  rwa [heq] at hS'

private lemma pbProb_map_split_head_tail :
    pbProb.map (fun s : ℕ → ℝ ↦ (s 0, fun j : ℕ ↦ s (j + 1))) =
      (expMeasure 1).prod pbProb := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ expMeasure 1)
    (e := fun _ : Unit ↦ (0 : ℕ)) (g := Nat.succ) Nat.succ_injective <| by
      rw [Set.disjoint_left]
      rintro _ ⟨_, rfl⟩ ⟨k, hk⟩
      exact Nat.succ_ne_zero k hk
  have heval0 : ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
      (fun (x : ℕ → ℝ) (_ : Unit) ↦ x 0)).map (fun f : Unit → ℝ ↦ f ()) = expMeasure 1 := by
    rw [Measure.map_map (μ := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      (g := fun f : Unit → ℝ ↦ f ()) (f := fun (x : ℕ → ℝ) (_ : Unit) ↦ x 0)
      (measurable_pi_apply ()) (by fun_prop)]
    change (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (fun x : ℕ → ℝ ↦ x 0) = _
    rw [Measure.infinitePi_map_eval]
  calc pbProb.map (fun s : ℕ → ℝ ↦ (s 0, fun j : ℕ ↦ s (j + 1)))
      = ((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
          (fun x : ℕ → ℝ ↦ (fun _ : Unit ↦ x 0, fun j : ℕ ↦ x (j + 1)))).map
          (Prod.map (fun f : Unit → ℝ ↦ f ()) id) := by
        rw [pbProb_def, Measure.map_map (μ := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
          (g := Prod.map (fun f : Unit → ℝ ↦ f ()) id)
          (f := fun x : ℕ → ℝ ↦ (fun _ : Unit ↦ x 0, fun j : ℕ ↦ x (j + 1)))
          (by fun_prop) (by fun_prop)]
        rfl
    _ = (((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
          (fun (x : ℕ → ℝ) (_ : Unit) ↦ x 0)).prod
          (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)).map
          (Prod.map (fun f : Unit → ℝ ↦ f ()) id) := by rw [hpair]
    _ = (expMeasure 1).prod pbProb := by
        rw [← Measure.map_prod_map _ _
          (measurable_pi_apply () : Measurable fun f : Unit → ℝ ↦ f ()) measurable_id,
          heval0, Measure.map_id, pbProb_def]

private lemma pbProb_map_scale_head_tail {r : ℝ} (hr : 0 < r) :
    pbProb.map (fun s : ℕ → ℝ ↦ (s 0 / r, fun j : ℕ ↦ s (j + 1))) =
      (expMeasure r).prod pbProb := by
  have hscale : (expMeasure 1).map (fun y : ℝ ↦ y / r) = expMeasure r := by
    have hdiv : (fun y : ℝ ↦ y / r) = fun y ↦ r⁻¹ * y := by ext y; ring
    rw [hdiv, TauCeti.Probability.expMeasure_map_const_mul (inv_pos.2 hr), one_div, inv_inv]
  calc pbProb.map (fun s : ℕ → ℝ ↦ (s 0 / r, fun j : ℕ ↦ s (j + 1)))
      = (pbProb.map (fun s : ℕ → ℝ ↦ (s 0, fun j : ℕ ↦ s (j + 1)))).map
          (Prod.map (fun y : ℝ ↦ y / r) id) := by
        rw [Measure.map_map (μ := pbProb) (g := Prod.map (fun y : ℝ ↦ y / r) id)
          (f := fun s : ℕ → ℝ ↦ (s 0, fun j : ℕ ↦ s (j + 1))) (by fun_prop) (by fun_prop)]
        rfl
    _ = ((expMeasure 1).prod pbProb).map (Prod.map (fun y : ℝ ↦ y / r) id) := by
        rw [pbProb_map_split_head_tail]
    _ = (expMeasure r).prod pbProb := by
        rw [← Measure.map_prod_map _ _ (by fun_prop : Measurable fun y : ℝ ↦ y / r) measurable_id,
          hscale, Measure.map_id]

private lemma lintegral_exp_neg_expMeasure {r₀ R' : ℝ} (hr₀ : 0 < r₀) (hR' : 0 ≤ R') :
    ∫⁻ t, ENNReal.ofReal (if 0 ≤ t then Real.exp (-(R' * t)) else 0) ∂(expMeasure r₀) =
      ENNReal.ofReal (r₀ / (r₀ + R')) := by
  have hR : 0 < r₀ + R' := add_pos_of_pos_of_nonneg hr₀ hR'
  have hm_g : Measurable fun t : ℝ ↦
      ENNReal.ofReal (if 0 ≤ t then Real.exp (-(R' * t)) else 0) :=
    Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ici
      ((measurable_const.mul measurable_id).neg.exp) measurable_const)
  have hm_pdf : Measurable (exponentialPDF r₀) :=
    (measurable_exponentialPDFReal r₀).ennreal_ofReal
  have hm_pdf' : Measurable (exponentialPDF (r₀ + R')) :=
    (measurable_exponentialPDFReal (r₀ + R')).ennreal_ofReal
  rw [TauCeti.Probability.expMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ hm_pdf hm_g]
  have hfn : (exponentialPDF r₀ *
      fun t : ℝ ↦ ENNReal.ofReal (if 0 ≤ t then Real.exp (-(R' * t)) else 0)) =
      fun t : ℝ ↦ ENNReal.ofReal (r₀ / (r₀ + R')) * exponentialPDF (r₀ + R') t := by
    ext t
    change exponentialPDF r₀ t *
      ENNReal.ofReal (if 0 ≤ t then Real.exp (-(R' * t)) else 0) = _
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, exponentialPDF_of_nonneg ht, exponentialPDF_of_nonneg ht,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hexp : Real.exp (-(r₀ * t)) * Real.exp (-(R' * t)) =
          Real.exp (-((r₀ + R') * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc r₀ * Real.exp (-(r₀ * t)) * Real.exp (-(R' * t))
          = r₀ * (Real.exp (-(r₀ * t)) * Real.exp (-(R' * t))) := by ring
        _ = r₀ * Real.exp (-((r₀ + R') * t)) := by rw [hexp]
        _ = r₀ / (r₀ + R') * ((r₀ + R') * Real.exp (-((r₀ + R') * t))) := by
            field_simp [hR.ne']
    · have hneg : t < 0 := not_le.1 ht
      rw [ite_eq_right ht, exponentialPDF_of_neg hneg, exponentialPDF_of_neg hneg,
        ENNReal.ofReal_zero, zero_mul, mul_zero]
  rw [hfn, lintegral_const_mul _ hm_pdf', lintegral_exponentialPDF_eq_one hR, mul_one]

private def piSplitAtEquiv {α : Type*} [DecidableEq α] (i₀ : α) (β : Type*)
    [MeasurableSpace β] : (α → β) ≃ᵐ β × ({j : α // j ≠ i₀} → β) where
  toEquiv := Equiv.piSplitAt i₀ (fun _ ↦ β)
  measurable_toFun :=
    (measurable_pi_apply i₀).prodMk (measurable_pi_iff.2 fun j ↦ measurable_pi_apply j.1)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun j ↦ ?_
    by_cases hj : j = i₀
    · subst hj
      simpa [Equiv.piSplitAt_symm_apply] using measurable_fst
    · have hfn : (fun p : β × ({k : α // k ≠ i₀} → β) ↦
          (Equiv.piSplitAt i₀ (fun _ ↦ β)).symm p j) = fun p ↦ p.2 ⟨j, hj⟩ := by
        ext p
        simp [Equiv.piSplitAt_symm_apply, hj]
      rw [hfn]
      exact (measurable_pi_apply _).comp measurable_snd

private lemma piSplitAtEquiv_symm_apply {α : Type*} [DecidableEq α] (i₀ : α) (β : Type*)
    [MeasurableSpace β] (p : β × ({j : α // j ≠ i₀} → β)) (j : α) :
    (piSplitAtEquiv i₀ β).symm p j = if h : j = i₀ then p.1 else p.2 ⟨j, h⟩ := by
  by_cases hj : j = i₀
  · subst hj; rfl
  · change (if h : j = i₀ then h.symm.rec p.1 else p.2 ⟨j, h⟩) =
      if h : j = i₀ then p.1 else p.2 ⟨j, h⟩
    rw [dite_eq_right hj, dite_eq_right hj]

private lemma prod_split_at {α β : Type*} [Fintype α] [DecidableEq α] [CommMonoid β]
    (i₀ : α) (f : α → β) :
    f i₀ * ∏ j : {j : α // j ≠ i₀}, f j.1 = ∏ j : α, f j := by
  rw [← Finset.prod_subtype (Finset.univ.erase i₀) (fun j ↦ by simp [ne_comm]) f,
    Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)]

private lemma map_restrict_pi_expMeasure_competing {α : Type*} [Fintype α] [DecidableEq α]
    {r : α → ℝ} (hr : ∀ j, 0 < r j) (i₀ : α) :
    ((Measure.pi fun i : α ↦ expMeasure (r i)).restrict
        {u : α → ℝ | ∀ j : α, j ≠ i₀ → u i₀ < u j}).map
        (fun (u : α → ℝ) (j : {j : α // j ≠ i₀}) ↦ u j.1 - u i₀) =
      ENNReal.ofReal (r i₀ / ∑ j : α, r j) •
        Measure.pi fun j : {j : α // j ≠ i₀} ↦ expMeasure (r j.1) := by
  let _ : ∀ i : α, IsProbabilityMeasure (expMeasure (r i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hr i)
  let ν : Measure (α → ℝ) := Measure.pi fun i : α ↦ expMeasure (r i)
  let E : Set (α → ℝ) := {u | ∀ j : α, j ≠ i₀ → u i₀ < u j}
  let diff : (α → ℝ) → ({j : α // j ≠ i₀} → ℝ) := fun u j ↦ u j.1 - u i₀
  have hdiff_meas : Measurable diff :=
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply j.1).sub (measurable_pi_apply i₀)
  have hE_eq : E = ⋂ j : α, ⋂ (_ : j ≠ i₀), {u : α → ℝ | u i₀ < u j} := by
    ext u; simp [E]
  have hE_meas : MeasurableSet E := hE_eq ▸ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply j)
  have hfin : IsFiniteMeasure ((ν.restrict E).map diff) := by
    have : IsFiniteMeasure (ν.restrict E) := inferInstance
    exact Measure.isFiniteMeasure_map (ν.restrict E) diff
  refine Measure.ext_pi fun s hs ↦ ?_
  have hs_box : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  rw [Measure.map_apply hdiff_meas hs_box, Measure.restrict_apply (hdiff_meas hs_box),
    smul_apply, smul_eq_mul, Measure.pi_pi]
  let sp := piSplitAtEquiv i₀ ℝ
  have hsp : MeasurePreserving sp ν
      ((expMeasure (r i₀)).prod (Measure.pi fun j : {j : α // j ≠ i₀} ↦ expMeasure (r j.1))) :=
    TauCeti.measurePreserving_piSplitAt (fun i : α ↦ expMeasure (r i)) i₀
  have hpre_sp : ν (diff ⁻¹' Set.univ.pi s ∩ E) =
      ((expMeasure (r i₀)).prod (Measure.pi fun j : {j : α // j ≠ i₀} ↦ expMeasure (r j.1)))
        (sp.symm ⁻¹' (diff ⁻¹' Set.univ.pi s ∩ E)) := by
    rw [← hsp.symm.measure_preimage ((hdiff_meas hs_box).inter hE_meas).nullMeasurableSet]
  rw [hpre_sp]
  have hpre_eq : sp.symm ⁻¹' (diff ⁻¹' Set.univ.pi s ∩ E) =
      {p : ℝ × ({j : α // j ≠ i₀} → ℝ) |
        p.2 ∈ Set.univ.pi fun j : {j : α // j ≠ i₀} ↦
          Set.Ioi p.1 ∩ ((fun x ↦ x - p.1) ⁻¹' s j)} := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies, E,
      Set.mem_ofPred_eq, diff, sp, piSplitAtEquiv_symm_apply, ↓reduceDIte]
    constructor
    · rintro ⟨hs_y, hE_y⟩ j
      exact ⟨by simpa [j.2] using hE_y j.1 j.2, by simpa [j.2] using hs_y j⟩
    · intro h
      refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
      · simpa [j.2] using (h j).2
      · simpa [hj] using (h ⟨j, hj⟩).1
  rw [hpre_eq, Measure.prod_apply (sp.symm.measurable ((hdiff_meas hs_box).inter hE_meas) |>.congr
    (by ext ⟨t, y⟩; simp [hpre_eq]))]
  have hsec : ∀ t : ℝ, (Measure.pi fun j : {j : α // j ≠ i₀} ↦ expMeasure (r j.1))
      (Prod.mk t ⁻¹' {p : ℝ × ({j : α // j ≠ i₀} → ℝ) |
        p.2 ∈ Set.univ.pi fun j ↦ Set.Ioi p.1 ∩ (fun x ↦ x - p.1) ⁻¹' s j}) =
      ∏ j : {j : α // j ≠ i₀},
        expMeasure (r j.1) (Set.Ioi t ∩ (fun x ↦ x - t) ⁻¹' s j) := fun t ↦ by
    have hpre_t : Prod.mk t ⁻¹' {p : ℝ × ({j : α // j ≠ i₀} → ℝ) |
        p.2 ∈ Set.univ.pi fun j ↦ Set.Ioi p.1 ∩ (fun x ↦ x - p.1) ⁻¹' s j} =
        Set.univ.pi fun j : {j : α // j ≠ i₀} ↦ Set.Ioi t ∩ (fun x ↦ x - t) ⁻¹' s j := by
      ext y; simp
    rw [hpre_t, Measure.pi_pi]
  simp_rw [hsec]
  have hae : (fun t : ℝ ↦ ∏ j : {j : α // j ≠ i₀},
      expMeasure (r j.1) (Set.Ioi t ∩ (fun x ↦ x - t) ⁻¹' s j)) =ᵐ[expMeasure (r i₀)]
      fun t : ℝ ↦ ENNReal.ofReal
        (if 0 ≤ t then Real.exp (-((∑ j : {j : α // j ≠ i₀}, r j.1) * t)) else 0) *
        ∏ j : {j : α // j ≠ i₀}, expMeasure (r j.1) (s j) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (r i₀)] with t ht
    rw [ite_eq_left ht.le]
    have hterm : ∀ j : {j : α // j ≠ i₀},
        expMeasure (r j.1) (Set.Ioi t ∩ (fun x ↦ x - t) ⁻¹' s j) =
          ENNReal.ofReal (Real.exp (-(r j.1 * t))) * expMeasure (r j.1) (s j) := fun j ↦ by
      have hcond := congrArg (fun μ : Measure ℝ ↦ μ (s j))
        (TauCeti.Probability.map_sub_cond_expMeasure (hr j.1) ht.le)
      rw [Measure.map_apply (by fun_prop) (hs j),
        ProbabilityTheory.cond_apply measurableSet_Ioi] at hcond
      have hIoi_val : expMeasure (r j.1) (Set.Ioi t) =
          ENNReal.ofReal (Real.exp (-(r j.1 * t))) := by
        rw [TauCeti.Probability.measure_Ioi_expMeasure (hr j.1) t, ite_eq_left ht.le]
      have hpos_val : expMeasure (r j.1) (Set.Ioi t) ≠ 0 := by
        rw [hIoi_val]; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      calc expMeasure (r j.1) (Set.Ioi t ∩ (fun x ↦ x - t) ⁻¹' s j)
          = expMeasure (r j.1) (Set.Ioi t) * ((expMeasure (r j.1) (Set.Ioi t))⁻¹ *
              expMeasure (r j.1) (Set.Ioi t ∩ (fun x ↦ x - t) ⁻¹' s j)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hpos_val (measure_ne_top _ _), one_mul]
        _ = ENNReal.ofReal (Real.exp (-(r j.1 * t))) * expMeasure (r j.1) (s j) := by
            rw [hcond, hIoi_val]
    simp_rw [hterm, Finset.prod_mul_distrib]
    congr 1
    have hprod_exp : ∀ S : Finset {j : α // j ≠ i₀},
        ∏ j ∈ S, ENNReal.ofReal (Real.exp (-(r j.1 * t))) =
          ENNReal.ofReal (Real.exp (-((∑ j ∈ S, r j.1) * t))) := fun S ↦ by
      induction S using Finset.induction with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
    exact hprod_exp Finset.univ
  have hm_f : Measurable fun t : ℝ ↦ ENNReal.ofReal
      (if 0 ≤ t then Real.exp (-((∑ j : {j : α // j ≠ i₀}, r j.1) * t)) else 0) :=
    Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ici
      ((measurable_const.mul measurable_id).neg.exp) measurable_const)
  rw [lintegral_congr_ae hae, lintegral_mul_const _ hm_f,
    lintegral_exp_neg_expMeasure (hr i₀) (Finset.sum_nonneg fun j _ ↦ (hr j.1).le)]
  congr 2
  have hsum : r i₀ + ∑ j : {j : α // j ≠ i₀}, r j.1 = ∑ j : α, r j := by
    rw [← Finset.sum_subtype (Finset.univ.erase i₀) (fun j ↦ by simp [ne_comm]) r,
      Finset.add_sum_erase Finset.univ r (Finset.mem_univ i₀)]
  rw [hsum]

/-! ### Competing-exponentials path-law induction -/

private noncomputable def listCounts {ι : Type*} {x₀ : ι → ℕ}
    (c : List {i : ι // 0 < x₀ i}) (i : {i : ι // 0 < x₀ i}) : ℕ :=
  let _ := Classical.decEq ι
  c.count i

private lemma listCounts_nil {ι : Type*} {x₀ : ι → ℕ} (i : {i : ι // 0 < x₀ i}) :
    listCounts ([] : List {i : ι // 0 < x₀ i}) i = 0 := rfl

private lemma listCounts_concat_self {ι : Type*} {x₀ : ι → ℕ}
    (c : List {i : ι // 0 < x₀ i}) (i₀ : {i : ι // 0 < x₀ i}) :
    listCounts (c ++ [i₀]) i₀ = listCounts c i₀ + 1 := by
  classical
  simp [listCounts]

private lemma listCounts_concat_of_ne {ι : Type*} {x₀ : ι → ℕ}
    (c : List {i : ι // 0 < x₀ i}) {i₀ j : {i : ι // 0 < x₀ i}} (h : j ≠ i₀) :
    listCounts (c ++ [i₀]) j = listCounts c j := by
  classical
  simp [listCounts, Ne.symm h]

private noncomputable def stageRate {ι : Type*} (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) (i : {i : ι // 0 < x₀ i}) : ℝ :=
  (x₀ i.1 : ℝ) + (listCounts c i : ℝ) * (m i.1 : ℝ)

private lemma stageRate_pos {ι : Type*} (m x₀ : ι → ℕ) (c : List {i : ι // 0 < x₀ i})
    (i : {i : ι // 0 < x₀ i}) : 0 < stageRate m x₀ c i := by
  dsimp only [stageRate]
  have hx : (0 : ℝ) < x₀ i.1 := by exact_mod_cast i.2
  positivity

private noncomputable def winPrefix {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (hpos : ∃ i, 0 < x₀ i) (c : List {i : ι // 0 < x₀ i}) : Set (ι → ℕ → ℝ) :=
  {ω | ∀ (r : ℕ) (hr : r < c.length), pbUrnWinner m x₀ hpos r ω = c[r].1}

private noncomputable def stageRem {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) (ω : ι → ℕ → ℝ)
    (i : {i : ι // 0 < x₀ i}) : ℝ :=
  (pbArrival (x₀ i.1) (m i.1) (listCounts c i + 1) (ω i.1) : ℝ) -
    (pbUrnTime m x₀ c.length ω : ℝ)

private noncomputable def stageTail {ι : Type*} (x₀ : ι → ℕ) (c : List {i : ι // 0 < x₀ i})
    (ω : ι → ℕ → ℝ) (i : {i : ι // 0 < x₀ i}) (j : ℕ) : ℝ :=
  ω i.1 (listCounts c i + 1 + j)

private noncomputable def stageWeight {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) : ℝ≥0∞ :=
  ∏ r : Fin c.length,
    ENNReal.ofReal (stageRate m x₀ (c.take r.1) c[r.1] /
      ∑ j : {i : ι // 0 < x₀ i}, stageRate m x₀ (c.take r.1) j)

private lemma stageWeight_nil {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ) :
    stageWeight m x₀ [] = 1 := by simp [stageWeight]

private lemma stageWeight_concat {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) (i₀ : {i : ι // 0 < x₀ i}) :
    stageWeight m x₀ (c ++ [i₀]) = stageWeight m x₀ c *
      ENNReal.ofReal (stageRate m x₀ c i₀ / ∑ j : {i : ι // 0 < x₀ i}, stageRate m x₀ c j) := by
  have hlen : (c ++ [i₀]).length = c.length + 1 := by simp
  have hprod_len : stageWeight m x₀ (c ++ [i₀]) = ∏ r : Fin (c.length + 1),
      ENNReal.ofReal (stageRate m x₀ ((c ++ [i₀]).take r.1) ((c ++ [i₀])[r.1]'(by omega)) /
        ∑ j : {i : ι // 0 < x₀ i}, stageRate m x₀ ((c ++ [i₀]).take r.1) j) := by
    dsimp only [stageWeight]
    exact Fintype.prod_equiv (finCongr hlen) _ _ fun r ↦ rfl
  rw [hprod_len, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr : r.1 < c.length := r.2
    simp [List.take_append_of_le_length hr.le, List.getElem_append_left hr]
  · simp [List.take_append_of_le_length le_rfl]

private lemma pbUrnCounts_eq_listCounts_of_mem_winPrefix {ι : Type*} [Fintype ι]
    {m x₀ : ι → ℕ} (hpos : ∃ i, 0 < x₀ i) {c : List {i : ι // 0 < x₀ i}}
    {ω : ι → ℕ → ℝ} (hω : ω ∈ winPrefix m x₀ hpos c) :
    ∀ i : {i : ι // 0 < x₀ i}, pbUrnCounts m x₀ c.length ω i.1 = listCounts c i := by
  classical
  induction c using List.reverseRecOn with
  | nil => intro i; simp [listCounts_nil]
  | append_singleton c i₀ ih =>
    intro i
    have hωc : ω ∈ winPrefix m x₀ hpos c := fun r hr ↦ by
      have hr' : r < (c ++ [i₀]).length := by simp; omega
      simpa [List.getElem_append_left hr] using hω r hr'
    have hwin_eq : pbUrnWinner m x₀ hpos c.length ω = i₀.1 := by
      have hlen : c.length < (c ++ [i₀]).length := by simp
      simpa using hω c.length hlen
    simp only [List.length_append, List.length_singleton]
    rw [pbUrnCounts_succ m x₀ hpos c.length ω, hwin_eq]
    by_cases hij : i = i₀
    · subst hij
      rw [Function.update_self, listCounts_concat_self, ih hωc i]
    · have hne : i.1 ≠ i₀.1 := fun heq ↦ hij (Subtype.ext heq)
      rw [Function.update_of_ne hne, listCounts_concat_of_ne c hij, ih hωc i]

private lemma measurableSet_winPrefix {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (hpos : ∃ i, 0 < x₀ i) (c : List {i : ι // 0 < x₀ i}) :
    MeasurableSet (winPrefix m x₀ hpos c) := by
  have heq : winPrefix m x₀ hpos c =
      ⋂ (r : Fin c.length), {ω | pbUrnWinner m x₀ hpos r.1 ω = c[r.1].1} := by
    ext ω
    simp only [winPrefix, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h r ↦ h r.1 r.2, fun h r hr ↦ h ⟨r, hr⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun r ↦ measurableSet_pbUrnWinner_eq m x₀ hpos r.1 _

private lemma measurable_stageRem {ι : Type*} [Fintype ι] (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) :
    Measurable (stageRem m x₀ c) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  have h1 : Measurable (fun ω : ι → ℕ → ℝ ↦
      (pbArrival (x₀ i.1) (m i.1) (listCounts c i + 1) (ω i.1) : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pbArrival _ _ _).comp (measurable_pi_apply i.1))
  have h2 : Measurable (fun ω : ι → ℕ → ℝ ↦ (pbUrnTime m x₀ c.length ω : ℝ)) :=
    measurable_subtype_coe.comp (measurable_pbUrnTime m x₀ c.length)
  exact h1.sub h2

private lemma measurable_stageTail {ι : Type*} (x₀ : ι → ℕ) (c : List {i : ι // 0 < x₀ i}) :
    Measurable (stageTail x₀ c) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
    (measurable_pi_apply (listCounts c i + 1 + j)).comp (measurable_pi_apply i.1)

private lemma restrict_map_stageRem_stageTail {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ i, 0 < m i) (x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (c : List {i : ι // 0 < x₀ i}) :
    ((pbUrnMeasure ι).restrict (winPrefix m x₀ hpos c)).map
        (fun ω ↦ (stageRem m x₀ c ω, stageTail x₀ c ω)) =
      stageWeight m x₀ c •
        ((Measure.pi fun i : {i : ι // 0 < x₀ i} ↦ expMeasure (stageRate m x₀ c i)).prod
          (Measure.pi fun _ : {i : ι // 0 < x₀ i} ↦ pbProb)) := by
  classical
  induction c using List.reverseRecOn with
  | nil =>
    let _ : ∀ i : {i : ι // 0 < x₀ i}, IsProbabilityMeasure (expMeasure (stageRate m x₀ [] i)) :=
      fun i ↦ isProbabilityMeasure_expMeasure (stageRate_pos m x₀ [] i)
    have hwin0 : winPrefix m x₀ hpos [] = Set.univ := by ext ω; simp [winPrefix]
    rw [hwin0, Measure.restrict_univ, stageWeight_nil, one_smul]
    have hae_rem :
        (fun ω : ι → ℕ → ℝ ↦ (stageRem m x₀ [] ω, stageTail x₀ [] ω)) =ᵐ[pbUrnMeasure ι]
        fun ω ↦ (fun i : {i : ι // 0 < x₀ i} ↦ ω i.1 0 / (x₀ i.1 : ℝ),
          fun i : {i : ι // 0 < x₀ i} ↦ fun j ↦ ω i.1 (j + 1)) := by
      filter_upwards [ae_regular_pbUrnClocks hm x₀] with ω ⟨h1, _, _⟩
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
      · have hpos0 : 0 ≤ ω i.1 0 := (h1 i.1 i.2 0).le
        have hden : (0 : ℝ) < x₀ i.1 := by exact_mod_cast i.2
        simp only [stageRem, listCounts_nil, List.length_nil, pbUrnTime_zero, NNReal.coe_zero,
          sub_zero, zero_add, pbArrival_succ, pbArrival_zero]
        rw [coe_pbWait_of_nonneg hden (by exact_mod_cast hm i.1) 0 hpos0]
        simp
      · simp [stageTail, listCounts_nil, add_comm]
    rw [Measure.map_congr hae_rem]
    have hproj : (pbUrnMeasure ι).map (fun (ω : ι → ℕ → ℝ) (i : {i : ι // 0 < x₀ i}) ↦ ω i.1) =
        Measure.pi fun _ : {i : ι // 0 < x₀ i} ↦ pbProb := by
      rw [pbUrnMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Subtype.val_injective,
        Measure.infinitePi_eq_pi]
    have hcomp_eq : (fun (ω : ι → ℕ → ℝ) ↦
          (fun i : {i : ι // 0 < x₀ i} ↦ ω i.1 0 / (x₀ i.1 : ℝ),
            fun i : {i : ι // 0 < x₀ i} ↦ fun j ↦ ω i.1 (j + 1))) =
        (fun x : {i : ι // 0 < x₀ i} → (ℕ → ℝ) ↦
          (fun i ↦ x i 0 / (x₀ i.1 : ℝ), fun i j ↦ x i (j + 1))) ∘
          (fun ω (i : {i : ι // 0 < x₀ i}) ↦ ω i.1) := rfl
    have hm1 : Measurable (fun x : {i : ι // 0 < x₀ i} → (ℕ → ℝ) ↦
        (fun i ↦ x i 0 / (x₀ i.1 : ℝ), fun i j ↦ x i (j + 1))) := by fun_prop
    rw [hcomp_eq, ← Measure.map_map hm1 (by fun_prop), hproj]
    have hsplit : ∀ i : {i : ι // 0 < x₀ i},
        pbProb.map (fun s : ℕ → ℝ ↦ (s 0 / (x₀ i.1 : ℝ), fun j ↦ s (j + 1))) =
          (expMeasure (stageRate m x₀ [] i)).prod pbProb := fun i ↦ by
      have hsr : stageRate m x₀ [] i = (x₀ i.1 : ℝ) := by simp [stageRate, listCounts_nil]
      rw [hsr]
      exact pbProb_map_scale_head_tail (by exact_mod_cast i.2)
    have : IsFiniteMeasure ((Measure.pi fun _ : {i : ι // 0 < x₀ i} ↦ pbProb).map
        (fun x ↦ (fun i ↦ x i 0 / (x₀ i.1 : ℝ), fun i j ↦ x i (j + 1)))) := inferInstance
    refine ext_pi_prod_pi fun s t hs ht ↦ ?_
    have hs_box : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    have ht_box : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
    rw [Measure.map_apply hm1 (hs_box.prod ht_box), Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hpre : (fun x : {i : ι // 0 < x₀ i} → (ℕ → ℝ) ↦
          (fun i ↦ x i 0 / (x₀ i.1 : ℝ), fun i j ↦ x i (j + 1))) ⁻¹'
            (Set.univ.pi s ×ˢ Set.univ.pi t) =
        Set.univ.pi fun i ↦ (fun r : ℕ → ℝ ↦ (r 0 / (x₀ i.1 : ℝ), fun j ↦ r (j + 1))) ⁻¹'
          (s i ×ˢ t i) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [hpre, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (by fun_prop) ((hs i).prod (ht i)), hsplit i, Measure.prod_prod]
  | append_singleton c i₀ ih =>
    let r : {i : ι // 0 < x₀ i} → ℝ := stageRate m x₀ c
    let r' : {i : ι // 0 < x₀ i} → ℝ := stageRate m x₀ (c ++ [i₀])
    have hr_pos : ∀ j, 0 < r j := stageRate_pos m x₀ c
    have hr'_pos : ∀ j, 0 < r' j := stageRate_pos m x₀ (c ++ [i₀])
    let _ : ∀ j, IsProbabilityMeasure (expMeasure (r j)) := fun j ↦
      isProbabilityMeasure_expMeasure (hr_pos j)
    let _ : ∀ j, IsProbabilityMeasure (expMeasure (r' j)) := fun j ↦
      isProbabilityMeasure_expMeasure (hr'_pos j)
    let g : (ι → ℕ → ℝ) → ({i : ι // 0 < x₀ i} → ℝ) × ({i : ι // 0 < x₀ i} → ℕ → ℝ) :=
      fun ω ↦ (stageRem m x₀ c ω, stageTail x₀ c ω)
    let g' : (ι → ℕ → ℝ) → ({i : ι // 0 < x₀ i} → ℝ) × ({i : ι // 0 < x₀ i} → ℕ → ℝ) :=
      fun ω ↦ (stageRem m x₀ (c ++ [i₀]) ω, stageTail x₀ (c ++ [i₀]) ω)
    have hg_m : Measurable g := (measurable_stageRem m x₀ c).prodMk (measurable_stageTail x₀ c)
    let E_u : Set ({i : ι // 0 < x₀ i} → ℝ) := {u | ∀ j, j ≠ i₀ → u i₀ < u j}
    let E : Set (({i : ι // 0 < x₀ i} → ℝ) × ({i : ι // 0 < x₀ i} → ℕ → ℝ)) := E_u ×ˢ Set.univ
    have hEu_eq : E_u = ⋂ j : {i : ι // 0 < x₀ i}, ⋂ (_ : j ≠ i₀), {u | u i₀ < u j} := by
      ext u; simp [E_u]
    have hEu_meas : MeasurableSet E_u := hEu_eq ▸ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply i₀) (measurable_pi_apply j)
    have hE_meas : MeasurableSet E := hEu_meas.prod MeasurableSet.univ
    let stepMap : ({i : ι // 0 < x₀ i} → ℝ) × ({i : ι // 0 < x₀ i} → ℕ → ℝ) →
        ({i : ι // 0 < x₀ i} → ℝ) × ({i : ι // 0 < x₀ i} → ℕ → ℝ) := fun p ↦
      (fun j ↦ if j = i₀ then p.2 i₀ 0 / r' i₀ else p.1 j - p.1 i₀,
       fun j n ↦ if j = i₀ then p.2 i₀ (n + 1) else p.2 j n)
    have hstep_m : Measurable stepMap := by
      refine (measurable_pi_iff.2 fun j ↦ ?_).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun n ↦ ?_)
      · by_cases hj : j = i₀
        · simp only [hj, ↓reduceIte]
          exact ((measurable_pi_apply 0).comp
            ((measurable_pi_apply i₀).comp measurable_snd)).div_const _
        · simp only [hj, ↓reduceIte]
          exact ((measurable_pi_apply j).comp measurable_fst).sub
            ((measurable_pi_apply i₀).comp measurable_fst)
      · by_cases hj : j = i₀
        · simp only [hj, ↓reduceIte]
          exact (measurable_pi_apply (n + 1)).comp ((measurable_pi_apply i₀).comp measurable_snd)
        · simp only [hj, ↓reduceIte]
          exact (measurable_pi_apply n).comp ((measurable_pi_apply j).comp measurable_snd)
    have hpre_win : winPrefix m x₀ hpos (c ++ [i₀]) =ᵐ[pbUrnMeasure ι]
        (g ⁻¹' E) ∩ winPrefix m x₀ hpos c := by
      filter_upwards [ae_regular_pbUrnClocks hm x₀] with ω ⟨_, _, h3⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, E,
        E_u, Set.mem_ofPred_eq, g]
      constructor
      · intro hω'
        have hωc : ω ∈ winPrefix m x₀ hpos c := fun r hr ↦ by
          have hr' : r < (c ++ [i₀]).length := by simp; omega
          simpa [List.getElem_append_left hr] using hω' r hr'
        have hwin_eq : pbUrnWinner m x₀ hpos c.length ω = i₀.1 := by
          have hlen : c.length < (c ++ [i₀]).length := by simp
          simpa using hω' c.length hlen
        have hcnt_c := pbUrnCounts_eq_listCounts_of_mem_winPrefix hpos hωc
        refine ⟨fun j hj ↦ ?_, hωc⟩
        have hne_i₀ : j.1 ≠ i₀.1 := fun heq ↦ hj (Subtype.ext heq)
        have hle : pbArrival (x₀ i₀.1) (m i₀.1) (listCounts c i₀ + 1) (ω i₀.1) ≤
            pbArrival (x₀ j.1) (m j.1) (listCounts c j + 1) (ω j.1) := by
          have hle' := pbArrival_pbUrnWinner_le m x₀ hpos c.length ω j.2
          rw [hwin_eq, hcnt_c i₀, hcnt_c j] at hle'
          exact hle'
        have hne_arr := h3 i₀.1 j.1 i₀.2 j.2 hne_i₀.symm (listCounts c i₀) (listCounts c j)
        have hlt_arr : (pbArrival (x₀ i₀.1) (m i₀.1) (listCounts c i₀ + 1) (ω i₀.1) : ℝ) <
            (pbArrival (x₀ j.1) (m j.1) (listCounts c j + 1) (ω j.1) : ℝ) := by
          exact_mod_cast lt_of_le_of_ne hle hne_arr
        simp only [stageRem]; linarith
      · rintro ⟨hlt, hωc⟩ r hr
        simp only [List.length_append, List.length_singleton] at hr
        rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr_lt | rfl
        · simpa [List.getElem_append_left hr_lt] using hωc r hr_lt
        · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          have hcnt_c := pbUrnCounts_eq_listCounts_of_mem_winPrefix hpos hωc
          refine eq_pbUrnWinner_of_strict m x₀ hpos c.length ω i₀.2 fun k hk hne ↦ ?_
          have hne_sub : (⟨k, hk⟩ : {i : ι // 0 < x₀ i}) ≠ i₀ := fun heq ↦
            hne (congrArg Subtype.val heq)
          have hlt_k := hlt ⟨k, hk⟩ hne_sub
          simp only [stageRem] at hlt_k
          have hlt_nn : pbArrival (x₀ i₀.1) (m i₀.1) (listCounts c i₀ + 1) (ω i₀.1) <
              pbArrival (x₀ k) (m k) (listCounts c ⟨k, hk⟩ + 1) (ω k) := by
            exact_mod_cast (by linarith :
              (pbArrival (x₀ i₀.1) (m i₀.1) (listCounts c i₀ + 1) (ω i₀.1) : ℝ) <
              (pbArrival (x₀ k) (m k) (listCounts c ⟨k, hk⟩ + 1) (ω k) : ℝ))
          rwa [hcnt_c i₀, hcnt_c ⟨k, hk⟩]
    have hg'_ae : ∀ᵐ ω ∂((pbUrnMeasure ι).restrict (winPrefix m x₀ hpos (c ++ [i₀]))),
        g' ω = stepMap (g ω) := by
      rw [ae_restrict_iff' (measurableSet_winPrefix m x₀ hpos (c ++ [i₀]))]
      filter_upwards [ae_regular_pbUrnClocks hm x₀] with ω ⟨h1, _, _⟩ hω'
      have hωc : ω ∈ winPrefix m x₀ hpos c := fun r hr ↦ by
        have hr' : r < (c ++ [i₀]).length := by simp; omega
        simpa [List.getElem_append_left hr] using hω' r hr'
      have hwin_eq : pbUrnWinner m x₀ hpos c.length ω = i₀.1 := by
        have hlen : c.length < (c ++ [i₀]).length := by simp
        simpa using hω' c.length hlen
      have hcnt_c := pbUrnCounts_eq_listCounts_of_mem_winPrefix hpos hωc
      have htau_succ : (pbUrnTime m x₀ (c ++ [i₀]).length ω : ℝ) =
          (pbArrival (x₀ i₀.1) (m i₀.1) (listCounts c i₀ + 1) (ω i₀.1) : ℝ) := by
        have ht := pbUrnTime_succ m x₀ hpos c.length ω
        rw [hwin_eq, hcnt_c i₀] at ht
        simpa using congrArg NNReal.toReal ht
      refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ funext fun n ↦ ?_)
      · simp only [g', g, stepMap, stageRem, htau_succ]
        by_cases hj : j = i₀
        · rw [hj]
          simp only [↓reduceIte, listCounts_concat_self]
          rw [pbArrival_succ, NNReal.coe_add, add_sub_cancel_left]
          have hden : 0 < (x₀ i₀.1 : ℝ) + ((listCounts c i₀ + 1 : ℕ) : ℝ) * (m i₀.1 : ℝ) := by
            have : (0 : ℝ) < x₀ i₀.1 := by exact_mod_cast i₀.2
            positivity
          rw [pbWait_def, Real.coe_toNNReal _ (div_nonneg (h1 i₀.1 i₀.2 _).le hden.le)]
          simp only [stageTail, r', stageRate, listCounts_concat_self, Nat.cast_add, Nat.cast_one,
            add_zero]
        · simp only [hj, ↓reduceIte, listCounts_concat_of_ne c hj]
          ring
      · simp only [g', g, stepMap, stageTail]
        by_cases hj : j = i₀
        · rw [hj]; simp only [↓reduceIte, listCounts_concat_self]; congr 1; omega
        · simp only [hj, ↓reduceIte, listCounts_concat_of_ne c hj]
    have hrest_eq : (pbUrnMeasure ι).restrict (winPrefix m x₀ hpos (c ++ [i₀])) =
        ((pbUrnMeasure ι).restrict (winPrefix m x₀ hpos c)).restrict (g ⁻¹' E) := by
      rw [Measure.restrict_congr_set hpre_win, Measure.restrict_restrict (hg_m hE_meas)]
    have hmap_restrict :
        (((pbUrnMeasure ι).restrict (winPrefix m x₀ hpos c)).restrict (g ⁻¹' E)).map g =
        (((pbUrnMeasure ι).restrict (winPrefix m x₀ hpos c)).map g).restrict E := by
      ext S hS
      rw [Measure.map_apply hg_m hS, Measure.restrict_apply (hg_m hS),
        Measure.restrict_apply' hE_meas, Measure.map_apply hg_m (hS.inter hE_meas),
        Set.preimage_inter]
    rw [Measure.map_congr hg'_ae, hrest_eq]
    change (((pbUrnMeasure ι).restrict (winPrefix m x₀ hpos c)).restrict
      (g ⁻¹' E)).map (stepMap ∘ g) = _
    rw [← Measure.map_map hstep_m hg_m, hmap_restrict, ih]
    rw [Measure.restrict_smul, Measure.map_smul _ hstep_m.aemeasurable, stageWeight_concat,
      mul_smul]
    congr 1
    have hprod_restrict : ((Measure.pi fun i : {i : ι // 0 < x₀ i} ↦ expMeasure (r i)).prod
        (Measure.pi fun _ : {i : ι // 0 < x₀ i} ↦ pbProb)).restrict E =
        ((Measure.pi fun i : {i : ι // 0 < x₀ i} ↦ expMeasure (r i)).restrict E_u).prod
          (Measure.pi fun _ : {i : ι // 0 < x₀ i} ↦ pbProb) :=
      (Measure.restrict_prod_eq_prod_univ E_u).symm
    rw [hprod_restrict]
    let μrem : Measure ({i : ι // 0 < x₀ i} → ℝ) :=
      (Measure.pi fun i : {i : ι // 0 < x₀ i} ↦ expMeasure (r i)).restrict E_u
    let μtail : Measure ({i : ι // 0 < x₀ i} → ℕ → ℝ) :=
      Measure.pi fun _ : {i : ι // 0 < x₀ i} ↦ pbProb
    have _ : IsFiniteMeasure μrem := inferInstance
    have _ : IsProbabilityMeasure μtail := inferInstance
    have hsplit_tail : MeasurePreserving (piSplitAtEquiv i₀ (ℕ → ℝ)) μtail
        (pbProb.prod (Measure.pi fun _ : {j : {i : ι // 0 < x₀ i} // j ≠ i₀} ↦ pbProb)) :=
      TauCeti.measurePreserving_piSplitAt (fun _ : {i : ι // 0 < x₀ i} ↦ pbProb) i₀
    let νrem_rest : Measure ({j : {i : ι // 0 < x₀ i} // j ≠ i₀} → ℝ) :=
      μrem.map fun u j ↦ u j.1 - u i₀
    have hrem_eq : νrem_rest =
        ENNReal.ofReal (r i₀ / ∑ j : {i : ι // 0 < x₀ i}, r j) •
          Measure.pi fun j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀} ↦ expMeasure (r j.1) :=
      map_restrict_pi_expMeasure_competing hr_pos i₀
    have htail_i0 : pbProb.map (fun s : ℕ → ℝ ↦ (s 0 / r' i₀, fun n ↦ s (n + 1))) =
        (expMeasure (r' i₀)).prod pbProb :=
      pbProb_map_scale_head_tail (hr'_pos i₀)
    have : IsFiniteMeasure ((μrem.prod μtail).map stepMap) := inferInstance
    refine ext_pi_prod_pi fun s t hs ht ↦ ?_
    have hs_box : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
    have ht_box : MeasurableSet (Set.univ.pi t) := MeasurableSet.univ_pi ht
    rw [Measure.map_apply hstep_m (hs_box.prod ht_box), smul_apply, smul_eq_mul,
      Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    have hpre_step : stepMap ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
        ((fun u : {i : ι // 0 < x₀ i} → ℝ ↦
            fun j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀} ↦ u j.1 - u i₀) ⁻¹'
            (Set.univ.pi fun j ↦ s j.1)) ×ˢ
          ((piSplitAtEquiv i₀ (ℕ → ℝ)) ⁻¹'
            (((fun r₀ : ℕ → ℝ ↦ (r₀ 0 / r' i₀, fun n ↦ r₀ (n + 1))) ⁻¹' (s i₀ ×ˢ t i₀)) ×ˢ
              (Set.univ.pi fun j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀} ↦ t j.1))) := by
      ext ⟨u, v⟩
      have hsp_v : (piSplitAtEquiv i₀ (ℕ → ℝ)) v = (v i₀, fun j ↦ v j.1) := rfl
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies, stepMap,
        hsp_v]
      change (∀ j, (if j = i₀ then v i₀ 0 / r' i₀ else u j - u i₀) ∈ s j) ∧
          (∀ j, (fun n ↦ if j = i₀ then v i₀ (n + 1) else v j n) ∈ t j) ↔
        (∀ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, u j.1 - u i₀ ∈ s j.1) ∧
          ((v i₀ 0 / r' i₀ ∈ s i₀ ∧ (fun n ↦ v i₀ (n + 1)) ∈ t i₀) ∧
            ∀ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, v j.1 ∈ t j.1)
      constructor
      · rintro ⟨hu, hv⟩
        exact ⟨fun j ↦ by simpa [j.2] using hu j.1,
          ⟨⟨by simpa using hu i₀, by simpa using hv i₀⟩, fun j ↦ by simpa [j.2] using hv j.1⟩⟩
      · rintro ⟨hu, ⟨⟨hv1, hv2⟩, hv_rest⟩⟩
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
        · by_cases hj : j = i₀
          · rw [hj]; simpa [hj] using hv1
          · simpa [hj] using hu ⟨j, hj⟩
        · by_cases hj : j = i₀
          · rw [hj]; simpa [hj] using hv2
          · simpa [hj] using hv_rest ⟨j, hj⟩
    have hm_diff : Measurable fun u : {i : ι // 0 < x₀ i} → ℝ ↦
        fun j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀} ↦ u j.1 - u i₀ := by fun_prop
    have hm_i0 : Measurable fun r₀ : ℕ → ℝ ↦ (r₀ 0 / r' i₀, fun n ↦ r₀ (n + 1)) := by fun_prop
    rw [hpre_step, Measure.prod_prod,
      ← Measure.map_apply hm_diff (MeasurableSet.univ_pi fun j ↦ hs j.1)]
    change νrem_rest (Set.univ.pi fun j ↦ s j.1) * _ = _
    rw [hrem_eq, smul_apply, smul_eq_mul, Measure.pi_pi]
    have htail_pre : μtail ((piSplitAtEquiv i₀ (ℕ → ℝ)) ⁻¹'
        (((fun r₀ : ℕ → ℝ ↦ (r₀ 0 / r' i₀, fun n ↦ r₀ (n + 1))) ⁻¹' (s i₀ ×ˢ t i₀)) ×ˢ
          Set.univ.pi fun j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀} ↦ t j.1)) =
        expMeasure (r' i₀) (s i₀) * pbProb (t i₀) *
          ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, pbProb (t j.1) := by
      rw [hsplit_tail.measure_preimage (((hm_i0 ((hs i₀).prod (ht i₀))).prod
          (MeasurableSet.univ_pi fun j ↦ ht j.1)).nullMeasurableSet),
        Measure.prod_prod, ← Measure.map_apply hm_i0 ((hs i₀).prod (ht i₀)), htail_i0,
        Measure.prod_prod, Measure.pi_pi]
    rw [htail_pre]
    have hprod_s : expMeasure (r' i₀) (s i₀) *
        ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, expMeasure (r j.1) (s j.1) =
        ∏ j : {i : ι // 0 < x₀ i}, expMeasure (r' j) (s j) := by
      have hne_eq : ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, expMeasure (r j.1) (s j.1) =
          ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, expMeasure (r' j.1) (s j.1) :=
        Finset.prod_congr rfl fun j _ ↦ by
          simp [r, r', stageRate, listCounts_concat_of_ne c j.2]
      rw [hne_eq]
      exact prod_split_at i₀ (fun j ↦ expMeasure (r' j) (s j))
    have hprod_t : pbProb (t i₀) * ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, pbProb (t j.1) =
        ∏ j : {i : ι // 0 < x₀ i}, pbProb (t j) :=
      prod_split_at i₀ (fun j ↦ pbProb (t j))
    calc (ENNReal.ofReal (r i₀ / ∑ j, r j) *
            ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, expMeasure (r j.1) (s j.1)) *
          (expMeasure (r' i₀) (s i₀) * pbProb (t i₀) *
            ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, pbProb (t j.1))
        = ENNReal.ofReal (r i₀ / ∑ j, r j) *
            ((expMeasure (r' i₀) (s i₀) *
                ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, expMeasure (r j.1) (s j.1)) *
              (pbProb (t i₀) * ∏ j : {j : {i : ι // 0 < x₀ i} // j ≠ i₀}, pbProb (t j.1))) := by
            ring
      _ = ENNReal.ofReal (r i₀ / ∑ j, r j) *
            ((∏ j, expMeasure (r' j) (s j)) * ∏ j, pbProb (t j)) := by
            rw [hprod_s, hprod_t]

private lemma pbUrnMeasure_winPrefix {ι : Type*} [Fintype ι] {m : ι → ℕ}
    (hm : ∀ i, 0 < m i) (x₀ : ι → ℕ) (hpos : ∃ i, 0 < x₀ i)
    (c : List {i : ι // 0 < x₀ i}) :
    pbUrnMeasure ι (winPrefix m x₀ hpos c) = stageWeight m x₀ c := by
  let _ : ∀ j : {i : ι // 0 < x₀ i}, IsProbabilityMeasure (expMeasure (stageRate m x₀ c j)) :=
    fun j ↦ isProbabilityMeasure_expMeasure (stageRate_pos m x₀ c j)
  have heval := congrArg (fun μ : Measure _ ↦ μ Set.univ)
    (restrict_map_stageRem_stageTail hm x₀ hpos c)
  have hm_pair : Measurable fun ω ↦ (stageRem m x₀ c ω, stageTail x₀ c ω) :=
    (measurable_stageRem m x₀ c).prodMk (measurable_stageTail x₀ c)
  rw [Measure.map_apply hm_pair MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, smul_apply, smul_eq_mul,
    measure_univ, mul_one] at heval
  exact heval

private noncomputable def walkStatesList {ι : Type*} (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) : ℕ → ι → ℕ
  | 0 => x₀
  | r + 1 =>
    if hr : r < c.length then polyaAdd m (walkStatesList m x₀ c r) c[r].1
    else walkStatesList m x₀ c r

private lemma walkStatesList_zero {ι : Type*} (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) : walkStatesList m x₀ c 0 = x₀ := rfl

private lemma walkStatesList_succ_of_lt {ι : Type*} (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) {r : ℕ} (hr : r < c.length) :
    walkStatesList m x₀ c (r + 1) = polyaAdd m (walkStatesList m x₀ c r) c[r].1 := by
  simp [walkStatesList, hr]

private lemma walkStatesList_append_cast {ι : Type*} (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) (i₀ : {i : ι // 0 < x₀ i}) {r : ℕ} (hr : r ≤ c.length) :
    walkStatesList m x₀ (c ++ [i₀]) r = walkStatesList m x₀ c r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hr_lt : r < c.length := hr
    have hr_app : r < (c ++ [i₀]).length := by simp; omega
    rw [walkStatesList_succ_of_lt m x₀ (c ++ [i₀]) hr_app, walkStatesList_succ_of_lt m x₀ c hr_lt,
      ih hr_lt.le, List.getElem_append_left hr_lt]

private lemma walkStatesList_append_last {ι : Type*} (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) (i₀ : {i : ι // 0 < x₀ i}) :
    walkStatesList m x₀ (c ++ [i₀]) (c.length + 1) =
      polyaAdd m (walkStatesList m x₀ c c.length) i₀.1 := by
  have hlt : c.length < (c ++ [i₀]).length := by simp
  rw [walkStatesList_succ_of_lt m x₀ (c ++ [i₀]) hlt, walkStatesList_append_cast _ _ _ _ le_rfl]
  simp

private lemma walkStatesList_eq_add_listCounts {ι : Type*} (m x₀ : ι → ℕ)
    (c : List {i : ι // 0 < x₀ i}) (i : ι) :
    walkStatesList m x₀ c c.length i =
      x₀ i + (if hi : 0 < x₀ i then listCounts c ⟨i, hi⟩ else 0) * m i := by
  induction c using List.reverseRecOn with
  | nil => simp [walkStatesList, listCounts_nil]
  | append_singleton c i₀ ih =>
    simp only [List.length_append, List.length_singleton]
    rw [walkStatesList_append_last]
    by_cases hii₀ : i = i₀.1
    · subst hii₀
      rw [polyaAdd_self, ih, dite_eq_left i₀.2, dite_eq_left i₀.2, listCounts_concat_self]
      ring
    · rw [polyaAdd_of_ne _ _ hii₀, ih]
      by_cases hi : 0 < x₀ i
      · have hne : (⟨i, hi⟩ : {j : ι // 0 < x₀ j}) ≠ i₀ := fun heq ↦ hii₀ (congrArg Subtype.val heq)
        simp [hi, listCounts_concat_of_ne c hne]
      · simp [hi]

private lemma pbUrnState_eq_walkStatesList_of_mem_winPrefix {ι : Type*} [Fintype ι]
    {m x₀ : ι → ℕ} (hpos : ∃ i, 0 < x₀ i) {c : List {i : ι // 0 < x₀ i}}
    {ω : ι → ℕ → ℝ} (hω : ω ∈ winPrefix m x₀ hpos c) (r : ℕ) (hr : r ≤ c.length) :
    pbUrnState m x₀ r ω = walkStatesList m x₀ c r := by
  induction r with
  | zero => simp [walkStatesList_zero]
  | succ r ih =>
    have hr_lt : r < c.length := hr
    rw [pbUrnState_succ m x₀ hpos r ω, ih hr_lt.le, walkStatesList_succ_of_lt m x₀ c hr_lt,
      hω r hr_lt]

/-- **Main embedding law equivalence**: for any finite colour type `ι`, positive replacement
weights `m`, and initial composition `x₀`, the embedded pure-birth state sequence
`n ↦ pbUrnState m x₀ n ω` has path law `polyaUrnLaw m x₀` under `pbUrnMeasure ι`. -/
theorem hasLaw_pbUrnState {ι : Type*} [Fintype ι] {m : ι → ℕ} (hm : ∀ i, 0 < m i)
    (x₀ : ι → ℕ) :
    HasLaw (fun ω n ↦ pbUrnState m x₀ n ω) (polyaUrnLaw m x₀) (pbUrnMeasure ι) := by
  classical
  let _ : Countable (ι → ℕ) := inferInstance
  let _ : MeasurableSingletonClass (ι → ℕ) := ⟨fun x ↦ (Set.to_countable _).measurableSet⟩
  rw [polyaUrnLaw_def,
    TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      (Measure.dirac x₀) (polyaUrnKernel m)
      (fun n ↦ (measurable_pbUrnState m x₀ n).aemeasurable)]
  intro n w
  have hpre_w : TauCeti.Probability.prefixLaw (pbUrnMeasure ι)
      (fun n ω ↦ pbUrnState m x₀ n ω) (n + 1) {w} =
      pbUrnMeasure ι {ω | ∀ j : Fin (n + 1), pbUrnState m x₀ j.1 ω = w j} := by
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_apply (measurable_pi_iff.2 fun j ↦ measurable_pbUrnState m x₀ j.1)
        (measurableSet_singleton w)]
    congr 1; ext ω; simp [funext_iff]
  rw [hpre_w]
  by_cases hpos : ∃ i, 0 < x₀ i
  · by_cases hex : ∃ c : List {i : ι // 0 < x₀ i}, c.length = n ∧
        ∀ j : Fin (n + 1), walkStatesList m x₀ c j.1 = w j
    · obtain ⟨c, hlen, hcw⟩ := hex
      have hset_eq : {ω : ι → ℕ → ℝ | ∀ j : Fin (n + 1), pbUrnState m x₀ j.1 ω = w j} =
          winPrefix m x₀ hpos c := by
        ext ω
        simp only [Set.mem_ofPred_eq, winPrefix]
        constructor
        · intro hω r hr
          have hrn : r < n := hlen ▸ hr
          have hs1 : pbUrnState m x₀ r ω = walkStatesList m x₀ c r := by
            rw [hω ⟨r, by omega⟩, hcw ⟨r, by omega⟩]
          have hs2 : pbUrnState m x₀ (r + 1) ω = walkStatesList m x₀ c (r + 1) := by
            rw [hω ⟨r + 1, by omega⟩, hcw ⟨r + 1, by omega⟩]
          have hstep_w := pbUrnState_succ m x₀ hpos r ω
          rw [hs1, hs2, walkStatesList_succ_of_lt m x₀ c hr] at hstep_w
          exact eq_of_polyaAdd_eq hm hstep_w.symm
        · intro hω j
          rw [← hcw j]
          exact pbUrnState_eq_walkStatesList_of_mem_winPrefix hpos hω j.1
            ((Nat.le_of_lt_succ j.2).trans hlen.ge)
      rw [hset_eq, pbUrnMeasure_winPrefix hm x₀ hpos c]
      have hw0 : w 0 = x₀ := by simpa [walkStatesList_zero] using (hcw 0).symm
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_mem (Set.mem_singleton_iff.2 hw0.symm), Pi.one_apply, one_mul]
      clear hset_eq hpre_w
      induction c using List.reverseRecOn generalizing n with
      | nil =>
        simp only [List.length_nil] at hlen; subst hlen; simp [stageWeight_nil]
      | append_singleton c i₀ ih =>
        simp only [List.length_append, List.length_singleton] at hlen
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨c.length, hlen.symm⟩
        have hlen' : c.length = n' := by omega
        let w' : Fin (n' + 1) → ι → ℕ := fun j ↦ w j.castSucc
        have hcw' : ∀ j : Fin (n' + 1), walkStatesList m x₀ c j.1 = w' j := fun j ↦ by
          dsimp only [w']
          rw [← hcw j.castSucc, Fin.val_castSucc,
            walkStatesList_append_cast _ _ _ _ ((Nat.le_of_lt_succ j.2).trans hlen'.ge)]
        rw [stageWeight_concat, ih n' w' hlen' hcw' hw0, Fin.prod_univ_castSucc]
        congr 1
        have hstep_eq : w (Fin.last n').castSucc = walkStatesList m x₀ c c.length := by
          have hfin : (Fin.last n').castSucc = ⟨c.length, by omega⟩ := by
            ext; simp [hlen']
          rw [hfin, ← hcw ⟨c.length, by omega⟩, walkStatesList_append_cast _ _ _ _ le_rfl]
        have hlast2 : w (Fin.last n').succ =
            polyaAdd m (walkStatesList m x₀ c c.length) i₀.1 := by
          have hfin : (Fin.last n').succ = ⟨c.length + 1, by omega⟩ := by
            ext; simp [hlen']
          rw [hfin, ← hcw ⟨c.length + 1, by omega⟩]
          exact walkStatesList_append_last m x₀ c i₀
        have hsum_ne : ∑ j : ι, walkStatesList m x₀ c c.length j ≠ 0 := by
          have hle_i₀ : x₀ i₀.1 ≤ walkStatesList m x₀ c c.length i₀.1 := by
            rw [walkStatesList_eq_add_listCounts]; omega
          have hsum_ge := Finset.single_le_sum
            (fun j _ ↦ Nat.zero_le (walkStatesList m x₀ c c.length j)) (Finset.mem_univ i₀.1)
          have hi0p : 0 < x₀ i₀.1 := i₀.2
          omega
        rw [polyaUrnKernel_apply_singleton, hstep_eq, hlast2,
          polyaUrnStepPMF_polyaAdd hm hsum_ne i₀.1]
        have hnum : (walkStatesList m x₀ c c.length i₀.1 : ℝ) = stageRate m x₀ c i₀ := by
          rw [walkStatesList_eq_add_listCounts, dite_eq_left i₀.2]
          push_cast; rfl
        have hden : (∑ j : ι, (walkStatesList m x₀ c c.length j : ℝ)) =
            ∑ j : {i : ι // 0 < x₀ i}, stageRate m x₀ c j := by
          have hsplit := Fintype.sum_subtype_add_sum_subtype (fun j : ι ↦ 0 < x₀ j)
            fun j ↦ (walkStatesList m x₀ c c.length j : ℝ)
          have hzero_sum :
              ∑ j : {j : ι // ¬ 0 < x₀ j}, (walkStatesList m x₀ c c.length j.1 : ℝ) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              rw [walkStatesList_eq_add_listCounts, dite_eq_right j.2]
              simp [Nat.eq_zero_of_not_pos j.2]
          rw [hzero_sum, add_zero] at hsplit
          rw [← hsplit]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [walkStatesList_eq_add_listCounts, dite_eq_left j.2]
          push_cast; rfl
        have hden_pos : 0 < ∑ j : {i : ι // 0 < x₀ i}, stageRate m x₀ c j :=
          Finset.sum_pos (fun j _ ↦ stageRate_pos m x₀ c j) (Finset.univ_nonempty_iff.2 ⟨i₀⟩)
        rw [ENNReal.ofReal_div_of_pos hden_pos, ← hnum, ← hden]
        have hsum_cast : ((∑ j : ι, walkStatesList m x₀ c c.length j : ℕ) : ℝ) =
            ∑ j : ι, (walkStatesList m x₀ c c.length j : ℝ) := by push_cast; rfl
        rw [ENNReal.ofReal_natCast, ← hsum_cast, ENNReal.ofReal_natCast]
    · have hemp : {ω : ι → ℕ → ℝ | ∀ j : Fin (n + 1), pbUrnState m x₀ j.1 ω = w j} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hω
        apply hex
        let c : List {i : ι // 0 < x₀ i} :=
          List.ofFn fun r : Fin n ↦
            ⟨pbUrnWinner m x₀ hpos r.1 ω, pbUrnWinner_pos m x₀ hpos r.1 ω⟩
        refine ⟨c, by simp [c], fun j ↦ ?_⟩
        rw [← hω j]
        have hind : ∀ k : ℕ, k ≤ n → pbUrnState m x₀ k ω = walkStatesList m x₀ c k := by
          intro k hk
          induction k with
          | zero => simp [walkStatesList_zero]
          | succ k ihk =>
            have hk_lt : k < c.length := by simp [c]; omega
            rw [pbUrnState_succ m x₀ hpos k ω, ihk (Nat.le_of_succ_le hk),
              walkStatesList_succ_of_lt m x₀ c hk_lt]
            simp [c]
        exact (hind j.1 (Nat.le_of_lt_succ j.2)).symm
      rw [hemp, measure_empty]
      symm
      by_contra hne
      have hdir : (Measure.dirac x₀) {w 0} ≠ 0 := left_ne_zero_of_mul hne
      have hprod : (∏ j : Fin n, polyaUrnKernel m (w j.castSucc) {w j.succ}) ≠ 0 :=
        right_ne_zero_of_mul hne
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at hdir
      have hw0 : w 0 = x₀ := by
        by_contra hw0_ne
        have hmem : x₀ ∉ ({w 0} : Set (ι → ℕ)) := fun h ↦
          hw0_ne (Set.mem_singleton_iff.1 h).symm
        rw [Set.indicator_of_notMem hmem] at hdir
        exact hdir rfl
      have hrec : ∀ r : ℕ, (hr : r ≤ n) →
          (∀ j : ι, x₀ j = 0 → w ⟨r, Nat.lt_succ_of_le hr⟩ j = 0) ∧
          (0 < ∑ j : ι, w ⟨r, Nat.lt_succ_of_le hr⟩ j) ∧
          ∃ d : List {i : ι // 0 < x₀ i}, d.length = r ∧
            ∀ s : Fin (r + 1), walkStatesList m x₀ d s.1 = w ⟨s.1, by omega⟩ := by
        intro r
        induction r with
        | zero =>
          intro _
          refine ⟨fun j hj0 ↦ by change w 0 j = 0; rw [hw0]; exact hj0, ?_, [], rfl, fun s ↦ ?_⟩
          · obtain ⟨a, ha0⟩ := hpos
            have hwa : w 0 a = x₀ a := by rw [hw0]
            have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (w 0 j)) (Finset.mem_univ a)
            change 0 < ∑ j, w 0 j; omega
          · have hs0 : s.1 = 0 := Nat.lt_one_iff.1 s.2
            simp [hw0, walkStatesList_zero]
        | succ r ihr =>
          intro hr
          obtain ⟨ih0, ihsum, d, hdlen, hdw⟩ := ihr (Nat.le_of_succ_le hr)
          have hpos_step : polyaUrnStepPMF m (w ⟨r, by omega⟩) (w ⟨r + 1, by omega⟩) ≠ 0 := by
            have h := Finset.prod_ne_zero_iff.1 hprod ⟨r, hr⟩ (Finset.mem_univ _)
            simpa [polyaUrnKernel_apply_singleton] using h
          obtain ⟨i, hi_pos, hi_eq⟩ :=
            exists_polyaAdd_of_polyaUrnStepPMF_ne_zero ihsum.ne' hpos_step
          have hx0i : 0 < x₀ i := by
            by_contra hx0_not
            have hx0_eq : x₀ i = 0 := Nat.eq_zero_of_not_pos hx0_not
            have hwi := ih0 i hx0_eq
            omega
          let i₀ : {k : ι // 0 < x₀ k} := ⟨i, hx0i⟩
          refine ⟨fun j hj0 ↦ ?_, ?_, d ++ [i₀], by simp [hdlen], fun s ↦ ?_⟩
          · have hj_ne : j ≠ i := fun he ↦ by subst he; omega
            rw [congrFun hi_eq j, polyaAdd_of_ne _ _ hj_ne]
            exact ih0 j hj0
          · have hwi : 0 < w ⟨r + 1, by omega⟩ i := by
              rw [congrFun hi_eq i, polyaAdd_self]; omega
            have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (w ⟨r + 1, by omega⟩ j))
              (Finset.mem_univ i)
            omega
          · have hs_le : s.1 ≤ r + 1 := Nat.le_of_lt_succ s.2
            rcases Nat.le_succ_iff.1 hs_le with hs_r | hs_eq
            · rw [walkStatesList_append_cast _ _ _ _ (hdlen ▸ hs_r)]
              exact hdw ⟨s.1, Nat.lt_succ_of_le hs_r⟩
            · have hs_last : s.1 = d.length + 1 := by omega
              have hw_eq : w ⟨s.1, by omega⟩ = w ⟨r + 1, by omega⟩ :=
                congrArg w (Fin.ext hs_eq)
              rw [hw_eq, hs_last, walkStatesList_append_last, hdlen,
                hdw ⟨r, Nat.lt_succ_self r⟩, hi_eq]
      obtain ⟨_, _, c, hclen, hcw⟩ := hrec n le_rfl
      exact hex ⟨c, hclen, hcw⟩
  · have hx0_zero : ∀ i, x₀ i = 0 := fun i ↦ by
      by_contra hnz; exact hpos ⟨i, Nat.pos_of_ne_zero hnz⟩
    have hx0_fun : x₀ = 0 := funext hx0_zero
    have hstate : ∀ ω k, pbUrnState m x₀ k ω = 0 := fun ω k ↦ by
      funext i
      rw [pbUrnState_def, pbUrnCounts_eq_zero_of_all_zero m x₀ hx0_zero k ω, hx0_zero i]
      simp
    by_cases hw : w = 0
    · subst hw
      have huniv : {ω : ι → ℕ → ℝ |
          ∀ j : Fin (n + 1), pbUrnState m x₀ j.1 ω = (0 : Fin (n + 1) → ι → ℕ) j} =
          Set.univ := by
        ext ω; simp [hstate]
      have hzero0 : (0 : Fin (n + 1) → ι → ℕ) 0 = 0 := rfl
      rw [huniv, measure_univ, hx0_fun, hzero0,
        Measure.dirac_apply_of_mem (Set.mem_singleton _), one_mul]
      refine (Finset.prod_eq_one fun j _ ↦ ?_).symm
      rw [polyaUrnKernel_apply_singleton, polyaUrnStepPMF_of_sum_eq_zero m (by simp),
        PMF.pure_apply]
      simp
    · have hemp : {ω : ι → ℕ → ℝ | ∀ j : Fin (n + 1), pbUrnState m x₀ j.1 ω = w j} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h; apply hw; funext j; simpa [hstate] using (h j).symm
      rw [hemp, measure_empty]
      symm
      by_contra hne
      have hdir : (Measure.dirac x₀) {w 0} ≠ 0 := left_ne_zero_of_mul hne
      have hprod : (∏ j : Fin n, polyaUrnKernel m (w j.castSucc) {w j.succ}) ≠ 0 :=
        right_ne_zero_of_mul hne
      rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at hdir
      have hw0 : w 0 = 0 := by
        by_contra hw0_ne
        have hmem : x₀ ∉ ({w 0} : Set (ι → ℕ)) := fun h ↦
          hw0_ne ((Set.mem_singleton_iff.1 h).symm.trans hx0_fun)
        rw [Set.indicator_of_notMem hmem] at hdir
        exact hdir rfl
      have hall0 : ∀ j : Fin (n + 1), w j = 0 := fun j ↦ by
        refine Fin.induction hw0 (fun i ih ↦ ?_) j
        have hstep := Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ _)
        rw [polyaUrnKernel_apply_singleton, ih,
          polyaUrnStepPMF_of_sum_eq_zero m (by simp), PMF.pure_apply] at hstep
        by_contra hne_i; simp [hne_i] at hstep
      exact hw (funext hall0)

end Papers.arxiv_2506_14859

end
