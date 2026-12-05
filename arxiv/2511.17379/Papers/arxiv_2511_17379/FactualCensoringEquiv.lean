module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17379.CondIndepCalculus

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Equivalence of Factual Censoring Independence and History $\overline{\Delta}_k$ Independence

Proves the Section 6 (`newmain.tex:718`) induction-and-monotonicity equivalence showing that
factual sequential conditional independence `CondIndepNonObsFactual` of $\Delta_k$ given
$\overline{\Delta}_{k-1} = 0$ is equivalent to unconditional conditional independence of the entire
observation-termination history $\overline{\Delta}_k$ given $(\overline{\mathbf{L}}_{k-1},
\overline{A}_{k-1}, \overline{Y}_{k-1})$.

## Main declarations

- `Papers.arxiv_2511_17379.condIndepNonObsFactual_iff_histDelta`

## Source correspondence

- `newmain.tex:715-719`: `condIndepNonObsFactual_iff_histDelta` formalizing the displayed
  equivalence "By induction and the monotonicity of $\Delta_k$, (4) is equivalent to
  $(\underline{Y}_k, \underline{\mathbf{L}}_k, \underline{A}_k) \independent \overline{\Delta}_k
  \mid (\overline{\mathbf{L}}_{k-1}, \overline{A}_{k-1}, \overline{Y}_{k-1})$".

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2511_17379

public section

section FactualCensoringEquiv

private lemma condIndepFun_congr_measure {Ω₀ 𝒳 𝒵 : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [StandardBorelSpace Ω₀] {μ₁ μ₂ : Measure Ω₀}
    (hfin₁ : IsFiniteMeasure μ₁) (hfin₂ : IsFiniteMeasure μ₂) (heq : μ₁ = μ₂)
    {m : MeasurableSpace Ω₀} (hm : m ≤ mΩ₀) (X : Ω₀ → 𝒳) (Z : Ω₀ → 𝒵) :
    @CondIndepFun Ω₀ m mΩ₀ _ hm 𝒳 𝒵 _ _ X Z μ₁ hfin₁ ↔
      @CondIndepFun Ω₀ m mΩ₀ _ hm 𝒳 𝒵 _ _ X Z μ₂ hfin₂ := by
  subst heq
  cases Subsingleton.elim hfin₁ hfin₂
  rfl

variable {Ω J : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ℒ 𝒜 : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)] [∀ m, MeasurableSpace (𝒜 m)]

/-- Equivalence between factual sequential conditional independence of $\Delta_k$ given
$\overline{\Delta}_{k-1} = 0$ (`CondIndepNonObsFactual`) and unconditional conditional
independence of the entire censoring history $\overline{\Delta}_k$ given
$(\overline{\mathbf{L}}_{k-1}, \overline{A}_{k-1}, \overline{Y}_{k-1})$ under
`IsMonotoneCensoring C` (`newmain.tex:718`). -/
theorem condIndepNonObsFactual_iff_histDelta [Countable J] {P : Measure Ω} [IsFiniteMeasure P]
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m)) (K : ℕ) :
    CondIndepNonObsFactual P L A C Y K ↔
      ∀ k, 1 ≤ k → k ≤ K →
        CondIndepOn P
          (fun ω ↦ (futureFrom Y k K ω, futureFrom L k K ω, futureFrom A k K ω))
          (histUpTo (nonObsIndicator C) k)
          (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω))
          univ := by
  rw [condIndepNonObsFactual_iff]
  let Δ := nonObsIndicator C
  have hΔ : ∀ m, Measurable (Δ m) := fun m ↦ measurable_nonObsIndicator (hC m)
  constructor
  · intro hFact k hk1 hkK
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    clear hk1
    induction m with
    | zero =>
        have hU₁ : {ω | ∀ i < 1, Δ i ω = false} = univ := by
          ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro i hi; obtain rfl : i = 0 := by omega
          exact hC_mono.nonObsIndicator_zero ω
        have hbase := hFact 1 le_rfl hkK
        rw [hU₁] at hbase
        let φ : Bool → (Fin 2 → Bool) := fun b i ↦ if i.1 = 0 then false else b
        have hcomp : histUpTo Δ 1 = φ ∘ Δ 1 := by
          ext ω i
          simp only [Function.comp_apply, histUpTo_apply, φ]
          by_cases hi0 : i.1 = 0
          · simp [hi0, Δ, hC_mono.nonObsIndicator_zero ω]
          · have hi1 : i.1 = 1 := by omega
            simp [hi1]
        rw [hcomp]
        exact hbase.comp measurable_id (measurable_of_countable φ)
    | succ m ih =>
        let k := m + 1
        have hk_le : k ≤ K := by omega
        have ih_k := ih hk_le
        let F_next := fun ω ↦
          (futureFrom Y (k + 1) K ω, futureFrom L (k + 1) K ω, futureFrom A (k + 1) K ω)
        let X_step := fun ω ↦ (Y k ω, L k ω, A k ω)
        let H_prev := fun ω ↦
          (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω)
        let H_curr := fun ω ↦ (histUpTo L k ω, histUpTo A k ω, histUpTo Y k ω)
        have hF_next : Measurable F_next :=
          (measurable_futureFrom hY (k + 1) K).prodMk
            ((measurable_futureFrom hL (k + 1) K).prodMk (measurable_futureFrom hA (k + 1) K))
        have hX_step : Measurable X_step := (hY k).prodMk ((hL k).prodMk (hA k))
        have hH_prev : Measurable H_prev :=
          (measurable_histUpTo hL (k - 1)).prodMk
            ((measurable_histUpTo hA (k - 1)).prodMk (measurable_histUpTo hY (k - 1)))
        have hH_curr : Measurable H_curr :=
          (measurable_histUpTo hL k).prodMk
            ((measurable_histUpTo hA k).prodMk (measurable_histUpTo hY k))
        let splitF : ((i : {i : Fin (K + 1) // k ≤ i.1}) → Bool) ×
            ((i : {i : Fin (K + 1) // k ≤ i.1}) → ℒ i.1.1) ×
            ((i : {i : Fin (K + 1) // k ≤ i.1}) → 𝒜 i.1.1) →
            (((i : {i : Fin (K + 1) // k + 1 ≤ i.1}) → Bool) ×
              ((i : {i : Fin (K + 1) // k + 1 ≤ i.1}) → ℒ i.1.1) ×
              ((i : {i : Fin (K + 1) // k + 1 ≤ i.1}) → 𝒜 i.1.1)) ×
              (Bool × ℒ k × 𝒜 k) :=
          fun p ↦
            (((fun i ↦ p.1 ⟨i.1, by omega⟩),
              (fun i ↦ p.2.1 ⟨i.1, by omega⟩),
              (fun i ↦ p.2.2 ⟨i.1, by omega⟩)),
             (p.1 ⟨⟨k, by omega⟩, le_rfl⟩,
              p.2.1 ⟨⟨k, by omega⟩, le_rfl⟩,
              p.2.2 ⟨⟨k, by omega⟩, le_rfl⟩))
        have hsplitF_meas : Measurable splitF := by
          refine Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
            (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
          · exact Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_fst
          · exact Measurable.of_eval fun i ↦
              (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
          · exact Measurable.of_eval fun i ↦
              (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
          · exact (measurable_pi_apply _).comp measurable_fst
          · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
          · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
        have hsplit_comp : splitF ∘
            (fun ω ↦ (futureFrom Y k K ω, futureFrom L k K ω, futureFrom A k K ω)) =
            fun ω ↦ (F_next ω, X_step ω) := by
          funext ω
          refine Prod.ext (Prod.ext (funext fun i ↦ by simp [splitF, F_next, futureFrom_apply])
            (Prod.ext (funext fun i ↦ by simp [splitF, F_next, futureFrom_apply])
              (funext fun i ↦ by simp [splitF, F_next, futureFrom_apply]))) ?_
          simp [splitF, X_step, futureFrom_apply]
        have hCI_split : CondIndepOn P (fun ω ↦ (F_next ω, X_step ω))
            (histUpTo Δ k) H_prev univ := by
          have hc := ih_k.comp hsplitF_meas measurable_id
          rwa [hsplit_comp, Function.id_comp] at hc
        have hCI_wu : CondIndepOn P F_next (histUpTo Δ k)
            (fun ω ↦ (H_prev ω, X_step ω)) univ :=
          condIndepOn_weak_union hCI_split hF_next hX_step
            (measurable_histUpTo hΔ k) hH_prev
        have hcomap_H : MeasurableSpace.comap H_curr inferInstance =
            MeasurableSpace.comap (fun ω ↦ (H_prev ω, X_step ω)) inferInstance := by
          let toCurr : (((i : Fin (k - 1 + 1)) → ℒ i.1) ×
              ((i : Fin (k - 1 + 1)) → 𝒜 i.1) × (Fin (k - 1 + 1) → Bool)) ×
              (Bool × ℒ k × 𝒜 k) →
              ((i : Fin (k + 1)) → ℒ i.1) × ((i : Fin (k + 1)) → 𝒜 i.1) × (Fin (k + 1) → Bool) :=
            fun ⟨⟨hl, ha, hy⟩, ⟨yk, lk, ak⟩⟩ ↦
              (Fin.lastCases lk hl, Fin.lastCases ak ha, Fin.lastCases yk hy)
          let fromCurr : ((i : Fin (k + 1)) → ℒ i.1) ×
              ((i : Fin (k + 1)) → 𝒜 i.1) × (Fin (k + 1) → Bool) →
              (((i : Fin (k - 1 + 1)) → ℒ i.1) ×
              ((i : Fin (k - 1 + 1)) → 𝒜 i.1) × (Fin (k - 1 + 1) → Bool)) ×
              (Bool × ℒ k × 𝒜 k) :=
            fun ⟨hl, ha, hy⟩ ↦
              (((fun i ↦ hl i.castSucc), (fun i ↦ ha i.castSucc), (fun i ↦ hy i.castSucc)),
               (hy (Fin.last k), hl (Fin.last k), ha (Fin.last k)))
          have hto_meas : Measurable toCurr := by
            refine Measurable.prodMk (Measurable.of_eval fun i ↦ ?_)
              (Measurable.prodMk (Measurable.of_eval fun i ↦ ?_) (Measurable.of_eval fun i ↦ ?_))
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [Fin.lastCases_last]
                exact measurable_fst.comp (measurable_snd.comp measurable_snd)
              · simp only [Fin.lastCases_castSucc]
                exact (measurable_pi_apply (⟨j.1, by omega⟩ : Fin (k - 1 + 1))).comp
                  (measurable_fst.comp measurable_fst)
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [Fin.lastCases_last]
                exact measurable_snd.comp (measurable_snd.comp measurable_snd)
              · simp only [Fin.lastCases_castSucc]
                exact (measurable_pi_apply (⟨j.1, by omega⟩ : Fin (k - 1 + 1))).comp
                  (measurable_fst.comp (measurable_snd.comp measurable_fst))
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp only [Fin.lastCases_last]
                exact measurable_fst.comp measurable_snd
              · simp only [Fin.lastCases_castSucc]
                exact (measurable_pi_apply (⟨j.1, by omega⟩ : Fin (k - 1 + 1))).comp
                  (measurable_snd.comp (measurable_snd.comp measurable_fst))
          have hfrom_meas : Measurable fromCurr := by
            refine Measurable.prodMk (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
              (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
            · exact Measurable.of_eval fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_fst
            · exact Measurable.of_eval fun j ↦
                (measurable_pi_apply j.castSucc).comp (measurable_fst.comp measurable_snd)
            · exact Measurable.of_eval fun j ↦
                (measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_snd)
            · exact (measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp measurable_snd)
            · exact (measurable_pi_apply (Fin.last k)).comp measurable_fst
            · exact (measurable_pi_apply (Fin.last k)).comp (measurable_fst.comp measurable_snd)
          have heq1 : H_curr = toCurr ∘ fun ω ↦ (H_prev ω, X_step ω) := by
            funext ω
            refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
                simp [H_curr, H_prev, X_step, toCurr, histUpTo_apply]
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
                simp [H_curr, H_prev, X_step, toCurr, histUpTo_apply]
            · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;>
                simp [H_curr, H_prev, X_step, toCurr, histUpTo_apply]
          have heq2 : (fun ω ↦ (H_prev ω, X_step ω)) = fromCurr ∘ H_curr := by
            funext ω
            simp only [Function.comp_apply, H_curr, H_prev, X_step, fromCurr]
            refine Prod.ext (Prod.ext (funext fun i ↦ by simp [histUpTo_apply])
              (Prod.ext (funext fun i ↦ by simp [histUpTo_apply])
                (funext fun i ↦ by simp [histUpTo_apply])))
              (by simp [histUpTo_apply])
          apply le_antisymm
          · rw [heq1, ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono hto_meas.comap_le
          · rw [heq2, ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono hfrom_meas.comap_le
        have hCI_curr : CondIndepOn P F_next (histUpTo Δ k) H_curr univ := by
          rw [condIndepOn_def, hcomap_H, ← condIndepOn_def]
          exact hCI_wu
        have hFact_next : CondIndepOn P F_next (Δ (k + 1)) H_curr
            {ω | ∀ i < k + 1, Δ i ω = false} :=
          hFact (k + 1) (by omega) hkK
        change CondIndepOn P F_next (histUpTo Δ (k + 1)) H_curr univ
        rw [condIndepOn_iff_condIndepFun hH_curr] at hCI_curr hFact_next ⊢
        rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hF_next
          (measurable_histUpTo hΔ (k + 1))]
        let μ := P[|univ]
        let mH := MeasurableSpace.comap H_curr inferInstance
        have hmH : mH ≤ mΩ := hH_curr.comap_le
        have hsing : ∀ (A_set : Set _) (hA_set : MeasurableSet A_set)
            (d : Fin (k + 2) → Bool),
            μ⟦F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {d} | mH⟧ =ᵐ[μ]
              μ⟦F_next ⁻¹' A_set | mH⟧ * μ⟦histUpTo Δ (k + 1) ⁻¹' {d} | mH⟧ := by
          intro A_set hA_set d
          let d_prev : Fin (k + 1) → Bool := fun i ↦ d i.castSucc
          let z_zero : Fin (k + 1) → Bool := fun _ ↦ false
          by_cases hd_zero : d_prev = z_zero
          · let U := {ω | ∀ i < k + 1, Δ i ω = false}
            have hU_meas : MeasurableSet[mΩ] U := by
              have hU_eq : U = histUpTo Δ k ⁻¹' {z_zero} := by
                ext ω
                simp only [U, z_zero, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff,
                  histUpTo_apply, Fin.forall_iff]
              rw [hU_eq]
              exact (@measurable_histUpTo _ _ mΩ _ _ hΔ k) (measurableSet_singleton z_zero)
            have hpre_d : histUpTo Δ (k + 1) ⁻¹' {d} =
                U ∩ Δ (k + 1) ⁻¹' {d (Fin.last (k + 1))} := by
              ext ω
              simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, U, mem_ofPred_eq]
              constructor
              · intro hω
                refine ⟨fun i hi ↦ ?_, by rw [← hω, histUpTo_apply]; rfl⟩
                have hcast : histUpTo Δ (k + 1) ω ⟨i, by omega⟩ = d ⟨i, by omega⟩ :=
                  congr_fun hω ⟨i, by omega⟩
                have hprev : d ⟨i, by omega⟩ = d_prev ⟨i, hi⟩ := rfl
                rw [hd_zero] at hprev
                simpa [histUpTo_apply] using hcast.trans hprev
              · rintro ⟨hUω, hlast⟩
                ext j
                rw [histUpTo_apply]
                refine Fin.lastCases ?_ (fun i ↦ ?_) j
                · exact hlast
                · have hprev : d i.castSucc = d_prev i := rfl
                  rw [hd_zero] at hprev
                  exact (hUω i.1 i.2).trans hprev.symm
            rw [hpre_d]
            let R := Δ (k + 1) ⁻¹' {d (Fin.last (k + 1))}
            have hR_meas : MeasurableSet[mΩ] R := hΔ (k + 1) (measurableSet_singleton _)
            by_cases hμU : μ U = 0
            · have hUR0 : μ (U ∩ R) = 0 := measure_mono_null inter_subset_left hμU
              have hFUR0 : μ (F_next ⁻¹' A_set ∩ (U ∩ R)) = 0 :=
                measure_mono_null inter_subset_right hUR0
              have h0₁ : (F_next ⁻¹' A_set ∩ (U ∩ R)).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
                ae_iff.mpr (measure_mono_null (fun _ hω ↦ by simpa using hω) hFUR0)
              have h0₂ : (U ∩ R).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
                ae_iff.mpr (measure_mono_null (fun _ hω ↦ by simpa using hω) hUR0)
              have hce1 : μ⟦F_next ⁻¹' A_set ∩ (U ∩ R) | mH⟧ =ᵐ[μ] 0 :=
                (condExp_congr_ae h0₁).trans (Filter.EventuallyEq.of_eq condExp_zero)
              have hce2 : μ⟦U ∩ R | mH⟧ =ᵐ[μ] 0 :=
                (condExp_congr_ae h0₂).trans (Filter.EventuallyEq.of_eq condExp_zero)
              filter_upwards [hce1, hce2] with ω h1 h2
              rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
            · have hμU_pos : (μ U).toReal ≠ 0 :=
                (ENNReal.toReal_pos hμU (measure_ne_top μ U)).ne'
              have hcond_U : P[|U] = μ[|U] := by
                rw [show μ = P[|univ] from rfl,
                  cond_cond_eq_cond_inter MeasurableSet.univ hU_meas P, univ_inter]
              let ν := μ[|U]
              have hFact_ν : F_next ⟂ᵢ[H_curr, hH_curr; ν] Δ (k + 1) :=
                (condIndepFun_congr_measure inferInstance inferInstance hcond_U
                  hH_curr.comap_le F_next (Δ (k + 1))).mp hFact_next
              have hU_pre : U = histUpTo Δ k ⁻¹' {z_zero} := by
                ext ω
                simp only [U, z_zero, mem_ofPred_eq, mem_preimage, mem_singleton_iff, funext_iff,
                  histUpTo_apply, Fin.forall_iff]
              have hCI_U := (condIndepFun_iff_condExp_inter_preimage_eq_mul hF_next
                (@measurable_histUpTo _ _ mΩ _ _ hΔ k)).mp hCI_curr A_set {z_zero} hA_set
                  (measurableSet_singleton z_zero)
              rw [← hU_pre] at hCI_U
              let gA : Ω → ℝ := μ⟦F_next ⁻¹' A_set | mH⟧
              have hgA_sm : StronglyMeasurable[mH] gA := stronglyMeasurable_condExp
              have hgA_bdd : ∀ᵐ ω ∂μ, ‖gA ω‖ ≤ 1 :=
                ae_bdd_norm_condExp_of_ae_bdd_norm (Filter.Eventually.of_forall fun ω ↦ by
                  simpa using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
              have hac_ν : ν ≪ μ := cond_absolutelyContinuous
              have hgA_int_ν : Integrable gA ν :=
                (integrable_const 1).mono' (hgA_sm.mono hmH).aestronglyMeasurable (hac_ν hgA_bdd)
              have hgA_ce_ν : ν⟦F_next ⁻¹' A_set | mH⟧ =ᵐ[ν] gA := by
                refine (ae_eq_condExp_of_forall_setIntegral_eq hmH
                  ((integrable_const 1).indicator (hF_next hA_set))
                  (fun _ _ _ ↦ hgA_int_ν.integrableOn) (fun G hG _ ↦ ?_)
                  hgA_sm.aestronglyMeasurable).symm
                have hGM : MeasurableSet[mΩ] G := hmH _ hG
                have hprod_int : Integrable (gA * U.indicator (fun _ ↦ (1 : ℝ))) μ := by
                  refine (integrable_const 1).mono'
                    ((hgA_sm.mono hmH).aestronglyMeasurable.mul
                      (measurable_const.indicator hU_meas).aestronglyMeasurable) ?_
                  filter_upwards [hgA_bdd] with ω hω
                  by_cases hωU : ω ∈ U
                  · simpa [hωU] using hω
                  · simp [hωU]
                have hpull_U : μ[gA * U.indicator (fun _ ↦ (1 : ℝ)) | mH] =ᵐ[μ]
                    gA * μ⟦U | mH⟧ :=
                  condExp_mul_of_aestronglyMeasurable_left hgA_sm.aestronglyMeasurable
                    hprod_int ((integrable_const 1).indicator hU_meas)
                have hset_μ : (∫ ω in G, (gA * U.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ) =
                    μ.real (G ∩ (F_next ⁻¹' A_set ∩ U)) := by
                  rw [← setIntegral_condExp hmH hprod_int hG,
                    setIntegral_congr_ae hGM ((hpull_U.trans hCI_U.symm).mono fun _ hω _ ↦ hω),
                    setIntegral_condExp hmH
                      ((integrable_const 1).indicator ((hF_next hA_set).inter hU_meas)) hG,
                    setIntegral_indicator ((hF_next hA_set).inter hU_meas),
                    setIntegral_const, smul_eq_mul, mul_one]
                have hfn : gA * U.indicator (fun _ ↦ (1 : ℝ)) = U.indicator gA := by
                  ext ω; by_cases hω : ω ∈ U <;> simp [hω]
                have h_lhs : (∫ ω in G, gA ω ∂ν) =
                    (μ U).toReal⁻¹ * μ.real (G ∩ (F_next ⁻¹' A_set ∩ U)) := by
                  rw [show ν = μ[|U] from rfl, ProbabilityTheory.cond, Measure.restrict_smul,
                    Measure.restrict_restrict hGM, integral_smul_measure, ENNReal.toReal_inv,
                    smul_eq_mul, ← setIntegral_indicator hU_meas, ← hfn, hset_μ]
                have h_rhs : (∫ ω in G, (F_next ⁻¹' A_set).indicator (fun _ ↦ (1 : ℝ)) ω ∂ν) =
                    ν.real (G ∩ F_next ⁻¹' A_set) := by
                  rw [setIntegral_indicator (hF_next hA_set), setIntegral_const, smul_eq_mul,
                    mul_one]
                rw [h_lhs, h_rhs]
                simp_rw [show ν = μ[|U] from rfl, measureReal_def]
                rw [cond_apply hU_meas, ENNReal.toReal_mul, ENNReal.toReal_inv]
                have hset_eq : G ∩ (F_next ⁻¹' A_set ∩ U) = U ∩ (G ∩ F_next ⁻¹' A_set) := by
                  ext ω; simp only [mem_inter_iff]; tauto
                rw [hset_eq]
              have hFact_UR := (condIndepFun_iff_condExp_inter_preimage_eq_mul hF_next
                (hΔ (k + 1))).mp hFact_ν A_set {d (Fin.last (k + 1))} hA_set
                  (measurableSet_singleton _)
              change ν⟦F_next ⁻¹' A_set ∩ R | mH⟧ =ᵐ[ν]
                ν⟦F_next ⁻¹' A_set | mH⟧ * ν⟦R | mH⟧ at hFact_UR
              have hprod_gAR_ν : Integrable (gA * R.indicator (fun _ ↦ (1 : ℝ))) ν := by
                refine (integrable_const 1).mono'
                  ((hgA_sm.mono hmH).aestronglyMeasurable.mul
                    (measurable_const.indicator hR_meas).aestronglyMeasurable) ?_
                filter_upwards [hac_ν hgA_bdd] with ω hω
                by_cases hωR : ω ∈ R
                · simpa [hωR] using hω
                · simp [hωR]
              have hpull_ν : ν[gA * R.indicator (fun _ ↦ (1 : ℝ)) | mH] =ᵐ[ν] gA * ν⟦R | mH⟧ :=
                condExp_mul_of_aestronglyMeasurable_left hgA_sm.aestronglyMeasurable
                  hprod_gAR_ν ((integrable_const 1).indicator hR_meas)
              have hprod_gAUR_μ : Integrable (gA * (U ∩ R).indicator (fun _ ↦ (1 : ℝ))) μ := by
                refine (integrable_const 1).mono'
                  ((hgA_sm.mono hmH).aestronglyMeasurable.mul
                    (measurable_const.indicator (hU_meas.inter hR_meas)).aestronglyMeasurable) ?_
                filter_upwards [hgA_bdd] with ω hω
                by_cases hωUR : ω ∈ U ∩ R
                · simpa [hωUR] using hω
                · simp [hωUR]
              have hpull_μ : μ[gA * (U ∩ R).indicator (fun _ ↦ (1 : ℝ)) | mH] =ᵐ[μ]
                  gA * μ⟦U ∩ R | mH⟧ :=
                condExp_mul_of_aestronglyMeasurable_left hgA_sm.aestronglyMeasurable
                  hprod_gAUR_μ ((integrable_const 1).indicator (hU_meas.inter hR_meas))
              have hce_final : μ⟦F_next ⁻¹' A_set ∩ (U ∩ R) | mH⟧ =ᵐ[μ]
                  μ[gA * (U ∩ R).indicator (fun _ ↦ (1 : ℝ)) | mH] := by
                refine ae_eq_condExp_of_forall_setIntegral_eq hmH
                  ((integrable_const 1).indicator ((hF_next hA_set).inter (hU_meas.inter hR_meas)))
                  (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun G hG _ ↦ ?_)
                  stronglyMeasurable_condExp.aestronglyMeasurable |>.symm
                have hGM : MeasurableSet[mΩ] G := hmH _ hG
                rw [setIntegral_condExp hmH hprod_gAUR_μ hG]
                have hfn1 : gA * (U ∩ R).indicator (fun _ ↦ (1 : ℝ)) =
                    U.indicator (gA * R.indicator (fun _ ↦ (1 : ℝ))) := by
                  ext ω; by_cases hUω : ω ∈ U <;> by_cases hRω : ω ∈ R <;> simp [hUω, hRω]
                rw [hfn1, setIntegral_indicator hU_meas]
                have hscale : (∫ ω in G ∩ U, (gA * R.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ) =
                    (μ U).toReal * ∫ ω in G, (gA * R.indicator (fun _ ↦ (1 : ℝ))) ω ∂ν := by
                  rw [show ν = μ[|U] from rfl, ProbabilityTheory.cond, Measure.restrict_smul,
                    Measure.restrict_restrict hGM, integral_smul_measure, ENNReal.toReal_inv,
                    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hμU_pos, one_mul]
                have hν_eq : (∫ ω in G, (gA * R.indicator (fun _ ↦ (1 : ℝ))) ω ∂ν) =
                    ν.real (G ∩ (F_next ⁻¹' A_set ∩ R)) := by
                  have hce_ν_eq : ν[gA * R.indicator (fun _ ↦ (1 : ℝ)) | mH] =ᵐ[ν]
                      ν⟦F_next ⁻¹' A_set ∩ R | mH⟧ := by
                    filter_upwards [hpull_ν, hgA_ce_ν, hFact_UR] with ω h1 h2 h3
                    rw [h1, Pi.mul_apply, ← h2, ← Pi.mul_apply, ← h3]
                  rw [← setIntegral_condExp hmH hprod_gAR_ν hG,
                    setIntegral_congr_ae hGM (hce_ν_eq.mono fun _ hω _ ↦ hω),
                    setIntegral_condExp hmH
                      ((integrable_const 1).indicator ((hF_next hA_set).inter hR_meas)) hG,
                    setIntegral_indicator ((hF_next hA_set).inter hR_meas),
                    setIntegral_const, smul_eq_mul, mul_one]
                rw [hscale, hν_eq, setIntegral_indicator
                  ((hF_next hA_set).inter (hU_meas.inter hR_meas)),
                  setIntegral_const, smul_eq_mul, mul_one]
                simp_rw [show ν = μ[|U] from rfl, measureReal_def]
                rw [cond_apply hU_meas, ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc,
                  mul_inv_cancel₀ hμU_pos, one_mul]
                have hset_eq : U ∩ (G ∩ (F_next ⁻¹' A_set ∩ R)) =
                    G ∩ (F_next ⁻¹' A_set ∩ (U ∩ R)) := by
                  ext ω; simp only [mem_inter_iff]; tauto
                rw [hset_eq]
              exact hce_final.trans hpull_μ
          · have hex_true : ∃ i : Fin (k + 1), d_prev i = true := by
              by_contra hall
              push Not at hall
              apply hd_zero
              ext i
              cases hdi : d_prev i
              · rfl
              · exact absurd hdi (hall i)
            obtain ⟨i₀, hi₀⟩ := hex_true
            cases hd_last : d (Fin.last (k + 1))
            · have hempty : histUpTo Δ (k + 1) ⁻¹' {d} = ∅ := by
                ext ω
                simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
                intro hω
                have hi : Δ i₀.1 ω = true := by
                  have h' := congr_fun hω i₀.castSucc
                  rw [histUpTo_apply] at h'
                  exact h'.trans hi₀
                have hmono : Δ (k + 1) ω = true :=
                  hC_mono.nonObsIndicator_mono (by omega : i₀.1 ≤ k + 1) hi
                have hlast : Δ (k + 1) ω = false := by
                  have h' := congr_fun hω (Fin.last (k + 1))
                  rw [histUpTo_apply, hd_last] at h'
                  exact h'
                exact Bool.false_ne_true (hlast.symm.trans hmono)
              rw [hempty, inter_empty]
              have h0 : (∅ : Set Ω).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] 0 :=
                Filter.EventuallyEq.of_eq (by ext ω; simp)
              have hce0 : μ⟦(∅ : Set Ω) | mH⟧ =ᵐ[μ] 0 :=
                (condExp_congr_ae h0).trans (Filter.EventuallyEq.of_eq condExp_zero)
              filter_upwards [hce0] with ω hω
              simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]
            · have hsame : histUpTo Δ (k + 1) ⁻¹' {d} = histUpTo Δ k ⁻¹' {d_prev} := by
                ext ω
                simp only [mem_preimage, mem_singleton_iff]
                constructor
                · intro hω; ext i; simpa [histUpTo_apply] using congr_fun hω i.castSucc
                · intro hω
                  have hi : Δ i₀.1 ω = true := by
                    have h' := congr_fun hω i₀
                    rw [histUpTo_apply] at h'
                    exact h'.trans hi₀
                  have hmono : Δ (k + 1) ω = true :=
                    hC_mono.nonObsIndicator_mono (by omega : i₀.1 ≤ k + 1) hi
                  ext j
                  rw [histUpTo_apply]
                  refine Fin.lastCases ?_ (fun i ↦ ?_) j
                  · rw [hd_last]; exact hmono
                  · simpa [histUpTo_apply] using congr_fun hω i
              rw [hsame]
              exact (condIndepFun_iff_condExp_inter_preimage_eq_mul hF_next
                (@measurable_histUpTo _ _ mΩ _ _ hΔ k)).mp hCI_curr A_set {d_prev} hA_set
                  (measurableSet_singleton d_prev)
        intro A_set B_set hA_set _
        classical
        let Bf : Finset (Fin (k + 2) → Bool) := B_set.toFinset
        have hB_union : histUpTo Δ (k + 1) ⁻¹' B_set =
            ⋃ d ∈ Bf, histUpTo Δ (k + 1) ⁻¹' {d} := by
          ext ω; simp [Bf]
        rw [hB_union, inter_iUnion₂]
        have hsum_ind : ∀ (S : Finset (Fin (k + 2) → Bool)),
            μ⟦⋃ d ∈ S, (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {d}) | mH⟧ =ᵐ[μ]
              μ⟦F_next ⁻¹' A_set | mH⟧ *
                μ⟦⋃ d ∈ S, histUpTo Δ (k + 1) ⁻¹' {d} | mH⟧ := by
          intro S
          refine Finset.induction_on S ?_ ?_
          · simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, indicator_empty,
              condExp_fun_zero]
            exact Filter.EventuallyEq.of_eq (funext fun _ ↦ (mul_zero _).symm)
          · intro d s hds ihs
            have hdisj₁ : Disjoint (histUpTo Δ (k + 1) ⁻¹' {d})
                (⋃ x ∈ s, histUpTo Δ (k + 1) ⁻¹' {x}) := by
              rw [disjoint_left]
              intro ω h1 h2
              simp only [mem_preimage, mem_singleton_iff, mem_iUnion] at h1 h2
              obtain ⟨x, hxs, hx⟩ := h2
              exact hds (h1.symm.trans hx ▸ hxs)
            have hdisj₂ : Disjoint (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {d})
                (⋃ x ∈ s, (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {x})) := by
              rw [← inter_iUnion₂]
              exact hdisj₁.mono inter_subset_right inter_subset_right
            have hm_d : MeasurableSet[mΩ] (histUpTo Δ (k + 1) ⁻¹' {d}) :=
              (@measurable_histUpTo _ _ mΩ _ _ hΔ (k + 1)) (measurableSet_singleton d)
            have hm_s : MeasurableSet[mΩ] (⋃ x ∈ s, histUpTo Δ (k + 1) ⁻¹' {x}) :=
              s.measurableSet_biUnion fun x _ ↦
                (@measurable_histUpTo _ _ mΩ _ _ hΔ (k + 1)) (measurableSet_singleton x)
            have hm_Ad : MeasurableSet[mΩ] (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {d}) :=
              (hF_next hA_set).inter hm_d
            have hm_As : MeasurableSet[mΩ]
                (⋃ x ∈ s, (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {x})) := by
              rw [← inter_iUnion₂]; exact (hF_next hA_set).inter hm_s
            have hind_add₁ : (⋃ x ∈ insert d s, histUpTo Δ (k + 1) ⁻¹' {x}).indicator
                (fun _ ↦ (1 : ℝ)) =
                (histUpTo Δ (k + 1) ⁻¹' {d}).indicator (fun _ ↦ (1 : ℝ)) +
                (⋃ x ∈ s, histUpTo Δ (k + 1) ⁻¹' {x}).indicator (fun _ ↦ (1 : ℝ)) := by
              rw [Finset.set_biUnion_insert]
              exact indicator_union_of_disjoint hdisj₁ _
            have hind_add₂ : (⋃ x ∈ insert d s,
                (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {x})).indicator (fun _ ↦ (1 : ℝ)) =
                (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {d}).indicator (fun _ ↦ (1 : ℝ)) +
                (⋃ x ∈ s, (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {x})).indicator
                  (fun _ ↦ (1 : ℝ)) := by
              rw [Finset.set_biUnion_insert]
              exact indicator_union_of_disjoint hdisj₂ _
            have hlin₁ : μ⟦⋃ x ∈ insert d s, histUpTo Δ (k + 1) ⁻¹' {x} | mH⟧ =ᵐ[μ]
                μ⟦histUpTo Δ (k + 1) ⁻¹' {d} | mH⟧ +
                  μ⟦⋃ x ∈ s, histUpTo Δ (k + 1) ⁻¹' {x} | mH⟧ := by
              change μ[(⋃ x ∈ insert d s, histUpTo Δ (k + 1) ⁻¹' {x}).indicator
                (fun _ ↦ (1 : ℝ)) | mH] =ᵐ[μ] _
              rw [hind_add₁]
              exact condExp_add ((integrable_const 1).indicator hm_d)
                ((integrable_const 1).indicator hm_s) mH
            have hlin₂ : μ⟦⋃ x ∈ insert d s,
                (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {x}) | mH⟧ =ᵐ[μ]
                μ⟦F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {d} | mH⟧ +
                  μ⟦⋃ x ∈ s, (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {x}) | mH⟧ := by
              change μ[(⋃ x ∈ insert d s,
                (F_next ⁻¹' A_set ∩ histUpTo Δ (k + 1) ⁻¹' {x})).indicator
                (fun _ ↦ (1 : ℝ)) | mH] =ᵐ[μ] _
              rw [hind_add₂]
              exact condExp_add ((integrable_const 1).indicator hm_Ad)
                ((integrable_const 1).indicator hm_As) mH
            filter_upwards [hlin₂, hsing A_set hA_set d, ihs, hlin₁] with ω h2 hd_eq hs_eq h1
            rw [h2, Pi.add_apply, hd_eq, hs_eq, Pi.mul_apply, Pi.mul_apply, ← mul_add,
              ← Pi.add_apply, ← h1, Pi.mul_apply]
        exact hsum_ind Bf
  · intro hAll k hk1 hkK
    have hk := hAll k hk1 hkK
    let splitΔ : (Fin (k + 1) → Bool) → (Fin (k - 1 + 1) → Bool) × Bool :=
      fun d ↦ (fun i ↦ d ⟨i.1, by omega⟩, d (Fin.last k))
    have hsplit_meas : Measurable splitΔ :=
      (Measurable.of_eval fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (k + 1))).prodMk
        (measurable_pi_apply (Fin.last k))
    have hCI_prod : CondIndepOn P
        (fun ω ↦ (futureFrom Y k K ω, futureFrom L k K ω, futureFrom A k K ω))
        (fun ω ↦ (histUpTo Δ (k - 1) ω, Δ k ω))
        (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω)) univ := by
      have hcomp := hk.comp measurable_id hsplit_meas
      have hsplit_eq : splitΔ ∘ histUpTo (nonObsIndicator C) k =
          fun ω ↦ (histUpTo Δ (k - 1) ω, Δ k ω) := by
        funext ω
        exact Prod.ext (funext fun i ↦ by simp [splitΔ, histUpTo_apply, Δ])
          (by simp [splitΔ, histUpTo_apply, Δ])
      rwa [Function.id_comp, hsplit_eq] at hcomp
    let z_zero : Fin (k - 1 + 1) → Bool := fun _ ↦ false
    have hF_meas : Measurable
        (fun ω ↦ (futureFrom Y k K ω, futureFrom L k K ω, futureFrom A k K ω)) :=
      (measurable_futureFrom hY k K).prodMk
        ((measurable_futureFrom hL k K).prodMk (measurable_futureFrom hA k K))
    have hH_meas : Measurable
        (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω)) :=
      (measurable_histUpTo hL (k - 1)).prodMk
        ((measurable_histUpTo hA (k - 1)).prodMk (measurable_histUpTo hY (k - 1)))
    have hres := condIndepOn_inter_of_condIndepOn_prod hCI_prod hF_meas
      (measurable_histUpTo hΔ (k - 1)) (hΔ k) hH_meas MeasurableSet.univ
      (measurableSet_singleton z_zero)
    have hset_eq : univ ∩ histUpTo Δ (k - 1) ⁻¹' {z_zero} =
        {ω | ∀ m < k, Δ m ω = false} := by
      ext ω
      simp only [univ_inter, mem_preimage, mem_singleton_iff, mem_ofPred_eq, funext_iff,
        histUpTo_apply, z_zero, Fin.forall_iff]
      exact ⟨fun h m hm ↦ h m (by omega), fun h m hm ↦ h m (by omega)⟩
    rwa [hset_eq] at hres

end FactualCensoringEquiv

end

end Papers.arxiv_2511_17379
