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

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2511_17379.CondIndepCalculus

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.Conditional

/-!
# Connection to Classical Survival Analysis Conditional Independent Censoring

Formalizes the Section 6 (`\label{sec:connection}`, `newmain.tex:721-726`) bridge between
longitudinal conditional independence of the observation-termination indicator $\Delta_k$ and
classical discrete-time and continuous-time conditional independent censoring hazard conditions of
Lan Wen, Aaron L. Sarvet, and Jessica G. Young, *"On treating right-censoring events like
treatments"* (`arXiv:2511.17379v1`):

1. `survivalOfFailureTime` ($Y_k = \mathbf{1}(k < T)$) and `censoringOfTime`
   ($\Delta_k = \mathbf{1}(C \le k)$), with monotonicity proofs
   `isSurvivalProcess_survivalOfFailureTime` and `isMonotoneCensoring_censoringOfTime`.
2. `discreteCensoringHazard_ae_eq`: equivalence on the at-risk stratum $\{C \ge k,\; T \ge k\}$
   between conditioning $\Delta_k$ on $(T, \overline{\widetilde{\mathbf{L}}}_K)$ and on
   $\overline{\widetilde{\mathbf{L}}}_{k-1}$.
3. `continuousCensoringCondDistrib_ae_eq` and `continuousCensoringHazard_tendsto_iff`:
   continuous-time conditional probability and $\varepsilon \to 0^+$ hazard limit invariance
   matching Remark 1 (`newmain.tex:724-726`).

## Main declarations

- `Papers.arxiv_2511_17379.survivalOfFailureTime`,
  `Papers.arxiv_2511_17379.censoringOfTime`
- `Papers.arxiv_2511_17379.isSurvivalProcess_survivalOfFailureTime`,
  `Papers.arxiv_2511_17379.isMonotoneCensoring_censoringOfTime`
- `Papers.arxiv_2511_17379.discreteCensoringHazard_ae_eq`
- `Papers.arxiv_2511_17379.continuousCensoringCondDistrib_ae_eq`,
  `Papers.arxiv_2511_17379.continuousCensoringHazard_tendsto_iff`

## Source correspondence

- `newmain.tex:721-726` (Section 6 Remark): `survivalOfFailureTime`, `censoringOfTime`,
  `discreteCensoringHazard_ae_eq`, `continuousCensoringCondDistrib_ae_eq`,
  `continuousCensoringHazard_tendsto_iff`.

## Formalization Notes

None.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_17379

public section

section ClassicalSurvivalConnection

/-- Survival indicator process $Y_k(\omega) = \mathbf{1}(k < T(\omega))$ induced by a discrete
failure time $T : \Omega \to \mathbb{N}$. -/
def survivalOfFailureTime {Ω : Type*} (T : Ω → ℕ) (k : ℕ) (ω : Ω) : Bool :=
  decide (k < T ω)

theorem survivalOfFailureTime_def {Ω : Type*} (T : Ω → ℕ) (k : ℕ) :
    survivalOfFailureTime T k = fun ω ↦ decide (k < T ω) := by rfl

@[simp, grind =]
theorem survivalOfFailureTime_apply {Ω : Type*} (T : Ω → ℕ) (k : ℕ) (ω : Ω) :
    survivalOfFailureTime T k ω = decide (k < T ω) := by rfl

/-- Observation-termination indicator process $\Delta_k(\omega) = \mathbf{1}(C(\omega) \le k)$
induced by a discrete censoring time $C : \Omega \to \mathbb{N}$. -/
def censoringOfTime {Ω : Type*} (C_time : Ω → ℕ) (k : ℕ) (ω : Ω) : Bool :=
  decide (C_time ω ≤ k)

theorem censoringOfTime_def {Ω : Type*} (C_time : Ω → ℕ) (k : ℕ) :
    censoringOfTime C_time k = fun ω ↦ decide (C_time ω ≤ k) := by rfl

@[simp, grind =]
theorem censoringOfTime_apply {Ω : Type*} (C_time : Ω → ℕ) (k : ℕ) (ω : Ω) :
    censoringOfTime C_time k ω = decide (C_time ω ≤ k) := by rfl

/-- When $T(\omega) \ge 1$ everywhere, `survivalOfFailureTime T` is a valid survival process. -/
theorem isSurvivalProcess_survivalOfFailureTime {Ω : Type*} {T : Ω → ℕ}
    (hT : ∀ ω, 1 ≤ T ω) : IsSurvivalProcess (survivalOfFailureTime T) := by
  rw [isSurvivalProcess_iff]
  refine ⟨fun ω ↦ decide_eq_true (by have := hT ω; omega), fun m n hmn ω hn ↦ ?_⟩
  have hlt : n < T ω := of_decide_eq_true hn
  exact decide_eq_true (by omega)

/-- When $C(\omega) \ge 1$ everywhere, `censoringOfTime C_time` forms a monotone censoring process.
-/
theorem isMonotoneCensoring_censoringOfTime {Ω : Type*} {C_time : Ω → ℕ}
    (hC : ∀ ω, 1 ≤ C_time ω) :
    IsMonotoneCensoring (fun k (_ : Unit) ω ↦ censoringOfTime C_time k ω) := by
  rw [isMonotoneCensoring_iff]
  refine ⟨fun _ ω ↦ decide_eq_false (by have := hC ω; omega), fun m n hmn _ ω hm ↦ ?_⟩
  have hle : C_time ω ≤ m := of_decide_eq_true hm
  exact decide_eq_true (by omega)

private def reconstructFailureTime (k K : ℕ)
    (fy : (m : {i : Fin (K + 1) // k ≤ i.1}) → Bool) : ℕ :=
  k + ∑ m : {i : Fin (K + 1) // k ≤ i.1}, if fy m = true then 1 else 0

private lemma reconstructFailureTime_eq {Ω : Type*} {T : Ω → ℕ} {k K : ℕ}
    (hkT : ∀ ω, T ω ≤ K + 1) {ω : Ω} (hge : k ≤ T ω) :
    reconstructFailureTime k K (futureFrom (survivalOfFailureTime T) k K ω) = T ω := by
  unfold reconstructFailureTime
  let S_true := Finset.univ.filter fun m : {i : Fin (K + 1) // k ≤ i.1} ↦ m.1.1 < T ω
  have hsum : (∑ m : {i : Fin (K + 1) // k ≤ i.1},
      if futureFrom (survivalOfFailureTime T) k K ω m = true then 1 else 0) = S_true.card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [survivalOfFailureTime]
  rw [hsum]
  have hbij : S_true.card = (Finset.Ico k (T ω)).card := by
    refine Finset.card_bij (fun m _ ↦ m.1.1) (fun m hm ↦ ?_) (fun m₁ _ m₂ _ heq ↦ ?_)
      (fun j hj ↦ ?_)
    · simp only [S_true, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact Finset.mem_Ico.mpr ⟨m.2, hm⟩
    · exact Subtype.ext (Fin.ext heq)
    · rw [Finset.mem_Ico] at hj
      have hjK : j < K + 1 := lt_of_lt_of_le hj.2 (hkT ω)
      exact ⟨⟨⟨j, hjK⟩, hj.1⟩, by simp [S_true, hj.2], rfl⟩
  rw [hbij, Nat.card_Ico]
  omega

/-- Discrete classical survival hazard identity: on the at-risk stratum $\{C \ge k,\; T \ge k\}$,
if $(\underline{Y}_k, \underline{\widetilde{\mathbf{L}}}_k) \independent \Delta_k \mid
\overline{\widetilde{\mathbf{L}}}_{k-1}$ and failure times are bounded by horizon $K + 1$, then the
discrete censoring hazard given $(T, \overline{\widetilde{\mathbf{L}}}_K)$ equals the hazard given
$\overline{\widetilde{\mathbf{L}}}_{k-1}$ almost everywhere. -/
theorem discreteCensoringHazard_ae_eq {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {ℒ' : ℕ → Type*} [∀ m, MeasurableSpace (ℒ' m)]
    {P : Measure Ω} {T C_time : Ω → ℕ}
    {L_tilde : (m : ℕ) → Ω → ℒ' m} {k K : ℕ}
    (hT_meas : Measurable T) (hC_meas : Measurable C_time)
    (hL_meas : ∀ m, Measurable (L_tilde m))
    (hT_le : ∀ ω, T ω ≤ K + 1) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hCI : CondIndepOn P
      (fun ω ↦ (futureFrom (survivalOfFailureTime T) k K ω, futureFrom L_tilde k K ω))
      (censoringOfTime C_time k)
      (histUpTo L_tilde (k - 1))
      {ω | k ≤ C_time ω ∧ k ≤ T ω}) :
    ∀ᵐ ω ∂P[|{ω | k ≤ C_time ω ∧ k ≤ T ω}],
      (condDistrib (censoringOfTime C_time k) (fun ω' ↦ (T ω', histUpTo L_tilde K ω'))
        (P[|{ω' | k ≤ C_time ω' ∧ k ≤ T ω'}]) (T ω, histUpTo L_tilde K ω)).real {true} =
      (condDistrib (censoringOfTime C_time k) (histUpTo L_tilde (k - 1))
        (P[|{ω' | k ≤ C_time ω' ∧ k ≤ T ω'}]) (histUpTo L_tilde (k - 1) ω)).real {true} := by
  let R := {ω | k ≤ C_time ω ∧ k ≤ T ω}
  have hR_meas : MeasurableSet R :=
    (hC_meas (measurableSet_Ici (a := k))).inter (hT_meas (measurableSet_Ici (a := k)))
  let μ := P[|R]
  let Z := censoringOfTime C_time k
  let W := histUpTo L_tilde (k - 1)
  let X := fun ω ↦ (futureFrom (survivalOfFailureTime T) k K ω, futureFrom L_tilde k K ω)
  have hZ : Measurable Z := (measurable_of_countable fun n : ℕ ↦ decide (n ≤ k)).comp hC_meas
  have hW : Measurable W := measurable_histUpTo hL_meas (k - 1)
  have hY_meas : ∀ m, Measurable (survivalOfFailureTime T m) := fun m ↦
    (measurable_of_countable fun n : ℕ ↦ decide (m < n)).comp hT_meas
  have hX : Measurable X :=
    (measurable_futureFrom hY_meas k K).prodMk (measurable_futureFrom hL_meas k K)
  let U := fun ω ↦ (T ω, histUpTo L_tilde K ω)
  let U' : Ω → ℕ × ((i : Fin (K + 1)) → ℒ' i.1) :=
    fun ω ↦ (reconstructFailureTime k K (futureFrom (survivalOfFailureTime T) k K ω),
      histUpTo L_tilde K ω)
  have hrec_meas : Measurable (reconstructFailureTime k K) :=
    measurable_of_countable _
  have hU'_meas : Measurable U' :=
    (hrec_meas.comp (measurable_futureFrom hY_meas k K)).prodMk (measurable_histUpTo hL_meas K)
  have hU_ae : U =ᵐ[μ] U' := by
    refine ae_cond_of_forall_mem hR_meas fun ω hω ↦ ?_
    exact Prod.ext (reconstructFailureTime_eq hT_le hω.2).symm rfl
  have hcd_congr : condDistrib Z U μ = condDistrib Z U' μ := condDistrib_congr_right hU_ae
  have hW_le_U' :
      MeasurableSpace.comap W inferInstance ≤ MeasurableSpace.comap U' inferInstance := by
    let projW : ℕ × ((i : Fin (K + 1)) → ℒ' i.1) → (i : Fin (k - 1 + 1)) → ℒ' i.1 :=
      fun p i ↦ p.2 ⟨i.1, by omega⟩
    have hprojW : Measurable projW :=
      Measurable.of_eval fun i ↦
        (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (K + 1))).comp measurable_snd
    have heq : W = projW ∘ U' := by
      funext ω i
      simp [W, projW, U', histUpTo_apply]
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hprojW.comap_le
  have hU'_le_XW : MeasurableSpace.comap U' inferInstance ≤
      MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap W inferInstance := by
    let stitch : (((m : {i : Fin (K + 1) // k ≤ i.1}) → Bool) ×
        ((m : {i : Fin (K + 1) // k ≤ i.1}) → ℒ' m.1.1)) ×
        ((i : Fin (k - 1 + 1)) → ℒ' i.1) →
        ℕ × ((i : Fin (K + 1)) → ℒ' i.1) :=
      fun ⟨⟨fy, fl⟩, hl⟩ ↦
        (reconstructFailureTime k K fy,
          fun i ↦ if hlt : i.1 < k then hl ⟨i.1, by omega⟩ else fl ⟨i, by omega⟩)
    have hstitch : Measurable stitch := by
      refine (hrec_meas.comp (measurable_fst.comp measurable_fst)).prodMk
        (Measurable.of_eval fun i ↦ ?_)
      by_cases hlt : i.1 < k
      · have hfn : (fun c : (((m : {i : Fin (K + 1) // k ≤ i.1}) → Bool) ×
            ((m : {i : Fin (K + 1) // k ≤ i.1}) → ℒ' m.1.1)) ×
            ((i : Fin (k - 1 + 1)) → ℒ' i.1) ↦ (stitch c).2 i) =
            fun c ↦ c.2 ⟨i.1, by omega⟩ := by
          ext c; simp [stitch, hlt]
        change Measurable fun c ↦ (stitch c).2 i
        rw [hfn]
        exact (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (k - 1 + 1))).comp measurable_snd
      · have hfn : (fun c : (((m : {i : Fin (K + 1) // k ≤ i.1}) → Bool) ×
            ((m : {i : Fin (K + 1) // k ≤ i.1}) → ℒ' m.1.1)) ×
            ((i : Fin (k - 1 + 1)) → ℒ' i.1) ↦ (stitch c).2 i) =
            fun c ↦ c.1.2 ⟨i, by omega⟩ := by
          ext c; simp [stitch, hlt]
        change Measurable fun c ↦ (stitch c).2 i
        rw [hfn]
        exact (measurable_pi_apply (⟨i, by omega⟩ : {i : Fin (K + 1) // k ≤ i.1})).comp
          (measurable_snd.comp measurable_fst)
    have heq : U' = stitch ∘ fun ω ↦ (X ω, W ω) := by
      ext ω : 1
      refine Prod.ext rfl (funext fun i ↦ ?_)
      by_cases hlt : i.1 < k <;> simp [U', X, W, stitch, histUpTo_apply, futureFrom_apply]
    have hcomap_prod : MeasurableSpace.comap (fun ω ↦ (X ω, W ω)) inferInstance =
        MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap W inferInstance := by
      change MeasurableSpace.comap (fun ω ↦ (X ω, W ω))
        (MeasurableSpace.comap Prod.fst inferInstance ⊔
          MeasurableSpace.comap Prod.snd inferInstance) = _
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      rfl
    rw [heq, ← MeasurableSpace.comap_comp, ← hcomap_prod]
    exact MeasurableSpace.comap_mono hstitch.comap_le
  rw [condIndepOn_iff_condIndepFun hW, condIndepFun_iff_condIndep] at hCI
  have hdrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    hX.comap_le hW.comap_le hZ.comap_le hCI (H := Z ⁻¹' {true})
    ⟨{true}, measurableSet_singleton true, rfl⟩
  have htower : μ[μ⟦Z ⁻¹' {true} | MeasurableSpace.comap X inferInstance ⊔
      MeasurableSpace.comap W inferInstance⟧ | MeasurableSpace.comap U' inferInstance] =ᵐ[μ]
      μ⟦Z ⁻¹' {true} | MeasurableSpace.comap U' inferInstance⟧ :=
    condExp_condExp_of_le hU'_le_XW (sup_le hX.comap_le hW.comap_le)
  have hce_U' : μ⟦Z ⁻¹' {true} | MeasurableSpace.comap U' inferInstance⟧ =ᵐ[μ]
      μ⟦Z ⁻¹' {true} | MeasurableSpace.comap W inferInstance⟧ := by
    have hsm_W : StronglyMeasurable[MeasurableSpace.comap U' inferInstance]
        (μ⟦Z ⁻¹' {true} | MeasurableSpace.comap W inferInstance⟧) :=
      stronglyMeasurable_condExp.mono hW_le_U'
    exact htower.symm.trans ((condExp_congr_ae hdrop).trans
      (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hU'_meas.comap_le hsm_W
        integrable_condExp)))
  have hcd_U' := condDistrib_ae_eq_condExp hU'_meas hZ (measurableSet_singleton true) (μ := μ)
  have hcd_W := condDistrib_ae_eq_condExp hW hZ (measurableSet_singleton true) (μ := μ)
  filter_upwards [hU_ae, hcd_U', hce_U', hcd_W] with ω hUU' h1 h2 h3
  change (condDistrib Z U μ (U ω)).real {true} = (condDistrib Z W μ (W ω)).real {true}
  rw [hcd_congr, hUU', h1, h2, ← h3]

/-- Measure-theoretic continuous-time conditional-distribution invariance: if for sufficiently small
$\varepsilon > 0$, $\mathbf{1}(C < t + \varepsilon) \independent (T, \overline{\mathbf{L}}(T)) \mid
\overline{\mathbf{L}}(t)$ on the at-risk stratum $\{C \ge t,\; T \ge t\}$, then the regular
conditional probability of $\{C < t + \varepsilon\}$ given $(T, \overline{\mathbf{L}}(T),
\overline{\mathbf{L}}(t))$ equals that given $\overline{\mathbf{L}}(t)$ almost everywhere on
$\{C \ge t,\; T \ge t\}$. -/
theorem continuousCensoringCondDistrib_ae_eq {Ω ℒ₀ ℋ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace ℒ₀] [MeasurableSpace ℋ]
    {P : Measure Ω}
    {T C_time : Ω → ℝ} {L_cont : ℝ → Ω → ℒ₀} {L_at_T : Ω → ℋ} {t : ℝ}
    (hC_meas : Measurable C_time) (hT_meas : Measurable T)
    (hLt_meas : Measurable (L_cont t)) (hLT_meas : Measurable L_at_T)
    (hCI : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      CondIndepOn P (fun ω ↦ decide (C_time ω < t + ε)) (fun ω ↦ (T ω, L_at_T ω))
        (L_cont t) {ω | t ≤ C_time ω ∧ t ≤ T ω}) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ᵐ ω ∂P[|{ω | t ≤ C_time ω ∧ t ≤ T ω}],
        (condDistrib (fun ω' ↦ decide (C_time ω' < t + ε))
          (fun ω' ↦ (T ω', L_at_T ω', L_cont t ω'))
          (P[|{ω' | t ≤ C_time ω' ∧ t ≤ T ω'}])
          (T ω, L_at_T ω, L_cont t ω)).real {true} =
        (condDistrib (fun ω' ↦ decide (C_time ω' < t + ε)) (L_cont t)
          (P[|{ω' | t ≤ C_time ω' ∧ t ≤ T ω'}]) (L_cont t ω)).real {true} := by
  refine hCI.mono fun ε hCIε ↦ ?_
  let μ := P[|{ω | t ≤ C_time ω ∧ t ≤ T ω}]
  let Z := fun ω ↦ decide (C_time ω < t + ε)
  let X := fun ω ↦ (T ω, L_at_T ω)
  let W := L_cont t
  let U := fun ω ↦ (T ω, L_at_T ω, L_cont t ω)
  have hZ : Measurable Z := by
    have hs : MeasurableSet {ω | C_time ω < t + ε} := hC_meas measurableSet_Iio
    refine measurable_to_countable' fun b ↦ ?_
    cases b
    · convert hs.compl using 1; ext ω; simp [Z]
    · convert hs using 1; ext ω; simp [Z]
  have hX : Measurable X := hT_meas.prodMk hLT_meas
  have hU : Measurable U := hT_meas.prodMk (hLT_meas.prodMk hLt_meas)
  rw [condIndepOn_iff_condIndepFun hLt_meas, condIndepFun_iff_condIndep] at hCIε
  have hsup : MeasurableSpace.comap U inferInstance =
      MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap W inferInstance := by
    let e₁ : ℝ × ℋ × ℒ₀ → (ℝ × ℋ) × ℒ₀ := fun ⟨a, b, c⟩ ↦ ((a, b), c)
    let e₂ : (ℝ × ℋ) × ℒ₀ → ℝ × ℋ × ℒ₀ := fun ⟨⟨a, b⟩, c⟩ ↦ (a, b, c)
    have he₁ : Measurable e₁ :=
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)
    have he₂ : Measurable e₂ :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have hprod : MeasurableSpace.comap (fun ω ↦ (X ω, W ω)) inferInstance =
        MeasurableSpace.comap X inferInstance ⊔ MeasurableSpace.comap W inferInstance := by
      change MeasurableSpace.comap (fun ω ↦ (X ω, W ω))
        (MeasurableSpace.comap Prod.fst inferInstance ⊔
          MeasurableSpace.comap Prod.snd inferInstance) = _
      rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      rfl
    rw [← hprod]
    apply le_antisymm
    · have : U = e₂ ∘ fun ω ↦ (X ω, W ω) := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono he₂.comap_le
    · have : (fun ω ↦ (X ω, W ω)) = e₁ ∘ U := rfl
      rw [this, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono he₁.comap_le
  have hdrop := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    hX.comap_le hLt_meas.comap_le hZ.comap_le hCIε.symm (H := Z ⁻¹' {true})
    ⟨{true}, measurableSet_singleton true, rfl⟩
  rw [← hsup] at hdrop
  have hcd_U := condDistrib_ae_eq_condExp hU hZ (measurableSet_singleton true) (μ := μ)
  have hcd_W := condDistrib_ae_eq_condExp hLt_meas hZ (measurableSet_singleton true) (μ := μ)
  filter_upwards [hcd_U, hdrop, hcd_W] with ω h1 h2 h3
  rw [h1, h2, ← h3]

/-- Continuous-time $\varepsilon \to 0^+$ limit connection to classical conditionally independent
censoring: if $\mathbf{1}(C < t + \varepsilon) \independent (T, \overline{\mathbf{L}}(T)) \mid
\overline{\mathbf{L}}(t)$ on $\{C \ge t,\; T \ge t\}$ for sufficiently small $\varepsilon > 0$,
then for every covariate value $l$ and measurable failure-trajectory event $F$ with positive
conditional probability, the conditional probabilities (and $\varepsilon^{-1}$-scaled hazards) of
$\{C < t + \varepsilon\}$ given $\{C \ge t, T \ge t, \overline{\mathbf{L}}(t) = l,
(T, \overline{\mathbf{L}}(T)) \in F\}$ and given $\{C \ge t, T \ge t,
\overline{\mathbf{L}}(t) = l\}$ coincide eventually as $\varepsilon \to 0^+$ and share identical
`Filter.Tendsto` limits along `𝓝[>] 0`. -/
theorem continuousCensoringHazard_tendsto_iff {Ω ℒ₀ ℋ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace ℒ₀] [MeasurableSingletonClass ℒ₀] [MeasurableSpace ℋ]
    {P : Measure Ω} [IsFiniteMeasure P]
    {T C_time : Ω → ℝ} {L_cont : ℝ → Ω → ℒ₀} {L_at_T : Ω → ℋ}
    {t : ℝ} {l : ℒ₀} {F : Set (ℝ × ℋ)}
    (hC_meas : Measurable C_time) (hT_meas : Measurable T)
    (hLt_meas : Measurable (L_cont t)) (hLT_meas : Measurable L_at_T)
    (hF : MeasurableSet F)
    (hpos : 0 < (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l}])
      ((fun ω ↦ (T ω, L_at_T ω)) ⁻¹' F))
    (hCI : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      CondIndepOn P (fun ω ↦ decide (C_time ω < t + ε)) (fun ω ↦ (T ω, L_at_T ω))
        (L_cont t) {ω | t ≤ C_time ω ∧ t ≤ T ω}) :
    ((fun ε ↦ (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l ∧ (T ω, L_at_T ω) ∈ F}]).real
        {ω | C_time ω < t + ε}) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l}]).real
        {ω | C_time ω < t + ε})) ∧
    (∀ p : ℝ,
      Tendsto (fun ε ↦
          (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l ∧ (T ω, L_at_T ω) ∈ F}]).real
            {ω | C_time ω < t + ε}) (𝓝[>] 0) (𝓝 p) ↔
        Tendsto (fun ε ↦
          (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l}]).real
            {ω | C_time ω < t + ε}) (𝓝[>] 0) (𝓝 p)) ∧
    (∀ h : ℝ,
      Tendsto (fun ε ↦ ε⁻¹ *
          (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l ∧ (T ω, L_at_T ω) ∈ F}]).real
            {ω | C_time ω < t + ε}) (𝓝[>] 0) (𝓝 h) ↔
        Tendsto (fun ε ↦ ε⁻¹ *
          (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l}]).real
            {ω | C_time ω < t + ε}) (𝓝[>] 0) (𝓝 h)) := by
  let R := {ω | t ≤ C_time ω ∧ t ≤ T ω}
  let S_l := {ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l}
  let fullTraj := fun ω ↦ (T ω, L_at_T ω)
  have hR_meas : MeasurableSet R :=
    (hC_meas measurableSet_Ici).inter (hT_meas measurableSet_Ici)
  have hSl_eq : S_l = R ∩ {ω | L_cont t ω = l} := by
    ext ω; simp [S_l, R, and_assoc]
  have hSl_meas : MeasurableSet S_l := by
    rw [hSl_eq]
    exact hR_meas.inter (hLt_meas (measurableSet_singleton l))
  have htraj_meas : Measurable fullTraj := hT_meas.prodMk hLT_meas
  have hev : (fun ε ↦ (P[|{ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l ∧
        (T ω, L_at_T ω) ∈ F}]).real {ω | C_time ω < t + ε}) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε ↦ (P[|S_l]).real {ω | C_time ω < t + ε}) := by
    refine hCI.mono fun ε hCIε ↦ ?_
    let Z := fun ω ↦ decide (C_time ω < t + ε)
    have hZ : Measurable Z := by
      have hs : MeasurableSet {ω | C_time ω < t + ε} := hC_meas measurableSet_Iio
      refine measurable_to_countable' fun b ↦ ?_
      cases b
      · convert hs.compl using 1; ext ω; simp [Z]
      · convert hs using 1; ext ω; simp [Z]
    have hCI_unit : CondIndepOn P Z fullTraj
        (fun ω ↦ ((), L_cont t ω)) R := by
      have hcomap_unit : MeasurableSpace.comap (fun ω ↦ ((), L_cont t ω)) inferInstance =
          MeasurableSpace.comap (L_cont t) inferInstance := by
        apply le_antisymm
        · have heq : (fun ω ↦ ((), L_cont t ω)) = (fun x ↦ ((), x)) ∘ L_cont t := rfl
          rw [heq, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_const.prodMk measurable_id).comap_le
        · have heq : L_cont t = Prod.snd ∘ fun ω ↦ ((), L_cont t ω) := rfl
          rw [heq, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono measurable_snd.comap_le
      rw [condIndepOn_def, hcomap_unit, ← condIndepOn_def]
      exact hCIε
    have hCI_Sl := condIndepOn_of_eq_on_cond hCI_unit hZ htraj_meas measurable_const hLt_meas
      hR_meas (measurableSet_singleton l)
    rw [← hSl_eq] at hCI_Sl
    let μ := P[|S_l]
    have hμ_ne : μ ≠ 0 := by
      intro h0
      have hpos' : 0 < μ (fullTraj ⁻¹' F) := hpos
      rw [h0] at hpos'
      simp at hpos'
    have hP_Sl : P S_l ≠ 0 := by
      intro h0
      exact hμ_ne (cond_eq_zero_of_meas_eq_zero h0)
    have hμ_prob : IsProbabilityMeasure μ := cond_isProbabilityMeasure hP_Sl
    have hce_const : ∀ {E : Set Ω}, MeasurableSet E →
        μ⟦E | MeasurableSpace.comap (fun _ : Ω ↦ ()) inferInstance⟧ =ᵐ[μ]
          fun _ ↦ μ.real E := by
      intro E hE
      refine (ae_eq_condExp_of_forall_setIntegral_eq (measurable_const (a := ())).comap_le
        ((integrable_const (1 : ℝ)).indicator hE)
        (fun _ _ _ ↦ (integrable_const (μ.real E)).integrableOn)
        (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
      obtain ⟨t, _, rfl⟩ := hs
      by_cases ht : () ∈ t
      · have hpre : (fun _ : Ω ↦ ()) ⁻¹' t = univ := by ext _; simp [ht]
        rw [hpre, setIntegral_univ, setIntegral_univ, integral_const, smul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, integral_indicator hE,
          setIntegral_const, smul_eq_mul, mul_one]
      · have hpre : (fun _ : Ω ↦ ()) ⁻¹' t = ∅ := by ext _; simp [ht]
        rw [hpre, setIntegral_empty, setIntegral_empty]
    rw [condIndepOn_iff_condIndepFun measurable_const] at hCI_Sl
    have hce_prod := (condIndepFun_iff_condExp_inter_preimage_eq_mul hZ htraj_meas).mp
      hCI_Sl {true} F (measurableSet_singleton true) hF
    have hZ_pre : Z ⁻¹' {true} = {ω | C_time ω < t + ε} := by
      ext ω; simp [Z]
    rw [hZ_pre] at hce_prod
    have hC_lt : MeasurableSet {ω | C_time ω < t + ε} :=
      hC_meas (measurableSet_Iio (a := t + ε))
    have hce_inter := hce_const (hC_lt.inter (htraj_meas hF))
    have hce_Z := hce_const hC_lt
    have hce_F := hce_const (htraj_meas hF)
    have hmul_real : μ.real ({ω | C_time ω < t + ε} ∩ fullTraj ⁻¹' F) =
        μ.real {ω | C_time ω < t + ε} * μ.real (fullTraj ⁻¹' F) := by
      have hae : (fun _ : Ω ↦ μ.real ({ω | C_time ω < t + ε} ∩ fullTraj ⁻¹' F)) =ᵐ[μ]
          fun _ ↦ μ.real {ω | C_time ω < t + ε} * μ.real (fullTraj ⁻¹' F) := by
        filter_upwards [hce_inter, hce_prod, hce_Z, hce_F] with ω h1 h2 h3 h4
        change (fun _ : Ω ↦ μ.real ({ω | C_time ω < t + ε} ∩ fullTraj ⁻¹' F)) ω = _
        rw [← h1, h2]
        dsimp only
        rw [h3, h4]
      obtain ⟨ω₀, hω₀⟩ := hae.exists
      exact hω₀
    have hset_SF : {ω | t ≤ C_time ω ∧ t ≤ T ω ∧ L_cont t ω = l ∧ (T ω, L_at_T ω) ∈ F} =
        S_l ∩ fullTraj ⁻¹' F := by
      ext ω; simp [S_l, fullTraj, and_assoc]
    dsimp only
    rw [hset_SF, ← cond_cond_eq_cond_inter hSl_meas (htraj_meas hF) P,
      measureReal_def, cond_apply (htraj_meas hF), ENNReal.toReal_mul, ENNReal.toReal_inv,
      inter_comm (fullTraj ⁻¹' F)]
    change (μ.real (fullTraj ⁻¹' F))⁻¹ * μ.real ({ω | C_time ω < t + ε} ∩ fullTraj ⁻¹' F) =
      μ.real {ω | C_time ω < t + ε}
    have hne : μ.real (fullTraj ⁻¹' F) ≠ 0 :=
      (ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)).ne'
    rw [hmul_real, mul_left_comm, inv_mul_cancel₀ hne, mul_one]
  refine ⟨hev, fun p ↦ tendsto_congr' hev, fun h ↦ tendsto_congr' ?_⟩
  exact hev.mono fun ε hε ↦ congrArg (ε⁻¹ * ·) hε

end ClassicalSurvivalConnection

end

end Papers.arxiv_2511_17379
