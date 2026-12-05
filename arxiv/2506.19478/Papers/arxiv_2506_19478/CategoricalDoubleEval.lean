module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Döring, Benedikt Wille, Maximilian
   Birr, Mihail Bîrsan, Martin Slowik, "ADDQ: Adaptive Distributional Double Q-Learning",
   arXiv:2506.19478 (v1), https://arxiv.org/abs/2506.19478. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19478.DoubleEvalBounds

import Mathlib.Probability.ConditionalExpectation

/-!
# Double Categorical Temporal-Difference Policy Evaluation (Lemma F.4)

Formalizes Lemma F.4 of `arXiv:2506.19478v1`
under standard Lean axioms: adaptive double categorical TD policy evaluation `(ηA_t, ηB_t)`
converges almost surely in `supCramerDist` to the unique fixed point `η_C` of `Π_C T^π`.

## Main declarations

* `Papers.arxiv_2506_19478.lemma_f4_double_categorical_policy_eval`,
  `Papers.arxiv_2506_19478.lemma_f4_double_categorical_policy_eval_exists`:
  almost-sure `supCramerDist` convergence of adaptive double categorical TD policy evaluation
  to the unique fixed point `η_C` of `Π_C T^π`.

## Source correspondence

* Appendix F Lemma F.4 (`\label{lem: double categorical policy evaluation}`,
  `main.tex`, lines 1668–1680, 1913–1964).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Lemma F.4: Double Categorical Policy Evaluation Convergence -/

section DoublePolicyEval

/-- Lemma F.4 (`\label{lem: double categorical policy evaluation}`, `main.tex:1668-1680,
1913-1964`): under Robbins–Monro step sizes, bounded rewards within
`[(1 - γ) θ 0, (1 - γ) θ (Fin.last m)]`, independent fair-coin updates `updA`, and
`ℱ (t + 1)`-measurable mixing weights `βA, βB ∈ [0, 1]`, both `ηA_t` and `ηB_t` converge almost
surely in `supCramerDist` to the fixed point `ηC` of `projDistBellmanOp θ hθ κ π γ`. -/
theorem lemma_f4_double_categorical_policy_eval {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [DecidableEq A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A)
    {Rmin Rmax γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRmin : θ 0 ≤ Rmin / (1 - γ)) (hRmax : Rmax / (1 - γ) ≤ θ (Fin.last m))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) {P : Measure Ω}
    [IsProbabilityMeasure P]
    {s : ℕ → Ω → S} {a : ℕ → Ω → A} {α : ℕ → Ω → (S × A) → ℝ}
    {R : ℕ → Ω → ℝ} {S_next : ℕ → Ω → S} {A_next : ℕ → Ω → A}
    {updA : ℕ → Ω → Bool} {βA βB : ℕ → Ω → ℝ} {ηA ηB : ℕ → Ω → S × A → Measure ℝ}
    {ηC : S × A → Measure ℝ} (hηC_fix : projDistBellmanOp θ hθ κ π γ ηC = ηC)
    (hη0A_prob : ∀ ω sa, IsProbabilityMeasure (ηA 0 ω sa))
    (hη0B_prob : ∀ ω sa, IsProbabilityMeasure (ηB 0 ω sa))
    (hη0A_supp : ∀ ω sa, ηA 0 ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hη0B_supp : ∀ ω sa, ηB 0 ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hη0A_meas : ∀ sa, Measurable[ℱ 0] fun ω ↦ ηA 0 ω sa)
    (hη0B_meas : ∀ sa, Measurable[ℱ 0] fun ω ↦ ηB 0 ω sa)
    (hs_meas : ∀ t, Measurable[ℱ t] (s t))
    (ha_meas : ∀ t, Measurable[ℱ t] (a t))
    (hα_meas : ∀ t sa, Measurable[ℱ t] fun ω ↦ α t ω sa)
    (hα_bdd : ∀ t ω sa, 0 ≤ α t ω sa ∧ α t ω sa ≤ 1)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂P,
      ¬ Summable (fun t ↦ if sa = (s t ω, a t ω) then α t ω sa else 0))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂P,
      Summable (fun t ↦ (if sa = (s t ω, a t ω) then α t ω sa else 0) ^ 2))
    (hR_meas : ∀ t, Measurable[ℱ (t + 1)] (R t))
    (hR_bdd : ∀ t ω, R t ω ∈ Set.Icc Rmin Rmax)
    (hSn_meas : ∀ t, Measurable[ℱ (t + 1)] (S_next t))
    (hAn_meas : ∀ t, Measurable[ℱ (t + 1)] (A_next t))
    (hupd_meas : ∀ t, Measurable[ℱ (t + 1)] (updA t))
    (hβA_meas : ∀ t, Measurable[ℱ (t + 1)] (βA t))
    (hβB_meas : ∀ t, Measurable[ℱ (t + 1)] (βB t))
    (hβA_bdd : ∀ t ω, βA t ω ∈ Set.Icc (0 : ℝ) 1)
    (hβB_bdd : ∀ t ω, βB t ω ∈ Set.Icc (0 : ℝ) 1)
    (hupd_indep : ∀ t, Indep
      (ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (R t ω, S_next t ω, A_next t ω)) inferInstance)
      (MeasurableSpace.comap (updA t) inferInstance) P)
    (hupd_half : ∀ t, P {ω | updA t ω = true} = 1 / 2)
    (hlaw : ∀ t (B : Set ℝ) s' a', MeasurableSet B →
      P[Set.indicator {ω | R t ω ∈ B ∧ S_next t ω = s' ∧ A_next t ω = a'} 1 | ℱ t] =ᵐ[P]
        fun ω ↦ (κ (s t ω) (a t ω)).real (B ×ˢ {s'}) * (π s' a').toReal)
    (hrec : ∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
      addqStep (categoricalCramerProj θ hθ) (updA t ω) (α t ω (s t ω, a t ω))
        (βA t ω) (βB t ω) γ (R t ω) (ηA t ω) (ηB t ω) (s t ω, a t ω)
        (S_next t ω) (A_next t ω) (A_next t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ supCramerDist (ηA t ω) ηC) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ supCramerDist (ηB t ω) ηC) atTop (𝓝 0) := by
  classical
  by_cases hSA : Nonempty (S × A)
  · have hθ_le : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le _)
    have hηC_eq : ∀ p, ηC p = categoricalCramerProj θ hθ (distBellmanOp κ π γ ηC p) := fun p ↦ by
      have hr := congrFun hηC_fix p; rw [projDistBellmanOp_def] at hr; exact hr.symm
    have hηC_prob : ∀ p, IsProbabilityMeasure (ηC p) := fun p ↦ by rw [hηC_eq p]; infer_instance
    have hηC_supp : ∀ p, ηC p (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun p ↦ by
      rw [hηC_eq p, categoricalCramerProj_def]
      exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
    have hηC_norm : ∀ p, HasFiniteCramerNorm (ηC p) := fun p ↦
      hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hηC_supp p)
    have hinv := addq_policy_eval_invariants θ hθ hγ₀ ℱ hη0A_prob hη0B_prob hη0A_supp hη0B_supp
      hη0A_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hR_meas hSn_meas hAn_meas hAn_meas
      hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd hrec
    let ηSide : Bool → ℕ → Ω → S × A → Measure ℝ := fun b ↦ if b then ηA else ηB
    let ηOther : Bool → ℕ → Ω → S × A → Measure ℝ := fun b ↦ if b then ηB else ηA
    let βSide : Bool → ℕ → Ω → ℝ := fun b ↦ if b then βA else βB
    have hSide_prob : ∀ b t ω sa, IsProbabilityMeasure (ηSide b t ω sa) := fun b t ω sa ↦ by
      cases b <;> [exact (hinv t).2.1 ω sa; exact (hinv t).1 ω sa]
    have hOther_prob : ∀ b t ω sa, IsProbabilityMeasure (ηOther b t ω sa) := fun b t ω sa ↦ by
      cases b <;> [exact (hinv t).1 ω sa; exact (hinv t).2.1 ω sa]
    have hSide_supp : ∀ b t ω sa, ηSide b t ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 :=
      fun b t ω sa ↦ by cases b <;> [exact (hinv t).2.2.2.1 ω sa; exact (hinv t).2.2.1 ω sa]
    have hOther_supp : ∀ b t ω sa, ηOther b t ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 :=
      fun b t ω sa ↦ by cases b <;> [exact (hinv t).2.2.1 ω sa; exact (hinv t).2.2.2.1 ω sa]
    have hSide_meas : ∀ b t sa, Measurable[ℱ t] fun ω ↦ ηSide b t ω sa := fun b t sa ↦ by
      cases b <;> [exact (hinv t).2.2.2.2.2 sa; exact (hinv t).2.2.2.2.1 sa]
    have hOther_meas : ∀ b t sa, Measurable[ℱ t] fun ω ↦ ηOther b t ω sa := fun b t sa ↦ by
      cases b <;> [exact (hinv t).2.2.2.2.1 sa; exact (hinv t).2.2.2.2.2 sa]
    have hSide_norm : ∀ b t ω sa, HasFiniteCramerNorm (ηSide b t ω sa) := fun b t ω sa ↦
      let _ := hSide_prob b t ω sa
      hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hSide_supp b t ω sa)
    have hβS_meas : ∀ b t, Measurable[ℱ (t + 1)] (βSide b t) := fun b t ↦ by
      cases b <;> [exact hβB_meas t; exact hβA_meas t]
    have hβS_bdd : ∀ b t ω, βSide b t ω ∈ Set.Icc (0 : ℝ) 1 := fun b t ω ↦ by
      cases b <;> [exact hβB_bdd t ω; exact hβA_bdd t ω]
    let ℱtilde : Filtration ℕ mΩ :=
      { seq := fun t ↦ ℱ t ⊔ MeasurableSpace.comap (updA t) inferInstance
        mono' := fun i j hij ↦ by
          rcases hij.eq_or_lt with rfl | hlt
          · exact le_rfl
          · exact sup_le ((ℱ.mono hlt.le).trans le_sup_left)
              (((hupd_meas i).comap_le.trans (ℱ.mono (Nat.succ_le_of_lt hlt))).trans le_sup_left)
        le' := fun t ↦ sup_le (ℱ.le t) ((hupd_meas t).comap_le.trans (ℱ.le (t + 1))) }
    have hℱ_le_tilde : ∀ t, ℱ t ≤ ℱtilde t := fun t ↦ le_sup_left
    have hℱ1_le_tilde1 : ∀ t, ℱ (t + 1) ≤ ℱtilde (t + 1) := fun t ↦ le_sup_left
    let coin : Bool → ℕ → Ω → Bool := fun b t ω ↦ if b then updA t ω else !updA t ω
    have hcoin_indep : ∀ b t, Indep
        (ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (R t ω, S_next t ω, A_next t ω)) inferInstance)
        (MeasurableSpace.comap (coin b t) inferInstance) P := fun b t ↦ by
      have hcom : MeasurableSpace.comap (coin b t) inferInstance ≤
          MeasurableSpace.comap (updA t) inferInstance := by
        cases b
        · have : coin false t = Bool.not ∘ updA t := rfl
          rw [this, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono (measurable_of_finite Bool.not).comap_le
        · exact le_rfl
      exact indep_of_indep_of_le_right (hupd_indep t) hcom
    let αVisit : ℕ → Ω → S × A → ℝ := fun t ω sa ↦
      if sa = (s t ω, a t ω) then α t ω sa else 0
    let αEff : Bool → ℕ → Ω → S × A → ℝ := fun b t ω sa ↦
      αVisit t ω sa * if coin b t ω then 1 else 0
    let ζ : ℕ → Ω → Bool × (S × A) → ℝ := fun t ω p ↦
      2 * αEff p.1 t ω p.2 - αEff p.1 t ω p.2 ^ 2
    let μTarg : Bool → ℕ → Ω → Measure ℝ := fun b t ω ↦ categoricalCramerProj θ hθ
      (bootstrapPushforward (R t ω) γ
        (addqTargetMixture (βSide b t ω) (ηSide b t ω (S_next t ω, A_next t ω))
          (ηOther b t ω (S_next t ω, A_next t ω))))
    have hμTarg_prob : ∀ b t ω, IsProbabilityMeasure (μTarg b t ω) := fun b t ω ↦ by
      let _ := hSide_prob b t ω (S_next t ω, A_next t ω)
      let _ := hOther_prob b t ω (S_next t ω, A_next t ω)
      have _ := isProbabilityMeasure_addqTargetMixture (hβS_bdd b t ω).1 (hβS_bdd b t ω).2
        (ηSide b t ω (S_next t ω, A_next t ω)) (ηOther b t ω (S_next t ω, A_next t ω))
      dsimp only [μTarg]; infer_instance
    have hμTarg_supp : ∀ b t ω, μTarg b t ω (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 :=
      fun b t ω ↦ by
        dsimp only [μTarg]; rw [categoricalCramerProj_def]
        exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
    have hμTarg_norm : ∀ b t ω, HasFiniteCramerNorm (μTarg b t ω) := fun b t ω ↦
      let _ := hμTarg_prob b t ω
      hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hμTarg_supp b t ω)
    have hμTarg_meas : ∀ b t, Measurable[ℱ (t + 1)] (μTarg b t) := fun b t ↦ by
      have : ∀ ω, IsProbabilityMeasure (ηSide b t ω (S_next t ω, A_next t ω)) :=
        fun ω ↦ hSide_prob b t ω _
      have : ∀ ω, IsProbabilityMeasure (ηOther b t ω (S_next t ω, A_next t ω)) :=
        fun ω ↦ hOther_prob b t ω _
      have hprob_mix : ∀ ω, IsProbabilityMeasure (addqTargetMixture (βSide b t ω)
          (ηSide b t ω (S_next t ω, A_next t ω))
          (ηOther b t ω (S_next t ω, A_next t ω))) := fun ω ↦
        isProbabilityMeasure_addqTargetMixture (hβS_bdd b t ω).1 (hβS_bdd b t ω).2 _ _
      have : ∀ ω, IsProbabilityMeasure (bootstrapPushforward (R t ω) γ
          (addqTargetMixture (βSide b t ω) (ηSide b t ω (S_next t ω, A_next t ω))
            (ηOther b t ω (S_next t ω, A_next t ω)))) := fun ω ↦ inferInstance
      have hle := ℱ.mono (Nat.le_succ t)
      have hSA : Measurable[ℱ (t + 1)] fun ω ↦ (S_next t ω, A_next t ω) :=
        (hSn_meas t).prodMk (hAn_meas t)
      have hmix : Measurable[ℱ (t + 1)] fun ω ↦ addqTargetMixture (βSide b t ω)
          (ηSide b t ω (S_next t ω, A_next t ω))
          (ηOther b t ω (S_next t ω, A_next t ω)) :=
        measurable_addqTargetMixture (hβS_meas b t) (hβS_bdd b t)
          (measurable_eval_discrete (fun p ↦ (hSide_meas b t p).mono hle le_rfl) hSA)
          (measurable_eval_discrete (fun p ↦ (hOther_meas b t p).mono hle le_rfl) hSA)
      have hboot := @measurable_bootstrapPushforward Ω (ℱ (t + 1)) (R t) γ hγ₀ _ hprob_mix
        (hR_meas t) hmix
      exact @measurable_categoricalCramerProj Ω (ℱ (t + 1)) m θ hθ _ _ hboot
    have hαVisit_rm : ∀ sa, IsAdaptedRobbinsMonro (fun t ω ↦ αVisit t ω sa) ℱ P := fun sa ↦ by
      refine isAdaptedRobbinsMonro_iff.mpr ⟨fun t ↦ ?_, fun t ω ↦ ?_, hα_ns sa, hα_sq sa⟩
      · have hset : MeasurableSet[ℱ t] {ω | sa = (s t ω, a t ω)} := by
          have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            exact eq_comm
          rw [heq]; exact ((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa)
        exact (Measurable.ite hset (hα_meas t sa) measurable_const).stronglyMeasurable
      · dsimp only [αVisit]; split_ifs <;> [exact hα_bdd t ω sa; exact ⟨le_rfl, zero_le_one⟩]
    have hαEff_rm_shift : ∀ b sa,
        IsAdaptedRobbinsMonro (fun t ω ↦ αEff b t ω sa) (natShiftFiltration ℱ 1) P :=
      fun b sa ↦ by
        let Y : ℕ → Ω → ℝ := fun t ω ↦ if coin b t ω then 1 else 0
        have hY_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Y t) := fun t ↦ by
          have hc : Measurable[ℱ (t + 1)] (coin b t) := by
            cases b
            · exact (measurable_of_finite Bool.not).comp (hupd_meas t)
            · exact hupd_meas t
          exact (Measurable.ite (hc (measurableSet_singleton true)) measurable_const
            measurable_const).stronglyMeasurable
        have hY_bdd : ∀ t ω, 0 ≤ Y t ω ∧ Y t ω ≤ 1 := fun t ω ↦ by
          dsimp only [Y]; split_ifs <;> norm_num
        have hY_cond : ∀ t, P[Y t | ℱ t] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) := fun t ↦ by
          have hc_ind : Indep (ℱ t) (MeasurableSpace.comap (updA t) inferInstance) P :=
            indep_of_indep_of_le_left (hupd_indep t) le_sup_left
          have hY_m : Measurable[MeasurableSpace.comap (updA t) inferInstance] (Y t) := by
            have hup : Measurable[MeasurableSpace.comap (updA t) inferInstance] (updA t) :=
              measurable_iff_comap_le.mpr le_rfl
            have hc : Measurable[MeasurableSpace.comap (updA t) inferInstance] (coin b t) := by
              cases b
              · exact (measurable_of_finite Bool.not).comp hup
              · exact hup
            exact Measurable.ite (hc (measurableSet_singleton true)) measurable_const
              measurable_const
          have hind_eq := condExp_indep_eq ((hupd_meas t).comap_le.trans (ℱ.le (t + 1))) (ℱ.le t)
            hY_m.stronglyMeasurable hc_ind.symm
          refine hind_eq.trans (Eventually.of_forall fun _ ↦ ?_)
          have hfalse : P {ω | updA t ω = false} = 1 / 2 := by
            have hc : {ω | updA t ω = false} = {ω | updA t ω = true}ᶜ := by
              ext ω; cases updA t ω <;> simp
            have hm1 : MeasurableSet {ω | updA t ω = true} :=
              ((hupd_meas t).mono (ℱ.le (t + 1)) le_rfl) (measurableSet_singleton true)
            rw [hc, measure_compl hm1 (measure_ne_top P _), measure_univ, hupd_half t, one_div]
            exact ENNReal.one_sub_inv_two
          have heq_ind : Y t = {ω | coin b t ω = true}.indicator (1 : Ω → ℝ) := by
            ext ω; simp [Y, Set.indicator_apply]
          have hm_c : MeasurableSet {ω | coin b t ω = true} := by
            cases b
            · have heq : {ω | coin false t ω = true} = {ω | updA t ω = false} := by
                ext ω; simp [coin]
              rw [heq]; exact ((hupd_meas t).mono (ℱ.le (t + 1)) le_rfl)
                (measurableSet_singleton false)
            · exact ((hupd_meas t).mono (ℱ.le (t + 1)) le_rfl) (measurableSet_singleton true)
          rw [heq_ind, integral_indicator_one hm_c, measureReal_def]
          cases b
          · have heq : {ω | coin false t ω = true} = {ω | updA t ω = false} := by
              ext ω; simp [coin]
            rw [heq, hfalse]; norm_num
          · change (P {ω | updA t ω = true}).toReal = 1 / 2
            rw [hupd_half t]; norm_num
        exact adaptedRobbinsMonro_mul_coin (hαVisit_rm sa) hY_meas hY_bdd hY_cond
    have hαEff_meas_tilde : ∀ b t sa, StronglyMeasurable[ℱtilde t] (fun ω ↦ αEff b t ω sa) :=
      fun b t sa ↦ by
        have hV : Measurable[ℱtilde t] (fun ω ↦ αVisit t ω sa) :=
          ((hαVisit_rm sa).stronglyAdapted t).measurable.mono (hℱ_le_tilde t) le_rfl
        have hup : Measurable[ℱtilde t] (updA t) :=
          ((measurable_iff_comap_le (f := updA t)).mpr le_rfl).mono (ma' := ℱtilde t) le_sup_right
            le_rfl
        have hY : Measurable[ℱtilde t] (fun ω ↦ if coin b t ω then (1 : ℝ) else 0) := by
          have hc : Measurable[ℱtilde t] (coin b t) := by
            cases b
            · exact (measurable_of_finite Bool.not).comp hup
            · exact hup
          exact Measurable.ite (hc (measurableSet_singleton true)) measurable_const measurable_const
        exact (hV.mul hY).stronglyMeasurable
    have hαEff_rm_tilde : ∀ p : Bool × (S × A),
        IsAdaptedRobbinsMonro (fun t ω ↦ αEff p.1 t ω p.2) ℱtilde P := fun ⟨b, sa⟩ ↦
      isAdaptedRobbinsMonro_iff.mpr
        ⟨fun t ↦ hαEff_meas_tilde b t sa,
          fun t ω ↦ ⟨(hαEff_rm_shift b sa).nonneg t ω, (hαEff_rm_shift b sa).le_one t ω⟩,
          (hαEff_rm_shift b sa).ae_not_summable, (hαEff_rm_shift b sa).ae_summable_sq⟩
    have hζ_rm : ∀ p : Bool × (S × A),
        IsAdaptedRobbinsMonro (fun t ω ↦ ζ t ω p) ℱtilde P := fun p ↦
      (hαEff_rm_tilde p).two_mul_sub_sq
    let X : ℕ → Ω → Bool × (S × A) → ℝ := fun t ω p ↦
      cramerDistSq (ηSide p.1 t ω p.2) (ηC p.2)
    let F : ℕ → Ω → Bool × (S × A) → ℝ := fun t ω p ↦
      (αEff p.1 t ω p.2 * cramerDistSq (μTarg p.1 t ω) (ηC p.2) +
        2 * (1 - αEff p.1 t ω p.2) * (if p.2 = (s t ω, a t ω) then
          cramerInner (ηSide p.1 t ω p.2) (ηC p.2) (μTarg p.1 t ω) (ηC p.2) else 0)) /
        (2 - αEff p.1 t ω p.2)
    have hrec_X : ∀ t ω p, X (t + 1) ω p =
        (1 - ζ t ω p) * X t ω p + ζ t ω p * F t ω p := by
      rintro t ω ⟨b, sa⟩
      have hupd_step : ηSide b (t + 1) ω sa =
          ENNReal.ofReal (1 - αEff b t ω sa) • ηSide b t ω sa +
            ENNReal.ofReal (αEff b t ω sa) • μTarg b t ω := by
        cases b
        · have hr := congrArg (fun q ↦ q.2 sa) (hrec t ω)
          rw [addqStep_snd_apply] at hr
          dsimp only [ηSide, ηOther, βSide, μTarg, αEff, αVisit, coin] at hr ⊢
          rcases Bool.dichotomy (updA t ω) with hupd | hupd
          · by_cases hsa : sa = (s t ω, a t ω)
            · simp only [hupd, Bool.false_eq_true, Bool.not_false, hsa, and_self, ↓reduceIte,
                mul_one] at hr ⊢
              exact hr
            · simp only [hupd, Bool.false_eq_true, Bool.not_false, hsa, and_false, ↓reduceIte,
                zero_mul] at hr ⊢
              exact hr
          · simp only [hupd, Bool.false_eq_true, Bool.not_true, false_and, ↓reduceIte,
              mul_zero] at hr ⊢
            exact hr
        · have hr := congrArg (fun q ↦ q.1 sa) (hrec t ω)
          rw [addqStep_fst_apply] at hr
          dsimp only [ηSide, ηOther, βSide, μTarg, αEff, αVisit, coin] at hr ⊢
          rcases Bool.dichotomy (updA t ω) with hupd | hupd
          · simp only [hupd, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero] at hr ⊢
            exact hr
          · by_cases hsa : sa = (s t ω, a t ω)
            · simp only [hupd, hsa, and_self, ↓reduceIte, mul_one] at hr ⊢
              exact hr
            · simp only [hupd, hsa, and_false, ↓reduceIte, zero_mul] at hr ⊢
              exact hr
      have ha_bdd : 0 ≤ αEff b t ω sa ∧ αEff b t ω sa ≤ 1 :=
        ⟨(hαEff_rm_tilde (b, sa)).nonneg t ω, (hαEff_rm_tilde (b, sa)).le_one t ω⟩
      have hconv := cramerDistSq_convexComb_left (hSide_norm b t ω sa) (hμTarg_norm b t ω)
        (hηC_norm sa) ha_bdd.1 ha_bdd.2
      rw [← hupd_step] at hconv
      change cramerDistSq (ηSide b (t + 1) ω sa) (ηC sa) = _ at hconv
      dsimp only [X, ζ, F]
      by_cases hsa : sa = (s t ω, a t ω)
      · simp only [eq_true hsa, ↓reduceIte]
        rw [hconv]
        have h2a : (2 : ℝ) - αEff b t ω sa ≠ 0 := by linarith [ha_bdd.2]
        field_simp [h2a]; ring
      · have ha0 : αEff b t ω sa = 0 := by simp [αEff, αVisit, hsa]
        rw [hconv, ha0]
        ring
    have hX0 : ∀ p, StronglyMeasurable[ℱtilde 0] (fun ω ↦ X 0 ω p) := fun ⟨b, sa⟩ ↦ by
      have : ∀ ω, IsProbabilityMeasure (ηSide b 0 ω sa) := fun ω ↦ hSide_prob b 0 ω sa
      have : ∀ _ : Ω, IsProbabilityMeasure (ηC sa) := fun _ ↦ hηC_prob sa
      exact ((measurable_cramerDistSq_of_support_Icc hθ_le (fun ω ↦ hSide_supp b 0 ω sa)
        (fun _ ↦ hηC_supp sa) (hSide_meas b 0 sa) measurable_const).mono (ma' := ℱtilde 0)
        (hℱ_le_tilde 0) le_rfl).stronglyMeasurable
    have hF_meas : ∀ t p, StronglyMeasurable[ℱtilde (t + 1)] (fun ω ↦ F t ω p) :=
      fun t ⟨b, sa⟩ ↦ by
        have : ∀ ω, IsProbabilityMeasure (ηSide b t ω sa) := fun ω ↦ hSide_prob b t ω sa
        have : ∀ _ : Ω, IsProbabilityMeasure (ηC sa) := fun _ ↦ hηC_prob sa
        have : ∀ ω, IsProbabilityMeasure (μTarg b t ω) := fun ω ↦ hμTarg_prob b t ω
        have hm_α : Measurable[ℱtilde (t + 1)] fun ω ↦ αEff b t ω sa :=
          ((hαEff_meas_tilde b t sa).mono (ℱtilde.mono (Nat.le_succ t))).measurable
        have hle := ℱ.mono (Nat.le_succ t)
        have hℱ1 := hℱ1_le_tilde1 t
        have hm_D : Measurable[ℱtilde (t + 1)] fun ω ↦ cramerDistSq (μTarg b t ω) (ηC sa) :=
          (measurable_cramerDistSq_of_support_Icc hθ_le (hμTarg_supp b t) (fun _ ↦ hηC_supp sa)
            (hμTarg_meas b t) measurable_const).mono hℱ1 le_rfl
        have hm_I : Measurable[ℱtilde (t + 1)] fun ω ↦
            cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa) :=
          (measurable_cramerInner_of_support_Icc hθ_le (fun ω ↦ hSide_supp b t ω sa)
            (fun _ ↦ hηC_supp sa) (hμTarg_supp b t) (fun _ ↦ hηC_supp sa)
            ((hSide_meas b t sa).mono hle le_rfl) measurable_const
            (hμTarg_meas b t) measurable_const).mono hℱ1 le_rfl
        have hset : MeasurableSet[ℱtilde (t + 1)] {ω | sa = (s t ω, a t ω)} := by
          have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            exact eq_comm
          rw [heq]
          exact hℱ1 _ (hle _ (((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa)))
        have hm_term : Measurable[ℱtilde (t + 1)] fun ω ↦
            if sa = (s t ω, a t ω) then
              cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa) else 0 :=
          Measurable.ite hset hm_I measurable_const
        dsimp only [F]
        exact (((hm_α.mul hm_D).add
          ((measurable_const.mul (measurable_const.sub hm_α)).mul hm_term)).div
          (measurable_const.sub hm_α)).stronglyMeasurable
    have hside_bounds : ∀ b t sa,
        (∀ ω, cramerDistSq (μTarg b t ω) (ηC sa) ≤ θ (Fin.last m) - θ 0 ∧
          |cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa)| ≤
            θ (Fin.last m) - θ 0) ∧
        (∀ᵐ ω ∂P, |P[fun ω' ↦ if sa = (s t ω', a t ω') then
            cramerInner (ηSide b t ω' sa) (ηC sa) (μTarg b t ω') (ηC sa) else 0 | ℱtilde t] ω| ≤
          Real.sqrt γ * max (supCramerDistSq (ηSide b t ω) ηC)
            (supCramerDistSq (ηOther b t ω) ηC)) := fun b t sa ↦ by
      have hSn_m : Measurable[mΩ] (S_next t) := (hSn_meas t).mono (ℱ.le (t + 1)) le_rfl
      have hAn_m : Measurable[mΩ] (A_next t) := (hAn_meas t).mono (ℱ.le (t + 1)) le_rfl
      have hβ_m : Measurable[mΩ] (βSide b t) := (hβS_meas b t).mono (ℱ.le (t + 1)) le_rfl
      have hc_m : Measurable[mΩ] (coin b t) := by
        cases b
        · exact ((measurable_of_finite Bool.not).comp (hupd_meas t)).mono (ℱ.le (t + 1)) le_rfl
        · exact (hupd_meas t).mono (ℱ.le (t + 1)) le_rfl
      have hbd := double_eval_side_bounds θ hθ κ π hγ₀ hγ₁ hRmin hRmax (ℱ.le t) (hs_meas t)
        (ha_meas t) ((hR_meas t).mono (ℱ.le (t + 1)) le_rfl) (hR_bdd t) hSn_m hAn_m hβ_m
        (hβS_bdd b t) (hSide_prob b t) (hOther_prob b t) (hSide_supp b t) (hOther_supp b t)
        (hSide_meas b t) (hOther_meas b t) hηC_fix (hlaw t) hc_m (hcoin_indep b t) sa
      have hfil : ℱ t ⊔ MeasurableSpace.comap (coin b t) inferInstance = ℱtilde t := by
        cases b
        · dsimp only [ℱtilde]
          have hcom : MeasurableSpace.comap (coin false t) inferInstance =
              MeasurableSpace.comap (updA t) inferInstance := by
            refine le_antisymm ?_ ?_
            · have : coin false t = Bool.not ∘ updA t := rfl
              rw [this, ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono (measurable_of_finite Bool.not).comap_le
            · have : updA t = Bool.not ∘ coin false t := by
                ext ω; dsimp only [Function.comp_apply, coin]
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_not]
              rw [this, ← MeasurableSpace.comap_comp]
              exact MeasurableSpace.comap_mono (measurable_of_finite Bool.not).comap_le
          rw [hcom]
        · rfl
      simpa only [hfil] using hbd
    let C : ℝ := θ (Fin.last m) - θ 0
    have hC₀ : 0 ≤ C := sub_nonneg.mpr hθ_le
    have hF_bd' : ∀ t ω p, |F t ω p| ≤ C := fun t ω ⟨b, sa⟩ ↦ by
      have ha_bdd : 0 ≤ αEff b t ω sa ∧ αEff b t ω sa ≤ 1 :=
        ⟨(hαEff_rm_tilde (b, sa)).nonneg t ω, (hαEff_rm_tilde (b, sa)).le_one t ω⟩
      have hden_pos : 0 < 2 - αEff b t ω sa := by linarith [ha_bdd.2]
      have hbd1 := (hside_bounds b t sa).1 ω
      have hD : |cramerDistSq (μTarg b t ω) (ηC sa)| ≤ C := by
        rw [abs_of_nonneg (cramerDistSq_nonneg _ _)]; exact hbd1.1
      have hI : |if sa = (s t ω, a t ω) then
          cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa) else 0| ≤ C := by
        split_ifs
        · exact hbd1.2
        · rw [abs_zero]; exact hC₀
      dsimp only [F]
      rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      have ha1 : |αEff b t ω sa * cramerDistSq (μTarg b t ω) (ηC sa)| =
          αEff b t ω sa * |cramerDistSq (μTarg b t ω) (ηC sa)| := by
        rw [abs_mul, abs_of_nonneg ha_bdd.1]
      have ha2 : |2 * (1 - αEff b t ω sa) * if sa = (s t ω, a t ω) then
          cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa) else 0| =
          2 * (1 - αEff b t ω sa) * |if sa = (s t ω, a t ω) then
            cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa) else 0| := by
        rw [abs_mul, abs_of_nonneg (by linarith [ha_bdd.2])]
      refine (abs_add_le _ _).trans ?_
      rw [ha1, ha2]
      calc αEff b t ω sa * |cramerDistSq (μTarg b t ω) (ηC sa)| +
            2 * (1 - αEff b t ω sa) * |if sa = (s t ω, a t ω) then
              cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa) else 0|
          ≤ αEff b t ω sa * C + 2 * (1 - αEff b t ω sa) * C := add_le_add
            (mul_le_mul_of_nonneg_left hD ha_bdd.1)
            (mul_le_mul_of_nonneg_left hI (by linarith [ha_bdd.2]))
        _ = C * (2 - αEff b t ω sa) := by ring
    have hF_L2 : ∀ t p, MemLp (fun ω ↦ F t ω p) 2 P := fun t p ↦
      MemLp.of_bound ((hF_meas t p).mono (ℱtilde.le (t + 1))).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bd' t ω p)
    let c : ℕ → Ω → ℝ := fun t ω ↦ C * ∑ q : Bool × (S × A), αEff q.1 t ω q.2
    have hc_zero : ∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0) := by
      have hall : ∀ᵐ ω ∂P, ∀ q : Bool × (S × A), Tendsto (fun t ↦ αEff q.1 t ω q.2) atTop (𝓝 0) :=
        ae_all_iff.mpr fun q ↦ (hαEff_rm_tilde q).ae_tendsto_zero
      filter_upwards [hall] with ω hq
      have hs : Tendsto (fun t ↦ ∑ q : Bool × (S × A), αEff q.1 t ω q.2) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun q _ ↦ hq q
      simpa [c] using tendsto_const_nhds.mul hs
    have hmean : ∀ t p,
        (fun ω ↦ |P[fun ω' ↦ F t ω' p | ℱtilde t] ω|) ≤ᵐ[P]
          fun ω ↦ Real.sqrt γ * ‖X t ω‖ + c t ω := fun t ⟨b, sa⟩ ↦ by
      let w1 : Ω → ℝ := fun ω ↦ αEff b t ω sa / (2 - αEff b t ω sa)
      let w2 : Ω → ℝ := fun ω ↦ 2 * (1 - αEff b t ω sa) / (2 - αEff b t ω sa)
      let D : Ω → ℝ := fun ω ↦ cramerDistSq (μTarg b t ω) (ηC sa)
      let term : Ω → ℝ := fun ω ↦ if sa = (s t ω, a t ω) then
        cramerInner (ηSide b t ω sa) (ηC sa) (μTarg b t ω) (ηC sa) else 0
      have hw1_m : StronglyMeasurable[ℱtilde t] w1 := by
        have hm := (hαEff_meas_tilde b t sa).measurable
        exact (hm.div (measurable_const.sub hm)).stronglyMeasurable
      have hw2_m : StronglyMeasurable[ℱtilde t] w2 := by
        have hm := (hαEff_meas_tilde b t sa).measurable
        exact ((measurable_const.mul (measurable_const.sub hm)).div
          (measurable_const.sub hm)).stronglyMeasurable
      have hw1_bdd : ∀ ω, 0 ≤ w1 ω ∧ w1 ω ≤ αEff b t ω sa := fun ω ↦ by
        have ha_bdd : 0 ≤ αEff b t ω sa ∧ αEff b t ω sa ≤ 1 :=
          ⟨(hαEff_rm_tilde (b, sa)).nonneg t ω, (hαEff_rm_tilde (b, sa)).le_one t ω⟩
        have hden : 1 ≤ 2 - αEff b t ω sa := by linarith [ha_bdd.2]
        exact ⟨div_nonneg ha_bdd.1 (by linarith), div_le_self ha_bdd.1 hden⟩
      have hw2_bdd : ∀ ω, 0 ≤ w2 ω ∧ w2 ω ≤ 1 := fun ω ↦ by
        have ha_bdd : 0 ≤ αEff b t ω sa ∧ αEff b t ω sa ≤ 1 :=
          ⟨(hαEff_rm_tilde (b, sa)).nonneg t ω, (hαEff_rm_tilde (b, sa)).le_one t ω⟩
        have hden : 0 < 2 - αEff b t ω sa := by linarith [ha_bdd.2]
        exact ⟨div_nonneg (by linarith [ha_bdd.2]) hden.le,
          (div_le_one hden).mpr (by linarith [ha_bdd.1])⟩
      have hD_m : Measurable[mΩ] D :=
        (measurable_cramerDistSq_of_support_Icc hθ_le (hμTarg_supp b t) (fun _ ↦ hηC_supp sa)
          (hμTarg_meas b t) measurable_const).mono (ℱ.le (t + 1)) le_rfl
      have hD_bdd : ∀ ω, 0 ≤ D ω ∧ D ω ≤ C := fun ω ↦
        ⟨cramerDistSq_nonneg _ _, (hside_bounds b t sa).1 ω |>.1⟩
      have hD_int : Integrable D P :=
        Integrable.of_bound hD_m.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hD_bdd ω).1]; exact (hD_bdd ω).2)
      have hterm_m : Measurable[mΩ] term := by
        have : ∀ ω, IsProbabilityMeasure (ηSide b t ω sa) := fun ω ↦ hSide_prob b t ω sa
        have : ∀ _ : Ω, IsProbabilityMeasure (ηC sa) := fun _ ↦ hηC_prob sa
        have : ∀ ω, IsProbabilityMeasure (μTarg b t ω) := fun ω ↦ hμTarg_prob b t ω
        have hle := ℱ.mono (Nat.le_succ t)
        have hm_I := (measurable_cramerInner_of_support_Icc hθ_le (fun ω ↦ hSide_supp b t ω sa)
          (fun _ ↦ hηC_supp sa) (hμTarg_supp b t) (fun _ ↦ hηC_supp sa)
          ((hSide_meas b t sa).mono hle le_rfl) measurable_const
          (hμTarg_meas b t) measurable_const).mono (ℱ.le (t + 1)) le_rfl
        have hset : MeasurableSet {ω | sa = (s t ω, a t ω)} := by
          have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            exact eq_comm
          rw [heq]
          exact (ℱ.le t) _ (((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa))
        exact Measurable.ite hset hm_I measurable_const
      have hterm_bdd : ∀ ω, |term ω| ≤ C := fun ω ↦ by
        dsimp only [term]
        split_ifs
        · exact (hside_bounds b t sa).1 ω |>.2
        · rw [abs_zero]; exact hC₀
      have hterm_int : Integrable term P :=
        Integrable.of_bound hterm_m.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hterm_bdd ω)
      have hw1D_int : Integrable (fun ω ↦ w1 ω * D ω) P :=
        Integrable.bdd_mul hD_int (hw1_m.mono (ℱtilde.le t)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hw1_bdd ω).1]
            exact (hw1_bdd ω).2.trans ((hαEff_rm_tilde (b, sa)).le_one t ω))
      have hw2T_int : Integrable (fun ω ↦ w2 ω * term ω) P :=
        Integrable.bdd_mul hterm_int (hw2_m.mono (ℱtilde.le t)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hw2_bdd ω).1]; exact (hw2_bdd ω).2)
      have hF_split : (fun ω ↦ F t ω (b, sa)) = fun ω ↦ w1 ω * D ω + w2 ω * term ω := by
        ext ω; dsimp only [F, w1, w2, D, term]; ring
      have hadd := condExp_add hw1D_int hw2T_int (ℱtilde t)
      have hmul1 := condExp_mul_of_stronglyMeasurable_left hw1_m hw1D_int hD_int
      have hmul2 := condExp_mul_of_stronglyMeasurable_left hw2_m hw2T_int hterm_int
      have hD_ce_le : P[D | ℱtilde t] ≤ᵐ[P] fun _ ↦ C := by
        refine (condExp_mono hD_int (integrable_const C)
          (Eventually.of_forall fun ω ↦ (hD_bdd ω).2)).trans_eq ?_
        exact EventuallyEq.of_eq (condExp_const (ℱtilde.le t) C)
      have hD_ce_nn : (0 : Ω → ℝ) ≤ᵐ[P] P[D | ℱtilde t] :=
        condExp_nonneg (Eventually.of_forall fun ω ↦ (hD_bdd ω).1)
      filter_upwards [hadd, hmul1, hmul2, hD_ce_le, hD_ce_nn, (hside_bounds b t sa).2] with
        ω h_add h_m1 h_m2 hDc1 hDc0 hI_bd
      rw [hF_split]
      have h_eq : P[fun ω' ↦ w1 ω' * D ω' + w2 ω' * term ω' | ℱtilde t] ω =
          w1 ω * P[D | ℱtilde t] ω + w2 ω * P[term | ℱtilde t] ω := by
        change P[(fun ω' ↦ w1 ω' * D ω') + fun ω' ↦ w2 ω' * term ω' | ℱtilde t] ω = _
        exact h_add.trans (congrArg₂ (· + ·) h_m1 h_m2)
      rw [h_eq]
      have hw1_term : |w1 ω * P[D | ℱtilde t] ω| ≤ c t ω := by
        rw [abs_of_nonneg (mul_nonneg (hw1_bdd ω).1 hDc0)]
        have hsum_ge : αEff b t ω sa ≤ ∑ q : Bool × (S × A), αEff q.1 t ω q.2 :=
          Finset.single_le_sum (fun q _ ↦ (hαEff_rm_tilde q).nonneg t ω)
            (Finset.mem_univ (b, sa))
        calc w1 ω * P[D | ℱtilde t] ω
            ≤ w1 ω * C := mul_le_mul_of_nonneg_left hDc1 (hw1_bdd ω).1
          _ ≤ αEff b t ω sa * C := mul_le_mul_of_nonneg_right (hw1_bdd ω).2 hC₀
          _ ≤ (∑ q : Bool × (S × A), αEff q.1 t ω q.2) * C :=
              mul_le_mul_of_nonneg_right hsum_ge hC₀
          _ = c t ω := by dsimp only [c]; ring
      have hmax_le : max (supCramerDistSq (ηSide b t ω) ηC)
          (supCramerDistSq (ηOther b t ω) ηC) ≤ ‖X t ω‖ := by
        refine max_le ?_ ?_
        · rw [supCramerDistSq_of_nonempty]
          refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
          have hn : |X t ω (b, p)| ≤ ‖X t ω‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (X t ω) (b, p)
          exact (le_abs_self _).trans hn
        · rw [supCramerDistSq_of_nonempty]
          refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
          have heq : cramerDistSq (ηOther b t ω p) (ηC p) = X t ω (!b, p) := by
            cases b <;> rfl
          rw [heq]
          have hn : |X t ω (!b, p)| ≤ ‖X t ω‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (X t ω) (!b, p)
          exact (le_abs_self _).trans hn
      have hw2_term : |w2 ω * P[term | ℱtilde t] ω| ≤ Real.sqrt γ * ‖X t ω‖ := by
        rw [abs_mul, abs_of_nonneg (hw2_bdd ω).1]
        calc w2 ω * |P[term | ℱtilde t] ω|
            ≤ 1 * (Real.sqrt γ * max (supCramerDistSq (ηSide b t ω) ηC)
                (supCramerDistSq (ηOther b t ω) ηC)) :=
              mul_le_mul (hw2_bdd ω).2 hI_bd (abs_nonneg _) zero_le_one
          _ ≤ Real.sqrt γ * ‖X t ω‖ := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hmax_le (Real.sqrt_nonneg γ)
      linarith [abs_add_le (w1 ω * P[D | ℱtilde t] ω) (w2 ω * P[term | ℱtilde t] ω)]
    have hvar : ∀ t p, Var[fun ω' ↦ F t ω' p; P | ℱtilde t] ≤ᵐ[P]
        fun ω ↦ C ^ 2 * (1 + Real.sqrt γ * ‖X t ω‖) ^ 2 := fun t p ↦ by
      have hsq : (fun ω' ↦ F t ω' p) ^ 2 ≤ᵐ[P] fun _ ↦ C ^ 2 :=
        Eventually.of_forall fun ω' ↦ by
          have ha := hF_bd' t ω' p
          change (F t ω' p) ^ 2 ≤ C ^ 2
          nlinarith [sq_abs (F t ω' p), abs_nonneg (F t ω' p), hC₀]
      have hcv := condVar_ae_le_condExp_sq (ℱtilde.le t) (hF_L2 t p)
      have hcm := condExp_mono (m := ℱtilde t) (hF_L2 t p).integrable_sq
        (integrable_const (C ^ 2)) hsq
      have hcc : P[fun _ ↦ C ^ 2 | ℱtilde t] =ᵐ[P] fun _ ↦ C ^ 2 :=
        EventuallyEq.of_eq (condExp_const (ℱtilde.le t) (C ^ 2))
      filter_upwards [hcv, hcm, hcc] with ω h1 h2 h3
      have hge1 : 1 ≤ 1 + Real.sqrt γ * ‖X t ω‖ := by
        linarith [mul_nonneg (Real.sqrt_nonneg γ) (norm_nonneg (X t ω))]
      have hsq1 : 1 ≤ (1 + Real.sqrt γ * ‖X t ω‖) ^ 2 := by nlinarith
      calc Var[fun ω' ↦ F t ω' p; P | ℱtilde t] ω
          ≤ P[(fun ω' ↦ F t ω' p) ^ 2 | ℱtilde t] ω := h1
        _ ≤ P[fun _ ↦ C ^ 2 | ℱtilde t] ω := h2
        _ = C ^ 2 := h3
        _ ≤ C ^ 2 * (1 + Real.sqrt γ * ‖X t ω‖) ^ 2 := by nlinarith [sq_nonneg C, hsq1]
    have hκ0 : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg γ
    have hκ1 : Real.sqrt γ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hγ₁)
    have hX_zero := stochastic_approximation_contraction hX0 hrec_X
      (fun p t ↦ (hζ_rm p).stronglyAdapted t)
      (fun t ω p ↦ ⟨(hζ_rm p).nonneg t ω, (hζ_rm p).le_one t ω⟩)
      (fun p ↦ (hζ_rm p).ae_not_summable) (fun p ↦ (hζ_rm p).ae_summable_sq)
      hF_meas hF_L2 hκ0 hκ1 (sq_nonneg C) hc_zero hmean hvar
    filter_upwards [hX_zero] with ω hω
    have h_coord : ∀ b sa, Tendsto (fun t ↦ cramerDist (ηSide b t ω sa) (ηC sa)) atTop (𝓝 0) :=
      fun b sa ↦ by
        have hsq : Tendsto (fun t ↦ cramerDistSq (ηSide b t ω sa) (ηC sa)) atTop (𝓝 0) := by
          have ht := (continuous_apply (b, sa)).tendsto 0 |>.comp hω
          rw [Pi.zero_apply] at ht
          exact ht
        have hr := Real.continuous_sqrt.tendsto 0 |>.comp hsq
        rw [Real.sqrt_zero] at hr
        exact hr.congr fun t ↦ (cramerDist_apply _ _).symm
    refine ⟨?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_finsetSum Finset.univ fun sa _ ↦ h_coord true sa)
        (fun t ↦ supCramerDist_nonneg _ _) (fun t ↦ ?_)
      rw [supCramerDist_of_nonempty]
      exact Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦
        Finset.single_le_sum (fun p _ ↦ cramerDist_nonneg (ηSide true t ω p) (ηC p))
          (Finset.mem_univ sa)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_finsetSum Finset.univ fun sa _ ↦ h_coord false sa)
        (fun t ↦ supCramerDist_nonneg _ _) (fun t ↦ ?_)
      rw [supCramerDist_of_nonempty]
      exact Finset.sup'_le Finset.univ_nonempty _ fun sa _ ↦
        Finset.single_le_sum (fun p _ ↦ cramerDist_nonneg (ηSide false t ω p) (ηC p))
          (Finset.mem_univ sa)
  · exfalso
    have h1 : P Set.univ = 1 := measure_univ
    have he : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦
      hSA ⟨(s 0 ω, a 0 ω)⟩
    rw [he, measure_empty] at h1
    exact zero_ne_one h1

/-- Existential form of Lemma F.4:
there exists a unique fixed point `ηC ∈ categoricalFamily θ` of `projDistBellmanOp θ hθ κ π γ` to
which both `(ηA_t)` and `(ηB_t)` converge almost surely in `supCramerDist`. -/
theorem lemma_f4_double_categorical_policy_eval_exists {S A : Type*} [Fintype S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [DecidableEq S] [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [DecidableEq A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A)
    {Rmin Rmax γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRmin : θ 0 ≤ Rmin / (1 - γ)) (hRmax : Rmax / (1 - γ) ≤ θ (Fin.last m))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) {P : Measure Ω}
    [IsProbabilityMeasure P]
    {s : ℕ → Ω → S} {a : ℕ → Ω → A} {α : ℕ → Ω → (S × A) → ℝ}
    {R : ℕ → Ω → ℝ} {S_next : ℕ → Ω → S} {A_next : ℕ → Ω → A}
    {updA : ℕ → Ω → Bool} {βA βB : ℕ → Ω → ℝ} {ηA ηB : ℕ → Ω → S × A → Measure ℝ}
    (hη0A_prob : ∀ ω sa, IsProbabilityMeasure (ηA 0 ω sa))
    (hη0B_prob : ∀ ω sa, IsProbabilityMeasure (ηB 0 ω sa))
    (hη0A_supp : ∀ ω sa, ηA 0 ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hη0B_supp : ∀ ω sa, ηB 0 ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hη0A_meas : ∀ sa, Measurable[ℱ 0] fun ω ↦ ηA 0 ω sa)
    (hη0B_meas : ∀ sa, Measurable[ℱ 0] fun ω ↦ ηB 0 ω sa)
    (hs_meas : ∀ t, Measurable[ℱ t] (s t))
    (ha_meas : ∀ t, Measurable[ℱ t] (a t))
    (hα_meas : ∀ t sa, Measurable[ℱ t] fun ω ↦ α t ω sa)
    (hα_bdd : ∀ t ω sa, 0 ≤ α t ω sa ∧ α t ω sa ≤ 1)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂P,
      ¬ Summable (fun t ↦ if sa = (s t ω, a t ω) then α t ω sa else 0))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂P,
      Summable (fun t ↦ (if sa = (s t ω, a t ω) then α t ω sa else 0) ^ 2))
    (hR_meas : ∀ t, Measurable[ℱ (t + 1)] (R t))
    (hR_bdd : ∀ t ω, R t ω ∈ Set.Icc Rmin Rmax)
    (hSn_meas : ∀ t, Measurable[ℱ (t + 1)] (S_next t))
    (hAn_meas : ∀ t, Measurable[ℱ (t + 1)] (A_next t))
    (hupd_meas : ∀ t, Measurable[ℱ (t + 1)] (updA t))
    (hβA_meas : ∀ t, Measurable[ℱ (t + 1)] (βA t))
    (hβB_meas : ∀ t, Measurable[ℱ (t + 1)] (βB t))
    (hβA_bdd : ∀ t ω, βA t ω ∈ Set.Icc (0 : ℝ) 1)
    (hβB_bdd : ∀ t ω, βB t ω ∈ Set.Icc (0 : ℝ) 1)
    (hupd_indep : ∀ t, Indep
      (ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (R t ω, S_next t ω, A_next t ω)) inferInstance)
      (MeasurableSpace.comap (updA t) inferInstance) P)
    (hupd_half : ∀ t, P {ω | updA t ω = true} = 1 / 2)
    (hlaw : ∀ t (B : Set ℝ) s' a', MeasurableSet B →
      P[Set.indicator {ω | R t ω ∈ B ∧ S_next t ω = s' ∧ A_next t ω = a'} 1 | ℱ t] =ᵐ[P]
        fun ω ↦ (κ (s t ω) (a t ω)).real (B ×ˢ {s'}) * (π s' a').toReal)
    (hrec : ∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
      addqStep (categoricalCramerProj θ hθ) (updA t ω) (α t ω (s t ω, a t ω))
        (βA t ω) (βB t ω) γ (R t ω) (ηA t ω) (ηB t ω) (s t ω, a t ω)
        (S_next t ω) (A_next t ω) (A_next t ω)) :
    ∃ ηC : S × A → Measure ℝ,
      (∀ sa, ηC sa ∈ categoricalFamily θ) ∧
      projDistBellmanOp θ hθ κ π γ ηC = ηC ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ supCramerDist (ηA t ω) ηC) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ supCramerDist (ηB t ω) ηC) atTop (𝓝 0)) := by
  obtain ⟨ηC, hηC_mem, hηC_fix, _⟩ := projDistBellmanOp_unique_fixedPoint θ hθ κ π hγ₀ hγ₁
  exact ⟨ηC, hηC_mem, hηC_fix, lemma_f4_double_categorical_policy_eval θ hθ κ π hγ₀ hγ₁ hRmin
    hRmax ℱ hηC_fix hη0A_prob hη0B_prob hη0A_supp hη0B_supp hη0A_meas hη0B_meas hs_meas ha_meas
    hα_meas hα_bdd hα_ns hα_sq hR_meas hR_bdd hSn_meas hAn_meas hupd_meas hβA_meas hβB_meas
    hβA_bdd hβB_bdd hupd_indep hupd_half hlaw hrec⟩

end DoublePolicyEval

end Papers.arxiv_2506_19478

end
