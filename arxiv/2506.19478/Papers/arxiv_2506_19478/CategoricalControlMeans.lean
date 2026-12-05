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

public import Papers.arxiv_2506_19478.CategoricalControlDiff

import Mathlib.Probability.ConditionalExpectation

/-!
# ADDQ Mean-Value Convergence (`Q^A_t, Q^B_t → Q^*`)

This module formalizes Step 1 of Theorems 3.1 and F.2 of `arXiv:2506.19478v1` under standard Lean
axioms: the induced ADDQ action-value expectations `Q^A_t, Q^B_t` converge almost surely to `Q^*`.

## Main declarations

* `Papers.arxiv_2506_19478.addq_qValues_tendsto_qStar`: Step 1 of Theorem F.2 / Theorem 3.1
  showing `Q^A_t, Q^B_t → Q^*` almost surely.

## Source correspondence

* Appendix F Proof of Theorem F.2, Step 1 (`main.tex`,
  lines 1727–1827) and Section 3.2 Theorem 3.1 (`main.tex`, lines 457–467).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Step 1 of Theorems 3.1 & F.2: Action-Value Convergence to `Q^*` -/

section Step1QValueConvergence

/-- Step 1 of Theorems 3.1 & F.2 (`main.tex:1727-1827`): under Robbins–Monro step sizes,
rewards in `[Rmin, Rmax]` with `[Rmin / (1 - γ), Rmax / (1 - γ)] ⊆ [θ 0, θ (Fin.last m)]`,
independent fair-coin updates `updA`, and asymptotically vanishing mixing-weight discrepancy
`|βA_t - βB_t| → 0` a.s., both induced expected action-value tables `Q^A_t` and `Q^B_t`
converge almost surely to `Q^*`. -/
theorem addq_qValues_tendsto_qStar {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [DecidableEq A] [Nonempty A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)]
    {Rmin Rmax γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRmin : θ 0 ≤ Rmin / (1 - γ)) (hRmax : Rmax / (1 - γ) ≤ θ (Fin.last m))
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) {P : Measure Ω}
    [IsProbabilityMeasure P]
    {s : ℕ → Ω → S} {a : ℕ → Ω → A} {α : ℕ → Ω → (S × A) → ℝ}
    {R : ℕ → Ω → ℝ} {S_next : ℕ → Ω → S} {aStar bStar : ℕ → Ω → A}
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
    (haStar_meas : ∀ t, Measurable[ℱ (t + 1)] (aStar t))
    (hbStar_meas : ∀ t, Measurable[ℱ (t + 1)] (bStar t))
    (hupd_meas : ∀ t, Measurable[ℱ (t + 1)] (updA t))
    (hβA_meas : ∀ t, Measurable[ℱ (t + 1)] (βA t))
    (hβB_meas : ∀ t, Measurable[ℱ (t + 1)] (βB t))
    (hβA_bdd : ∀ t ω, βA t ω ∈ Set.Icc (0 : ℝ) 1)
    (hβB_bdd : ∀ t ω, βB t ω ∈ Set.Icc (0 : ℝ) 1)
    (hβ_diff : ∀ᵐ ω ∂P, Tendsto (fun t ↦ |βA t ω - βB t ω|) atTop (𝓝 0))
    (hupd_indep : ∀ t, Indep
      (ℱ t ⊔ MeasurableSpace.comap
        (fun ω ↦ (R t ω, S_next t ω, aStar t ω, bStar t ω, βA t ω, βB t ω)) inferInstance)
      (MeasurableSpace.comap (updA t) inferInstance) P)
    (hupd_half : ∀ t, P {ω | updA t ω = true} = 1 / 2)
    (hlaw : ∀ t (B : Set ℝ) s', MeasurableSet B →
      P[Set.indicator {ω | R t ω ∈ B ∧ S_next t ω = s'} 1 | ℱ t] =ᵐ[P]
        fun ω ↦ (κ (s t ω) (a t ω)).real (B ×ˢ {s'}))
    (haStar_greedy : ∀ t ω,
      IsGreedyAction (fun sa ↦ ∫ z, z ∂ηA t ω sa) (S_next t ω) (aStar t ω))
    (hbStar_greedy : ∀ t ω,
      IsGreedyAction (fun sa ↦ ∫ z, z ∂ηB t ω sa) (S_next t ω) (bStar t ω))
    (hrec : ∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
      addqStep (categoricalCramerProj θ hθ) (updA t ω) (α t ω (s t ω, a t ω))
        (βA t ω) (βB t ω) γ (R t ω) (ηA t ω) (ηB t ω) (s t ω, a t ω)
        (S_next t ω) (aStar t ω) (bStar t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t sa ↦ ∫ z, z ∂ηA t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁)) ∧
      Tendsto (fun t sa ↦ ∫ z, z ∂ηB t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁)) := by
  classical
  have hdiff := addq_qValues_diff_tendsto_zero θ hθ hγ₀ hγ₁ hRmin hRmax ℱ hη0A_prob hη0B_prob
    hη0A_supp hη0B_supp hη0A_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hα_ns hα_sq
    hR_meas hR_bdd hSn_meas haStar_meas hbStar_meas hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd
    hβ_diff hupd_indep hupd_half haStar_greedy hbStar_greedy hrec
  by_cases hSA : Nonempty (S × A)
  · have hinv := addq_policy_eval_invariants θ hθ hγ₀ ℱ hη0A_prob hη0B_prob hη0A_supp hη0B_supp
      hη0A_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hR_meas hSn_meas haStar_meas hbStar_meas
      hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd hrec
    have hθ_le : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le _)
    let QA : ℕ → Ω → S × A → ℝ := fun t ω sa ↦ ∫ z, z ∂ηA t ω sa
    let QB : ℕ → Ω → S × A → ℝ := fun t ω sa ↦ ∫ z, z ∂ηB t ω sa
    let QStar : S × A → ℝ := qStar κ hγ₀ hγ₁
    let X : ℕ → Ω → S × A → ℝ := fun t ω sa ↦ QA t ω sa - QStar sa
    have hQA_meas : ∀ t sa, Measurable[ℱ t] fun ω ↦ QA t ω sa := fun t sa ↦ by
      have : ∀ ω, IsProbabilityMeasure (ηA t ω sa) := fun ω ↦ (hinv t).1 ω sa
      exact measurable_integral_id_of_support_Icc hθ_le (fun ω ↦ (hinv t).2.2.1 ω sa)
        ((hinv t).2.2.2.2.1 sa)
    have hQB_meas : ∀ t sa, Measurable[ℱ t] fun ω ↦ QB t ω sa := fun t sa ↦ by
      have : ∀ ω, IsProbabilityMeasure (ηB t ω sa) := fun ω ↦ (hinv t).2.1 ω sa
      exact measurable_integral_id_of_support_Icc hθ_le (fun ω ↦ (hinv t).2.2.2.1 ω sa)
        ((hinv t).2.2.2.2.2 sa)
    have hQA_abs : ∀ t ω sa, |QA t ω sa| ≤ max |θ 0| |θ (Fin.last m)| := fun t ω sa ↦ by
      have : IsProbabilityMeasure (ηA t ω sa) := (hinv t).1 ω sa
      exact (abs_integral_id_le_of_compl_Icc ((hinv t).2.2.1 ω sa)).2
    have hQB_abs : ∀ t ω sa, |QB t ω sa| ≤ max |θ 0| |θ (Fin.last m)| := fun t ω sa ↦ by
      have : IsProbabilityMeasure (ηB t ω sa) := (hinv t).2.1 ω sa
      exact (abs_integral_id_le_of_compl_Icc ((hinv t).2.2.2.1 ω sa)).2
    let Qmax : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : S × A ↦ |QStar p|
    have hQStar_abs : ∀ p, |QStar p| ≤ Qmax := fun p ↦
      Finset.le_sup' (fun q : S × A ↦ |QStar q|) (Finset.mem_univ p)
    have hQmax0 : 0 ≤ Qmax := (abs_nonneg _).trans (hQStar_abs (Classical.choice hSA))
    let αVisit : ℕ → Ω → S × A → ℝ := fun t ω sa ↦
      if sa = (s t ω, a t ω) then α t ω sa else 0
    let TQ : ℕ → Ω → ℝ := fun t ω ↦ R t ω +
      γ * Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (S_next t ω, a')) -
      QStar (s t ω, a t ω)
    let err : ℕ → Ω → ℝ := fun t ω ↦
      γ * (1 - βA t ω) * (QB t ω (S_next t ω, aStar t ω) - QA t ω (S_next t ω, aStar t ω))
    let Xcur : ℕ → Ω → ℝ := fun t ω ↦ X t ω (s t ω, a t ω)
    let rawF : ℕ → Ω → ℝ := fun t ω ↦ if updA t ω then TQ t ω + err t ω else Xcur t ω
    let F : ℕ → Ω → S × A → ℝ := fun t ω sa ↦ if sa = (s t ω, a t ω) then rawF t ω else 0
    have hrec_X : ∀ t ω sa, X (t + 1) ω sa =
        (1 - αVisit t ω sa) * X t ω sa + αVisit t ω sa * F t ω sa := fun t ω sa ↦ by
      have : ∀ p, IsProbabilityMeasure (ηA t ω p) := fun p ↦ (hinv t).1 ω p
      have : ∀ p, IsProbabilityMeasure (ηB t ω p) := fun p ↦ (hinv t).2.1 ω p
      have h1 := integral_id_addqStep_fst θ hθ hγ₀ hγ₁ hRmin hRmax (updA := updA t ω)
        (βB := βB t ω) (hα_bdd t ω (s t ω, a t ω)) (hβA_bdd t ω) (hR_bdd t ω)
        ((hinv t).2.2.1 ω) ((hinv t).2.2.2.1 ω) (s t ω, a t ω) sa
        (S_next t ω) (aStar t ω) (bStar t ω)
      rw [← hrec t ω] at h1
      change QA (t + 1) ω sa = _ at h1
      have hsup : QA t ω (S_next t ω, aStar t ω) =
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (S_next t ω, a')) :=
        (haStar_greedy t ω).eq_sup'
      dsimp only [X, αVisit, F, rawF, TQ, err, Xcur] at h1 ⊢
      by_cases hsa : sa = (s t ω, a t ω)
      · rcases Bool.dichotomy (updA t ω) with hupd | hupd
        · simp only [hupd, Bool.false_eq_true, false_and, ↓reduceIte, zero_mul, sub_zero,
            one_mul, hsa] at h1 ⊢
          rw [h1]; ring
        · simp only [hupd, hsa, and_self, ↓reduceIte] at h1 ⊢
          rw [h1, ← hsup]; ring
      · simp only [hsa, and_false, ↓reduceIte, zero_mul, sub_zero, one_mul, add_zero] at h1 ⊢
        rw [h1]
    have hX0 : ∀ sa, StronglyMeasurable[ℱ 0] (fun ω ↦ X 0 ω sa) := fun sa ↦
      ((hQA_meas 0 sa).sub measurable_const).stronglyMeasurable
    have hα_adp : ∀ sa, StronglyAdapted ℱ (fun t ω ↦ αVisit t ω sa) := fun sa t ↦ by
      have hset : MeasurableSet[ℱ t] {ω | sa = (s t ω, a t ω)} := by
        have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
          exact eq_comm
        rw [heq]; exact ((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa)
      exact (Measurable.ite hset (hα_meas t sa) measurable_const).stronglyMeasurable
    have hαV_bdd : ∀ t ω sa, 0 ≤ αVisit t ω sa ∧ αVisit t ω sa ≤ 1 := fun t ω sa ↦ by
      dsimp only [αVisit]; split_ifs <;> [exact hα_bdd t ω sa; exact ⟨le_rfl, zero_le_one⟩]
    let mPast : ℕ → MeasurableSpace Ω := fun t ↦ ℱ t ⊔ MeasurableSpace.comap
      (fun ω ↦ (R t ω, S_next t ω, aStar t ω, bStar t ω, βA t ω, βB t ω)) inferInstance
    let mRS : ℕ → MeasurableSpace Ω := fun t ↦
      ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ (R t ω, S_next t ω)) inferInstance
    have hm_le_RS : ∀ t, ℱ t ≤ mRS t := fun t ↦ le_sup_left
    have hmRS_le_past : ∀ t, mRS t ≤ mPast t := fun t ↦ by
      refine sup_le le_sup_left ?_
      have hfac : (fun ω ↦ (R t ω, S_next t ω)) =
          (fun p : ℝ × S × A × A × ℝ × ℝ ↦ (p.1, p.2.1)) ∘
            (fun ω ↦ (R t ω, S_next t ω, aStar t ω, bStar t ω, βA t ω, βB t ω)) := rfl
      rw [hfac, ← MeasurableSpace.comap_comp]
      exact (MeasurableSpace.comap_mono (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd)).comap_le).trans le_sup_right
    have hmPast_le : ∀ t, mPast t ≤ ℱ (t + 1) := fun t ↦
      sup_le (ℱ.mono (Nat.le_succ t))
        ((hR_meas t).prodMk ((hSn_meas t).prodMk ((haStar_meas t).prodMk
          ((hbStar_meas t).prodMk ((hβA_meas t).prodMk (hβB_meas t))))) |>.comap_le)
    have hmPast_mΩ : ∀ t, mPast t ≤ mΩ := fun t ↦ (hmPast_le t).trans (ℱ.le (t + 1))
    have hTQ_meas : ∀ t, Measurable[mPast t] (TQ t) := fun t ↦ by
      have hR_m : Measurable[mRS t] (R t) :=
        (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
      have hSn_m : Measurable[mRS t] (S_next t) :=
        (measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
      have hs_m : Measurable[mRS t] (s t) := (hs_meas t).mono (hm_le_RS t) le_rfl
      have ha_m : Measurable[mRS t] (a t) := (ha_meas t).mono (hm_le_RS t) le_rfl
      have hQA_m : ∀ p, Measurable[mRS t] fun ω ↦ QA t ω p :=
        fun p ↦ (hQA_meas t p).mono (hm_le_RS t) le_rfl
      have hsup_s : ∀ s' : S, Measurable[mRS t] fun ω ↦
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (s', a')) := fun s' ↦ by
        have heq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (s', a'))) =
            Finset.univ.sup' Finset.univ_nonempty (fun a' ω ↦ QA t ω (s', a')) := by
          ext ω
          exact (Finset.sup'_apply (s := (Finset.univ : Finset A)) Finset.univ_nonempty
            (fun a' ω ↦ QA t ω (s', a')) ω).symm
        rw [heq]
        exact measurable_finset_sup' Finset.univ_nonempty (fun a' _ ↦ hQA_m (s', a'))
      have hsup_m : Measurable[mRS t] fun ω ↦
          Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (S_next t ω, a')) :=
        @measurable_eval_discrete Ω S ℝ _ _ _ (mRS t) _
          (fun ω s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (s', a')))
          (S_next t) hsup_s hSn_m
      have hQStar_m : Measurable[mRS t] fun ω ↦ QStar (s t ω, a t ω) :=
        (measurable_of_finite (f := QStar)).comp (hs_m.prodMk ha_m)
      exact ((hR_m.add (measurable_const.mul hsup_m)).sub hQStar_m).mono (hmRS_le_past t) le_rfl
    have herr_meas : ∀ t, Measurable[mPast t] (err t) := fun t ↦ by
      have hSn_p : Measurable[mPast t] (S_next t) :=
        ((measurable_fst.comp measurable_snd).comp
          (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
      have haS_p : Measurable[mPast t] (aStar t) :=
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
          (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
      have hβA_p : Measurable[mPast t] (βA t) :=
        ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          (measurable_snd.comp measurable_snd)))).comp
          (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
      have hQA_p : ∀ p, Measurable[mPast t] fun ω ↦ QA t ω p :=
        fun p ↦ (hQA_meas t p).mono (le_sup_left) le_rfl
      have hQB_p : ∀ p, Measurable[mPast t] fun ω ↦ QB t ω p :=
        fun p ↦ (hQB_meas t p).mono (le_sup_left) le_rfl
      exact (measurable_const.mul (measurable_const.sub hβA_p)).mul
        ((measurable_eval_discrete hQB_p (hSn_p.prodMk haS_p)).sub
          (measurable_eval_discrete hQA_p (hSn_p.prodMk haS_p)))
    have hXcur_meas : ∀ t, Measurable[ℱ t] (Xcur t) := fun t ↦ by
      have hX_t : ∀ p, Measurable[ℱ t] fun ω ↦ X t ω p :=
        fun p ↦ (hQA_meas t p).sub measurable_const
      exact measurable_eval_discrete hX_t ((hs_meas t).prodMk (ha_meas t))
    let M : ℝ := max |Rmin| |Rmax| + (3 * γ + 1) * max |θ 0| |θ (Fin.last m)| + Qmax
    have hM0 : 0 ≤ M := by positivity
    have hTQ_bdd : ∀ t ω, |TQ t ω| ≤ max |Rmin| |Rmax| + γ * max |θ 0| |θ (Fin.last m)| + Qmax :=
      fun t ω ↦ by
        dsimp only [TQ]
        have hr : |R t ω| ≤ max |Rmin| |Rmax| := by
          rw [abs_le]
          exact ⟨by linarith [(hR_bdd t ω).1, neg_abs_le Rmin, le_max_left |Rmin| |Rmax|],
            by linarith [(hR_bdd t ω).2, le_abs_self Rmax, le_max_right |Rmin| |Rmax|]⟩
        obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun a' ↦ QA t ω (S_next t ω, a'))
        have hsup_bd : |Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ QA t ω (S_next t ω, a'))| ≤ max |θ 0| |θ (Fin.last m)| := by
          rw [ha₀]; exact hQA_abs t ω (S_next t ω, a₀)
        have hqs := hQStar_abs (s t ω, a t ω)
        have ha1 := abs_sub (R t ω + γ * Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ QA t ω (S_next t ω, a'))) (QStar (s t ω, a t ω))
        have ha2 := abs_add_le (R t ω) (γ * Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ QA t ω (S_next t ω, a')))
        rw [abs_mul, abs_of_nonneg hγ₀] at ha2
        nlinarith [mul_le_mul_of_nonneg_left hsup_bd hγ₀]
    have herr_bdd : ∀ t ω, |err t ω| ≤ γ * ‖QB t ω - QA t ω‖ := fun t ω ↦ by
      dsimp only [err]
      rw [abs_mul, abs_mul, abs_of_nonneg hγ₀,
        abs_of_nonneg (sub_nonneg.mpr (hβA_bdd t ω).2)]
      have h1 := sub_nonneg.mpr (hβA_bdd t ω).1
      have hdiff_n : |QB t ω (S_next t ω, aStar t ω) - QA t ω (S_next t ω, aStar t ω)| ≤
          ‖QB t ω - QA t ω‖ := by
        simpa [Pi.sub_apply, Real.norm_eq_abs] using
          norm_le_pi_norm (QB t ω - QA t ω) (S_next t ω, aStar t ω)
      have hlin : γ * (1 - βA t ω) ≤ γ := by nlinarith [(hβA_bdd t ω).1]
      calc γ * (1 - βA t ω) * |QB t ω (S_next t ω, aStar t ω) - QA t ω (S_next t ω, aStar t ω)|
          ≤ γ * |QB t ω (S_next t ω, aStar t ω) - QA t ω (S_next t ω, aStar t ω)| :=
            mul_le_mul_of_nonneg_right hlin (abs_nonneg _)
        _ ≤ γ * ‖QB t ω - QA t ω‖ := mul_le_mul_of_nonneg_left hdiff_n hγ₀
    have herr_unif : ∀ t ω, |err t ω| ≤ 2 * γ * max |θ 0| |θ (Fin.last m)| := fun t ω ↦ by
      have hnorm : ‖QB t ω - QA t ω‖ ≤ 2 * max |θ 0| |θ (Fin.last m)| := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro p
        have hd : |QB t ω p - QA t ω p| ≤ 2 * max |θ 0| |θ (Fin.last m)| := by
          linarith [abs_sub (QB t ω p) (QA t ω p), hQB_abs t ω p, hQA_abs t ω p]
        simpa [Pi.sub_apply, Real.norm_eq_abs] using hd
      calc |err t ω| ≤ γ * ‖QB t ω - QA t ω‖ := herr_bdd t ω
        _ ≤ γ * (2 * max |θ 0| |θ (Fin.last m)|) := mul_le_mul_of_nonneg_left hnorm hγ₀
        _ = 2 * γ * max |θ 0| |θ (Fin.last m)| := by ring
    have hXcur_bdd : ∀ t ω, |Xcur t ω| ≤ max |θ 0| |θ (Fin.last m)| + Qmax := fun t ω ↦ by
      dsimp only [Xcur, X]
      exact (abs_sub _ _).trans (add_le_add (hQA_abs t ω _) (hQStar_abs _))
    have hF_meas : ∀ t sa, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ F t ω sa) := fun t sa ↦ by
      have hset : MeasurableSet[ℱ (t + 1)] {ω | sa = (s t ω, a t ω)} := by
        have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
          exact eq_comm
        rw [heq]
        exact (ℱ.mono (Nat.le_succ t)) _
          (((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa))
      have hraw : Measurable[ℱ (t + 1)] (rawF t) :=
        Measurable.ite ((hupd_meas t) (measurableSet_singleton true))
          (((hTQ_meas t).add (herr_meas t)).mono (hmPast_le t) le_rfl)
          ((hXcur_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
      exact (Measurable.ite hset hraw measurable_const).stronglyMeasurable
    have hRmax0 : 0 ≤ max |Rmin| |Rmax| := by positivity
    have hθmax0 : 0 ≤ max |θ 0| |θ (Fin.last m)| := by positivity
    have hF_bdd : ∀ t ω sa, |F t ω sa| ≤ M := fun t ω sa ↦ by
      dsimp only [F, rawF]
      split_ifs
      · refine (abs_add_le _ _).trans ?_
        have := hTQ_bdd t ω; have := herr_unif t ω
        dsimp only [M]; linarith [hθmax0]
      · have := hXcur_bdd t ω
        dsimp only [M]; linarith [mul_nonneg hγ₀ hθmax0, hRmax0]
      · rw [abs_zero]; exact hM0
    have hF_L2 : ∀ t sa, MemLp (fun ω ↦ F t ω sa) 2 P := fun t sa ↦
      MemLp.of_bound ((hF_meas t sa).mono (ℱ.le (t + 1))).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd t ω sa)
    let κ_c : ℝ := (γ + 1) / 2
    have hκ0 : 0 ≤ κ_c := by dsimp only [κ_c]; linarith
    have hκ1 : κ_c < 1 := by dsimp only [κ_c]; linarith
    let c : ℕ → Ω → ℝ := fun t ω ↦ γ * ‖QB t ω - QA t ω‖
    have hc_zero : ∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0) := by
      filter_upwards [hdiff] with ω hω
      have hω' : Tendsto (fun t ↦ QB t ω - QA t ω) atTop (𝓝 0) := hω
      have hn : Tendsto (fun t ↦ ‖QB t ω - QA t ω‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hω'.norm
      simpa only [c, mul_zero] using tendsto_const_nhds.mul hn
    have hmean : ∀ t sa, (fun ω ↦ |P[fun ω' ↦ F t ω' sa | ℱ t] ω|) ≤ᵐ[P]
        fun ω ↦ κ_c * ‖X t ω‖ + c t ω := fun t sa ↦ by
      have hTQ_int : Integrable (TQ t) P :=
        Integrable.of_bound ((hTQ_meas t).mono (hmPast_mΩ t) le_rfl).aestronglyMeasurable
          (max |Rmin| |Rmax| + γ * max |θ 0| |θ (Fin.last m)| + Qmax)
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hTQ_bdd t ω)
      have herr_int : Integrable (err t) P :=
        Integrable.of_bound ((herr_meas t).mono (hmPast_mΩ t) le_rfl).aestronglyMeasurable
          (2 * γ * max |θ 0| |θ (Fin.last m)|)
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact herr_unif t ω)
      have hXc_int : Integrable (Xcur t) P :=
        Integrable.of_bound ((hXcur_meas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable
          (max |θ 0| |θ (Fin.last m)| + Qmax)
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hXcur_bdd t ω)
      have hraw_meas : Measurable[ℱ (t + 1)] (rawF t) :=
        Measurable.ite ((hupd_meas t) (measurableSet_singleton true))
          (((hTQ_meas t).add (herr_meas t)).mono (hmPast_le t) le_rfl)
          ((hXcur_meas t).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
      have hraw_int : Integrable (rawF t) P :=
        Integrable.of_bound (hraw_meas.mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable M
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; dsimp only [rawF]
            split_ifs
            · refine (abs_add_le _ _).trans ?_
              have := hTQ_bdd t ω; have := herr_unif t ω
              dsimp only [M]; linarith [hθmax0]
            · have := hXcur_bdd t ω
              dsimp only [M]; linarith [mul_nonneg hγ₀ hθmax0, hRmax0])
      let ind : Ω → ℝ := fun ω ↦ if sa = (s t ω, a t ω) then 1 else 0
      have hind_m : StronglyMeasurable[ℱ t] ind := by
        have hset : MeasurableSet[ℱ t] {ω | sa = (s t ω, a t ω)} := by
          have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
            exact eq_comm
          rw [heq]; exact ((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa)
        exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
      have hF_split : (fun ω ↦ F t ω sa) = fun ω ↦ ind ω * rawF t ω := by
        ext ω; dsimp only [F, ind]; split_ifs <;> ring
      have hF_int : Integrable (fun ω ↦ ind ω * rawF t ω) P := by
        rw [← hF_split]; exact (hF_L2 t sa).integrable one_le_two
      have hpull := condExp_mul_of_stronglyMeasurable_left hind_m hF_int hraw_int
      have hsplit_raw : rawF t = fun ω ↦
          ((if updA t ω = true then TQ t ω else 0) +
            (if updA t ω = false then Xcur t ω else 0)) +
          (if updA t ω = true then err t ω else 0) := by
        ext ω; dsimp only [rawF]; cases updA t ω <;> simp
      have hupd_mΩ : Measurable[mΩ] (updA t) := (hupd_meas t).mono (ℱ.le (t + 1)) le_rfl
      have hTQ_ite_int : Integrable (fun ω ↦ if updA t ω = true then TQ t ω else 0) P :=
        Integrable.of_bound (Measurable.ite
            (ℱ.le (t + 1) _ (hupd_meas t (measurableSet_singleton true)))
          ((hTQ_meas t).mono (hmPast_mΩ t) le_rfl) measurable_const).aestronglyMeasurable
          (max |Rmin| |Rmax| + γ * max |θ 0| |θ (Fin.last m)| + Qmax)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; split_ifs
            · exact hTQ_bdd t ω
            · rw [abs_zero]; positivity)
      have hXc_ite_int : Integrable (fun ω ↦ if updA t ω = false then Xcur t ω else 0) P :=
        Integrable.of_bound (Measurable.ite
            (ℱ.le (t + 1) _ (hupd_meas t (measurableSet_singleton false)))
          ((hXcur_meas t).mono (ℱ.le t) le_rfl) measurable_const).aestronglyMeasurable
          (max |θ 0| |θ (Fin.last m)| + Qmax)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; split_ifs
            · exact hXcur_bdd t ω
            · rw [abs_zero]; positivity)
      have herr_ite_int : Integrable (fun ω ↦ if updA t ω = true then err t ω else 0) P :=
        Integrable.of_bound (Measurable.ite
            (ℱ.le (t + 1) _ (hupd_meas t (measurableSet_singleton true)))
          ((herr_meas t).mono (hmPast_mΩ t) le_rfl) measurable_const).aestronglyMeasurable
          (2 * γ * max |θ 0| |θ (Fin.last m)|)
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; split_ifs
            · exact herr_unif t ω
            · rw [abs_zero]; positivity)
      have hadd1 := condExp_add (hTQ_ite_int.add hXc_ite_int) herr_ite_int (ℱ t)
      have hadd2 := condExp_add hTQ_ite_int hXc_ite_int (ℱ t)
      have hhalf_TQ := condExp_ite_indep_coin_eq_half (le_sup_left) (hmPast_mΩ t) hupd_mΩ
        (hupd_indep t) (hupd_half t) true (hTQ_meas t).stronglyMeasurable hTQ_int
      have hhalf_Xc := condExp_ite_indep_coin_eq_half (mPast := mPast t) le_sup_left (hmPast_mΩ t)
        hupd_mΩ (hupd_indep t) (hupd_half t) false
        ((hXcur_meas t).mono (ma' := mPast t) le_sup_left le_rfl).stronglyMeasurable hXc_int
      have hXc_ce : P[Xcur t | ℱ t] =ᵐ[P] Xcur t :=
        EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t)
          (hXcur_meas t).stronglyMeasurable hXc_int)
      have hR_ce := condExp_R_eq_meanReward κ (ℱ.le t) (hs_meas t) (ha_meas t)
        ((hR_meas t).mono (ℱ.le (t + 1)) le_rfl) (hR_bdd t)
        ((hSn_meas t).mono (ℱ.le (t + 1)) le_rfl) (hlaw t)
      have hsup_ce := condExp_greedy_Q_eq κ (ℱ.le t) (hQA_meas t)
        ⟨max |θ 0| |θ (Fin.last m)|, hQA_abs t⟩
        ((hSn_meas t).mono (ℱ.le (t + 1)) le_rfl) (hlaw t)
      have hR_int : Integrable (R t) P :=
        Integrable.of_bound ((hR_meas t).mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable
          (max |Rmin| |Rmax|) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [(hR_bdd t ω).1, neg_abs_le Rmin, le_max_left |Rmin| |Rmax|],
              by linarith [(hR_bdd t ω).2, le_abs_self Rmax, le_max_right |Rmin| |Rmax|]⟩)
      have hsup_int : Integrable (fun ω ↦ γ * Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ QA t ω (S_next t ω, a'))) P := by
        refine Integrable.of_bound ?_ (γ * max |θ 0| |θ (Fin.last m)|)
          (Eventually.of_forall fun ω ↦ ?_)
        · have hm : Measurable[ℱ (t + 1)] fun ω ↦ γ * Finset.univ.sup' Finset.univ_nonempty
              (fun a' ↦ QA t ω (S_next t ω, a')) := by
            refine measurable_const.mul (@measurable_eval_discrete Ω S ℝ _ _ _ (ℱ (t + 1)) _
              (fun ω s' ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (s', a')))
              (S_next t) (fun s' ↦ ?_) (hSn_meas t))
            have heq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
                (fun a' ↦ QA t ω (s', a'))) =
                Finset.univ.sup' Finset.univ_nonempty (fun a' ω ↦ QA t ω (s', a')) := by
              ext ω
              exact (Finset.sup'_apply (s := (Finset.univ : Finset A)) Finset.univ_nonempty
                (fun a' ω ↦ QA t ω (s', a')) ω).symm
            rw [heq]
            exact measurable_finset_sup' Finset.univ_nonempty fun a' _ ↦
              (hQA_meas t (s', a')).mono (ℱ.mono (Nat.le_succ t)) le_rfl
          exact (hm.mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable
        · obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
            (fun a' ↦ QA t ω (S_next t ω, a'))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hγ₀, ha₀]
          exact mul_le_mul_of_nonneg_left (hQA_abs t ω (S_next t ω, a₀)) hγ₀
      have hQsa_meas : StronglyMeasurable[ℱ t] (fun ω ↦ QStar (s t ω, a t ω)) :=
        ((measurable_of_finite (f := QStar)).comp
          ((hs_meas t).prodMk (ha_meas t))).stronglyMeasurable
      have hQsa_int : Integrable (fun ω ↦ QStar (s t ω, a t ω)) P :=
        Integrable.of_bound (hQsa_meas.mono (ℱ.le t)).aestronglyMeasurable Qmax
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hQStar_abs _)
      have hQsa_ce : P[fun ω ↦ QStar (s t ω, a t ω) | ℱ t] =ᵐ[P]
          fun ω ↦ QStar (s t ω, a t ω) :=
        EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t) hQsa_meas hQsa_int)
      have hTQ_split1 := condExp_sub (hR_int.add hsup_int) hQsa_int (ℱ t)
      have hTQ_split2 := condExp_add hR_int hsup_int (ℱ t)
      have hTQ_sm := condExp_smul (m₀ := mΩ) (μ := P) γ (fun ω ↦
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ QA t ω (S_next t ω, a'))) (ℱ t)
      have hc_meas : Measurable[ℱ t] (c t) := by
        have hcoord : ∀ p : S × A, Measurable[ℱ t] fun ω ↦ (QB t ω - QA t ω) p :=
          fun p ↦ (hQB_meas t p).sub (hQA_meas t p)
        exact measurable_const.mul ((Continuous.measurable continuous_norm).comp
          ((@measurable_pi_iff _ _ _ (ℱ t) _ _).mpr hcoord))
      have hc_int : Integrable (c t) P :=
        Integrable.of_bound ((hc_meas.mono (ℱ.le t) le_rfl).aestronglyMeasurable)
          (2 * γ * max |θ 0| |θ (Fin.last m)|) (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hγ₀ (norm_nonneg _))]
            have hnb : ‖QB t ω - QA t ω‖ ≤ 2 * max |θ 0| |θ (Fin.last m)| := by
              rw [pi_norm_le_iff_of_nonneg (by positivity)]
              intro p
              rw [Pi.sub_apply, Real.norm_eq_abs]
              linarith [(abs_sub (QB t ω p) (QA t ω p)).trans
                (add_le_add (hQB_abs t ω p) (hQA_abs t ω p))]
            change γ * ‖QB t ω - QA t ω‖ ≤ 2 * γ * max |θ 0| |θ (Fin.last m)|
            nlinarith [hγ₀, hnb])
      have hc_ce : P[c t | ℱ t] =ᵐ[P] c t :=
        EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (ℱ.le t) hc_meas.stronglyMeasurable hc_int)
      have herr_hi : P[fun ω ↦ if updA t ω = true then err t ω else 0 | ℱ t] ≤ᵐ[P]
          P[c t | ℱ t] :=
        condExp_mono herr_ite_int hc_int (Eventually.of_forall fun ω ↦ by
          dsimp only
          split_ifs
          · exact (le_abs_self _).trans (herr_bdd t ω)
          · dsimp only [c]; exact mul_nonneg hγ₀ (norm_nonneg _))
      have herr_lo : P[fun ω ↦ -c t ω | ℱ t] ≤ᵐ[P]
          P[fun ω ↦ if updA t ω = true then err t ω else 0 | ℱ t] :=
        condExp_mono hc_int.neg herr_ite_int (Eventually.of_forall fun ω ↦ by
          dsimp only
          split_ifs
          · linarith [(abs_le.mp (herr_bdd t ω)).1]
          · dsimp only [c]; exact neg_nonpos.mpr (mul_nonneg hγ₀ (norm_nonneg _)))
      have hneg_c : P[fun ω ↦ -c t ω | ℱ t] =ᵐ[P] -P[c t | ℱ t] := condExp_neg (c t) (ℱ t)
      filter_upwards [hpull, hadd1, hadd2, hhalf_TQ, hhalf_Xc, hXc_ce, hR_ce, hsup_ce, hQsa_ce,
        hTQ_split1, hTQ_split2, hTQ_sm, hc_ce, herr_hi, herr_lo, hneg_c] with
        ω h_p h_a1 h_a2 h_TQ h_Xc h_Xce h_Rc h_sc h_Qce h_ts1 h_ts2 h_tsm h_cce h_eh h_el h_nc
      have hTQ_val : P[TQ t | ℱ t] ω = qOptBellmanOp κ γ (QA t ω) (s t ω, a t ω) -
          qOptBellmanOp κ γ QStar (s t ω, a t ω) := by
        have hfix : QStar (s t ω, a t ω) = qOptBellmanOp κ γ QStar (s t ω, a t ω) := by
          dsimp only [QStar]; rw [qOptBellmanOp_qStar]
        dsimp only [TQ]
        change P[(R t + fun ω' ↦ γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ QA t ω' (S_next t ω', a'))) -
            (fun ω' ↦ QStar (s t ω', a t ω')) | ℱ t] ω = _
        rw [h_ts1]
        change P[R t + (fun ω' ↦ γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ QA t ω' (S_next t ω', a'))) | ℱ t] ω -
            P[fun ω' ↦ QStar (s t ω', a t ω') | ℱ t] ω = _
        rw [h_ts2]
        change P[R t | ℱ t] ω + P[γ • fun ω' ↦ Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ QA t ω' (S_next t ω', a')) | ℱ t] ω -
            P[fun ω' ↦ QStar (s t ω', a t ω') | ℱ t] ω = _
        rw [h_tsm, Pi.smul_apply, smul_eq_mul, h_Rc, h_sc, h_Qce, ← hfix, qOptBellmanOp_apply]
      have hcontr : |P[TQ t | ℱ t] ω| ≤ γ * ‖X t ω‖ := by
        rw [hTQ_val]
        have hn1 : |qOptBellmanOp κ γ (QA t ω) (s t ω, a t ω) -
            qOptBellmanOp κ γ QStar (s t ω, a t ω)| ≤
            ‖qOptBellmanOp κ γ (QA t ω) - qOptBellmanOp κ γ QStar‖ := by
          simpa [Pi.sub_apply, Real.norm_eq_abs] using
            norm_le_pi_norm (qOptBellmanOp κ γ (QA t ω) - qOptBellmanOp κ γ QStar) (s t ω, a t ω)
        exact hn1.trans (norm_qOptBellmanOp_sub_le κ hγ₀ (QA t ω) QStar)
      have herr_bd : |P[fun ω' ↦ if updA t ω' = true then err t ω' else 0 | ℱ t] ω| ≤ c t ω :=
        abs_le.mpr ⟨by simpa [Pi.neg_apply, h_cce] using h_nc.symm.trans_le h_el,
          h_eh.trans_eq h_cce⟩
      have hXc_bd : |Xcur t ω| ≤ ‖X t ω‖ := by
        simpa [Xcur, Real.norm_eq_abs] using norm_le_pi_norm (X t ω) (s t ω, a t ω)
      have hF_eq : P[fun ω' ↦ F t ω' sa | ℱ t] ω =
          ind ω * ((1 / 2 : ℝ) * P[TQ t | ℱ t] ω + (1 / 2 : ℝ) * Xcur t ω +
            P[fun ω' ↦ if updA t ω' = true then err t ω' else 0 | ℱ t] ω) := by
        rw [hF_split]
        change P[ind * rawF t | ℱ t] ω = _
        rw [h_p]
        dsimp only [Pi.mul_apply]
        congr 1
        rw [hsplit_raw]
        change P[((fun ω' ↦ if updA t ω' = true then TQ t ω' else 0) +
            (fun ω' ↦ if updA t ω' = false then Xcur t ω' else 0)) +
            (fun ω' ↦ if updA t ω' = true then err t ω' else 0) | ℱ t] ω = _
        rw [h_a1]
        change P[(fun ω' ↦ if updA t ω' = true then TQ t ω' else 0) +
            (fun ω' ↦ if updA t ω' = false then Xcur t ω' else 0) | ℱ t] ω +
            P[fun ω' ↦ if updA t ω' = true then err t ω' else 0 | ℱ t] ω = _
        rw [h_a2]
        change P[fun ω' ↦ if updA t ω' = true then TQ t ω' else 0 | ℱ t] ω +
            P[fun ω' ↦ if updA t ω' = false then Xcur t ω' else 0 | ℱ t] ω + _ = _
        rw [h_TQ, h_Xc, h_Xce]
      have hind_abs : |ind ω| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
      have htri : |(1 / 2 : ℝ) * P[TQ t | ℱ t] ω + (1 / 2 : ℝ) * Xcur t ω +
          P[fun ω' ↦ if updA t ω' = true then err t ω' else 0 | ℱ t] ω| ≤
          κ_c * ‖X t ω‖ + c t ω := by
        have h1 : |(1 / 2 : ℝ) * P[TQ t | ℱ t] ω| ≤ (1 / 2 : ℝ) * (γ * ‖X t ω‖) := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left hcontr (by norm_num)
        have h2 : |(1 / 2 : ℝ) * Xcur t ω| ≤ (1 / 2 : ℝ) * ‖X t ω‖ := by
          rw [abs_mul, abs_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left hXc_bd (by norm_num)
        have htri1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2))
          herr_bd)
        dsimp only [κ_c]; linarith
      rw [hF_eq, abs_mul]
      calc |ind ω| * |(1 / 2 : ℝ) * P[TQ t | ℱ t] ω + (1 / 2 : ℝ) * Xcur t ω +
            P[fun ω' ↦ if updA t ω' = true then err t ω' else 0 | ℱ t] ω|
          ≤ 1 * (κ_c * ‖X t ω‖ + c t ω) := mul_le_mul hind_abs htri (abs_nonneg _) zero_le_one
        _ = κ_c * ‖X t ω‖ + c t ω := one_mul _
    have hvar : ∀ t sa, Var[fun ω' ↦ F t ω' sa; P | ℱ t] ≤ᵐ[P]
        fun ω ↦ M ^ 2 * (1 + κ_c * ‖X t ω‖) ^ 2 := fun t sa ↦ by
      have hsq : (fun ω' ↦ F t ω' sa) ^ 2 ≤ᵐ[P] fun _ ↦ M ^ 2 :=
        Eventually.of_forall fun ω' ↦ by
          have ha := hF_bdd t ω' sa
          change (F t ω' sa) ^ 2 ≤ M ^ 2
          nlinarith [sq_abs (F t ω' sa), abs_nonneg (F t ω' sa), hM0]
      have hcv := condVar_ae_le_condExp_sq (ℱ.le t) (hF_L2 t sa)
      have hcm := condExp_mono (m := ℱ t) (hF_L2 t sa).integrable_sq (integrable_const (M ^ 2)) hsq
      have hcc : P[fun _ ↦ M ^ 2 | ℱ t] =ᵐ[P] fun _ ↦ M ^ 2 :=
        EventuallyEq.of_eq (condExp_const (ℱ.le t) (M ^ 2))
      filter_upwards [hcv, hcm, hcc] with ω h1 h2 h3
      have hge1 : 1 ≤ 1 + κ_c * ‖X t ω‖ := by
        linarith [mul_nonneg hκ0 (norm_nonneg (X t ω))]
      have hsq1 : 1 ≤ (1 + κ_c * ‖X t ω‖) ^ 2 := by nlinarith
      calc Var[fun ω' ↦ F t ω' sa; P | ℱ t] ω
          ≤ P[(fun ω' ↦ F t ω' sa) ^ 2 | ℱ t] ω := h1
        _ ≤ P[fun _ ↦ M ^ 2 | ℱ t] ω := h2
        _ = M ^ 2 := h3
        _ ≤ M ^ 2 * (1 + κ_c * ‖X t ω‖) ^ 2 := by nlinarith [sq_nonneg M, hsq1]
    have hX_zero := stochastic_approximation_contraction hX0 hrec_X hα_adp hαV_bdd hα_ns hα_sq
      hF_meas hF_L2 hκ0 hκ1 (sq_nonneg M) hc_zero hmean hvar
    filter_upwards [hX_zero, hdiff] with ω hω hω_diff
    have hQA_lim : Tendsto (fun t ↦ QA t ω) atTop (𝓝 QStar) := by
      have hsum : Tendsto (fun t ↦ X t ω + QStar) atTop (𝓝 (0 + QStar)) :=
        hω.add tendsto_const_nhds
      have hsum' : (fun t ↦ X t ω + QStar) = fun t ↦ QA t ω := by
        ext t sa; simp [X]
      rw [hsum', zero_add] at hsum
      exact hsum
    have hQB_lim : Tendsto (fun t ↦ QB t ω) atTop (𝓝 QStar) := by
      have hω_diff' : Tendsto (fun t ↦ QB t ω - QA t ω) atTop (𝓝 0) := hω_diff
      have hsum : Tendsto (fun t ↦ (QB t ω - QA t ω) + QA t ω) atTop (𝓝 (0 + QStar)) :=
        hω_diff'.add hQA_lim
      have hsum' : (fun t ↦ (QB t ω - QA t ω) + QA t ω) = fun t ↦ QB t ω := by
        ext t sa; simp
      rw [hsum', zero_add] at hsum
      exact hsum
    exact ⟨hQA_lim, hQB_lim⟩
  · exfalso
    have h1 : P Set.univ = 1 := measure_univ
    have he : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦
      hSA ⟨(s 0 ω, a 0 ω)⟩
    rw [he, measure_empty] at h1
    exact zero_ne_one h1

end Step1QValueConvergence

end Papers.arxiv_2506_19478

end
