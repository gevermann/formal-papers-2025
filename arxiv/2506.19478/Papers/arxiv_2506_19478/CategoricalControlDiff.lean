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

public import Papers.arxiv_2506_19478.MeanCramerTransport

import Mathlib.Probability.ConditionalExpectation

/-!
# ADDQ Twin-Estimator Action-Value Convergence (`Q^B_t - Q^A_t → 0`)

This module establishes the first half of Step 1 of Theorems 3.1 and F.2 of `arXiv:2506.19478v1`
under standard Lean axioms: when `|βA_t - βB_t| → 0` almost surely and the update coin `updA_t` is
independent and fair, the difference `Q^B_t - Q^A_t` between the induced action-value expectations
converges almost surely to zero.

## Main declarations

* `Papers.arxiv_2506_19478.addq_qValues_diff_tendsto_zero`: almost-sure convergence
  `Q^B_t - Q^A_t → 0` for the induced ADDQ expected action-values.

## Source correspondence

* Appendix F Proof of Theorem F.2, Step 1 (`main.tex`,
  lines 1775–1827) and Section 3.2 Theorem 3.1 (`main.tex`, lines 457–467).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Twin-Estimator Expectation Difference Convergence (`Q^B_t - Q^A_t → 0`) -/

section TwinExpectationDiff

/-- First half of Step 1 of Theorems 3.1 & F.2 (`main.tex:1775-1825`): the difference between
the two ADDQ action-value expectation tables `Q^B_t - Q^A_t` converges almost surely to `0`. -/
theorem addq_qValues_diff_tendsto_zero {S A : Type*} [Finite S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] [Finite A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [DecidableEq A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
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
    (haStar_greedy : ∀ t ω,
      IsGreedyAction (fun sa ↦ ∫ z, z ∂ηA t ω sa) (S_next t ω) (aStar t ω))
    (hbStar_greedy : ∀ t ω,
      IsGreedyAction (fun sa ↦ ∫ z, z ∂ηB t ω sa) (S_next t ω) (bStar t ω))
    (hrec : ∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
      addqStep (categoricalCramerProj θ hθ) (updA t ω) (α t ω (s t ω, a t ω))
        (βA t ω) (βB t ω) γ (R t ω) (ηA t ω) (ηB t ω) (s t ω, a t ω)
        (S_next t ω) (aStar t ω) (bStar t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t sa ↦ (∫ z, z ∂ηB t ω sa) - (∫ z, z ∂ηA t ω sa)) atTop (𝓝 0) := by
  classical
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite A
  have hinv := addq_policy_eval_invariants θ hθ hγ₀ ℱ hη0A_prob hη0B_prob hη0A_supp hη0B_supp
    hη0A_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hR_meas hSn_meas haStar_meas hbStar_meas
    hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd hrec
  have hθ_le : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le _)
  let QA : ℕ → Ω → S × A → ℝ := fun t ω sa ↦ ∫ z, z ∂ηA t ω sa
  let QB : ℕ → Ω → S × A → ℝ := fun t ω sa ↦ ∫ z, z ∂ηB t ω sa
  let XBA : ℕ → Ω → S × A → ℝ := fun t ω sa ↦ QB t ω sa - QA t ω sa
  have hQA_meas : ∀ t sa, Measurable[ℱ t] fun ω ↦ QA t ω sa := fun t sa ↦ by
    have : ∀ ω, IsProbabilityMeasure (ηA t ω sa) := fun ω ↦ (hinv t).1 ω sa
    exact measurable_integral_id_of_support_Icc hθ_le (fun ω ↦ (hinv t).2.2.1 ω sa)
      ((hinv t).2.2.2.2.1 sa)
  have hQB_meas : ∀ t sa, Measurable[ℱ t] fun ω ↦ QB t ω sa := fun t sa ↦ by
    have : ∀ ω, IsProbabilityMeasure (ηB t ω sa) := fun ω ↦ (hinv t).2.1 ω sa
    exact measurable_integral_id_of_support_Icc hθ_le (fun ω ↦ (hinv t).2.2.2.1 ω sa)
      ((hinv t).2.2.2.2.2 sa)
  have hQA_Icc : ∀ t ω sa, QA t ω sa ∈ Set.Icc (θ 0) (θ (Fin.last m)) := fun t ω sa ↦ by
    have : IsProbabilityMeasure (ηA t ω sa) := (hinv t).1 ω sa
    exact (abs_integral_id_le_of_compl_Icc ((hinv t).2.2.1 ω sa)).1
  have hQB_Icc : ∀ t ω sa, QB t ω sa ∈ Set.Icc (θ 0) (θ (Fin.last m)) := fun t ω sa ↦ by
    have : IsProbabilityMeasure (ηB t ω sa) := (hinv t).2.1 ω sa
    exact (abs_integral_id_le_of_compl_Icc ((hinv t).2.2.2.1 ω sa)).1
  have hQA_abs : ∀ t ω sa, |QA t ω sa| ≤ max |θ 0| |θ (Fin.last m)| := fun t ω sa ↦ by
    have : IsProbabilityMeasure (ηA t ω sa) := (hinv t).1 ω sa
    exact (abs_integral_id_le_of_compl_Icc ((hinv t).2.2.1 ω sa)).2
  have hQB_abs : ∀ t ω sa, |QB t ω sa| ≤ max |θ 0| |θ (Fin.last m)| := fun t ω sa ↦ by
    have : IsProbabilityMeasure (ηB t ω sa) := (hinv t).2.1 ω sa
    exact (abs_integral_id_le_of_compl_Icc ((hinv t).2.2.2.1 ω sa)).2
  let αVisit : ℕ → Ω → S × A → ℝ := fun t ω sa ↦
    if sa = (s t ω, a t ω) then α t ω sa else 0
  let TB : ℕ → Ω → ℝ := fun t ω ↦ R t ω + γ * (βB t ω * QB t ω (S_next t ω, bStar t ω) +
    (1 - βB t ω) * QA t ω (S_next t ω, bStar t ω)) - QA t ω (s t ω, a t ω)
  let TA : ℕ → Ω → ℝ := fun t ω ↦ QB t ω (s t ω, a t ω) -
    (R t ω + γ * (βA t ω * QA t ω (S_next t ω, aStar t ω) +
      (1 - βA t ω) * QB t ω (S_next t ω, aStar t ω)))
  let rawF : ℕ → Ω → ℝ := fun t ω ↦ if updA t ω then TA t ω else TB t ω
  let Ftilde : ℕ → Ω → S × A → ℝ := fun t ω sa ↦
    if sa = (s t ω, a t ω) then rawF t ω else 0
  have hrec_X : ∀ t ω sa, XBA (t + 1) ω sa =
      (1 - αVisit t ω sa) * XBA t ω sa + αVisit t ω sa * Ftilde t ω sa := by
    intro t ω sa
    have : ∀ p, IsProbabilityMeasure (ηA t ω p) := fun p ↦ (hinv t).1 ω p
    have : ∀ p, IsProbabilityMeasure (ηB t ω p) := fun p ↦ (hinv t).2.1 ω p
    have h1 := integral_id_addqStep_fst θ hθ hγ₀ hγ₁ hRmin hRmax (updA := updA t ω)
      (βB := βB t ω) (hα_bdd t ω (s t ω, a t ω)) (hβA_bdd t ω) (hR_bdd t ω)
      ((hinv t).2.2.1 ω) ((hinv t).2.2.2.1 ω) (s t ω, a t ω) sa (S_next t ω) (aStar t ω)
      (bStar t ω)
    have h2 := integral_id_addqStep_snd θ hθ hγ₀ hγ₁ hRmin hRmax (updA := updA t ω)
      (βA := βA t ω) (hα_bdd t ω (s t ω, a t ω)) (hβB_bdd t ω) (hR_bdd t ω)
      ((hinv t).2.2.1 ω) ((hinv t).2.2.2.1 ω) (s t ω, a t ω) sa (S_next t ω) (aStar t ω)
      (bStar t ω)
    rw [← hrec t ω] at h1 h2
    change QA (t + 1) ω sa = _ at h1
    change QB (t + 1) ω sa = _ at h2
    dsimp only [XBA, αVisit, Ftilde, rawF, TA, TB] at h1 h2 ⊢
    by_cases hsa : sa = (s t ω, a t ω)
    · rcases Bool.dichotomy (updA t ω) with hupd | hupd
      · simp only [hupd, Bool.not_false, hsa, and_self, ↓reduceIte, Bool.false_eq_true,
          false_and, zero_mul, sub_zero, one_mul] at h1 h2 ⊢
        rw [h1, h2]; ring
      · simp only [hupd, hsa, and_self, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          false_and, zero_mul, sub_zero, one_mul] at h1 h2 ⊢
        rw [h1, h2]; ring
    · simp only [hsa, and_false, ↓reduceIte, zero_mul, sub_zero, one_mul, add_zero] at h1 h2 ⊢
      rw [h1, h2]
  have hX0 : ∀ sa, StronglyMeasurable[ℱ 0] (fun ω ↦ XBA 0 ω sa) := fun sa ↦
    ((hQB_meas 0 sa).sub (hQA_meas 0 sa)).stronglyMeasurable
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
  have hm_le : ∀ t, ℱ t ≤ mPast t := fun t ↦ le_sup_left
  have hmPast_le : ∀ t, mPast t ≤ ℱ (t + 1) := fun t ↦
    sup_le (ℱ.mono (Nat.le_succ t))
      ((hR_meas t).prodMk ((hSn_meas t).prodMk ((haStar_meas t).prodMk
        ((hbStar_meas t).prodMk ((hβA_meas t).prodMk (hβB_meas t))))) |>.comap_le)
  have hmPast_mΩ : ∀ t, mPast t ≤ mΩ := fun t ↦ (hmPast_le t).trans (ℱ.le (t + 1))
  have hT_meas_past : ∀ t, Measurable[mPast t] (TB t) ∧ Measurable[mPast t] (TA t) := fun t ↦ by
    have hR_p : Measurable[mPast t] (R t) :=
      (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
    have hSn_p : Measurable[mPast t] (S_next t) :=
      ((measurable_fst.comp measurable_snd).comp
        (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
    have haS_p : Measurable[mPast t] (aStar t) :=
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).comp
        (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
    have hbS_p : Measurable[mPast t] (bStar t) :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
        (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
    have hβA_p : Measurable[mPast t] (βA t) :=
      ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))).comp
        (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
    have hβB_p : Measurable[mPast t] (βB t) :=
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))).comp
        (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_right le_rfl
    have hs_p : Measurable[mPast t] (s t) := (hs_meas t).mono (hm_le t) le_rfl
    have ha_p : Measurable[mPast t] (a t) := (ha_meas t).mono (hm_le t) le_rfl
    have hQA_p : ∀ p, Measurable[mPast t] fun ω ↦ QA t ω p :=
      fun p ↦ (hQA_meas t p).mono (hm_le t) le_rfl
    have hQB_p : ∀ p, Measurable[mPast t] fun ω ↦ QB t ω p :=
      fun p ↦ (hQB_meas t p).mono (hm_le t) le_rfl
    have hQA_sa : Measurable[mPast t] fun ω ↦ QA t ω (s t ω, a t ω) :=
      measurable_eval_discrete hQA_p (hs_p.prodMk ha_p)
    have hQB_sa : Measurable[mPast t] fun ω ↦ QB t ω (s t ω, a t ω) :=
      measurable_eval_discrete hQB_p (hs_p.prodMk ha_p)
    have hQA_aS : Measurable[mPast t] fun ω ↦ QA t ω (S_next t ω, aStar t ω) :=
      measurable_eval_discrete hQA_p (hSn_p.prodMk haS_p)
    have hQB_aS : Measurable[mPast t] fun ω ↦ QB t ω (S_next t ω, aStar t ω) :=
      measurable_eval_discrete hQB_p (hSn_p.prodMk haS_p)
    have hQA_bS : Measurable[mPast t] fun ω ↦ QA t ω (S_next t ω, bStar t ω) :=
      measurable_eval_discrete hQA_p (hSn_p.prodMk hbS_p)
    have hQB_bS : Measurable[mPast t] fun ω ↦ QB t ω (S_next t ω, bStar t ω) :=
      measurable_eval_discrete hQB_p (hSn_p.prodMk hbS_p)
    refine ⟨?_, ?_⟩
    · exact (hR_p.add (measurable_const.mul ((hβB_p.mul hQB_bS).add
        ((measurable_const.sub hβB_p).mul hQA_bS)))).sub hQA_sa
    · exact hQB_sa.sub (hR_p.add (measurable_const.mul ((hβA_p.mul hQA_aS).add
        ((measurable_const.sub hβA_p).mul hQB_aS))))
  let M : ℝ := max |Rmin| |Rmax| + (γ + 1) * max |θ 0| |θ (Fin.last m)|
  have hM0 : 0 ≤ M := by positivity
  have hTB_bdd : ∀ t ω, |TB t ω| ≤ M := fun t ω ↦ by
    dsimp only [TB]
    have hr : |R t ω| ≤ max |Rmin| |Rmax| := by
      rw [abs_le]
      exact ⟨by linarith [(hR_bdd t ω).1, neg_abs_le Rmin, le_max_left |Rmin| |Rmax|],
        by linarith [(hR_bdd t ω).2, le_abs_self Rmax, le_max_right |Rmin| |Rmax|]⟩
    have h1 := hQA_abs t ω (s t ω, a t ω)
    have h2 := hQB_abs t ω (S_next t ω, bStar t ω)
    have h3 := hQA_abs t ω (S_next t ω, bStar t ω)
    have hmix : |βB t ω * QB t ω (S_next t ω, bStar t ω) +
        (1 - βB t ω) * QA t ω (S_next t ω, bStar t ω)| ≤ max |θ 0| |θ (Fin.last m)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hβB_bdd t ω).1,
        abs_of_nonneg (sub_nonneg.mpr (hβB_bdd t ω).2)]
      nlinarith [(hβB_bdd t ω).1, (hβB_bdd t ω).2]
    have hmul : |γ * (βB t ω * QB t ω (S_next t ω, bStar t ω) +
        (1 - βB t ω) * QA t ω (S_next t ω, bStar t ω))| ≤ γ * max |θ 0| |θ (Fin.last m)| := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left hmix hγ₀
    have ha1 := abs_sub (R t ω + γ * (βB t ω * QB t ω (S_next t ω, bStar t ω) +
      (1 - βB t ω) * QA t ω (S_next t ω, bStar t ω))) (QA t ω (s t ω, a t ω))
    have ha2 := abs_add_le (R t ω) (γ * (βB t ω * QB t ω (S_next t ω, bStar t ω) +
      (1 - βB t ω) * QA t ω (S_next t ω, bStar t ω)))
    dsimp only [M]; linarith
  have hTA_bdd : ∀ t ω, |TA t ω| ≤ M := fun t ω ↦ by
    dsimp only [TA]
    have hr : |R t ω| ≤ max |Rmin| |Rmax| := by
      rw [abs_le]
      exact ⟨by linarith [(hR_bdd t ω).1, neg_abs_le Rmin, le_max_left |Rmin| |Rmax|],
        by linarith [(hR_bdd t ω).2, le_abs_self Rmax, le_max_right |Rmin| |Rmax|]⟩
    have h1 := hQB_abs t ω (s t ω, a t ω)
    have h2 := hQA_abs t ω (S_next t ω, aStar t ω)
    have h3 := hQB_abs t ω (S_next t ω, aStar t ω)
    have hmix : |βA t ω * QA t ω (S_next t ω, aStar t ω) +
        (1 - βA t ω) * QB t ω (S_next t ω, aStar t ω)| ≤ max |θ 0| |θ (Fin.last m)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hβA_bdd t ω).1,
        abs_of_nonneg (sub_nonneg.mpr (hβA_bdd t ω).2)]
      nlinarith [(hβA_bdd t ω).1, (hβA_bdd t ω).2]
    have hmul : |γ * (βA t ω * QA t ω (S_next t ω, aStar t ω) +
        (1 - βA t ω) * QB t ω (S_next t ω, aStar t ω))| ≤ γ * max |θ 0| |θ (Fin.last m)| := by
      rw [abs_mul, abs_of_nonneg hγ₀]
      exact mul_le_mul_of_nonneg_left hmix hγ₀
    have ha1 := abs_sub (QB t ω (s t ω, a t ω)) (R t ω + γ * (βA t ω *
      QA t ω (S_next t ω, aStar t ω) + (1 - βA t ω) * QB t ω (S_next t ω, aStar t ω)))
    have ha2 := abs_add_le (R t ω) (γ * (βA t ω * QA t ω (S_next t ω, aStar t ω) +
      (1 - βA t ω) * QB t ω (S_next t ω, aStar t ω)))
    dsimp only [M]; linarith
  have hF_meas : ∀ t sa, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ Ftilde t ω sa) := fun t sa ↦ by
    have hset : MeasurableSet[ℱ (t + 1)] {ω | sa = (s t ω, a t ω)} := by
      have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
        exact eq_comm
      rw [heq]
      exact (ℱ.mono (Nat.le_succ t)) _
        (((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa))
    have hraw : Measurable[ℱ (t + 1)] (rawF t) :=
      Measurable.ite ((hupd_meas t) (measurableSet_singleton true))
        ((hT_meas_past t).2.mono (hmPast_le t) le_rfl)
        ((hT_meas_past t).1.mono (hmPast_le t) le_rfl)
    exact (Measurable.ite hset hraw measurable_const).stronglyMeasurable
  have hF_bdd : ∀ t ω sa, |Ftilde t ω sa| ≤ M := fun t ω sa ↦ by
    dsimp only [Ftilde, rawF]
    split_ifs
    · exact hTA_bdd t ω
    · exact hTB_bdd t ω
    · rw [abs_zero]; exact hM0
  have hF_L2 : ∀ t sa, MemLp (fun ω ↦ Ftilde t ω sa) 2 P := fun t sa ↦
    MemLp.of_bound ((hF_meas t sa).mono (ℱ.le (t + 1))).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hF_bdd t ω sa)
  let κ_c : ℝ := (γ + 1) / 2
  have hκ0 : 0 ≤ κ_c := by dsimp only [κ_c]; linarith
  have hκ1 : κ_c < 1 := by dsimp only [κ_c]; linarith
  let Cgrid : ℝ := θ (Fin.last m) - θ 0
  have hCgrid0 : 0 ≤ Cgrid := sub_nonneg.mpr hθ_le
  let c : ℕ → Ω → ℝ := fun t ω ↦ (γ / 2) * Cgrid * P[fun ω' ↦ |βB t ω' - βA t ω'| | ℱ t] ω
  have hβdiff_meas : ∀ t, StronglyMeasurable fun ω ↦ |βB t ω - βA t ω| := fun t ↦
    (continuous_abs.measurable.comp
      (((hβB_meas t).sub (hβA_meas t)).mono (ℱ.le (t + 1)) le_rfl)).stronglyMeasurable
  have hβdiff_bdd : ∀ t ω, |(|βB t ω - βA t ω|)| ≤ 1 := fun t ω ↦ by
    rw [abs_abs, abs_le]
    exact ⟨by linarith [(hβB_bdd t ω).1, (hβA_bdd t ω).2],
      by linarith [(hβB_bdd t ω).2, (hβA_bdd t ω).1]⟩
  have hβdiff_zero : ∀ᵐ ω ∂P, Tendsto (fun t ↦ |βB t ω - βA t ω|) atTop (𝓝 0) := by
    filter_upwards [hβ_diff] with ω hω
    simpa only [abs_sub_comm] using hω
  have hc_zero : ∀ᵐ ω ∂P, Tendsto (fun t ↦ c t ω) atTop (𝓝 0) := by
    have hhunt := condExp_tendsto_zero_of_tendsto_ae_bdd ℱ zero_le_one hβdiff_meas hβdiff_bdd
      hβdiff_zero
    filter_upwards [hhunt] with ω hω
    simpa [c] using (tendsto_const_nhds.mul hω)
  have hmean : ∀ t sa, (fun ω ↦ |P[fun ω' ↦ Ftilde t ω' sa | ℱ t] ω|) ≤ᵐ[P]
      fun ω ↦ κ_c * ‖XBA t ω‖ + c t ω := fun t sa ↦ by
    have hTB_int : Integrable (TB t) P :=
      Integrable.of_bound ((hT_meas_past t).1.mono (hmPast_mΩ t) le_rfl).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hTB_bdd t ω)
    have hTA_int : Integrable (TA t) P :=
      Integrable.of_bound ((hT_meas_past t).2.mono (hmPast_mΩ t) le_rfl).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hTA_bdd t ω)
    have hraw_meas_t1 : Measurable[ℱ (t + 1)] (rawF t) :=
      Measurable.ite ((hupd_meas t) (measurableSet_singleton true))
        ((hT_meas_past t).2.mono (hmPast_le t) le_rfl)
        ((hT_meas_past t).1.mono (hmPast_le t) le_rfl)
    have hraw_int : Integrable (rawF t) P :=
      Integrable.of_bound (hraw_meas_t1.mono (ℱ.le (t + 1)) le_rfl).aestronglyMeasurable
        M (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; dsimp only [rawF]
          split_ifs <;> [exact hTA_bdd t ω; exact hTB_bdd t ω])
    let ind : Ω → ℝ := fun ω ↦ if sa = (s t ω, a t ω) then 1 else 0
    have hind_m : StronglyMeasurable[ℱ t] ind := by
      have hset : MeasurableSet[ℱ t] {ω | sa = (s t ω, a t ω)} := by
        have heq : {ω | sa = (s t ω, a t ω)} = (fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
          exact eq_comm
        rw [heq]; exact ((hs_meas t).prodMk (ha_meas t)) (measurableSet_singleton sa)
      exact (Measurable.ite hset measurable_const measurable_const).stronglyMeasurable
    have hF_split : (fun ω ↦ Ftilde t ω sa) = fun ω ↦ ind ω * rawF t ω := by
      ext ω; dsimp only [Ftilde, ind]; split_ifs <;> ring
    have hF_int : Integrable (fun ω ↦ ind ω * rawF t ω) P := by
      rw [← hF_split]; exact (hF_L2 t sa).integrable one_le_two
    have hpull := condExp_mul_of_stronglyMeasurable_left hind_m hF_int hraw_int
    have hsplit_raw : rawF t = fun ω ↦
        (if updA t ω = true then TA t ω else 0) + (if updA t ω = false then TB t ω else 0) := by
      ext ω; dsimp only [rawF]; cases updA t ω <;> simp
    have hTA_ite_int : Integrable (fun ω ↦ if updA t ω = true then TA t ω else 0) P :=
      Integrable.of_bound (Measurable.ite
          (ℱ.le (t + 1) _ (hupd_meas t (measurableSet_singleton true)))
        ((hT_meas_past t).2.mono (hmPast_mΩ t) le_rfl) measurable_const).aestronglyMeasurable
        M (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> [exact hTA_bdd t ω; simp [hM0]])
    have hTB_ite_int : Integrable (fun ω ↦ if updA t ω = false then TB t ω else 0) P :=
      Integrable.of_bound (Measurable.ite
          (ℱ.le (t + 1) _ (hupd_meas t (measurableSet_singleton false)))
        ((hT_meas_past t).1.mono (hmPast_mΩ t) le_rfl) measurable_const).aestronglyMeasurable
        M (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; split_ifs <;> [exact hTB_bdd t ω; simp [hM0]])
    have hupd_mΩ : Measurable[mΩ] (updA t) := (hupd_meas t).mono (ℱ.le (t + 1)) le_rfl
    have hhalfA := condExp_ite_indep_coin_eq_half (hm_le t) (hmPast_mΩ t) hupd_mΩ (hupd_indep t)
      (hupd_half t) true (hT_meas_past t).2.stronglyMeasurable hTA_int
    have hhalfB := condExp_ite_indep_coin_eq_half (hm_le t) (hmPast_mΩ t) hupd_mΩ (hupd_indep t)
      (hupd_half t) false (hT_meas_past t).1.stronglyMeasurable hTB_int
    have hadd_raw := condExp_add hTA_ite_int hTB_ite_int (ℱ t)
    have hadd_T := condExp_add hTA_int hTB_int (ℱ t)
    let sumT : Ω → ℝ := fun ω ↦ TA t ω + TB t ω
    have hsumT_meas : StronglyMeasurable sumT :=
      (((hT_meas_past t).2.add (hT_meas_past t).1).mono (hmPast_mΩ t) le_rfl).stronglyMeasurable
    have hsumT_bdd : ∀ ω, |sumT ω| ≤ 2 * M := fun ω ↦
      (abs_add_le _ _).trans (by linarith [hTA_bdd t ω, hTB_bdd t ω])
    have habs_ce := condExp_abs_le_of_bdd (m := ℱ t) (P := P) hsumT_meas hsumT_bdd
    have hpoint_sum : ∀ ω, |sumT ω| ≤ (1 + γ) * ‖XBA t ω‖ +
        γ * Cgrid * |βB t ω - βA t ω| := fun ω ↦ by
      have h1 : |QB t ω (s t ω, a t ω) - QA t ω (s t ω, a t ω)| ≤ ‖XBA t ω‖ := by
        simpa [XBA, Real.norm_eq_abs] using norm_le_pi_norm (XBA t ω) (s t ω, a t ω)
      have hBA_greedy1 : |QB t ω (S_next t ω, bStar t ω) - QA t ω (S_next t ω, aStar t ω)| ≤
          ‖XBA t ω‖ := by
        have ha_g : QA t ω (S_next t ω, bStar t ω) ≤ QA t ω (S_next t ω, aStar t ω) :=
          isGreedyAction_iff.mp (haStar_greedy t ω) (bStar t ω)
        have hb_g : QB t ω (S_next t ω, aStar t ω) ≤ QB t ω (S_next t ω, bStar t ω) :=
          isGreedyAction_iff.mp (hbStar_greedy t ω) (aStar t ω)
        have hb_norm : |XBA t ω (S_next t ω, bStar t ω)| ≤ ‖XBA t ω‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (XBA t ω) (S_next t ω, bStar t ω)
        have ha_norm : |XBA t ω (S_next t ω, aStar t ω)| ≤ ‖XBA t ω‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (XBA t ω) (S_next t ω, aStar t ω)
        rw [abs_le] at hb_norm ha_norm ⊢
        dsimp only [XBA] at hb_norm ha_norm
        exact ⟨by linarith [ha_norm.1, hb_g], by linarith [hb_norm.2, ha_g]⟩
      have hBA_greedy2 : |QA t ω (S_next t ω, bStar t ω) - QB t ω (S_next t ω, aStar t ω)| ≤
          ‖XBA t ω‖ := by
        have ha_g : QA t ω (S_next t ω, bStar t ω) ≤ QA t ω (S_next t ω, aStar t ω) :=
          isGreedyAction_iff.mp (haStar_greedy t ω) (bStar t ω)
        have hb_g : QB t ω (S_next t ω, aStar t ω) ≤ QB t ω (S_next t ω, bStar t ω) :=
          isGreedyAction_iff.mp (hbStar_greedy t ω) (aStar t ω)
        have hb_norm : |XBA t ω (S_next t ω, bStar t ω)| ≤ ‖XBA t ω‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (XBA t ω) (S_next t ω, bStar t ω)
        have ha_norm : |XBA t ω (S_next t ω, aStar t ω)| ≤ ‖XBA t ω‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (XBA t ω) (S_next t ω, aStar t ω)
        rw [abs_le] at hb_norm ha_norm ⊢
        dsimp only [XBA] at hb_norm ha_norm
        exact ⟨by linarith [hb_norm.2, hb_g], by linarith [ha_norm.1, ha_g]⟩
      have hQ_diff :
          |QA t ω (S_next t ω, aStar t ω) - QB t ω (S_next t ω, aStar t ω)| ≤ Cgrid := by
        have hA := hQA_Icc t ω (S_next t ω, aStar t ω)
        have hB := hQB_Icc t ω (S_next t ω, aStar t ω)
        rw [abs_le]; exact ⟨by dsimp only [Cgrid]; linarith [hA.1, hB.2],
          by dsimp only [Cgrid]; linarith [hA.2, hB.1]⟩
      have hsum_alg : sumT ω = (QB t ω (s t ω, a t ω) - QA t ω (s t ω, a t ω)) +
          γ * (βB t ω * (QB t ω (S_next t ω, bStar t ω) - QA t ω (S_next t ω, aStar t ω)) +
            (1 - βB t ω) * (QA t ω (S_next t ω, bStar t ω) - QB t ω (S_next t ω, aStar t ω)) +
            (βB t ω - βA t ω) * (QA t ω (S_next t ω, aStar t ω) -
              QB t ω (S_next t ω, aStar t ω))) := by
        dsimp only [sumT, TA, TB]; ring
      rw [hsum_alg]
      have h2 : |βB t ω * (QB t ω (S_next t ω, bStar t ω) - QA t ω (S_next t ω, aStar t ω)) +
          (1 - βB t ω) * (QA t ω (S_next t ω, bStar t ω) - QB t ω (S_next t ω, aStar t ω)) +
          (βB t ω - βA t ω) * (QA t ω (S_next t ω, aStar t ω) -
            QB t ω (S_next t ω, aStar t ω))| ≤
          ‖XBA t ω‖ + Cgrid * |βB t ω - βA t ω| := by
        have ha : |βB t ω * (QB t ω (S_next t ω, bStar t ω) - QA t ω (S_next t ω, aStar t ω))| ≤
            βB t ω * ‖XBA t ω‖ := by
          rw [abs_mul, abs_of_nonneg (hβB_bdd t ω).1]
          exact mul_le_mul_of_nonneg_left hBA_greedy1 (hβB_bdd t ω).1
        have hb : |(1 - βB t ω) * (QA t ω (S_next t ω, bStar t ω) -
            QB t ω (S_next t ω, aStar t ω))| ≤ (1 - βB t ω) * ‖XBA t ω‖ := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hβB_bdd t ω).2)]
          exact mul_le_mul_of_nonneg_left hBA_greedy2 (sub_nonneg.mpr (hβB_bdd t ω).2)
        have hc : |(βB t ω - βA t ω) * (QA t ω (S_next t ω, aStar t ω) -
            QB t ω (S_next t ω, aStar t ω))| ≤ Cgrid * |βB t ω - βA t ω| := by
          rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right hQ_diff (abs_nonneg _)
        have htri := (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)
        linarith
      calc |(QB t ω (s t ω, a t ω) - QA t ω (s t ω, a t ω)) + γ * _|
          ≤ |QB t ω (s t ω, a t ω) - QA t ω (s t ω, a t ω)| +
              γ * |βB t ω * (QB t ω (S_next t ω, bStar t ω) - QA t ω (S_next t ω, aStar t ω)) +
                (1 - βB t ω) *
                  (QA t ω (S_next t ω, bStar t ω) - QB t ω (S_next t ω, aStar t ω)) +
                (βB t ω - βA t ω) * (QA t ω (S_next t ω, aStar t ω) -
                  QB t ω (S_next t ω, aStar t ω))| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_of_nonneg hγ₀]
        _ ≤ ‖XBA t ω‖ + γ * (‖XBA t ω‖ + Cgrid * |βB t ω - βA t ω|) :=
            add_le_add h1 (mul_le_mul_of_nonneg_left h2 hγ₀)
        _ = (1 + γ) * ‖XBA t ω‖ + γ * Cgrid * |βB t ω - βA t ω| := by ring
    let rhs : Ω → ℝ := fun ω ↦ (1 + γ) * ‖XBA t ω‖ + γ * Cgrid * |βB t ω - βA t ω|
    have hXBA_meas : Measurable[ℱ t] fun ω ↦ ‖XBA t ω‖ := by
      have hcoord : ∀ p : S × A, Measurable[ℱ t] fun ω ↦ XBA t ω p :=
        fun p ↦ (hQB_meas t p).sub (hQA_meas t p)
      exact (Continuous.measurable continuous_norm).comp
        ((@measurable_pi_iff _ _ _ (ℱ t) _ _).mpr hcoord)
    have hrhs_int : Integrable rhs P := by
      have hXBA_norm_int : Integrable (fun ω ↦ ‖XBA t ω‖) P := by
        refine Integrable.of_bound (hXBA_meas.mono (ℱ.le t) le_rfl).aestronglyMeasurable
          (2 * max |θ 0| |θ (Fin.last m)|) (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (norm_nonneg _), pi_norm_le_iff_of_nonneg (by positivity)]
        intro p
        have hdiff : |XBA t ω p| ≤ 2 * max |θ 0| |θ (Fin.last m)| := by
          dsimp only [XBA]
          linarith [(abs_sub (QB t ω p) (QA t ω p)), hQB_abs t ω p, hQA_abs t ω p]
        simpa [Real.norm_eq_abs] using hdiff
      have hβ_int : Integrable (fun ω ↦ |βB t ω - βA t ω|) P :=
        Integrable.of_bound (hβdiff_meas t).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hβdiff_bdd t ω)
      exact (hXBA_norm_int.const_mul (1 + γ)).add (hβ_int.const_mul (γ * Cgrid))
    have habs_sum_int : Integrable (fun ω ↦ |sumT ω|) P :=
      (hTA_int.add hTB_int).abs
    have hce_mono := condExp_mono (m := ℱ t) habs_sum_int hrhs_int (Eventually.of_forall hpoint_sum)
    have hXBA_pull : P[fun ω ↦ (1 + γ) * ‖XBA t ω‖ | ℱ t] =ᵐ[P]
        fun ω ↦ (1 + γ) * ‖XBA t ω‖ := by
      refine EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le t)
        (measurable_const.mul hXBA_meas).stronglyMeasurable ?_)
      refine Integrable.of_bound
        ((measurable_const.mul (hXBA_meas.mono (ℱ.le t) le_rfl)).aestronglyMeasurable)
        ((1 + γ) * (2 * max |θ 0| |θ (Fin.last m)|)) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro p
      have hdiff : |XBA t ω p| ≤ 2 * max |θ 0| |θ (Fin.last m)| := by
        dsimp only [XBA]; linarith [abs_sub (QB t ω p) (QA t ω p), hQB_abs t ω p, hQA_abs t ω p]
      simpa [Real.norm_eq_abs] using hdiff
    have hrhs_ce : P[rhs | ℱ t] =ᵐ[P] fun ω ↦
        (1 + γ) * ‖XBA t ω‖ + γ * Cgrid * P[fun ω' ↦ |βB t ω' - βA t ω'| | ℱ t] ω := by
      have h1_int : Integrable (fun ω ↦ (1 + γ) * ‖XBA t ω‖) P := by
        refine Integrable.of_bound
          ((measurable_const.mul (hXBA_meas.mono (ℱ.le t) le_rfl)).aestronglyMeasurable)
          ((1 + γ) * (2 * max |θ 0| |θ (Fin.last m)|)) (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro p
        have hdiff : |XBA t ω p| ≤ 2 * max |θ 0| |θ (Fin.last m)| := by
          dsimp only [XBA]
          linarith [abs_sub (QB t ω p) (QA t ω p), hQB_abs t ω p, hQA_abs t ω p]
        simpa [Real.norm_eq_abs] using hdiff
      have h2_int : Integrable (fun ω ↦ (γ * Cgrid) • |βB t ω - βA t ω|) P :=
        (Integrable.of_bound (hβdiff_meas t).aestronglyMeasurable 1
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact hβdiff_bdd t ω)).smul (γ * Cgrid)
      have hadd := condExp_add h1_int h2_int (ℱ t)
      have hsm := condExp_smul (m₀ := mΩ) (μ := P) (γ * Cgrid) (fun ω ↦ |βB t ω - βA t ω|) (ℱ t)
      filter_upwards [hadd, hXBA_pull, hsm] with ω h_add h_p h_s
      change P[(fun ω' ↦ (1 + γ) * ‖XBA t ω'‖) +
          (fun ω' ↦ (γ * Cgrid) • |βB t ω' - βA t ω'|) | ℱ t] ω = _
      rw [h_add]
      change P[fun ω' ↦ (1 + γ) * ‖XBA t ω'‖ | ℱ t] ω +
          P[(γ * Cgrid) • fun ω' ↦ |βB t ω' - βA t ω'| | ℱ t] ω = _
      rw [h_p, h_s]
      simp [smul_eq_mul]
    filter_upwards [hpull, hadd_raw, hhalfA, hhalfB, hadd_T, habs_ce, hce_mono, hrhs_ce] with
      ω h_p h_ar h_hA h_hB h_aT h_abs h_m h_rc
    have hF_eq : P[fun ω' ↦ Ftilde t ω' sa | ℱ t] ω =
        ind ω * ((1 / 2 : ℝ) * P[sumT | ℱ t] ω) := by
      rw [hF_split]
      change P[ind * rawF t | ℱ t] ω = _
      rw [h_p]
      dsimp only [Pi.mul_apply]
      congr 1
      rw [hsplit_raw]
      change P[(fun ω' ↦ if updA t ω' = true then TA t ω' else 0) +
          (fun ω' ↦ if updA t ω' = false then TB t ω' else 0) | ℱ t] ω = _
      rw [h_ar]
      change P[fun ω' ↦ if updA t ω' = true then TA t ω' else 0 | ℱ t] ω +
          P[fun ω' ↦ if updA t ω' = false then TB t ω' else 0 | ℱ t] ω = _
      rw [h_hA, h_hB]
      change _ = (1 / 2 : ℝ) * P[(fun ω' ↦ TA t ω') + (fun ω' ↦ TB t ω') | ℱ t] ω
      rw [h_aT]
      simp only [Pi.add_apply]; ring
    rw [hF_eq, abs_mul, abs_mul]
    have hind_abs : |ind ω| ≤ 1 := by dsimp only [ind]; split_ifs <;> norm_num
    have hsum_le : |P[sumT | ℱ t] ω| ≤
        (1 + γ) * ‖XBA t ω‖ + γ * Cgrid * P[fun ω' ↦ |βB t ω' - βA t ω'| | ℱ t] ω :=
      h_abs.trans (h_m.trans_eq h_rc)
    calc |ind ω| * (|(1 / 2 : ℝ)| * |P[sumT | ℱ t] ω|)
        ≤ 1 * ((1 / 2 : ℝ) * ((1 + γ) * ‖XBA t ω‖ +
            γ * Cgrid * P[fun ω' ↦ |βB t ω' - βA t ω'| | ℱ t] ω)) := by
          refine mul_le_mul hind_abs ?_ (by positivity) zero_le_one
          rw [abs_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ = κ_c * ‖XBA t ω‖ + c t ω := by
          dsimp only [κ_c, c]; ring
  have hvar : ∀ t sa, Var[fun ω' ↦ Ftilde t ω' sa; P | ℱ t] ≤ᵐ[P]
      fun ω ↦ M ^ 2 * (1 + κ_c * ‖XBA t ω‖) ^ 2 := fun t sa ↦ by
    have hsq : (fun ω' ↦ Ftilde t ω' sa) ^ 2 ≤ᵐ[P] fun _ ↦ M ^ 2 :=
      Eventually.of_forall fun ω' ↦ by
        have ha := hF_bdd t ω' sa
        change (Ftilde t ω' sa) ^ 2 ≤ M ^ 2
        nlinarith [sq_abs (Ftilde t ω' sa), abs_nonneg (Ftilde t ω' sa), hM0]
    have hcv := condVar_ae_le_condExp_sq (ℱ.le t) (hF_L2 t sa)
    have hcm := condExp_mono (m := ℱ t) (hF_L2 t sa).integrable_sq (integrable_const (M ^ 2)) hsq
    have hcc : P[fun _ ↦ M ^ 2 | ℱ t] =ᵐ[P] fun _ ↦ M ^ 2 :=
      EventuallyEq.of_eq (condExp_const (ℱ.le t) (M ^ 2))
    filter_upwards [hcv, hcm, hcc] with ω h1 h2 h3
    have hge1 : 1 ≤ 1 + κ_c * ‖XBA t ω‖ := by
      linarith [mul_nonneg hκ0 (norm_nonneg (XBA t ω))]
    have hsq1 : 1 ≤ (1 + κ_c * ‖XBA t ω‖) ^ 2 := by nlinarith
    calc Var[fun ω' ↦ Ftilde t ω' sa; P | ℱ t] ω
        ≤ P[(fun ω' ↦ Ftilde t ω' sa) ^ 2 | ℱ t] ω := h1
      _ ≤ P[fun _ ↦ M ^ 2 | ℱ t] ω := h2
      _ = M ^ 2 := h3
      _ ≤ M ^ 2 * (1 + κ_c * ‖XBA t ω‖) ^ 2 := by nlinarith [sq_nonneg M, hsq1]
  exact stochastic_approximation_contraction hX0 hrec_X hα_adp hαV_bdd hα_ns hα_sq hF_meas hF_L2
    hκ0 hκ1 (sq_nonneg M) hc_zero hmean hvar

end TwinExpectationDiff

end Papers.arxiv_2506_19478

end
