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

public import Papers.arxiv_2506_19478.CategoricalControlMeans
public import Papers.arxiv_2506_19478.CategoricalDoubleEval

import Mathlib.Analysis.PSeries
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# ADDQ Convergence in Categorical Distributional Double Q-Learning (Theorems 3.1 & F.2)

This module formalizes Theorems 3.1 and F.2 of `arXiv:2506.19478v1` under standard Lean axioms,
together with measurability/range lemmas for the variance-based adaptive weighting rule
(`adaptiveBeta ∘ relReturnVariance`) and a non-degenerate `Measure.infinitePi` stochastic MDP
rollout witness jointly satisfying all hypotheses of Theorem 3.1.

## Main declarations

* `Papers.arxiv_2506_19478.thm_f2_double_categorical_control`: Appendix F Theorem F.2, proving
  both almost-sure mean convergence `Q^A_t, Q^B_t → Q^*` and (under `IsUniqueOptimalPolicy`)
  almost-sure `supCramerDist` convergence of `(η^A_t, η^B_t)` to the unique fixed point `η^*_C` of
  `Π_C T^{π^*}` whose greedy policy is `π^*`.
* `Papers.arxiv_2506_19478.thm_3_1_addq_categorical_control`: Section 3.2 Theorem 3.1 for ADDQ
  (`Algorithm 2`) in the categorical parametrization.
* `Papers.arxiv_2506_19478.addq_adaptive_rule_admissible`: verifies adaptedness, `[0, 1]` bounds,
  and vanishing discrepancy for the symmetric variance-based adaptive rule of Section 3.3.
* `Papers.arxiv_2506_19478.thm_3_1_addq_categorical_control_witness`: non-degenerate joint
  `Measure.infinitePi` stochastic MDP rollout satisfying all hypotheses of Theorem 3.1 with
  the adaptive variance rule.

## Source correspondence

* Section 3.2 Theorem 3.1 (`\label{thm:double categorical control1}`,
  `main.tex`, lines 457–467).
* Section 3.3 Adaptive weighting rule (`\label{adap_rule}`, `main.tex`, lines 483–508).
* Appendix F Theorem F.2 (`\label{thm:double categorical control}`, `main.tex`, lines 1628–1642,
  1727–1911).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Coupled Policy-Evaluation Iterates and Theorem F.2 (Step 2 + Full Proof) -/

section CategoricalControlTheorems

private def coupledAddqSeq {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (projF : Measure ℝ → Measure ℝ) (γ : ℝ)
    (s : ℕ → Ω → S) (a : ℕ → Ω → A) (α : ℕ → Ω → (S × A) → ℝ)
    (R : ℕ → Ω → ℝ) (S_next : ℕ → Ω → S) (πStar : S → A)
    (updA : ℕ → Ω → Bool) (βA βB : ℕ → Ω → ℝ)
    (η0A η0B : Ω → S × A → Measure ℝ) (k : ℕ) :
    ℕ → Ω → (S × A → Measure ℝ) × (S × A → Measure ℝ)
  | 0, ω => (η0A ω, η0B ω)
  | n + 1, ω =>
      let prev := coupledAddqSeq projF γ s a α R S_next πStar updA βA βB η0A η0B k n ω
      addqStep projF (updA (n + k) ω) (α (n + k) ω (s (n + k) ω, a (n + k) ω))
        (βA (n + k) ω) (βB (n + k) ω) γ (R (n + k) ω) prev.1 prev.2
        (s (n + k) ω, a (n + k) ω) (S_next (n + k) ω)
        (πStar (S_next (n + k) ω)) (πStar (S_next (n + k) ω))

private lemma coupledAddqSeq_eq_addq {S A Ω : Type*} [DecidableEq S] [DecidableEq A]
    (projF : Measure ℝ → Measure ℝ) (γ : ℝ)
    {s : ℕ → Ω → S} {a : ℕ → Ω → A} {α : ℕ → Ω → (S × A) → ℝ}
    {R : ℕ → Ω → ℝ} {S_next : ℕ → Ω → S} {aStar bStar : ℕ → Ω → A}
    {updA : ℕ → Ω → Bool} {βA βB : ℕ → Ω → ℝ} {ηA ηB : ℕ → Ω → S × A → Measure ℝ}
    (hrec : ∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
      addqStep projF (updA t ω) (α t ω (s t ω, a t ω))
        (βA t ω) (βB t ω) γ (R t ω) (ηA t ω) (ηB t ω) (s t ω, a t ω)
        (S_next t ω) (aStar t ω) (bStar t ω))
    {πStar : S → A} {k : ℕ} {ω : Ω}
    (hmatch : ∀ t ≥ k, aStar t ω = πStar (S_next t ω) ∧ bStar t ω = πStar (S_next t ω)) :
    ∀ n : ℕ, (ηA (n + k) ω, ηB (n + k) ω) =
      coupledAddqSeq projF γ s a α R S_next πStar updA βA βB (ηA k) (ηB k) k n ω
  | 0 => by simp [coupledAddqSeq]
  | n + 1 => by
      have ih := coupledAddqSeq_eq_addq projF γ hrec hmatch n
      have hmn := hmatch (n + k) (Nat.le_add_left k n)
      rw [Nat.add_right_comm n 1 k, hrec (n + k) ω]
      dsimp only [coupledAddqSeq]
      rw [← ih, hmn.1, hmn.2]

/-- Theorem F.2 (`\label{thm:double categorical control}`, `main.tex:1628-1638, 1727-1911`):
under Robbins–Monro step sizes, bounded rewards in `[Rmin, Rmax]` with
`[Rmin / (1 - γ), Rmax / (1 - γ)] ⊆ [θ 0, θ (Fin.last m)]`, independent fair-coin updates
`updA_t`, and `ℱ (t + 1)`-measurable mixing weights `βA_t, βB_t ∈ [0, 1]` satisfying
`|βA_t - βB_t| → 0` a.s., the induced action-value expectations `(Q^A_t, Q^B_t)` converge a.s.
to `Q^*`. Moreover, if `πStar` is the unique optimal policy, then `(η^A_t, η^B_t)` converge a.s.
in `supCramerDist` to the unique fixed point `η^*_C ∈ F_{C,m+1}` of `Π_C T^{π^*}`, whose greedy
policy is `πStar`. -/
theorem thm_f2_double_categorical_control {S A : Type*} [Fintype S] [MeasurableSpace S]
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
    (∀ᵐ ω ∂P, Tendsto (fun t sa ↦ ∫ z, z ∂ηA t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁)) ∧
        Tendsto (fun t sa ↦ ∫ z, z ∂ηB t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁))) ∧
      (∀ {πStar : S → A}, IsUniqueOptimalPolicy κ hγ₀ hγ₁ πStar →
        ∃ ηC : S × A → Measure ℝ,
          (∀ sa, ηC sa ∈ categoricalFamily θ) ∧
          projDistBellmanOp θ hθ κ (fun s ↦ PMF.pure (πStar s)) γ ηC = ηC ∧
          IsQGreedyPolicy (fun sa ↦ ∫ z, z ∂ηC sa) πStar ∧
          (∀ s a', IsGreedyAction (fun sa ↦ ∫ z, z ∂ηC sa) s a' ↔ a' = πStar s) ∧
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ supCramerDist (ηA t ω) ηC) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ supCramerDist (ηB t ω) ηC) atTop (𝓝 0))) := by
  classical
  have hmean := addq_qValues_tendsto_qStar θ hθ κ hγ₀ hγ₁ hRmin hRmax ℱ hη0A_prob hη0B_prob
    hη0A_supp hη0B_supp hη0A_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hα_ns hα_sq
    hR_meas hR_bdd hSn_meas haStar_meas hbStar_meas hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd
    hβ_diff hupd_indep hupd_half hlaw haStar_greedy hbStar_greedy hrec
  refine ⟨hmean, ?_⟩
  intro πStar hπ
  have hinv := addq_policy_eval_invariants θ hθ hγ₀ ℱ hη0A_prob hη0B_prob hη0A_supp hη0B_supp
    hη0A_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hR_meas hSn_meas haStar_meas hbStar_meas
    hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd hrec
  let π : S → PMF A := fun s' ↦ PMF.pure (πStar s')
  obtain ⟨ηC, hηC_mem, hηC_fix, _⟩ := projDistBellmanOp_unique_fixedPoint θ hθ κ π hγ₀ hγ₁
  have hcoupled_conv : ∀ k : ℕ, ∀ᵐ ω ∂P,
      let seq := coupledAddqSeq (categoricalCramerProj θ hθ) γ s a α R S_next πStar updA
        βA βB (ηA k) (ηB k) k
      Tendsto (fun n ↦ supCramerDist (seq n ω).1 ηC) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ supCramerDist (seq n ω).2 ηC) atTop (𝓝 0) := fun k ↦ by
    let ℱ' := natShiftFiltration ℱ k
    let ηtA : ℕ → Ω → S × A → Measure ℝ := fun n ω ↦
      (coupledAddqSeq (categoricalCramerProj θ hθ) γ s a α R S_next πStar updA βA βB
        (ηA k) (ηB k) k n ω).1
    let ηtB : ℕ → Ω → S × A → Measure ℝ := fun n ω ↦
      (coupledAddqSeq (categoricalCramerProj θ hθ) γ s a α R S_next πStar updA βA βB
        (ηA k) (ηB k) k n ω).2
    refine lemma_f4_double_categorical_policy_eval θ hθ κ π hγ₀ hγ₁ hRmin hRmax ℱ' hηC_fix
      (hinv k).1 (hinv k).2.1 (hinv k).2.2.1 (hinv k).2.2.2.1
      (fun sa ↦ by
        rw [natShiftFiltration_apply, zero_add]
        exact (hinv k).2.2.2.2.1 sa)
      (fun sa ↦ by
        rw [natShiftFiltration_apply, zero_add]
        exact (hinv k).2.2.2.2.2 sa)
      (fun n ↦ by
        rw [natShiftFiltration_apply]
        exact hs_meas (n + k))
      (fun n ↦ by
        rw [natShiftFiltration_apply]
        exact ha_meas (n + k))
      (fun n sa ↦ by
        rw [natShiftFiltration_apply]
        exact hα_meas (n + k) sa)
      (fun n ω sa ↦ hα_bdd (n + k) ω sa)
      (fun sa ↦ (hα_ns sa).mono fun ω hns ↦ (summable_nat_add_iff k).not.mpr hns)
      (fun sa ↦ (hα_sq sa).mono fun ω hsq ↦ (summable_nat_add_iff k).mpr hsq)
      (fun n ↦ by
        rw [natShiftFiltration_apply, Nat.add_right_comm n 1 k]
        exact hR_meas (n + k))
      (fun n ω ↦ hR_bdd (n + k) ω)
      (fun n ↦ by
        rw [natShiftFiltration_apply, Nat.add_right_comm n 1 k]
        exact hSn_meas (n + k))
      (fun n ↦ by
        rw [natShiftFiltration_apply, Nat.add_right_comm n 1 k]
        exact (measurable_of_finite πStar).comp (hSn_meas (n + k)))
      (fun n ↦ by
        rw [natShiftFiltration_apply, Nat.add_right_comm n 1 k]
        exact hupd_meas (n + k))
      (fun n ↦ by
        rw [natShiftFiltration_apply, Nat.add_right_comm n 1 k]
        exact hβA_meas (n + k))
      (fun n ↦ by
        rw [natShiftFiltration_apply, Nat.add_right_comm n 1 k]
        exact hβB_meas (n + k))
      (fun n ω ↦ hβA_bdd (n + k) ω) (fun n ω ↦ hβB_bdd (n + k) ω)
      (fun n ↦ ?_) (fun n ↦ hupd_half (n + k)) (fun n B s' a' hB ↦ ?_)
      (fun _ _ ↦ rfl)
    · let φ : ℝ × S × A × A × ℝ × ℝ → ℝ × S × A := fun p ↦ (p.1, p.2.1, πStar p.2.1)
      have hφ_m : Measurable φ :=
        measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_of_finite πStar).comp (measurable_fst.comp measurable_snd)))
      have hcom : MeasurableSpace.comap
          (fun ω ↦ (R (n + k) ω, S_next (n + k) ω, πStar (S_next (n + k) ω))) inferInstance ≤
          MeasurableSpace.comap (fun ω ↦ (R (n + k) ω, S_next (n + k) ω,
            aStar (n + k) ω, bStar (n + k) ω, βA (n + k) ω, βB (n + k) ω)) inferInstance := by
        rw [show (fun ω ↦ (R (n + k) ω, S_next (n + k) ω, πStar (S_next (n + k) ω))) =
            φ ∘ (fun ω ↦ (R (n + k) ω, S_next (n + k) ω, aStar (n + k) ω,
              bStar (n + k) ω, βA (n + k) ω, βB (n + k) ω)) from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hφ_m.comap_le
      refine indep_of_indep_of_le_left (hupd_indep (n + k)) (sup_le ?_ (hcom.trans le_sup_right))
      dsimp only [ℱ']
      rw [natShiftFiltration_apply]
      exact le_sup_left
    · rw [natShiftFiltration_apply]
      by_cases ha' : a' = πStar s'
      · subst ha'
        have hset : {ω | R (n + k) ω ∈ B ∧ S_next (n + k) ω = s' ∧
            πStar (S_next (n + k) ω) = πStar s'} =
            {ω | R (n + k) ω ∈ B ∧ S_next (n + k) ω = s'} := by
          ext ω; simp only [Set.mem_ofPred_eq]; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨h1, h2, congrArg πStar h2⟩⟩
        rw [hset]
        refine (hlaw (n + k) B s' hB).trans (Eventually.of_forall fun ω ↦ ?_)
        simp [π, PMF.pure_apply]
      · have hset : {ω | R (n + k) ω ∈ B ∧ S_next (n + k) ω = s' ∧
            πStar (S_next (n + k) ω) = a'} = ∅ := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hs', hpa⟩; exact ha' (hpa.symm.trans (congrArg πStar hs'))
        rw [hset, Set.indicator_empty, condExp_const (ℱ.le (n + k)) (0 : ℝ)]
        exact Eventually.of_forall fun ω ↦ by simp [π, PMF.pure_apply, ha']
  have hcoupled_all := ae_all_iff.mpr hcoupled_conv
  obtain ⟨hgap_pos, hunique⟩ := minActionGap_pos_and_unique_greedy hπ
  have hdist_lim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ supCramerDist (ηA t ω) ηC) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ supCramerDist (ηB t ω) ηC) atTop (𝓝 0) := by
    filter_upwards [hmean, hcoupled_all] with ω ⟨hQA_lim, hQB_lim⟩ hcp
    let ε := minActionGap (qStar κ hγ₀ hγ₁) πStar / 2
    have hε : 0 < ε := half_pos hgap_pos
    have hballA : ∀ᶠ t in atTop, ‖(fun sa ↦ ∫ z, z ∂ηA t ω sa) - qStar κ hγ₀ hγ₁‖ < ε :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hQA_lim).eventually (gt_mem_nhds hε)
    have hballB : ∀ᶠ t in atTop, ‖(fun sa ↦ ∫ z, z ∂ηB t ω sa) - qStar κ hγ₀ hγ₁‖ < ε :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hQB_lim).eventually (gt_mem_nhds hε)
    obtain ⟨k, hk⟩ := (hballA.and hballB).exists_forall_of_atTop
    have hmatch : ∀ t ≥ k,
        aStar t ω = πStar (S_next t ω) ∧ bStar t ω = πStar (S_next t ω) := fun t ht ↦
      ⟨hunique _ (hk t ht).1 (S_next t ω) (aStar t ω) (haStar_greedy t ω),
       hunique _ (hk t ht).2 (S_next t ω) (bStar t ω) (hbStar_greedy t ω)⟩
    have heq := coupledAddqSeq_eq_addq (categoricalCramerProj θ hθ) γ hrec hmatch
    obtain ⟨hA_sh, hB_sh⟩ := hcp k
    have hA_sh' : Tendsto (fun n ↦ supCramerDist (ηA (n + k) ω) ηC) atTop (𝓝 0) :=
      hA_sh.congr fun n ↦ by rw [← heq n]
    have hB_sh' : Tendsto (fun n ↦ supCramerDist (ηB (n + k) ω) ηC) atTop (𝓝 0) :=
      hB_sh.congr fun n ↦ by rw [← heq n]
    exact ⟨(tendsto_add_atTop_iff_nat k).mp hA_sh', (tendsto_add_atTop_iff_nat k).mp hB_sh'⟩
  obtain ⟨ω₀, ⟨hQA_ω₀, _⟩, ⟨hdist_ω₀, _⟩⟩ := (hmean.and hdist_lim).exists
  have hηC_prob : ∀ sa, IsProbabilityMeasure (ηC sa) := fun sa ↦ by
    have hfix := congrFun hηC_fix sa
    rw [projDistBellmanOp_def] at hfix
    rw [← hfix]; infer_instance
  have hηC_supp : ∀ sa, ηC sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun sa ↦ by
    have hfix := congrFun hηC_fix sa
    rw [projDistBellmanOp_def, categoricalCramerProj_def] at hfix
    rw [← hfix]
    exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
  have hθ_le : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le _)
  have hmean_ηC : (fun sa ↦ ∫ z, z ∂ηC sa) = qStar κ hγ₀ hγ₁ := by
    ext sa
    have h_to_ηC : Tendsto (fun t ↦ ∫ z, z ∂ηA t ω₀ sa) atTop (𝓝 (∫ z, z ∂ηC sa)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ t, ‖∫ z, z ∂ηA t ω₀ sa - ∫ z, z ∂ηC sa‖ ≤
          Real.sqrt (θ (Fin.last m) - θ 0) * supCramerDist (ηA t ω₀) ηC := fun t ↦ by
        have _ := (hinv t).1 ω₀ sa
        have _ := hηC_prob sa
        rw [Real.norm_eq_abs]
        exact (abs_integral_id_sub_integral_id_le_cramerDist hθ_le
          ((hinv t).2.2.1 ω₀ sa) (hηC_supp sa)).trans
          (mul_le_mul_of_nonneg_left (cramerDist_le_supCramerDist _ _ sa) (Real.sqrt_nonneg _))
      have h0 : Tendsto (fun t ↦ Real.sqrt (θ (Fin.last m) - θ 0) *
          supCramerDist (ηA t ω₀) ηC) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hdist_ω₀
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ norm_nonneg _) hle
    exact tendsto_nhds_unique h_to_ηC ((tendsto_pi_nhds.mp hQA_ω₀) sa)
  have hgreedy : IsQGreedyPolicy (fun sa ↦ ∫ z, z ∂ηC sa) πStar := by
    rw [hmean_ηC]; exact hπ.isQGreedyPolicy
  have hiff : ∀ s a', IsGreedyAction (fun sa ↦ ∫ z, z ∂ηC sa) s a' ↔ a' = πStar s := fun s a' ↦ by
    rw [hmean_ηC]
    refine ⟨fun hg ↦ ?_, fun ha' ↦ ha' ▸ (isQGreedyPolicy_def _ _).mp hπ.isQGreedyPolicy s⟩
    exact hunique (qStar κ hγ₀ hγ₁) (by simpa using half_pos hgap_pos) s a' hg
  exact ⟨ηC, hηC_mem, hηC_fix, hgreedy, hiff, hdist_lim⟩

/-- Theorem 3.1 (`\label{thm:double categorical control1}`, `main.tex:457-467`): main-text
convergence theorem for categorical ADDQ (`Algorithm 2`), showing almost-sure `Q`-value convergence
to `Q^*` and, when a unique optimal policy `πStar` exists, almost-sure `supCramerDist` convergence
of `(η^A_t, η^B_t)` to the unique fixed point `η^*_C ∈ F_{C,m+1}` of `Π_C T^{π^*}` with greedy
policy `πStar`. -/
theorem thm_3_1_addq_categorical_control {S A : Type*} [Fintype S] [MeasurableSpace S]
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
    (∀ᵐ ω ∂P, Tendsto (fun t sa ↦ ∫ z, z ∂ηA t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁)) ∧
        Tendsto (fun t sa ↦ ∫ z, z ∂ηB t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁))) ∧
      (∀ {πStar : S → A}, IsUniqueOptimalPolicy κ hγ₀ hγ₁ πStar →
        ∃ ηC : S × A → Measure ℝ,
          (∀ sa, ηC sa ∈ categoricalFamily θ) ∧
          projDistBellmanOp θ hθ κ (fun s ↦ PMF.pure (πStar s)) γ ηC = ηC ∧
          IsQGreedyPolicy (fun sa ↦ ∫ z, z ∂ηC sa) πStar ∧
          (∀ᵐ ω ∂P, Tendsto (fun t ↦ supCramerDist (ηA t ω) ηC) atTop (𝓝 0) ∧
            Tendsto (fun t ↦ supCramerDist (ηB t ω) ηC) atTop (𝓝 0))) := by
  have h := thm_f2_double_categorical_control θ hθ κ hγ₀ hγ₁ hRmin hRmax ℱ hη0A_prob hη0B_prob
    hη0A_supp hη0B_supp hη0A_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hα_ns hα_sq
    hR_meas hR_bdd hSn_meas haStar_meas hbStar_meas hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd
    hβ_diff hupd_indep hupd_half hlaw haStar_greedy hbStar_greedy hrec
  refine ⟨h.1, fun hπ ↦ ?_⟩
  obtain ⟨ηC, h1, h2, h3, _, h5⟩ := h.2 hπ
  exact ⟨ηC, h1, h2, h3, h5⟩

end CategoricalControlTheorems

/-! ### 2. Measurability of Adaptive Return-Variance Weights (`main.tex:483-508`) -/

section AdaptiveVarianceMeasurability

/-- Measurability of `ω ↦ returnVariance (μ ω)` for `m`-measurable probability kernels supported
on `[a, b]`. -/
theorem measurable_returnVariance_of_support_Icc {Ω : Type*} {m : MeasurableSpace Ω}
    {a b : ℝ} (hab : a ≤ b) {μ : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (μ ω)]
    (hμ_supp : ∀ ω, μ ω (Set.Icc a b)ᶜ = 0) (hμ : Measurable[m] μ) :
    Measurable[m] fun ω ↦ returnVariance (μ ω) := by
  let clamp : ℝ → ℝ := fun z ↦ min b (max a z)
  have hclamp_meas : Measurable clamp := by fun_prop
  have hclamp_bd : ∀ z, |clamp z| ≤ max |a| |b| := fun z ↦ by
    have hlo : a ≤ clamp z := le_min hab (le_max_left a z)
    have hhi : clamp z ≤ b := min_le_left b _
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
      by linarith [le_abs_self b, le_max_right |a| |b|]⟩
  have heq : (fun ω ↦ returnVariance (μ ω)) = fun ω ↦
      (∫⁻ z, ENNReal.ofReal ((clamp z) ^ 2) ∂(μ ω)).toReal - (∫ z, z ∂(μ ω)) ^ 2 := by
    ext ω
    set c : ℝ := ∫ w, w ∂(μ ω)
    have h_ae : ∀ᵐ z ∂(μ ω), z = clamp z := (ae_iff.mpr (hμ_supp ω)).mono fun z hz ↦ by
      dsimp only [clamp]; rw [max_eq_right hz.1, min_eq_right hz.2]
    have hc1 : Integrable clamp (μ ω) :=
      Integrable.of_bound hclamp_meas.aestronglyMeasurable (max |a| |b|)
        (Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hclamp_bd z)
    have hc2 : Integrable (fun z ↦ (clamp z) ^ 2) (μ ω) :=
      Integrable.of_bound (hclamp_meas.pow_const 2).aestronglyMeasurable ((max |a| |b|) ^ 2)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hclamp_bd z) 2)
    have h_mean : c = ∫ z, clamp z ∂(μ ω) := integral_congr_ae h_ae
    have h_var_ae : ∀ᵐ z ∂(μ ω), (z - c) ^ 2 = (clamp z) ^ 2 - (2 * c * clamp z - c ^ 2) :=
      h_ae.mono fun z hz ↦ by
        conv_lhs => rw [hz]
        ring
    have h_sub_int : Integrable (fun z ↦ 2 * c * clamp z - c ^ 2) (μ ω) :=
      (hc1.const_mul _).sub (integrable_const _)
    rw [returnVariance_def, integral_congr_ae h_var_ae, integral_sub hc2 h_sub_int,
      integral_sub (hc1.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul, probReal_univ, one_mul, ← h_mean,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z ↦ sq_nonneg (clamp z))
        (hclamp_meas.pow_const 2).aestronglyMeasurable]
    ring
  rw [heq]
  exact (ENNReal.measurable_toReal.comp ((Measure.measurable_lintegral
    (ENNReal.measurable_ofReal.comp (hclamp_meas.pow_const 2))).comp hμ)).sub
    ((measurable_integral_id_of_support_Icc hab hμ_supp hμ).pow_const 2)

/-- Measurability of the adaptive variance weight
`adaptiveBeta (relReturnVariance returnVariance (ηA ω) (ηB ω) (s' ω) (a' ω))` with respect to
any sub-σ-algebra making `(ηA, ηB, s', a')` measurable. -/
theorem measurable_adaptiveBeta_relReturnVariance {S A Ω : Type*} [Countable S] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {m : MeasurableSpace Ω} {a b : ℝ} (hab : a ≤ b)
    {ηA ηB : Ω → S × A → Measure ℝ}
    [∀ ω sa, IsProbabilityMeasure (ηA ω sa)] [∀ ω sa, IsProbabilityMeasure (ηB ω sa)]
    (hηA_s : ∀ ω sa, ηA ω sa (Set.Icc a b)ᶜ = 0)
    (hηB_s : ∀ ω sa, ηB ω sa (Set.Icc a b)ᶜ = 0)
    (hηA_m : ∀ sa, Measurable[m] fun ω ↦ ηA ω sa)
    (hηB_m : ∀ sa, Measurable[m] fun ω ↦ ηB ω sa)
    {s' : Ω → S} {a' : Ω → A} (hs' : Measurable[m] s') (ha' : Measurable[m] a') :
    Measurable[m] fun ω ↦
      adaptiveBeta (relReturnVariance returnVariance (ηA ω) (ηB ω) (s' ω) (a' ω)) := by
  have hVA : ∀ sa, Measurable[m] fun ω ↦ returnVariance (ηA ω sa) := fun sa ↦
    measurable_returnVariance_of_support_Icc hab (fun ω ↦ hηA_s ω sa) (hηA_m sa)
  have hVB : ∀ sa, Measurable[m] fun ω ↦ returnVariance (ηB ω sa) := fun sa ↦
    measurable_returnVariance_of_support_Icc hab (fun ω ↦ hηB_s ω sa) (hηB_m sa)
  have hsym : ∀ s0 a0, Measurable[m] fun ω ↦
      symReturnVariance returnVariance (ηA ω) (ηB ω) s0 a0 := fun s0 a0 ↦ by
    simp only [symReturnVariance_def]
    exact measurable_const.mul ((hVA (s0, a0)).add (hVB (s0, a0)))
  have havg : ∀ s0, Measurable[m] fun ω ↦
      stateAvgVariance returnVariance (ηA ω) (ηB ω) s0 := fun s0 ↦ by
    simp only [stateAvgVariance_def]
    exact measurable_const.mul (Finset.measurable_sum Finset.univ fun a0 _ ↦ hsym s0 a0)
  have hrel : ∀ p : S × A, Measurable[m] fun ω ↦
      relReturnVariance returnVariance (ηA ω) (ηB ω) p.1 p.2 := fun ⟨s0, a0⟩ ↦ by
    simp only [relReturnVariance_def]
    exact Measurable.ite ((havg s0) (measurableSet_singleton 0)) measurable_const
      ((hsym s0 a0).div (havg s0))
  have had : ∀ p : S × A, Measurable[m] fun ω ↦
      adaptiveBeta (relReturnVariance returnVariance (ηA ω) (ηB ω) p.1 p.2) := fun p ↦ by
    have hbm : Measurable adaptiveBeta := by
      change Measurable fun r : ℝ ↦ adaptiveBeta r
      simp_rw [adaptiveBeta_def]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const)
    exact hbm.comp (hrel p)
  exact @measurable_eval_discrete Ω (S × A) ℝ _ _ _ m _
    (fun ω p ↦ adaptiveBeta (relReturnVariance returnVariance (ηA ω) (ηB ω) p.1 p.2))
    (fun ω ↦ (s' ω, a' ω)) had (hs'.prodMk ha')

/-- Admissibility of the symmetric adaptive variance weighting rule of Section 3.3
(`\label{adap_rule}`, `main.tex:483-508`) for Theorem 3.1. -/
theorem addq_adaptive_rule_admissible {S A Ω : Type*} [Countable S] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) {a b : ℝ}
    (hab : a ≤ b) {S_next : ℕ → Ω → S} {aStar : ℕ → Ω → A} {ηA ηB : ℕ → Ω → S × A → Measure ℝ}
    (hprobA : ∀ t ω sa, IsProbabilityMeasure (ηA t ω sa))
    (hprobB : ∀ t ω sa, IsProbabilityMeasure (ηB t ω sa))
    (hsuppA : ∀ t ω sa, ηA t ω sa (Set.Icc a b)ᶜ = 0)
    (hsuppB : ∀ t ω sa, ηB t ω sa (Set.Icc a b)ᶜ = 0)
    (hmeasA : ∀ t sa, Measurable[ℱ t] fun ω ↦ ηA t ω sa)
    (hmeasB : ∀ t sa, Measurable[ℱ t] fun ω ↦ ηB t ω sa)
    (hSn : ∀ t, Measurable[ℱ (t + 1)] (S_next t))
    (haS : ∀ t, Measurable[ℱ (t + 1)] (aStar t)) :
    let β : ℕ → Ω → ℝ := fun t ω ↦
      adaptiveBeta (relReturnVariance returnVariance (ηA t ω) (ηB t ω) (S_next t ω) (aStar t ω))
    (∀ t, Measurable[ℱ (t + 1)] (β t)) ∧
      (∀ t ω, β t ω ∈ Set.Icc (0 : ℝ) 1) := by
  refine ⟨fun t ↦ ?_, fun t ω ↦ adaptiveBeta_mem_Icc _⟩
  have hle := ℱ.mono (Nat.le_succ t)
  exact measurable_adaptiveBeta_relReturnVariance hab (hsuppA t) (hsuppB t)
    (fun sa ↦ (hmeasA t sa).mono hle le_rfl) (fun sa ↦ (hmeasB t sa).mono hle le_rfl)
    (hSn t) (haS t)

end AdaptiveVarianceMeasurability

/-! ### 3. Non-Degenerate Stochastic MDP Rollout Witness for Theorem 3.1 -/

section JointRolloutWitness

private def fairCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance isProbabilityMeasure_fairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := ⟨by
  simp only [fairCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one, one_div, ENNReal.inv_two_add_inv_two]⟩

private def witnessRewardMeasure (a : Fin 2) : Measure ℝ :=
  if a = 0 then (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  else (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 0

private def witnessNextStateMeasure : Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private def witnessKernel (_s : Fin 2) (a : Fin 2) : Measure (ℝ × Fin 2) :=
  (witnessRewardMeasure a).prod witnessNextStateMeasure

private instance isProbabilityMeasure_witnessRewardMeasure (a : Fin 2) :
    IsProbabilityMeasure (witnessRewardMeasure a) := ⟨by
  dsimp only [witnessRewardMeasure]
  split_ifs <;> simp [one_div, ENNReal.inv_two_add_inv_two]⟩

private instance isProbabilityMeasure_witnessNextStateMeasure :
    IsProbabilityMeasure witnessNextStateMeasure := ⟨by
  simp [witnessNextStateMeasure, one_div, ENNReal.inv_two_add_inv_two]⟩

private instance isProbabilityMeasure_witnessKernel (s a : Fin 2) :
    IsProbabilityMeasure (witnessKernel s a) := by
  dsimp only [witnessKernel]; infer_instance

private def witnessTheta : Fin 3 → ℝ := ![-2, 0, 2]

private lemma strictMono_witnessTheta : StrictMono witnessTheta := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [witnessTheta]

private lemma qStar_witnessKernel (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1) :
    qStar witnessKernel hγ₀ hγ₁ = fun p : Fin 2 × Fin 2 ↦ if p.2 = 0 then (1 : ℝ) else 0 := by
  symm
  refine qStar_unique witnessKernel hγ₀ hγ₁ ?_
  ext ⟨s, a⟩
  have hmean : meanReward witnessKernel s a = if a = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by
    rw [meanReward_def, witnessKernel]
    have hmap : ((witnessRewardMeasure a).prod witnessNextStateMeasure).map Prod.fst =
        witnessRewardMeasure a := by
      simp [Measure.map_fst_prod]
    have heq : ∫ rs : ℝ × Fin 2, rs.1 ∂((witnessRewardMeasure a).prod witnessNextStateMeasure) =
        ∫ r : ℝ, r ∂witnessRewardMeasure a := by
      conv_rhs => rw [← hmap]
      exact (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm
    rw [heq]
    dsimp only [witnessRewardMeasure]
    split_ifs <;>
    · rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure (by simp))
          ((integrable_dirac eNorm_lt_top).smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num
  have hst : ∀ s' : Fin 2, stateTransProb witnessKernel s a s' = (1 / 2 : ℝ) := fun s' ↦ by
    rw [stateTransProb_def, witnessKernel, measureReal_def, Measure.prod_prod,
      measure_univ, one_mul, witnessNextStateMeasure]
    fin_cases s' <;> simp [Measure.dirac_apply']
  rw [qOptBellmanOp_apply, hmean]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun a' : Fin 2 ↦ if a' = 0 then (1 : ℝ) else 0) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun a' _ ↦ by split_ifs <;> norm_num) ?_
    have h0 := Finset.le_sup' (fun a' : Fin 2 ↦ if a' = 0 then (1 : ℝ) else 0)
      (Finset.mem_univ (0 : Fin 2))
    simp only [↓reduceIte] at h0
    exact h0
  simp only [hsup, hst]
  fin_cases a <;> norm_num [Fin.sum_univ_two]

private noncomputable def witnessArgmax (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) : Fin 2 :=
  if Q (s, 1) ≤ Q (s, 0) then 0 else 1

private lemma isGreedyAction_witnessArgmax (Q : Fin 2 × Fin 2 → ℝ) (s : Fin 2) :
    IsGreedyAction Q s (witnessArgmax Q s) := by
  rw [isGreedyAction_iff]
  intro a
  dsimp only [witnessArgmax]
  fin_cases a <;> split_ifs <;> simp_all
  linarith

private lemma measurable_witnessArgmax {Ω : Type*} {m : MeasurableSpace Ω}
    {η : Ω → Fin 2 × Fin 2 → Measure ℝ}
    [∀ ω sa, IsProbabilityMeasure (η ω sa)]
    (hη_supp : ∀ ω sa, η ω sa (Set.Icc (witnessTheta 0) (witnessTheta (Fin.last 2)))ᶜ = 0)
    (hη_meas : ∀ sa, Measurable[m] fun ω ↦ η ω sa)
    {S_next : Ω → Fin 2} (hSn : Measurable[m] S_next) :
    Measurable[m] fun ω ↦ witnessArgmax (fun sa ↦ ∫ z, z ∂η ω sa) (S_next ω) := by
  have hθ_le : witnessTheta 0 ≤ witnessTheta (Fin.last 2) :=
    strictMono_witnessTheta.monotone (Fin.zero_le _)
  have hQ_m : ∀ sa, Measurable[m] fun ω ↦ ∫ z, z ∂η ω sa := fun sa ↦
    measurable_integral_id_of_support_Icc hθ_le (fun ω ↦ hη_supp ω sa) (hη_meas sa)
  have hQ0 := @measurable_eval_discrete Ω (Fin 2) ℝ _ _ _ m _
    (fun ω s' ↦ ∫ z, z ∂η ω (s', 0)) S_next (fun s' ↦ hQ_m (s', 0)) hSn
  have hQ1 := @measurable_eval_discrete Ω (Fin 2) ℝ _ _ _ m _
    (fun ω s' ↦ ∫ z, z ∂η ω (s', 1)) S_next (fun s' ↦ hQ_m (s', 1)) hSn
  have hset : MeasurableSet[m] {ω | ∫ z, z ∂η ω (S_next ω, 1) ≤ ∫ z, z ∂η ω (S_next ω, 0)} :=
    measurableSet_le hQ1 hQ0
  exact Measurable.ite hset measurable_const measurable_const

private lemma addqStep_one_side_invariant {S A Ω : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] [Countable A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [DecidableEq A] {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {m₀ m₁ : MeasurableSpace Ω} (hle : m₀ ≤ m₁)
    {ηA ηB ηNext : Ω → S × A → Measure ℝ}
    (hAp : ∀ ω sa, IsProbabilityMeasure (ηA ω sa))
    (hBp : ∀ ω sa, IsProbabilityMeasure (ηB ω sa))
    (hAs : ∀ ω sa, ηA ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hAm : ∀ sa, Measurable[m₀] fun ω ↦ ηA ω sa)
    (hBm : ∀ sa, Measurable[m₀] fun ω ↦ ηB ω sa)
    {s : Ω → S} {a : Ω → A} {α : Ω → S × A → ℝ} {R : Ω → ℝ} {S_next : Ω → S} {aStar : Ω → A}
    {upd : Ω → Bool} {β : Ω → ℝ}
    (hs : Measurable[m₀] s) (ha : Measurable[m₀] a)
    (hα_m : ∀ sa, Measurable[m₀] fun ω ↦ α ω sa) (hα_b : ∀ ω sa, 0 ≤ α ω sa ∧ α ω sa ≤ 1)
    (hR : Measurable[m₁] R) (hSn : Measurable[m₁] S_next) (haS : Measurable[m₁] aStar)
    (hupd : Measurable[m₁] upd) (hβ_m : Measurable[m₁] β) (hβ_b : ∀ ω, β ω ∈ Set.Icc (0 : ℝ) 1)
    (heq : ∀ ω sa, ηNext ω sa =
      let α' := if upd ω ∧ sa = (s ω, a ω) then α ω sa else 0
      ENNReal.ofReal (1 - α') • ηA ω sa +
        ENNReal.ofReal α' • categoricalCramerProj θ hθ (bootstrapPushforward (R ω) γ
          (addqTargetMixture (β ω) (ηA ω (S_next ω, aStar ω)) (ηB ω (S_next ω, aStar ω))))) :
    (∀ ω sa, IsProbabilityMeasure (ηNext ω sa)) ∧
      (∀ ω sa, ηNext ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0) ∧
      (∀ sa, Measurable[m₁] fun ω ↦ ηNext ω sa) := by
  have hpmix : ∀ ω, IsProbabilityMeasure (addqTargetMixture (β ω)
      (ηA ω (S_next ω, aStar ω)) (ηB ω (S_next ω, aStar ω))) := fun ω ↦
    let _ := hAp ω (S_next ω, aStar ω); let _ := hBp ω (S_next ω, aStar ω)
    isProbabilityMeasure_addqTargetMixture (hβ_b ω).1 (hβ_b ω).2 _ _
  have hp : ∀ ω sa, IsProbabilityMeasure (ηNext ω sa) := fun ω sa ↦ by
    rw [heq ω sa]; let _ := hAp ω sa; let _ := hpmix ω
    let α' := if upd ω ∧ sa = (s ω, a ω) then α ω sa else 0
    have hα' : 0 ≤ α' ∧ α' ≤ 1 := by
      dsimp only [α']; split_ifs <;> [exact hα_b ω sa; exact ⟨le_rfl, zero_le_one⟩]
    exact isProbabilityMeasure_convexComb hα'.1 hα'.2
  have hsu : ∀ ω sa, ηNext ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun ω sa ↦ by
    rw [heq ω sa]
    simp only [add_apply, smul_apply, smul_eq_mul, hAs ω sa, mul_zero, zero_add]
    rw [categoricalCramerProj_def, categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _,
      mul_zero]
  refine ⟨hp, hsu, fun sa ↦ ?_⟩
  have hAm1 : ∀ p, Measurable[m₁] fun ω ↦ ηA ω p := fun p ↦ (hAm p).mono hle le_rfl
  have hBm1 : ∀ p, Measurable[m₁] fun ω ↦ ηB ω p := fun p ↦ (hBm p).mono hle le_rfl
  have hSA : Measurable[m₁] fun ω ↦ (S_next ω, aStar ω) := hSn.prodMk haS
  have : ∀ ω, IsProbabilityMeasure (ηA ω (S_next ω, aStar ω)) := fun ω ↦ hAp ω _
  have : ∀ ω, IsProbabilityMeasure (ηB ω (S_next ω, aStar ω)) := fun ω ↦ hBp ω _
  have hmix : Measurable[m₁] fun ω ↦ addqTargetMixture (β ω)
      (ηA ω (S_next ω, aStar ω)) (ηB ω (S_next ω, aStar ω)) :=
    measurable_addqTargetMixture hβ_m hβ_b
      (measurable_eval_discrete hAm1 hSA) (measurable_eval_discrete hBm1 hSA)
  have hboot : Measurable[m₁] fun ω ↦ bootstrapPushforward (R ω) γ
      (addqTargetMixture (β ω) (ηA ω (S_next ω, aStar ω)) (ηB ω (S_next ω, aStar ω))) :=
    @measurable_bootstrapPushforward Ω m₁ R γ hγ₀ _ hpmix hR hmix
  have hproj : Measurable[m₁] fun ω ↦ categoricalCramerProj θ hθ (bootstrapPushforward (R ω) γ
      (addqTargetMixture (β ω) (ηA ω (S_next ω, aStar ω)) (ηB ω (S_next ω, aStar ω)))) :=
    @measurable_categoricalCramerProj Ω m₁ m θ hθ _ _ hboot
  simp_rw [heq]
  let α' : Ω → ℝ := fun ω ↦ if upd ω ∧ sa = (s ω, a ω) then α ω sa else 0
  have hset : MeasurableSet[m₁] {ω | upd ω ∧ sa = (s ω, a ω)} := by
    have hs_eq : {ω | upd ω ∧ sa = (s ω, a ω)} =
        (upd ⁻¹' {true}) ∩ ((fun ω ↦ (s ω, a ω)) ⁻¹' {sa}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact and_congr Iff.rfl eq_comm
    rw [hs_eq]
    exact (hupd (measurableSet_singleton true)).inter
      (((hs.mono hle le_rfl).prodMk (ha.mono hle le_rfl)) (measurableSet_singleton sa))
  have hα'_m : Measurable[m₁] α' := Measurable.ite hset ((hα_m sa).mono hle le_rfl) measurable_const
  have hα'_b : ∀ ω, α' ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦ by
    dsimp only [α']; split_ifs <;> [exact hα_b ω sa; exact ⟨le_rfl, zero_le_one⟩]
  have : ∀ ω, IsProbabilityMeasure (ηA ω sa) := fun ω ↦ hAp ω sa
  have : ∀ ω, IsProbabilityMeasure (categoricalCramerProj θ hθ (bootstrapPushforward (R ω) γ
      (addqTargetMixture (β ω) (ηA ω (S_next ω, aStar ω)) (ηB ω (S_next ω, aStar ω))))) :=
    fun ω ↦ let _ := hpmix ω; inferInstance
  exact measurable_convexComb_measure hα'_m hα'_b (hAm1 sa) hproj

private noncomputable def witnessRolloutState
    (s : ℕ → (ℕ × Fin 3 → Bool) → Fin 2)
    (a : ℕ → (ℕ × Fin 3 → Bool) → Fin 2)
    (α : ℕ → (ℕ × Fin 3 → Bool) → Fin 2 × Fin 2 → ℝ)
    (R : ℕ → (ℕ × Fin 3 → Bool) → ℝ)
    (S_next : ℕ → (ℕ × Fin 3 → Bool) → Fin 2)
    (updA : ℕ → (ℕ × Fin 3 → Bool) → Bool) :
    ℕ → (ℕ × Fin 3 → Bool) → (Fin 2 × Fin 2 → Measure ℝ) × (Fin 2 × Fin 2 → Measure ℝ)
  | 0, _ => (fun _ ↦ Measure.dirac 0, fun _ ↦ Measure.dirac 0)
  | t + 1, ω =>
      let cur := witnessRolloutState s a α R S_next updA t ω
      let aStar := witnessArgmax (fun sa ↦ ∫ z, z ∂cur.1 sa) (S_next t ω)
      let bStar := witnessArgmax (fun sa ↦ ∫ z, z ∂cur.2 sa) (S_next t ω)
      let β := adaptiveBeta
        (relReturnVariance returnVariance cur.1 cur.2 (S_next t ω) aStar)
      addqStep (categoricalCramerProj witnessTheta strictMono_witnessTheta) (updA t ω)
        (α t ω (s t ω, a t ω)) β β (1 / 2) (R t ω) cur.1 cur.2 (s t ω, a t ω)
        (S_next t ω) aStar bStar

/-- Non-degenerate joint `Measure.infinitePi` Markov rollout witness for Theorem 3.1
(`thm_3_1_addq_categorical_control`) with genuinely stochastic rewards and transitions (`Fin 2 ×
Fin 2`, `γ = 1/2`, `θ = ![-2, 0, 2]`, `πStar ≡ 0`) and the Section 3.3 adaptive return-variance
weighting rule (`adaptiveBeta ∘ relReturnVariance`). -/
theorem thm_3_1_addq_categorical_control_witness :
    ∃ (S A : Type) (_ : Fintype S) (_ : MeasurableSpace S) (_ : DiscreteMeasurableSpace S)
      (_ : DecidableEq S) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : DiscreteMeasurableSpace A) (_ : DecidableEq A) (_ : Nonempty A)
      (m : ℕ) (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
      (κ : S → A → Measure (ℝ × S)) (_ : ∀ s a, IsProbabilityMeasure (κ s a))
      (Rmin Rmax γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
      (_ : θ 0 ≤ Rmin / (1 - γ)) (_ : Rmax / (1 - γ) ≤ θ (Fin.last m))
      (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
      (_ : IsProbabilityMeasure P)
      (s : ℕ → Ω → S) (a : ℕ → Ω → A) (α : ℕ → Ω → (S × A) → ℝ)
      (R : ℕ → Ω → ℝ) (S_next : ℕ → Ω → S) (aStar bStar : ℕ → Ω → A)
      (updA : ℕ → Ω → Bool) (βA βB : ℕ → Ω → ℝ) (ηA ηB : ℕ → Ω → S × A → Measure ℝ)
      (πStar : S → A),
      1 < Fintype.card S ∧ 1 < Fintype.card A ∧ 0 < γ ∧
      IsUniqueOptimalPolicy κ hγ₀ hγ₁ πStar ∧
      (∀ ω sa, ηA 0 ω sa = Measure.dirac 0 ∧ ηB 0 ω sa = Measure.dirac 0) ∧
      (∀ ω sa, IsProbabilityMeasure (ηA 0 ω sa) ∧ IsProbabilityMeasure (ηB 0 ω sa)) ∧
      (∀ ω sa, ηA 0 ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 ∧
        ηB 0 ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0) ∧
      (∀ sa, Measurable[ℱ 0] (fun ω ↦ ηA 0 ω sa) ∧ Measurable[ℱ 0] (fun ω ↦ ηB 0 ω sa)) ∧
      (∀ t, Measurable[ℱ t] (s t) ∧ Measurable[ℱ t] (a t) ∧
        ∀ sa, Measurable[ℱ t] fun ω ↦ α t ω sa) ∧
      (∀ t ω sa, 0 ≤ α t ω sa ∧ α t ω sa ≤ 1) ∧
      (∀ sa, (∀ᵐ ω ∂P, ¬ Summable (fun t ↦ if sa = (s t ω, a t ω) then α t ω sa else 0)) ∧
        ∀ᵐ ω ∂P, Summable (fun t ↦ (if sa = (s t ω, a t ω) then α t ω sa else 0) ^ 2)) ∧
      (∀ t, Measurable[ℱ (t + 1)] (R t) ∧ Measurable[ℱ (t + 1)] (S_next t) ∧
        Measurable[ℱ (t + 1)] (aStar t) ∧ Measurable[ℱ (t + 1)] (bStar t) ∧
        Measurable[ℱ (t + 1)] (updA t) ∧ Measurable[ℱ (t + 1)] (βA t) ∧
        Measurable[ℱ (t + 1)] (βB t)) ∧
      (∀ t ω, R t ω ∈ Set.Icc Rmin Rmax ∧ βA t ω ∈ Set.Icc (0 : ℝ) 1 ∧
        βB t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t ↦ |βA t ω - βB t ω|) atTop (𝓝 0)) ∧
      (∀ t, Indep (ℱ t ⊔ MeasurableSpace.comap
        (fun ω ↦ (R t ω, S_next t ω, aStar t ω, bStar t ω, βA t ω, βB t ω)) inferInstance)
        (MeasurableSpace.comap (updA t) inferInstance) P ∧ P {ω | updA t ω = true} = 1 / 2) ∧
      (∀ t (B : Set ℝ) s', MeasurableSet B →
        P[Set.indicator {ω | R t ω ∈ B ∧ S_next t ω = s'} 1 | ℱ t] =ᵐ[P]
          fun ω ↦ (κ (s t ω) (a t ω)).real (B ×ˢ {s'})) ∧
      (∀ t ω, IsGreedyAction (fun sa ↦ ∫ z, z ∂ηA t ω sa) (S_next t ω) (aStar t ω) ∧
        IsGreedyAction (fun sa ↦ ∫ z, z ∂ηB t ω sa) (S_next t ω) (bStar t ω)) ∧
      (∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
        addqStep (categoricalCramerProj θ hθ) (updA t ω) (α t ω (s t ω, a t ω))
          (βA t ω) (βB t ω) γ (R t ω) (ηA t ω) (ηB t ω) (s t ω, a t ω)
          (S_next t ω) (aStar t ω) (bStar t ω)) ∧
      (∀ t ω, βA t ω = adaptiveBeta
        (relReturnVariance returnVariance (ηA t ω) (ηB t ω) (S_next t ω) (aStar t ω)) ∧
        βB t ω = βA t ω) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t sa ↦ ∫ z, z ∂ηA t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁)) ∧
        Tendsto (fun t sa ↦ ∫ z, z ∂ηB t ω sa) atTop (𝓝 (qStar κ hγ₀ hγ₁))) ∧
      (∃ ηC : S × A → Measure ℝ,
        (∀ sa, ηC sa ∈ categoricalFamily θ) ∧
        projDistBellmanOp θ hθ κ (fun s ↦ PMF.pure (πStar s)) γ ηC = ηC ∧
        IsQGreedyPolicy (fun sa ↦ ∫ z, z ∂ηC sa) πStar ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ supCramerDist (ηA t ω) ηC) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ supCramerDist (ηB t ω) ηC) atTop (𝓝 0))) := by
  let Ω := ℕ × Fin 3 → Bool
  let mΩ : MeasurableSpace Ω := inferInstance
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ × Fin 3 ↦ fairCoinMeasure
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let mCoord : ℕ × Fin 3 → MeasurableSpace Ω := fun p ↦
    MeasurableSpace.comap (fun ω ↦ ω p) inferInstance
  have hmCoord_le : ∀ p, mCoord p ≤ mΩ := fun p ↦ (measurable_pi_apply p).comap_le
  have hind_coord : iIndep mCoord P :=
    (iIndepFun_infinitePi (P := fun _ : ℕ × Fin 3 ↦ fairCoinMeasure)
      (X := fun _ ↦ id) fun _ ↦ measurable_id).iIndep
  have hind_fun : iIndepFun (fun p (ω : Ω) ↦ ω p) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ × Fin 3 ↦ fairCoinMeasure)
      (X := fun _ ↦ id) fun _ ↦ measurable_id
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun t ↦ ⨆ p ∈ {p : ℕ × Fin 3 | p.1 < t}, mCoord p
      mono' := fun _ _ hij ↦ iSup₂_le fun p hp ↦
        le_iSup₂_of_le p (lt_of_lt_of_le hp hij) le_rfl
      le' := fun _ ↦ iSup₂_le fun p _ ↦ hmCoord_le p }
  let s : ℕ → Ω → Fin 2
    | 0, _ => 0
    | t + 1, ω => if ω (t, 1) then 1 else 0
  let a : ℕ → Ω → Fin 2 := fun t _ ↦ if t % 2 = 0 then 0 else 1
  let α : ℕ → Ω → Fin 2 × Fin 2 → ℝ := fun t _ _ ↦ 1 / ((t : ℝ) + 1)
  let R : ℕ → Ω → ℝ := fun t ω ↦
    if a t ω = 0 then (if ω (t, 0) then 1 else 0) else (if ω (t, 0) then 0 else -1)
  let S_next : ℕ → Ω → Fin 2 := fun t ω ↦ if ω (t, 1) then 1 else 0
  let updA : ℕ → Ω → Bool := fun t ω ↦ ω (t, 2)
  let ηPair := witnessRolloutState s a α R S_next updA
  let ηA : ℕ → Ω → Fin 2 × Fin 2 → Measure ℝ := fun t ω ↦ (ηPair t ω).1
  let ηB : ℕ → Ω → Fin 2 × Fin 2 → Measure ℝ := fun t ω ↦ (ηPair t ω).2
  let aStar : ℕ → Ω → Fin 2 := fun t ω ↦ witnessArgmax (fun sa ↦ ∫ z, z ∂ηA t ω sa) (S_next t ω)
  let bStar : ℕ → Ω → Fin 2 := fun t ω ↦ witnessArgmax (fun sa ↦ ∫ z, z ∂ηB t ω sa) (S_next t ω)
  let βA : ℕ → Ω → ℝ := fun t ω ↦
    adaptiveBeta (relReturnVariance returnVariance (ηA t ω) (ηB t ω) (S_next t ω) (aStar t ω))
  let βB : ℕ → Ω → ℝ := βA
  let mL : ℕ → MeasurableSpace Ω := fun t ↦
    ⨆ p ∈ {p : ℕ × Fin 3 | p.1 < t ∨ (p.1 = t ∧ p.2 ≠ 2)}, mCoord p
  have hℱ_le_mL : ∀ t, ℱ t ≤ mL t := fun t ↦
    iSup₂_le fun p hp ↦ le_iSup₂ (f := fun q (_ : q ∈ {p : ℕ × Fin 3 |
      p.1 < t ∨ (p.1 = t ∧ p.2 ≠ 2)}) ↦ mCoord q) p (Or.inl hp)
  have hm0_le_mL : ∀ t, mCoord (t, 0) ≤ mL t := fun t ↦
    le_iSup₂ (f := fun q (_ : q ∈ {p : ℕ × Fin 3 |
      p.1 < t ∨ (p.1 = t ∧ p.2 ≠ 2)}) ↦ mCoord q) (t, 0)
      (Or.inr ⟨rfl, by change (0 : Fin 3) ≠ 2; decide⟩)
  have hm1_le_mL : ∀ t, mCoord (t, 1) ≤ mL t := fun t ↦
    le_iSup₂ (f := fun q (_ : q ∈ {p : ℕ × Fin 3 |
      p.1 < t ∨ (p.1 = t ∧ p.2 ≠ 2)}) ↦ mCoord q) (t, 1)
      (Or.inr ⟨rfl, by change (1 : Fin 3) ≠ 2; decide⟩)
  have hmL_le_ℱ1 : ∀ t, mL t ≤ ℱ (t + 1) := fun t ↦
    iSup₂_le fun p hp ↦ le_iSup₂ (f := fun q (_ : q ∈ {q : ℕ × Fin 3 | q.1 < t + 1}) ↦ mCoord q)
      p (by change p.1 < t + 1; rcases hp with h | ⟨h, _⟩ <;> omega)
  have hs_meas : ∀ t, Measurable[ℱ t] (s t) := fun t ↦ by
    cases t with
    | zero => exact measurable_const
    | succ t =>
      have hm1 : Measurable[mCoord (t, 1)] (fun ω : Ω ↦ ω (t, 1)) :=
        measurable_iff_comap_le.mpr le_rfl
      have hsub : mCoord (t, 1) ≤ ℱ (t + 1) :=
        le_iSup₂ (f := fun p (_ : p ∈ {p : ℕ × Fin 3 | p.1 < t + 1}) ↦ mCoord p)
          (t, 1) (Nat.lt_succ_self t)
      exact Measurable.ite ((hm1.mono hsub le_rfl) (measurableSet_singleton true))
        measurable_const measurable_const
  have ha_meas : ∀ t, Measurable[ℱ t] (a t) := fun _ ↦ measurable_const
  have hα_meas : ∀ t sa, Measurable[ℱ t] fun ω ↦ α t ω sa := fun _ _ ↦ measurable_const
  have hα_bdd : ∀ t ω sa, 0 ≤ α t ω sa ∧ α t ω sa ≤ 1 := fun t _ _ ↦
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hR_mL : ∀ t, Measurable[mL t] (R t) := fun t ↦ by
    have hb : Measurable[mL t] (fun ω : Ω ↦ ω (t, 0)) :=
      (measurable_iff_comap_le.mpr le_rfl).mono (hm0_le_mL t) le_rfl
    by_cases hpar : t % 2 = 0
    · simp only [R, a, hpar, ↓reduceIte]
      exact Measurable.ite (hb (measurableSet_singleton true)) measurable_const measurable_const
    · simp only [R, a, hpar, ↓reduceIte, Fin.isValue]
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      exact Measurable.ite (hb (measurableSet_singleton true)) measurable_const measurable_const
  have hR_meas : ∀ t, Measurable[ℱ (t + 1)] (R t) := fun t ↦
    (hR_mL t).mono (hmL_le_ℱ1 t) le_rfl
  have hR_bdd : ∀ t ω, R t ω ∈ Set.Icc (-1 : ℝ) 1 := fun t ω ↦ by
    dsimp only [R]; split_ifs <;> constructor <;> norm_num
  have hSn_mL : ∀ t, Measurable[mL t] (S_next t) := fun t ↦
    Measurable.ite (((measurable_iff_comap_le.mpr le_rfl).mono (hm1_le_mL t) le_rfl)
      (measurableSet_singleton true)) measurable_const measurable_const
  have hSn_meas : ∀ t, Measurable[ℱ (t + 1)] (S_next t) := fun t ↦
    (hSn_mL t).mono (hmL_le_ℱ1 t) le_rfl
  have hupd_meas : ∀ t, Measurable[ℱ (t + 1)] (updA t) := fun t ↦
    (measurable_iff_comap_le.mpr le_rfl).mono
      (le_iSup₂ (f := fun p (_ : p ∈ {p : ℕ × Fin 3 | p.1 < t + 1}) ↦ mCoord p)
        (t, 2) (Nat.lt_succ_self t)) le_rfl
  have hrec : ∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
      addqStep (categoricalCramerProj witnessTheta strictMono_witnessTheta) (updA t ω)
        (α t ω (s t ω, a t ω)) (βA t ω) (βB t ω) (1 / 2) (R t ω) (ηA t ω) (ηB t ω)
        (s t ω, a t ω) (S_next t ω) (aStar t ω) (bStar t ω) := fun _ _ ↦ rfl
  have hη0_prob : ∀ ω sa, IsProbabilityMeasure (ηA 0 ω sa) := fun _ _ ↦ by
    dsimp only [ηA, ηPair, witnessRolloutState]; infer_instance
  have hη0B_prob : ∀ ω sa, IsProbabilityMeasure (ηB 0 ω sa) := hη0_prob
  have hη0_supp : ∀ ω sa, ηA 0 ω sa (Set.Icc (witnessTheta 0) (witnessTheta (Fin.last 2)))ᶜ = 0 :=
    fun _ _ ↦ by
      dsimp only [ηA, ηPair, witnessRolloutState]
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]
      simp [witnessTheta]
  have hη0B_supp := hη0_supp
  have hη0_meas : ∀ sa, Measurable[ℱ 0] fun ω ↦ ηA 0 ω sa := fun _ ↦ measurable_const
  have hη0B_meas := hη0_meas
  have hstep_inv : ∀ t, (∀ ω sa, IsProbabilityMeasure (ηA t ω sa)) ∧
      (∀ ω sa, IsProbabilityMeasure (ηB t ω sa)) ∧
      (∀ ω sa, ηA t ω sa (Set.Icc (witnessTheta 0) (witnessTheta (Fin.last 2)))ᶜ = 0) ∧
      (∀ ω sa, ηB t ω sa (Set.Icc (witnessTheta 0) (witnessTheta (Fin.last 2)))ᶜ = 0) ∧
      (∀ sa, Measurable[ℱ t] fun ω ↦ ηA t ω sa) ∧
      (∀ sa, Measurable[ℱ t] fun ω ↦ ηB t ω sa) := by
    intro t
    induction t with
    | zero => exact ⟨hη0_prob, hη0B_prob, hη0_supp, hη0B_supp, hη0_meas, hη0B_meas⟩
    | succ t ih =>
      rcases ih with ⟨hAp, hBp, hAs, hBs, hAm, hBm⟩
      have haS_t : Measurable[ℱ (t + 1)] (aStar t) :=
        @measurable_witnessArgmax Ω (ℱ (t + 1)) (ηA t) hAp hAs
          (fun sa ↦ (hAm sa).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (S_next t) (hSn_meas t)
      have hbS_t : Measurable[ℱ (t + 1)] (bStar t) :=
        @measurable_witnessArgmax Ω (ℱ (t + 1)) (ηB t) hBp hBs
          (fun sa ↦ (hBm sa).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (S_next t) (hSn_meas t)
      have hβA_t : Measurable[ℱ (t + 1)] (βA t) :=
        @measurable_adaptiveBeta_relReturnVariance (Fin 2) (Fin 2) Ω _ _ _ _ _ _
          (ℱ (t + 1)) _ _ (strictMono_witnessTheta.monotone (Fin.zero_le _)) (ηA t) (ηB t)
          hAp hBp hAs hBs (fun sa ↦ (hAm sa).mono (ℱ.mono (Nat.le_succ t)) le_rfl)
          (fun sa ↦ (hBm sa).mono (ℱ.mono (Nat.le_succ t)) le_rfl) (S_next t) (aStar t)
          (hSn_meas t) haS_t
      have hA_next := addqStep_one_side_invariant (ηNext := ηA (t + 1)) witnessTheta
        strictMono_witnessTheta (by norm_num : (0 : ℝ) ≤ 1 / 2) (ℱ.mono (Nat.le_succ t))
        hAp hBp hAs hAm hBm (hs_meas t) (ha_meas t) (fun sa ↦ hα_meas t sa)
        (fun ω sa ↦ hα_bdd t ω sa) (hR_meas t) (hSn_meas t) haS_t (hupd_meas t) hβA_t
        (fun ω ↦ adaptiveBeta_mem_Icc _) (fun ω sa ↦ by
          have hr := congrArg (fun p ↦ p.1 sa) (hrec t ω)
          rw [addqStep_fst_apply] at hr
          exact hr)
      have hB_next := addqStep_one_side_invariant (ηNext := ηB (t + 1)) witnessTheta
        strictMono_witnessTheta (by norm_num : (0 : ℝ) ≤ 1 / 2) (ℱ.mono (Nat.le_succ t))
        hBp hAp hBs hBm hAm (hs_meas t) (ha_meas t) (fun sa ↦ hα_meas t sa)
        (fun ω sa ↦ hα_bdd t ω sa) (hR_meas t) (hSn_meas t) hbS_t
        ((measurable_of_finite Bool.not).comp (hupd_meas t)) hβA_t
        (fun ω ↦ adaptiveBeta_mem_Icc _) (fun ω sa ↦ by
          have hr := congrArg (fun p ↦ p.2 sa) (hrec t ω)
          rw [addqStep_snd_apply] at hr
          exact hr)
      exact ⟨hA_next.1, hB_next.1, hA_next.2.1, hB_next.2.1, hA_next.2.2, hB_next.2.2⟩
  have haStar_mL : ∀ t, Measurable[mL t] (aStar t) := fun t ↦
    @measurable_witnessArgmax Ω (mL t) (ηA t) (hstep_inv t).1 (hstep_inv t).2.2.1
      (fun sa ↦ ((hstep_inv t).2.2.2.2.1 sa).mono (hℱ_le_mL t) le_rfl) (S_next t) (hSn_mL t)
  have hbStar_mL : ∀ t, Measurable[mL t] (bStar t) := fun t ↦
    @measurable_witnessArgmax Ω (mL t) (ηB t) (hstep_inv t).2.1 (hstep_inv t).2.2.2.1
      (fun sa ↦ ((hstep_inv t).2.2.2.2.2 sa).mono (hℱ_le_mL t) le_rfl) (S_next t) (hSn_mL t)
  have hβA_mL : ∀ t, Measurable[mL t] (βA t) := fun t ↦
    @measurable_adaptiveBeta_relReturnVariance (Fin 2) (Fin 2) Ω _ _ _ _ _ _
      (mL t) _ _ (strictMono_witnessTheta.monotone (Fin.zero_le _)) (ηA t) (ηB t)
      (hstep_inv t).1 (hstep_inv t).2.1 (hstep_inv t).2.2.1 (hstep_inv t).2.2.2.1
      (fun sa ↦ ((hstep_inv t).2.2.2.2.1 sa).mono (hℱ_le_mL t) le_rfl)
      (fun sa ↦ ((hstep_inv t).2.2.2.2.2 sa).mono (hℱ_le_mL t) le_rfl)
      (S_next t) (aStar t) (hSn_mL t) (haStar_mL t)
  have haStar_meas : ∀ t, Measurable[ℱ (t + 1)] (aStar t) := fun t ↦
    (haStar_mL t).mono (hmL_le_ℱ1 t) le_rfl
  have hbStar_meas : ∀ t, Measurable[ℱ (t + 1)] (bStar t) := fun t ↦
    (hbStar_mL t).mono (hmL_le_ℱ1 t) le_rfl
  have hβA_meas : ∀ t, Measurable[ℱ (t + 1)] (βA t) := fun t ↦
    (hβA_mL t).mono (hmL_le_ℱ1 t) le_rfl
  have hβB_meas : ∀ t, Measurable[ℱ (t + 1)] (βB t) := hβA_meas
  have hβA_bdd : ∀ t ω, βA t ω ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ adaptiveBeta_mem_Icc _
  have hβB_bdd : ∀ t ω, βB t ω ∈ Set.Icc (0 : ℝ) 1 := hβA_bdd
  have hβ_diff : ∀ᵐ ω ∂P, Tendsto (fun t ↦ |βA t ω - βB t ω|) atTop (𝓝 0) :=
    Eventually.of_forall fun ω ↦ by simp [βB]
  have hα_sq_base : Summable (fun t : ℕ ↦ (1 / ((t : ℝ) + 1)) ^ 2) := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    refine hs.congr fun t ↦ ?_
    have hpos : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hpos]
    norm_num [one_div, inv_pow]
  have hα_sq : ∀ sa : Fin 2 × Fin 2, ∀ᵐ ω ∂P,
      Summable (fun t ↦ (if sa = (s t ω, a t ω) then α t ω sa else 0) ^ 2) := fun sa ↦
    Eventually.of_forall fun ω ↦
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ by
        split_ifs
        · exact le_rfl
        · simpa using sq_nonneg _) hα_sq_base
  have hα_ns : ∀ sa : Fin 2 × Fin 2, ∀ᵐ ω ∂P,
      ¬ Summable (fun t ↦ if sa = (s t ω, a t ω) then α t ω sa else 0) := fun ⟨s₀, a₀⟩ ↦ by
    let idx : ℕ → ℕ := fun n ↦ 2 * n + a₀.1 + 2
    have hidx_inj : Function.Injective idx := fun n₁ n₂ h ↦ by dsimp only [idx] at h; omega
    let αSub : ℕ → Ω → ℝ := fun n _ ↦ 1 / ((idx n : ℝ) + 1)
    let Y : ℕ → Ω → ℝ := fun n ω ↦
      if (if ω (2 * n + a₀.1 + 1, 1) then (1 : Fin 2) else 0) = s₀ then 1 else 0
    have hαSub_ns : ¬ Summable (fun n ↦ αSub n (fun _ ↦ false)) := by
      intro hsum
      have hharm : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
        have h := Real.not_summable_one_div_natCast
        rw [← summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1] at h
        simpa [Nat.cast_add, Nat.cast_one] using h
      refine hharm ?_
      have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 4 * αSub n (fun _ ↦ false) := fun n ↦ by
        dsimp only [αSub, idx]
        have ha_le : (a₀.1 : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp a₀.isLt
        have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < ((2 * n + a₀.1 + 2 : ℕ) : ℝ) + 1 := by positivity
        rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
        push_cast
        linarith
      exact Summable.of_nonneg_of_le (fun n ↦ by positivity) hle (hsum.mul_left 4)
    have hαSub_sq : Summable (fun n ↦ (αSub n (fun _ ↦ false)) ^ 2) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hα_sq_base
      have hle : (1 : ℝ) / ((idx n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        dsimp only [idx]; push_cast; linarith
      exact pow_le_pow_left₀ (by positivity) hle 2
    have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ by
      have hm : Measurable fun ω : Ω ↦ ω (2 * n + a₀.1 + 1, 1) := measurable_pi_apply _
      exact Measurable.ite ((Measurable.ite (hm (measurableSet_singleton true))
        measurable_const measurable_const) (measurableSet_singleton s₀))
        measurable_const measurable_const
    have hY_indep : iIndepFun Y P := by
      have hpre := hind_fun.precomp (g := fun n ↦ (2 * n + a₀.1 + 1, 1)) fun n₁ n₂ h ↦ by
        simp only [Prod.mk.injEq] at h; omega
      let φ : ℕ → Bool → ℝ := fun _ b ↦ if (if b then (1 : Fin 2) else 0) = s₀ then 1 else 0
      exact hpre.comp φ fun _ ↦ measurable_of_finite _
    have hαY_indep : IndepFun (fun ω n ↦ αSub n ω) (fun ω n ↦ Y n ω) P :=
      indepFun_const_left (fun n ↦ 1 / ((idx n : ℝ) + 1)) (fun ω n ↦ Y n ω)
    have hY_bern : ∀ n, P {ω | Y n ω = 1} = 1 / 2 ∧ P {ω | Y n ω = 0} = 1 / 2 := fun n ↦ by
      have hmap : P.map (fun ω : Ω ↦ ω (2 * n + a₀.1 + 1, 1)) = fairCoinMeasure :=
        Measure.infinitePi_map_eval (fun _ : ℕ × Fin 3 ↦ fairCoinMeasure) _
      let p : ℕ × Fin 3 := (2 * n + a₀.1 + 1, 1)
      have hm : Measurable fun ω : Ω ↦ ω p := measurable_pi_apply p
      fin_cases s₀
      · have h1 : {ω | Y n ω = 1} = (fun ω : Ω ↦ ω p) ⁻¹' {false} := by
          ext ω; simp [Y, p]
        have h0 : {ω | Y n ω = 0} = (fun ω : Ω ↦ ω p) ⁻¹' {true} := by
          ext ω; simp [Y, p]
        rw [h1, h0, ← Measure.map_apply hm (measurableSet_singleton false),
          ← Measure.map_apply hm (measurableSet_singleton true), hmap]
        simp [fairCoinMeasure, Measure.dirac_apply']
      · have h1 : {ω | Y n ω = 1} = (fun ω : Ω ↦ ω p) ⁻¹' {true} := by
          ext ω; simp [Y, p]
        have h0 : {ω | Y n ω = 0} = (fun ω : Ω ↦ ω p) ⁻¹' {false} := by
          ext ω; simp [Y, p]
        rw [h1, h0, ← Measure.map_apply hm (measurableSet_singleton true),
          ← Measure.map_apply hm (measurableSet_singleton false), hmap]
        simp [fairCoinMeasure, Measure.dirac_apply']
    have hthin := (ae_not_summable_and_summable_sq_mul_bernoulli_half
      (α := αSub) (Y := Y) (fun _ ↦ measurable_const)
      (Eventually.of_forall fun _ _ ↦ by dsimp only [αSub]; positivity)
      (Eventually.of_forall fun _ ↦ hαSub_ns) (Eventually.of_forall fun _ ↦ hαSub_sq)
      hY_meas hY_indep hαY_indep hY_bern).1
    filter_upwards [hthin] with ω hns hsum
    refine hns ?_
    have hcomp := hsum.comp_injective hidx_inj
    refine hcomp.congr fun n ↦ ?_
    have ha_eq : a (idx n) ω = a₀ := by
      dsimp only [a, idx]
      fin_cases a₀ <;> simp
    have hs_eq : s (idx n) ω = if ω (2 * n + a₀.1 + 1, 1) then 1 else 0 := by
      have heq_idx : idx n = (2 * n + a₀.1 + 1) + 1 := rfl
      rw [heq_idx]
    dsimp only [Function.comp_apply, αSub, Y]
    rw [hs_eq, ha_eq]
    by_cases hs' : (if ω (2 * n + a₀.1 + 1, 1) then (1 : Fin 2) else 0) = s₀
    · simp [hs', α]
    · simp [hs', Ne.symm hs', Prod.mk.injEq]
  have hupd_indep : ∀ t, Indep
      (ℱ t ⊔ MeasurableSpace.comap
        (fun ω ↦ (R t ω, S_next t ω, aStar t ω, bStar t ω, βA t ω, βB t ω)) inferInstance)
      (MeasurableSpace.comap (updA t) inferInstance) P := fun t ↦ by
    let S_left : Set (ℕ × Fin 3) := {p | p.1 < t ∨ (p.1 = t ∧ p.2 ≠ 2)}
    let S_right : Set (ℕ × Fin 3) := {(t, 2)}
    have hdisj : Disjoint S_left S_right := Set.disjoint_left.2 fun p hp1 hp2 ↦ by
      simp only [S_right, Set.mem_singleton_iff] at hp2
      subst hp2
      simp only [S_left, Set.mem_ofPred_eq] at hp1
      omega
    have hind_sup := indep_iSup_of_disjoint hmCoord_le hind_coord hdisj
    have hleft_le : ℱ t ⊔ MeasurableSpace.comap
        (fun ω ↦ (R t ω, S_next t ω, aStar t ω, bStar t ω, βA t ω, βB t ω)) inferInstance ≤
        ⨆ p ∈ S_left, mCoord p := by
      refine sup_le (hℱ_le_mL t) ?_
      exact ((hR_mL t).prodMk ((hSn_mL t).prodMk ((haStar_mL t).prodMk
        ((hbStar_mL t).prodMk ((hβA_mL t).prodMk (hβA_mL t)))))).comap_le
    have hright_le : MeasurableSpace.comap (updA t) inferInstance ≤ ⨆ p ∈ S_right, mCoord p :=
      le_iSup₂ (f := fun p (_ : p ∈ S_right) ↦ mCoord p) (t, 2) (Set.mem_singleton (t, 2))
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind_sup hright_le) hleft_le
  have hupd_half : ∀ t, P {ω | updA t ω = true} = 1 / 2 := fun t ↦ by
    have hm : Measurable fun ω : Ω ↦ ω (t, 2) := measurable_pi_apply (t, 2)
    have hmap : P.map (fun ω : Ω ↦ ω (t, 2)) = fairCoinMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ × Fin 3 ↦ fairCoinMeasure) (t, 2)
    change P ((fun ω : Ω ↦ ω (t, 2)) ⁻¹' {true}) = 1 / 2
    rw [← Measure.map_apply hm (measurableSet_singleton true), hmap]
    simp [fairCoinMeasure, Measure.dirac_apply']
  have hlaw : ∀ t (B : Set ℝ) s', MeasurableSet B →
      P[Set.indicator {ω | R t ω ∈ B ∧ S_next t ω = s'} 1 | ℱ t] =ᵐ[P]
        fun ω ↦ (witnessKernel (s t ω) (a t ω)).real (B ×ˢ {s'}) := fun t B s' hB ↦ by
    let E : Set Ω := {ω | R t ω ∈ B ∧ S_next t ω = s'}
    have ⟨hE_mΩ, hce⟩ : MeasurableSet[mΩ] E ∧
        P[E.indicator (1 : Ω → ℝ) | ℱ t] =ᵐ[P] fun _ ↦ ∫ x, E.indicator (1 : Ω → ℝ) x ∂P := by
      let mPair : MeasurableSpace Ω := mCoord (t, 0) ⊔ mCoord (t, 1)
      have hmPair_le : mPair ≤ mΩ := sup_le (hmCoord_le (t, 0)) (hmCoord_le (t, 1))
      have hpair_disj : Disjoint ({(t, 0), (t, 1)} : Set (ℕ × Fin 3))
          {p : ℕ × Fin 3 | p.1 < t} := by
        refine Set.disjoint_left.2 fun p hp1 hp2 ↦ ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1
        simp only [Set.mem_ofPred_eq] at hp2
        rcases hp1 with rfl | rfl <;> omega
      have hind_pair : Indep mPair (ℱ t) P := by
        have hi := indep_iSup_of_disjoint hmCoord_le hind_coord hpair_disj
        have hle_p : mPair ≤ ⨆ p ∈ ({(t, 0), (t, 1)} : Set (ℕ × Fin 3)), mCoord p :=
          sup_le (le_iSup₂ (f := fun p (_ : p ∈ ({(t, 0), (t, 1)} : Set (ℕ × Fin 3))) ↦
              mCoord p) (t, 0) (Set.mem_insert _ _))
            (le_iSup₂ (f := fun p (_ : p ∈ ({(t, 0), (t, 1)} : Set (ℕ × Fin 3))) ↦ mCoord p)
              (t, 1) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        exact indep_of_indep_of_le_left hi hle_p
      have hR_p : Measurable[mPair] (R t) := by
        have hb : Measurable[mPair] (fun ω : Ω ↦ ω (t, 0)) :=
          (measurable_iff_comap_le.mpr le_rfl).mono le_sup_left le_rfl
        by_cases hpar : t % 2 = 0
        · simp only [R, a, hpar, ↓reduceIte]
          exact Measurable.ite (hb (measurableSet_singleton true)) measurable_const measurable_const
        · simp only [R, a, hpar, ↓reduceIte, Fin.isValue]
          have hne : (1 : Fin 2) ≠ 0 := by decide
          simp only [hne, ↓reduceIte]
          exact Measurable.ite (hb (measurableSet_singleton true)) measurable_const measurable_const
      have hSn_p : Measurable[mPair] (S_next t) :=
        Measurable.ite (((measurable_iff_comap_le.mpr le_rfl).mono le_sup_right le_rfl)
          (measurableSet_singleton true)) measurable_const measurable_const
      have hE_m : MeasurableSet[mPair] E := (hR_p hB).inter (hSn_p (measurableSet_singleton s'))
      have hf_sm : StronglyMeasurable[mPair] (E.indicator (1 : Ω → ℝ)) :=
        stronglyMeasurable_const.indicator hE_m
      exact ⟨hmPair_le _ hE_m, condExp_indep_eq hmPair_le (ℱ.le t) hf_sm hind_pair⟩
    refine hce.trans (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [integral_indicator_one hE_mΩ]
    let a0 : Fin 2 := if t % 2 = 0 then 0 else 1
    let rFun : Bool → ℝ := fun b ↦ if a0 = 0 then (if b then 1 else 0) else (if b then 0 else -1)
    let sFun : Bool → Fin 2 := fun b ↦ if b then 1 else 0
    have hr_m : Measurable rFun := measurable_of_finite rFun
    have hs_m : Measurable sFun := measurable_of_finite sFun
    have hmap_r : fairCoinMeasure.map rFun = witnessRewardMeasure a0 := by
      dsimp only [fairCoinMeasure, witnessRewardMeasure]
      rw [Measure.map_add _ _ hr_m, Measure.map_smul _ hr_m.aemeasurable,
        Measure.map_smul _ hr_m.aemeasurable, Measure.map_dirac true, Measure.map_dirac false]
      by_cases ha0 : a0 = 0
      · simp only [ha0, ↓reduceIte, rFun, Bool.false_eq_true]; rw [add_comm]
      · simp only [ha0, ↓reduceIte, rFun, Bool.false_eq_true]; rw [add_comm]
    have hmap_s : fairCoinMeasure.map sFun = witnessNextStateMeasure := by
      dsimp only [fairCoinMeasure, witnessNextStateMeasure]
      rw [Measure.map_add _ _ hs_m, Measure.map_smul _ hs_m.aemeasurable,
        Measure.map_smul _ hs_m.aemeasurable, Measure.map_dirac true, Measure.map_dirac false]
      simp only [sFun, ↓reduceIte, Bool.false_eq_true]; rw [add_comm]
    have hm01 : Measurable[mΩ] (fun ω' : Ω ↦ (ω' (t, 0), ω' (t, 1))) :=
      (@measurable_pi_apply (ℕ × Fin 3) (fun _ ↦ Bool) _ ((t, 0) : ℕ × Fin 3)).prodMk
        (@measurable_pi_apply (ℕ × Fin 3) (fun _ ↦ Bool) _ ((t, 1) : ℕ × Fin 3))
    have hE_eq : E = (fun ω' : Ω ↦ (ω' (t, 0), ω' (t, 1))) ⁻¹'
        ((rFun ⁻¹' B) ×ˢ (sFun ⁻¹' {s'})) := by
      ext ω'; simp [E, R, S_next, rFun, sFun, a, a0]
    have hne : ((t, 0) : ℕ × Fin 3) ≠ (t, 1) := by simp
    have hprod_map := Measure.infinitePi_map_eval_prod
      (P := fun _ : ℕ × Fin 3 ↦ fairCoinMeasure) hne
    rw [hE_eq, measureReal_def,
      ← Measure.map_apply hm01 ((hr_m hB).prod (hs_m (measurableSet_singleton s'))),
      hprod_map, Measure.prod_prod, ENNReal.toReal_mul]
    have ha_const : a t ω = a0 := rfl
    rw [ha_const, witnessKernel, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← hmap_r, ← hmap_s, Measure.map_apply hr_m hB,
      Measure.map_apply hs_m (measurableSet_singleton s')]
  have hmain := thm_3_1_addq_categorical_control witnessTheta strictMono_witnessTheta witnessKernel
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num [witnessTheta]) (by norm_num [witnessTheta]) ℱ hη0_prob hη0B_prob hη0_supp
    hη0B_supp hη0_meas hη0B_meas hs_meas ha_meas hα_meas hα_bdd hα_ns hα_sq hR_meas hR_bdd
    hSn_meas haStar_meas hbStar_meas hupd_meas hβA_meas hβB_meas hβA_bdd hβB_bdd hβ_diff
    hupd_indep hupd_half hlaw
    (fun t ω ↦ isGreedyAction_witnessArgmax _ _) (fun t ω ↦ isGreedyAction_witnessArgmax _ _) hrec
  let πStar : Fin 2 → Fin 2 := fun _ ↦ 0
  have hπ : IsUniqueOptimalPolicy witnessKernel (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) πStar := by
    rw [isUniqueOptimalPolicy_iff]
    intro s0 a0 ha0
    rw [qStar_witnessKernel]
    have ha1 : a0 = 1 := by
      fin_cases a0
      · exact False.elim (ha0 rfl)
      · rfl
    simp [ha1, πStar]
  refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, 2, witnessTheta,
    strictMono_witnessTheta, witnessKernel, isProbabilityMeasure_witnessKernel, (-1), 1, (1 / 2),
    (by norm_num), (by norm_num), (by norm_num [witnessTheta]), (by norm_num [witnessTheta]),
    Ω, mΩ, ℱ, P, hP, s, a, α, R, S_next, aStar, bStar, updA, βA, βB, ηA, ηB, πStar,
    by decide, by decide, by norm_num, hπ, fun _ _ ↦ ⟨rfl, rfl⟩,
    fun ω sa ↦ ⟨hη0_prob ω sa, hη0B_prob ω sa⟩,
    fun ω sa ↦ ⟨hη0_supp ω sa, hη0B_supp ω sa⟩,
    fun sa ↦ ⟨hη0_meas sa, hη0B_meas sa⟩,
    fun t ↦ ⟨hs_meas t, ha_meas t, hα_meas t⟩, hα_bdd,
    fun sa ↦ ⟨hα_ns sa, hα_sq sa⟩,
    fun t ↦ ⟨hR_meas t, hSn_meas t, haStar_meas t, hbStar_meas t, hupd_meas t, hβA_meas t,
      hβB_meas t⟩,
    fun t ω ↦ ⟨hR_bdd t ω, hβA_bdd t ω, hβB_bdd t ω⟩, hβ_diff,
    fun t ↦ ⟨hupd_indep t, hupd_half t⟩, hlaw,
    fun t ω ↦ ⟨isGreedyAction_witnessArgmax _ _, isGreedyAction_witnessArgmax _ _⟩,
    hrec, fun _ _ ↦ ⟨rfl, rfl⟩, hmain.1, ?_⟩
  obtain ⟨ηC, hηC1, hηC2, hηC3, hηC4⟩ := hmain.2 hπ
  exact ⟨ηC, hηC1, hηC2, hηC3, hηC4⟩

end JointRolloutWitness

end Papers.arxiv_2506_19478

end
