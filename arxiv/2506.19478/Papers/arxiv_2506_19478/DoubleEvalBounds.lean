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

public import PaperLib.Probability.FiltrationEnlargement.Basic
public import Papers.arxiv_2506_19478.BoundedCramerKernels

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.ConditionalExpectation

/-!
# ADDQ Step Invariants and Side-Agnostic Conditional Cramér Decomposition

This module proves the measurability, probability-measure, bounded-support, and adaptedness
invariants of `addqStep` recursions together with the side-agnostic conditional Cramér inner-product
bound (`double_eval_side_bounds`) used in Lemma F.4 of `arXiv:2506.19478v1`, under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2506_19478.measurable_eval_discrete`,
  `Papers.arxiv_2506_19478.measurable_convexComb_measure`,
  `Papers.arxiv_2506_19478.measurable_addqTargetMixture`,
  `Papers.arxiv_2506_19478.cramerDistSq_convexComb_left`,
  `Papers.arxiv_2506_19478.addq_policy_eval_invariants`:
  measurability of discrete-index evaluations and convex measure mixtures, Hilbert expansion
  against a fixed target measure, and inductive probability/support/adaptedness invariants for
  `addqStep` recursions.
* `Papers.arxiv_2506_19478.double_eval_side_bounds`:
  side-agnostic Lemma F.4 conditional Cramér inner-product bound obtained by splitting at
  `Π_C(b_{R_t,γ}#η_C(S_{t+1}, A_{t+1}))` and dropping the independent coin σ-algebra.

## Source correspondence

* Appendix F Proof of Lemma F.4 (`\label{lem: double categorical policy evaluation}`,
  `main.tex`, lines 1668–1680, 1913–1964).

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19478

open Convexity MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Discrete-Index Measurability, Convex Mixtures, and ADDQ Step Invariants -/

section Invariants

/-- Evaluating an adapted family `f : Ω → I → α` at a measurable discrete index `g : Ω → I`
preserves measurability. -/
theorem measurable_eval_discrete {Ω I α : Type*} [Countable I]
    [MeasurableSpace I] [MeasurableSingletonClass I]
    {m : MeasurableSpace Ω} {mα : MeasurableSpace α}
    {f : Ω → I → α} {g : Ω → I}
    (hf : ∀ i, Measurable[m] fun ω ↦ f ω i) (hg : Measurable[m] g) :
    Measurable[m] fun ω ↦ f ω (g ω) := by
  intro s hs
  have hpre : (fun ω ↦ f ω (g ω)) ⁻¹' s =
      ⋃ i : I, (g ⁻¹' {i} ∩ (fun ω ↦ f ω i) ⁻¹' s) := by
    ext ω; simp
  rw [hpre]
  exact MeasurableSet.iUnion fun i ↦ (hg (measurableSet_singleton i)).inter (hf i hs)

/-- Measurability of convex combinations of probability measures. -/
theorem measurable_convexComb_measure {Ω : Type*} {m : MeasurableSpace Ω}
    {w : Ω → ℝ} {μ ν : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ ω)] [∀ ω, IsProbabilityMeasure (ν ω)]
    (hw_meas : Measurable[m] w) (hw_bdd : ∀ ω, w ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ : Measurable[m] μ) (hν : Measurable[m] ν) :
    Measurable[m] fun ω ↦ ENNReal.ofReal (1 - w ω) • μ ω + ENNReal.ofReal (w ω) • ν ω := by
  have : ∀ ω, IsProbabilityMeasure
      (ENNReal.ofReal (1 - w ω) • μ ω + ENNReal.ofReal (w ω) • ν ω) := fun ω ↦
    isProbabilityMeasure_convexComb (hw_bdd ω).1 (hw_bdd ω).2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (mα := m)
    (S := Set.range Set.Iic) (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_
  rintro _ ⟨x, rfl⟩
  have hcoe : (fun ω ↦ (ENNReal.ofReal (1 - w ω) • μ ω +
        ENNReal.ofReal (w ω) • ν ω) (Set.Iic x)) =
      fun ω ↦ ENNReal.ofReal (1 - w ω) * μ ω (Set.Iic x) +
        ENNReal.ofReal (w ω) * ν ω (Set.Iic x) := by
    ext ω; simp [add_apply, smul_apply, smul_eq_mul]
  rw [hcoe]
  have h1 : Measurable[m] fun ω ↦ ENNReal.ofReal (1 - w ω) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hw_meas)
  have h2 : Measurable[m] fun ω ↦ ENNReal.ofReal (w ω) :=
    ENNReal.measurable_ofReal.comp hw_meas
  have hm1 : Measurable[m] fun ω ↦ μ ω (Set.Iic x) :=
    (Measure.measurable_coe measurableSet_Iic).comp hμ
  have hm2 : Measurable[m] fun ω ↦ ν ω (Set.Iic x) :=
    (Measure.measurable_coe measurableSet_Iic).comp hν
  exact (h1.mul hm1).add (h2.mul hm2)

/-- Measurability of `ω ↦ addqTargetMixture (β ω) (μ ω) (ν ω)` for probability kernels. -/
theorem measurable_addqTargetMixture {Ω : Type*} {m : MeasurableSpace Ω}
    {β : Ω → ℝ} {μ ν : Ω → Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ ω)] [∀ ω, IsProbabilityMeasure (ν ω)]
    (hβ_meas : Measurable[m] β) (hβ_bdd : ∀ ω, β ω ∈ Set.Icc (0 : ℝ) 1)
    (hμ : Measurable[m] μ) (hν : Measurable[m] ν) :
    Measurable[m] fun ω ↦ addqTargetMixture (β ω) (μ ω) (ν ω) := by
  have heq : (fun ω ↦ addqTargetMixture (β ω) (μ ω) (ν ω)) =
      fun ω ↦ ENNReal.ofReal (1 - (1 - β ω)) • μ ω + ENNReal.ofReal (1 - β ω) • ν ω := by
    ext ω; rw [addqTargetMixture_def]
  rw [heq]
  exact measurable_convexComb_measure (measurable_const.sub hβ_meas)
    (fun ω ↦ ⟨sub_nonneg.mpr (hβ_bdd ω).2, by linarith [(hβ_bdd ω).1]⟩) hμ hν

/-- `addqTargetMixture β μ μ = μ` whenever `β ∈ [0, 1]`. -/
lemma addqTargetMixture_self {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (μ : Measure ℝ) :
    addqTargetMixture β μ μ = μ := by
  rw [addqTargetMixture_eq, ← add_smul, ← ENNReal.ofReal_add hβ₀ (sub_nonneg.mpr hβ₁),
    add_sub_cancel, ENNReal.ofReal_one, one_smul]

/-- Hilbert expansion of `cramerDistSq` for a convex combination on the left against a fixed
probability measure `w`. -/
theorem cramerDistSq_convexComb_left {μ₁ μ₂ w : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure w] (hμ₁ : HasFiniteCramerNorm μ₁)
    (hμ₂ : HasFiniteCramerNorm μ₂) (hw : HasFiniteCramerNorm w) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    cramerDistSq (ENNReal.ofReal (1 - α) • μ₁ + ENNReal.ofReal α • μ₂) w =
      (1 - α) ^ 2 * cramerDistSq μ₁ w + α ^ 2 * cramerDistSq μ₂ w +
        2 * (1 - α) * α * cramerInner μ₁ w μ₂ w := by
  have hw_eq : ENNReal.ofReal (1 - α) • w + ENNReal.ofReal α • w = w := by
    rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel,
      ENNReal.ofReal_one, one_smul]
  have hc := cramerDistSq_convexComb hμ₁ hμ₂ hw hw hα0 hα1
  rwa [hw_eq] at hc

/-- Inductive probability-measure, `[θ 0, θ (Fin.last m)]`-support, and `ℱ t`-measurability
invariants for any coupled `addqStep` recursion with generic `ℱ (t + 1)`-measurable next-action
selectors `aStar, bStar`. -/
theorem addq_policy_eval_invariants {S A : Type*} [Countable S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [Countable A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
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
    (hR_meas : ∀ t, Measurable[ℱ (t + 1)] (R t))
    (hSn_meas : ∀ t, Measurable[ℱ (t + 1)] (S_next t))
    (haStar_meas : ∀ t, Measurable[ℱ (t + 1)] (aStar t))
    (hbStar_meas : ∀ t, Measurable[ℱ (t + 1)] (bStar t))
    (hupd_meas : ∀ t, Measurable[ℱ (t + 1)] (updA t))
    (hβA_meas : ∀ t, Measurable[ℱ (t + 1)] (βA t))
    (hβB_meas : ∀ t, Measurable[ℱ (t + 1)] (βB t))
    (hβA_bdd : ∀ t ω, βA t ω ∈ Set.Icc (0 : ℝ) 1)
    (hβB_bdd : ∀ t ω, βB t ω ∈ Set.Icc (0 : ℝ) 1)
    (hrec : ∀ t ω, (ηA (t + 1) ω, ηB (t + 1) ω) =
      addqStep (categoricalCramerProj θ hθ) (updA t ω) (α t ω (s t ω, a t ω))
        (βA t ω) (βB t ω) γ (R t ω) (ηA t ω) (ηB t ω) (s t ω, a t ω)
        (S_next t ω) (aStar t ω) (bStar t ω)) :
    ∀ t, (∀ ω sa, IsProbabilityMeasure (ηA t ω sa)) ∧
      (∀ ω sa, IsProbabilityMeasure (ηB t ω sa)) ∧
      (∀ ω sa, ηA t ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0) ∧
      (∀ ω sa, ηB t ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0) ∧
      (∀ sa, Measurable[ℱ t] fun ω ↦ ηA t ω sa) ∧
      (∀ sa, Measurable[ℱ t] fun ω ↦ ηB t ω sa) := by
  intro t
  classical
  induction t with
  | zero => exact ⟨hη0A_prob, hη0B_prob, hη0A_supp, hη0B_supp, hη0A_meas, hη0B_meas⟩
  | succ t ih =>
    rcases ih with ⟨hAp, hBp, hAs, hBs, hAm, hBm⟩
    have hηA_eq : ∀ ω sa, ηA (t + 1) ω sa =
        let αA := if updA t ω ∧ sa = (s t ω, a t ω) then α t ω sa else 0
        ENNReal.ofReal (1 - αA) • ηA t ω sa +
          ENNReal.ofReal αA • categoricalCramerProj θ hθ
            (bootstrapPushforward (R t ω) γ
              (addqTargetMixture (βA t ω) (ηA t ω (S_next t ω, aStar t ω))
                (ηB t ω (S_next t ω, aStar t ω)))) := fun ω sa ↦ by
      have hr := congrArg (fun p ↦ p.1 sa) (hrec t ω)
      rw [addqStep_fst_apply] at hr
      dsimp only at hr ⊢
      rcases Bool.dichotomy (updA t ω) with hupd | hupd
      · simp only [hupd, Bool.false_eq_true, false_and, ↓reduceIte] at hr ⊢
        exact hr
      · by_cases hsa : sa = (s t ω, a t ω)
        · simp only [hupd, hsa, and_self, ↓reduceIte] at hr ⊢
          exact hr
        · simp only [hupd, hsa, and_false, ↓reduceIte] at hr ⊢
          exact hr
    have hηB_eq : ∀ ω sa, ηB (t + 1) ω sa =
        let αB := if !updA t ω ∧ sa = (s t ω, a t ω) then α t ω sa else 0
        ENNReal.ofReal (1 - αB) • ηB t ω sa +
          ENNReal.ofReal αB • categoricalCramerProj θ hθ
            (bootstrapPushforward (R t ω) γ
              (addqTargetMixture (βB t ω) (ηB t ω (S_next t ω, bStar t ω))
                (ηA t ω (S_next t ω, bStar t ω)))) := fun ω sa ↦ by
      have hr := congrArg (fun p ↦ p.2 sa) (hrec t ω)
      rw [addqStep_snd_apply] at hr
      dsimp only at hr ⊢
      rcases Bool.dichotomy (updA t ω) with hupd | hupd
      · by_cases hsa : sa = (s t ω, a t ω)
        · simp only [hupd, Bool.not_false, hsa, and_self, ↓reduceIte] at hr ⊢
          exact hr
        · simp only [hupd, Bool.not_false, hsa, and_false, ↓reduceIte] at hr ⊢
          exact hr
      · simp only [hupd, Bool.not_true, Bool.false_eq_true, false_and, ↓reduceIte] at hr ⊢
        exact hr
    have hprob_mixA : ∀ ω, IsProbabilityMeasure (addqTargetMixture (βA t ω)
        (ηA t ω (S_next t ω, aStar t ω)) (ηB t ω (S_next t ω, aStar t ω))) := fun ω ↦
      let _ := hAp ω (S_next t ω, aStar t ω)
      let _ := hBp ω (S_next t ω, aStar t ω)
      isProbabilityMeasure_addqTargetMixture (hβA_bdd t ω).1 (hβA_bdd t ω).2 _ _
    have hprob_mixB : ∀ ω, IsProbabilityMeasure (addqTargetMixture (βB t ω)
        (ηB t ω (S_next t ω, bStar t ω)) (ηA t ω (S_next t ω, bStar t ω))) := fun ω ↦
      let _ := hAp ω (S_next t ω, bStar t ω)
      let _ := hBp ω (S_next t ω, bStar t ω)
      isProbabilityMeasure_addqTargetMixture (hβB_bdd t ω).1 (hβB_bdd t ω).2 _ _
    have hAp1 : ∀ ω sa, IsProbabilityMeasure (ηA (t + 1) ω sa) := fun ω sa ↦ by
      rw [hηA_eq ω sa]
      let _ := hAp ω sa; let _ := hprob_mixA ω
      let αA := if updA t ω ∧ sa = (s t ω, a t ω) then α t ω sa else 0
      have hαA : 0 ≤ αA ∧ αA ≤ 1 := by
        dsimp only [αA]; split_ifs <;> [exact hα_bdd t ω sa; exact ⟨le_rfl, zero_le_one⟩]
      exact isProbabilityMeasure_convexComb hαA.1 hαA.2
    have hBp1 : ∀ ω sa, IsProbabilityMeasure (ηB (t + 1) ω sa) := fun ω sa ↦ by
      rw [hηB_eq ω sa]
      let _ := hBp ω sa; let _ := hprob_mixB ω
      let αB := if !updA t ω ∧ sa = (s t ω, a t ω) then α t ω sa else 0
      have hαB : 0 ≤ αB ∧ αB ≤ 1 := by
        dsimp only [αB]; split_ifs <;> [exact hα_bdd t ω sa; exact ⟨le_rfl, zero_le_one⟩]
      exact isProbabilityMeasure_convexComb hαB.1 hαB.2
    have hAs1 : ∀ ω sa, ηA (t + 1) ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun ω sa ↦ by
      rw [hηA_eq ω sa]
      simp only [add_apply, smul_apply, smul_eq_mul, hAs ω sa, mul_zero, zero_add]
      rw [categoricalCramerProj_def,
        categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _, mul_zero]
    have hBs1 : ∀ ω sa, ηB (t + 1) ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun ω sa ↦ by
      rw [hηB_eq ω sa]
      simp only [add_apply, smul_apply, smul_eq_mul, hBs ω sa, mul_zero, zero_add]
      rw [categoricalCramerProj_def,
        categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _, mul_zero]
    have hle : ℱ t ≤ ℱ (t + 1) := ℱ.mono (Nat.le_succ t)
    have hs1 : Measurable[ℱ (t + 1)] (s t) := (hs_meas t).mono hle le_rfl
    have ha1 : Measurable[ℱ (t + 1)] (a t) := (ha_meas t).mono hle le_rfl
    have hAm1 : ∀ sa, Measurable[ℱ (t + 1)] fun ω ↦ ηA t ω sa :=
      fun sa ↦ (hAm sa).mono hle le_rfl
    have hBm1 : ∀ sa, Measurable[ℱ (t + 1)] fun ω ↦ ηB t ω sa :=
      fun sa ↦ (hBm sa).mono hle le_rfl
    have hSA_A : Measurable[ℱ (t + 1)] fun ω ↦ (S_next t ω, aStar t ω) :=
      (hSn_meas t).prodMk (haStar_meas t)
    have hSA_B : Measurable[ℱ (t + 1)] fun ω ↦ (S_next t ω, bStar t ω) :=
      (hSn_meas t).prodMk (hbStar_meas t)
    have hmA_next : Measurable[ℱ (t + 1)] fun ω ↦
        categoricalCramerProj θ hθ (bootstrapPushforward (R t ω) γ
          (addqTargetMixture (βA t ω) (ηA t ω (S_next t ω, aStar t ω))
            (ηB t ω (S_next t ω, aStar t ω)))) := by
      have : ∀ ω, IsProbabilityMeasure (ηA t ω (S_next t ω, aStar t ω)) := fun ω ↦ hAp ω _
      have : ∀ ω, IsProbabilityMeasure (ηB t ω (S_next t ω, aStar t ω)) := fun ω ↦ hBp ω _
      have : ∀ ω, IsProbabilityMeasure (bootstrapPushforward (R t ω) γ
          (addqTargetMixture (βA t ω) (ηA t ω (S_next t ω, aStar t ω))
            (ηB t ω (S_next t ω, aStar t ω)))) := fun ω ↦
        let _ := hprob_mixA ω; inferInstance
      have h_mix : Measurable[ℱ (t + 1)] fun ω ↦ addqTargetMixture (βA t ω)
          (ηA t ω (S_next t ω, aStar t ω)) (ηB t ω (S_next t ω, aStar t ω)) :=
        measurable_addqTargetMixture (hβA_meas t) (hβA_bdd t)
          (measurable_eval_discrete hAm1 hSA_A) (measurable_eval_discrete hBm1 hSA_A)
      have h_boot : Measurable[ℱ (t + 1)] fun ω ↦ bootstrapPushforward (R t ω) γ
          (addqTargetMixture (βA t ω) (ηA t ω (S_next t ω, aStar t ω))
            (ηB t ω (S_next t ω, aStar t ω))) :=
        @measurable_bootstrapPushforward Ω (ℱ (t + 1)) (R t) γ hγ₀ _ hprob_mixA
          (hR_meas t) h_mix
      exact @measurable_categoricalCramerProj Ω (ℱ (t + 1)) m θ hθ _ _ h_boot
    have hmB_next : Measurable[ℱ (t + 1)] fun ω ↦
        categoricalCramerProj θ hθ (bootstrapPushforward (R t ω) γ
          (addqTargetMixture (βB t ω) (ηB t ω (S_next t ω, bStar t ω))
            (ηA t ω (S_next t ω, bStar t ω)))) := by
      have : ∀ ω, IsProbabilityMeasure (ηA t ω (S_next t ω, bStar t ω)) := fun ω ↦ hAp ω _
      have : ∀ ω, IsProbabilityMeasure (ηB t ω (S_next t ω, bStar t ω)) := fun ω ↦ hBp ω _
      have : ∀ ω, IsProbabilityMeasure (bootstrapPushforward (R t ω) γ
          (addqTargetMixture (βB t ω) (ηB t ω (S_next t ω, bStar t ω))
            (ηA t ω (S_next t ω, bStar t ω)))) := fun ω ↦
        let _ := hprob_mixB ω; inferInstance
      have h_mix : Measurable[ℱ (t + 1)] fun ω ↦ addqTargetMixture (βB t ω)
          (ηB t ω (S_next t ω, bStar t ω)) (ηA t ω (S_next t ω, bStar t ω)) :=
        measurable_addqTargetMixture (hβB_meas t) (hβB_bdd t)
          (measurable_eval_discrete hBm1 hSA_B) (measurable_eval_discrete hAm1 hSA_B)
      have h_boot : Measurable[ℱ (t + 1)] fun ω ↦ bootstrapPushforward (R t ω) γ
          (addqTargetMixture (βB t ω) (ηB t ω (S_next t ω, bStar t ω))
            (ηA t ω (S_next t ω, bStar t ω))) :=
        @measurable_bootstrapPushforward Ω (ℱ (t + 1)) (R t) γ hγ₀ _ hprob_mixB
          (hR_meas t) h_mix
      exact @measurable_categoricalCramerProj Ω (ℱ (t + 1)) m θ hθ _ _ h_boot
    refine ⟨hAp1, hBp1, hAs1, hBs1, fun sa ↦ ?_, fun sa ↦ ?_⟩
    · simp_rw [hηA_eq]
      let αA : Ω → ℝ := fun ω ↦ if updA t ω ∧ sa = (s t ω, a t ω) then α t ω sa else 0
      have hsetA : MeasurableSet[ℱ (t + 1)] {ω | updA t ω ∧ sa = (s t ω, a t ω)} := by
        have heq : {ω | updA t ω ∧ sa = (s t ω, a t ω)} =
            (updA t ⁻¹' {true}) ∩ ((fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff]
          exact and_congr Iff.rfl eq_comm
        rw [heq]
        exact ((hupd_meas t) (measurableSet_singleton true)).inter
          ((hs1.prodMk ha1) (measurableSet_singleton sa))
      have hαA_meas : Measurable[ℱ (t + 1)] αA :=
        Measurable.ite hsetA ((hα_meas t sa).mono hle le_rfl) measurable_const
      have hαA_bdd : ∀ ω, αA ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦ by
        dsimp only [αA]; split_ifs <;> [exact hα_bdd t ω sa; exact ⟨le_rfl, zero_le_one⟩]
      have : ∀ ω, IsProbabilityMeasure (ηA t ω sa) := fun ω ↦ hAp ω sa
      have : ∀ ω, IsProbabilityMeasure (categoricalCramerProj θ hθ
          (bootstrapPushforward (R t ω) γ
            (addqTargetMixture (βA t ω) (ηA t ω (S_next t ω, aStar t ω))
              (ηB t ω (S_next t ω, aStar t ω))))) := fun ω ↦ inferInstance
      exact measurable_convexComb_measure hαA_meas hαA_bdd (hAm1 sa) hmA_next
    · simp_rw [hηB_eq]
      let αB : Ω → ℝ := fun ω ↦ if !updA t ω ∧ sa = (s t ω, a t ω) then α t ω sa else 0
      have hsetB : MeasurableSet[ℱ (t + 1)] {ω | !updA t ω ∧ sa = (s t ω, a t ω)} := by
        have heq : {ω | !updA t ω ∧ sa = (s t ω, a t ω)} =
            (updA t ⁻¹' {false}) ∩ ((fun ω ↦ (s t ω, a t ω)) ⁻¹' {sa}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
            Set.mem_singleton_iff, Bool.not_eq_true']
          exact and_congr Iff.rfl eq_comm
        rw [heq]
        exact ((hupd_meas t) (measurableSet_singleton false)).inter
          ((hs1.prodMk ha1) (measurableSet_singleton sa))
      have hαB_meas : Measurable[ℱ (t + 1)] αB :=
        Measurable.ite hsetB ((hα_meas t sa).mono hle le_rfl) measurable_const
      have hαB_bdd : ∀ ω, αB ω ∈ Set.Icc (0 : ℝ) 1 := fun ω ↦ by
        dsimp only [αB]; split_ifs <;> [exact hα_bdd t ω sa; exact ⟨le_rfl, zero_le_one⟩]
      have : ∀ ω, IsProbabilityMeasure (ηB t ω sa) := fun ω ↦ hBp ω sa
      have : ∀ ω, IsProbabilityMeasure (categoricalCramerProj θ hθ
          (bootstrapPushforward (R t ω) γ
            (addqTargetMixture (βB t ω) (ηB t ω (S_next t ω, bStar t ω))
              (ηA t ω (S_next t ω, bStar t ω))))) := fun ω ↦ inferInstance
      exact measurable_convexComb_measure hαB_meas hαB_bdd (hBm1 sa) hmB_next

end Invariants

/-! ### 2. Side-Agnostic Conditional Cramér-Inner Bound -/

section DoubleEvalBounds

private lemma cdf_dirac_eq_one {a z : ℝ} (h : a ≤ z) : cdf (Measure.dirac a) z = 1 :=
  Measure.cdf_eq_one_of_ae_le _ ((ae_dirac_iff measurableSet_Iic).mpr h)

private lemma cdf_dirac_eq_zero {a z : ℝ} (h : z < a) : cdf (Measure.dirac a) z = 0 :=
  Measure.cdf_eq_zero_of_ae_lt _ ((ae_dirac_iff measurableSet_Ioi).mpr h)

private lemma intervalIntegral_cdf_sub_eq_cramerInner_dirac {m : ℕ} (θ : Fin (m + 1) → ℝ)
    (hθ : StrictMono θ) (i : Fin m) (μ ν : Measure ℝ) :
    (∫ z in θ i.castSucc..θ i.succ, (cdf μ z - cdf ν z)) =
      cramerInner μ ν (Measure.dirac (θ i.castSucc)) (Measure.dirac (θ i.succ)) := by
  have hlt : θ i.castSucc < θ i.succ := hθ i.castSucc_lt_succ
  have hμ := hasFiniteCramerNorm_dirac (θ i.castSucc)
  have hν := hasFiniteCramerNorm_dirac (θ i.succ)
  have hg_int : Integrable (fun z ↦ (cdf μ z - cdf ν z) *
      (cdf (Measure.dirac (θ i.castSucc)) z - cdf (Measure.dirac (θ i.succ)) z)) volume := by
    let g : ℝ → ℝ := fun z ↦ (cdf μ z - cdf ν z) *
      (cdf (Measure.dirac (θ i.castSucc)) z - cdf (Measure.dirac (θ i.succ)) z)
    have hm : Measurable g := ((monotone_cdf _).measurable.sub (monotone_cdf _).measurable).mul
      ((monotone_cdf _).measurable.sub (monotone_cdf _).measurable)
    let _ : IsFiniteMeasure (volume.restrict (Set.Ico (θ i.castSucc) (θ i.succ))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
    refine ((integrable_indicator_iff measurableSet_Ico).mpr
      (integrable_const (μ := volume.restrict (Set.Ico (θ i.castSucc) (θ i.succ))) (2 : ℝ))).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases hz : z ∈ Set.Ico (θ i.castSucc) (θ i.succ)
    · rw [Set.indicator_of_mem hz]
      have h1 : |cdf μ z - cdf ν z| ≤ 2 := abs_le.mpr
        ⟨by linarith [cdf_nonneg μ z, cdf_le_one ν z],
          by linarith [cdf_le_one μ z, cdf_nonneg ν z]⟩
      simpa [g, cdf_dirac_eq_one hz.1, cdf_dirac_eq_zero hz.2] using h1
    · rw [Set.indicator_of_notMem hz]
      rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hz
      have hd : cdf (Measure.dirac (θ i.castSucc)) z - cdf (Measure.dirac (θ i.succ)) z = 0 := by
        rcases hz with hz | hz
        · rw [cdf_dirac_eq_zero hz, cdf_dirac_eq_zero (hz.trans hlt), sub_zero]
        · rw [cdf_dirac_eq_one (hlt.le.trans hz), cdf_dirac_eq_one hz, sub_self]
      simp [hd]
  rw [cramerInner_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ico
    (θ i.castSucc) (θ i.succ))]
  · rw [intervalIntegral.integral_of_le hlt.le, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ico fun z hz ↦ ?_
    rw [cdf_dirac_eq_one hz.1, cdf_dirac_eq_zero hz.2, sub_zero, mul_one]
  · intro z hz
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hz
    rcases hz with hz | hz
    · simp [cdf_dirac_eq_zero hz, cdf_dirac_eq_zero (hz.trans hlt)]
    · simp [cdf_dirac_eq_one (hlt.le.trans hz), cdf_dirac_eq_one hz]

private lemma measurable_supCramerDistSq {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty (S × A)] {m : MeasurableSpace Ω} {a b : ℝ} (hab : a ≤ b)
    {η : Ω → S × A → Measure ℝ} {ηC : S × A → Measure ℝ}
    [∀ ω p, IsProbabilityMeasure (η ω p)] [∀ p, IsProbabilityMeasure (ηC p)]
    (hη_s : ∀ ω p, η ω p (Set.Icc a b)ᶜ = 0) (hC_s : ∀ p, ηC p (Set.Icc a b)ᶜ = 0)
    (hη_m : ∀ p, Measurable[m] fun ω ↦ η ω p) :
    Measurable[m] fun ω ↦ supCramerDistSq (η ω) ηC := by
  have hsq : ∀ p, Measurable[m] fun ω ↦ cramerDistSq (η ω p) (ηC p) := fun p ↦
    measurable_cramerDistSq_of_support_Icc hab (fun ω ↦ hη_s ω p) (fun _ ↦ hC_s p)
      (hη_m p) measurable_const
  simp_rw [supCramerDistSq_of_nonempty]
  have heq : (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty
      fun p ↦ cramerDistSq (η ω p) (ηC p)) =
      Finset.univ.sup' Finset.univ_nonempty fun p ω ↦ cramerDistSq (η ω p) (ηC p) := by
    ext ω
    exact (Finset.sup'_apply (s := (Finset.univ : Finset (S × A))) Finset.univ_nonempty
      (fun p ω ↦ cramerDistSq (η ω p) (ηC p)) ω).symm
  rw [heq]
  exact Finset.measurable_sup' Finset.univ_nonempty (fun p _ ↦ hsq p)

private lemma measurable_categoricalCramerCumWeight {Ω : Type*} {m : MeasurableSpace Ω}
    {mgrid : ℕ} (θ : Fin (mgrid + 1) → ℝ) (hθ : StrictMono θ) (i : Fin mgrid)
    {μ : Ω → Measure ℝ} [∀ ω, IsProbabilityMeasure (μ ω)] (hμ : Measurable[m] μ) :
    Measurable[m] fun ω ↦ categoricalCramerCumWeight θ i (μ ω) := by
  let φ : ℝ → ℝ := fun y ↦ max 0 (θ i.succ - max (θ i.castSucc) y)
  have hφ : Measurable φ := by fun_prop
  have heq : (fun ω ↦ categoricalCramerCumWeight θ i (μ ω)) = fun ω ↦
      (θ i.succ - θ i.castSucc)⁻¹ * (∫⁻ y, ENNReal.ofReal (φ y) ∂μ ω).toReal := by
    ext ω
    have hnn : 0 ≤ᵐ[μ ω] φ := Eventually.of_forall fun y ↦ le_max_left 0 _
    rw [categoricalCramerCumWeight_eq_integral_clamp hθ i (μ ω)]
    change (θ i.succ - θ i.castSucc)⁻¹ * ∫ y, φ y ∂μ ω = _
    rw [integral_eq_lintegral_of_nonneg_ae hnn hφ.aestronglyMeasurable]
  rw [heq]
  exact measurable_const.mul (ENNReal.measurable_toReal.comp
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hφ)).comp hμ))

private lemma measurable_cramerInner_dirac_ite {Ω : Type*} {m : MeasurableSpace Ω}
    {mgrid : ℕ} (θ : Fin (mgrid + 1) → ℝ) (hθ : StrictMono θ) (i : Fin mgrid)
    {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet[m] {ω | p ω})
    {μ : Ω → Measure ℝ} {ν : Measure ℝ}
    [∀ ω, IsProbabilityMeasure (μ ω)] [IsProbabilityMeasure ν]
    (hμ_s : ∀ ω, μ ω (Set.Icc (θ 0) (θ (Fin.last mgrid)))ᶜ = 0)
    (hν_s : ν (Set.Icc (θ 0) (θ (Fin.last mgrid)))ᶜ = 0)
    (hμ_m : Measurable[m] μ) :
    Measurable[m] fun ω ↦ if p ω then
      cramerInner (μ ω) ν (Measure.dirac (θ i.castSucc)) (Measure.dirac (θ i.succ)) else 0 := by
  have hθ_le : θ 0 ≤ θ (Fin.last mgrid) := hθ.monotone (Fin.zero_le _)
  have hdir0 : Measure.dirac (θ i.castSucc) (Set.Icc (θ 0) (θ (Fin.last mgrid)))ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]
    intro hmem; exact hmem ⟨hθ.monotone (Fin.zero_le _), hθ.monotone (Fin.le_last _)⟩
  have hdir1 : Measure.dirac (θ i.succ) (Set.Icc (θ 0) (θ (Fin.last mgrid)))ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, Set.indicator_of_notMem]
    intro hmem; exact hmem ⟨hθ.monotone (Fin.zero_le _), hθ.monotone (Fin.le_last _)⟩
  have hm : Measurable[m] fun ω ↦ cramerInner (μ ω) ν
      (Measure.dirac (θ i.castSucc)) (Measure.dirac (θ i.succ)) :=
    measurable_cramerInner_of_support_Icc hθ_le hμ_s (fun _ ↦ hν_s) (fun _ ↦ hdir0) (fun _ ↦ hdir1)
      hμ_m measurable_const measurable_const measurable_const
  exact Measurable.ite hp hm measurable_const

/-- Side-agnostic Lemma F.4 inner step: splits `cramerInner` at
`μStar := Π_C(b_{R,γ}#ηC(S_next, A_next))`, bounds the discrepancy against `μStar` pointwise by
`√γ * max (supCramerDistSq ηSelf ηC) (supCramerDistSq ηOther ηC)`, and annihilates the
`μStar - ηC` residual conditionally via `condExp_sup_eq_of_indep`, `condExp_comp_rsa_eq`, and
`categoricalCramerCumWeight_distBellmanOp`, without assuming `β` is `m₀`-measurable. -/
theorem double_eval_side_bounds {S A : Type*} [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] [DecidableEq S] [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [DecidableEq A]
    {m : ℕ} (θ : Fin (m + 1) → ℝ) (hθ : StrictMono θ)
    (κ : S → A → Measure (ℝ × S)) [∀ s a, IsProbabilityMeasure (κ s a)] (π : S → PMF A)
    {Rmin Rmax γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hRmin : θ 0 ≤ Rmin / (1 - γ)) (hRmax : Rmax / (1 - γ) ≤ θ (Fin.last m))
    {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm₀ : m₀ ≤ mΩ)
    {s : Ω → S} {a : Ω → A} {R : Ω → ℝ} {S_next : Ω → S} {A_next : Ω → A} {β : Ω → ℝ}
    {ηSelf ηOther : Ω → S × A → Measure ℝ} {ηC : S × A → Measure ℝ}
    (hs : Measurable[m₀] s) (ha : Measurable[m₀] a)
    (hR : Measurable[mΩ] R) (hR_bdd : ∀ ω, R ω ∈ Set.Icc Rmin Rmax)
    (hSn : Measurable[mΩ] S_next) (hAn : Measurable[mΩ] A_next)
    (hβ_meas : Measurable[mΩ] β) (hβ_bdd : ∀ ω, β ω ∈ Set.Icc (0 : ℝ) 1)
    (hSelf_prob : ∀ ω sa, IsProbabilityMeasure (ηSelf ω sa))
    (hOther_prob : ∀ ω sa, IsProbabilityMeasure (ηOther ω sa))
    (hSelf_supp : ∀ ω sa, ηSelf ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hOther_supp : ∀ ω sa, ηOther ω sa (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0)
    (hSelf_meas : ∀ sa, Measurable[m₀] fun ω ↦ ηSelf ω sa)
    (hOther_meas : ∀ sa, Measurable[m₀] fun ω ↦ ηOther ω sa)
    (hηC_fix : projDistBellmanOp θ hθ κ π γ ηC = ηC)
    (hlaw : ∀ (B : Set ℝ) s' a', MeasurableSet B →
      P[Set.indicator {ω | R ω ∈ B ∧ S_next ω = s' ∧ A_next ω = a'} 1 | m₀] =ᵐ[P]
        fun ω ↦ (κ (s ω) (a ω)).real (B ×ˢ {s'}) * (π s' a').toReal)
    {coin : Ω → Bool} (hcoin : Measurable[mΩ] coin)
    (hcoin_indep : Indep
      (m₀ ⊔ MeasurableSpace.comap (fun ω ↦ (R ω, S_next ω, A_next ω)) inferInstance)
      (MeasurableSpace.comap coin inferInstance) P)
    (sa : S × A) :
    let μTarg : Ω → Measure ℝ := fun ω ↦ categoricalCramerProj θ hθ
      (bootstrapPushforward (R ω) γ
        (addqTargetMixture (β ω) (ηSelf ω (S_next ω, A_next ω))
          (ηOther ω (S_next ω, A_next ω))))
    let mEnl : MeasurableSpace Ω := m₀ ⊔ MeasurableSpace.comap coin inferInstance
    (∀ ω, cramerDistSq (μTarg ω) (ηC sa) ≤ θ (Fin.last m) - θ 0 ∧
      |cramerInner (ηSelf ω sa) (ηC sa) (μTarg ω) (ηC sa)| ≤ θ (Fin.last m) - θ 0) ∧
    (∀ᵐ ω ∂P, |P[fun ω' ↦ if sa = (s ω', a ω') then
        cramerInner (ηSelf ω' sa) (ηC sa) (μTarg ω') (ηC sa) else 0 | mEnl] ω| ≤
      Real.sqrt γ * max (supCramerDistSq (ηSelf ω) ηC) (supCramerDistSq (ηOther ω) ηC)) := by
  intro μTarg mEnl
  have _ : Nonempty (S × A) := ⟨sa⟩
  have hmEnl : mEnl ≤ mΩ := sup_le hm₀ hcoin.comap_le
  have hθ_le : θ 0 ≤ θ (Fin.last m) := hθ.monotone (Fin.zero_le _)
  have hηC_eq : ∀ p, ηC p = categoricalCramerProj θ hθ (distBellmanOp κ π γ ηC p) := fun p ↦ by
    have hr := congrFun hηC_fix p
    rw [projDistBellmanOp_def] at hr
    exact hr.symm
  have hηC_prob : ∀ p, IsProbabilityMeasure (ηC p) := fun p ↦ by
    rw [hηC_eq p]; infer_instance
  have hηC_supp : ∀ p, ηC p (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun p ↦ by
    rw [hηC_eq p, categoricalCramerProj_def]
    exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
  have hηC_norm : ∀ p, HasFiniteCramerNorm (ηC p) := fun p ↦
    hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hηC_supp p)
  have hSelf_norm : ∀ ω p, HasFiniteCramerNorm (ηSelf ω p) := fun ω p ↦
    let _ := hSelf_prob ω p
    hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hSelf_supp ω p)
  have hOther_norm : ∀ ω p, HasFiniteCramerNorm (ηOther ω p) := fun ω p ↦
    let _ := hOther_prob ω p
    hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hOther_supp ω p)
  have hTarg_prob : ∀ ω, IsProbabilityMeasure (μTarg ω) := fun ω ↦ by
    let _ := hSelf_prob ω (S_next ω, A_next ω)
    let _ := hOther_prob ω (S_next ω, A_next ω)
    have _ := isProbabilityMeasure_addqTargetMixture (hβ_bdd ω).1 (hβ_bdd ω).2
      (ηSelf ω (S_next ω, A_next ω)) (ηOther ω (S_next ω, A_next ω))
    dsimp only [μTarg]; infer_instance
  have hTarg_supp : ∀ ω, μTarg ω (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun ω ↦ by
    dsimp only [μTarg]; rw [categoricalCramerProj_def]
    exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
  have hTarg_norm : ∀ ω, HasFiniteCramerNorm (μTarg ω) := fun ω ↦
    let _ := hTarg_prob ω
    hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hTarg_supp ω)
  let μStar : Ω → Measure ℝ := fun ω ↦
    categoricalCramerProj θ hθ (bootstrapPushforward (R ω) γ (ηC (S_next ω, A_next ω)))
  have hStar_prob : ∀ ω, IsProbabilityMeasure (μStar ω) := fun ω ↦ by
    let _ := hηC_prob (S_next ω, A_next ω)
    dsimp only [μStar]; infer_instance
  have hStar_supp : ∀ ω, μStar ω (Set.Icc (θ 0) (θ (Fin.last m)))ᶜ = 0 := fun ω ↦ by
    dsimp only [μStar]; rw [categoricalCramerProj_def]
    exact categoricalSupportMeasure_compl_Icc_eq_zero hθ.monotone _
  have hStar_norm : ∀ ω, HasFiniteCramerNorm (μStar ω) := fun ω ↦
    let _ := hStar_prob ω
    hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero (hStar_supp ω)
  have h_unif : ∀ ω, cramerDistSq (μTarg ω) (ηC sa) ≤ θ (Fin.last m) - θ 0 ∧
      |cramerInner (ηSelf ω sa) (ηC sa) (μTarg ω) (ηC sa)| ≤ θ (Fin.last m) - θ 0 := fun ω ↦ by
    let _ := hSelf_prob ω sa
    let _ := hηC_prob sa
    let _ := hTarg_prob ω
    have hsq1 := cramerDistSq_le_of_compl_Icc hθ_le (hTarg_supp ω) (hηC_supp sa)
    have hsq2 := cramerDistSq_le_of_compl_Icc hθ_le (hSelf_supp ω sa) (hηC_supp sa)
    have hcs := abs_cramerInner_le_mul_cramerDist (hSelf_norm ω sa) (hηC_norm sa)
      (hTarg_norm ω) (hηC_norm sa)
    rw [cramerDist_apply, cramerDist_apply] at hcs
    have hmul : Real.sqrt (cramerDistSq (ηSelf ω sa) (ηC sa)) *
        Real.sqrt (cramerDistSq (μTarg ω) (ηC sa)) ≤ θ (Fin.last m) - θ 0 := by
      calc Real.sqrt (cramerDistSq (ηSelf ω sa) (ηC sa)) *
            Real.sqrt (cramerDistSq (μTarg ω) (ηC sa))
          ≤ Real.sqrt (θ (Fin.last m) - θ 0) * Real.sqrt (θ (Fin.last m) - θ 0) :=
            mul_le_mul (Real.sqrt_le_sqrt hsq2) (Real.sqrt_le_sqrt hsq1)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = θ (Fin.last m) - θ 0 := Real.mul_self_sqrt (sub_nonneg.mpr hθ_le)
    exact ⟨hsq1, hcs.trans hmul⟩
  refine ⟨h_unif, ?_⟩
  let M : Ω → ℝ := fun ω ↦
    max (supCramerDistSq (ηSelf ω) ηC) (supCramerDistSq (ηOther ω) ηC)
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ le_max_of_le_left (supCramerDistSq_nonneg _ _)
  have hM_bdd : ∀ ω, M ω ≤ θ (Fin.last m) - θ 0 := fun ω ↦ by
    refine max_le ?_ ?_
    · rw [supCramerDistSq_of_nonempty]
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      let _ := hSelf_prob ω p; let _ := hηC_prob p
      exact cramerDistSq_le_of_compl_Icc hθ_le (hSelf_supp ω p) (hηC_supp p)
    · rw [supCramerDistSq_of_nonempty]
      refine Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ ?_
      let _ := hOther_prob ω p; let _ := hηC_prob p
      exact cramerDistSq_le_of_compl_Icc hθ_le (hOther_supp ω p) (hηC_supp p)
  have hM_meas0 : Measurable[m₀] M := by
    let _ := hSelf_prob
    let _ := hOther_prob
    let _ := hηC_prob
    exact (measurable_supCramerDistSq (m := m₀) hθ_le hSelf_supp hηC_supp hSelf_meas).max
      (measurable_supCramerDistSq (m := m₀) hθ_le hOther_supp hηC_supp hOther_meas)
  have hM_measEnl : StronglyMeasurable[mEnl] M :=
    (hM_meas0.mono (ma' := mEnl) le_sup_left le_rfl).stronglyMeasurable
  have hM_int : Integrable (fun ω ↦ Real.sqrt γ * M ω) P :=
    Integrable.of_bound
      ((hM_meas0.mono (ma' := mΩ) hm₀ le_rfl).const_mul (Real.sqrt γ)).aestronglyMeasurable
      (Real.sqrt γ * (θ (Fin.last m) - θ 0))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg γ) (hM_nn ω))]
        exact mul_le_mul_of_nonneg_left (hM_bdd ω) (Real.sqrt_nonneg γ))
  let term1 : Ω → ℝ := fun ω ↦
    if sa = (s ω, a ω) then cramerInner (ηSelf ω sa) (ηC sa) (μTarg ω) (μStar ω) else 0
  let term2 : Ω → ℝ := fun ω ↦
    if sa = (s ω, a ω) then cramerInner (ηSelf ω sa) (ηC sa) (μStar ω) (ηC sa) else 0
  have hsplit : (fun ω ↦ if sa = (s ω, a ω) then
        cramerInner (ηSelf ω sa) (ηC sa) (μTarg ω) (ηC sa) else 0) =
      fun ω ↦ term1 ω + term2 ω := by
    ext ω; dsimp only [term1, term2]
    by_cases h : sa = (s ω, a ω)
    · simp only [eq_true h, ↓reduceIte]
      exact cramerInner_split_right (hSelf_norm ω sa) (hηC_norm sa) (hTarg_norm ω)
        (hStar_norm ω) (hηC_norm sa)
    · simp only [eq_false h, ↓reduceIte, add_zero]
  have hSA_meas_mΩ : Measurable[mΩ] fun ω ↦ (S_next ω, A_next ω) := hSn.prodMk hAn
  have hTarg_meas_mΩ : Measurable[mΩ] μTarg := by
    have : ∀ ω, IsProbabilityMeasure (ηSelf ω (S_next ω, A_next ω)) := fun ω ↦ hSelf_prob ω _
    have : ∀ ω, IsProbabilityMeasure (ηOther ω (S_next ω, A_next ω)) := fun ω ↦ hOther_prob ω _
    have : ∀ ω, IsProbabilityMeasure (addqTargetMixture (β ω)
        (ηSelf ω (S_next ω, A_next ω)) (ηOther ω (S_next ω, A_next ω))) := fun ω ↦
      isProbabilityMeasure_addqTargetMixture (hβ_bdd ω).1 (hβ_bdd ω).2 _ _
    have : ∀ ω, IsProbabilityMeasure (bootstrapPushforward (R ω) γ
        (addqTargetMixture (β ω) (ηSelf ω (S_next ω, A_next ω))
          (ηOther ω (S_next ω, A_next ω)))) := fun ω ↦ inferInstance
    have h_mix : Measurable[mΩ] fun ω ↦ addqTargetMixture (β ω)
        (ηSelf ω (S_next ω, A_next ω)) (ηOther ω (S_next ω, A_next ω)) :=
      measurable_addqTargetMixture hβ_meas hβ_bdd
        (measurable_eval_discrete (fun p ↦ (hSelf_meas p).mono hm₀ le_rfl) hSA_meas_mΩ)
        (measurable_eval_discrete (fun p ↦ (hOther_meas p).mono hm₀ le_rfl) hSA_meas_mΩ)
    have h_boot : Measurable[mΩ] fun ω ↦ bootstrapPushforward (R ω) γ
        (addqTargetMixture (β ω) (ηSelf ω (S_next ω, A_next ω))
          (ηOther ω (S_next ω, A_next ω))) :=
      measurable_bootstrapPushforward hγ₀ hR h_mix
    exact @measurable_categoricalCramerProj Ω mΩ m θ hθ _ _ h_boot
  have hStar_meas_mΩ : Measurable[mΩ] μStar := by
    have : ∀ ω, IsProbabilityMeasure (ηC (S_next ω, A_next ω)) := fun ω ↦ hηC_prob _
    have : ∀ ω, IsProbabilityMeasure (bootstrapPushforward (R ω) γ
        (ηC (S_next ω, A_next ω))) := fun ω ↦ inferInstance
    have hηC_sa_m : Measurable[mΩ] fun ω ↦ ηC (S_next ω, A_next ω) :=
      (measurable_of_finite (f := ηC)).comp hSA_meas_mΩ
    exact @measurable_categoricalCramerProj Ω mΩ m θ hθ _ _
      (measurable_bootstrapPushforward hγ₀ hR hηC_sa_m)
  have hset_m0 : MeasurableSet[m₀] {ω | sa = (s ω, a ω)} := by
    have heq : {ω | sa = (s ω, a ω)} = (fun ω ↦ (s ω, a ω)) ⁻¹' {sa} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      exact eq_comm
    rw [heq]; exact (hs.prodMk ha) (measurableSet_singleton sa)
  have hterm1_meas : Measurable[mΩ] term1 := by
    have : ∀ ω, IsProbabilityMeasure (ηSelf ω sa) := fun ω ↦ hSelf_prob ω sa
    have : ∀ _ : Ω, IsProbabilityMeasure (ηC sa) := fun _ ↦ hηC_prob sa
    have : ∀ ω, IsProbabilityMeasure (μTarg ω) := fun ω ↦ hTarg_prob ω
    have : ∀ ω, IsProbabilityMeasure (μStar ω) := fun ω ↦ hStar_prob ω
    have hc : Measurable[mΩ] fun ω ↦ cramerInner (ηSelf ω sa) (ηC sa) (μTarg ω) (μStar ω) :=
      measurable_cramerInner_of_support_Icc hθ_le (fun ω ↦ hSelf_supp ω sa)
        (fun _ ↦ hηC_supp sa) hTarg_supp hStar_supp ((hSelf_meas sa).mono hm₀ le_rfl)
        measurable_const hTarg_meas_mΩ hStar_meas_mΩ
    exact Measurable.ite (hm₀ _ hset_m0) hc measurable_const
  have hterm1_bd : ∀ ω, |term1 ω| ≤ Real.sqrt γ * M ω := fun ω ↦ by
    dsimp only [term1]
    by_cases h : sa = (s ω, a ω)
    · simp only [eq_true h, ↓reduceIte]
      let _ := hSelf_prob ω sa; let _ := hηC_prob sa
      let _ := hTarg_prob ω; let _ := hStar_prob ω
      let pNext := (S_next ω, A_next ω)
      let _ := hSelf_prob ω pNext; let _ := hOther_prob ω pNext; let _ := hηC_prob pNext
      have _ := isProbabilityMeasure_addqTargetMixture (hβ_bdd ω).1 (hβ_bdd ω).2
        (ηSelf ω pNext) (ηOther ω pNext)
      have hcs := abs_cramerInner_le_mul_cramerDist (hSelf_norm ω sa) (hηC_norm sa)
        (hTarg_norm ω) (hStar_norm ω)
      have hds1 : cramerDist (ηSelf ω sa) (ηC sa) ≤ Real.sqrt (M ω) := by
        rw [cramerDist_apply]
        exact Real.sqrt_le_sqrt ((cramerDistSq_le_supCramerDistSq (ηSelf ω) ηC sa).trans
          (le_max_left _ _))
      have hds2_sq : cramerDistSq (μTarg ω) (μStar ω) ≤ γ * M ω := by
        have h1 : cramerDistSq (μTarg ω) (μStar ω) ≤ cramerDistSq
            (bootstrapPushforward (R ω) γ
              (addqTargetMixture (β ω) (ηSelf ω pNext) (ηOther ω pNext)))
            (bootstrapPushforward (R ω) γ (ηC pNext)) :=
          cramerDistSq_categoricalCramerProj_le θ hθ
            (hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero
              (bootstrapPushforward_compl_Icc_eq_zero hγ₀ hγ₁ hRmin hRmax (hR_bdd ω)
                (addqTargetMixture_compl_Icc_eq_zero (hSelf_supp ω pNext) (hOther_supp ω pNext))))
            (hasFiniteCramerNorm_of_measure_compl_Icc_eq_zero
              (bootstrapPushforward_compl_Icc_eq_zero hγ₀ hγ₁ hRmin hRmax (hR_bdd ω)
                (hηC_supp pNext)))
        have h2 : cramerDistSq (bootstrapPushforward (R ω) γ
              (addqTargetMixture (β ω) (ηSelf ω pNext) (ηOther ω pNext)))
            (bootstrapPushforward (R ω) γ (ηC pNext)) ≤
            γ * cramerDistSq (addqTargetMixture (β ω) (ηSelf ω pNext) (ηOther ω pNext))
              (ηC pNext) :=
          cramerDistSq_bootstrapPushforward_le (R ω) hγ₀ _ _
        have h3 : cramerDistSq (addqTargetMixture (β ω) (ηSelf ω pNext) (ηOther ω pNext))
            (ηC pNext) ≤ M ω := by
          conv_lhs => rw [← addqTargetMixture_self (hβ_bdd ω).1 (hβ_bdd ω).2 (ηC pNext)]
          refine (cramerDistSq_addqTargetMixture_le (hβ_bdd ω).1 (hβ_bdd ω).2
            (hSelf_norm ω pNext) (hOther_norm ω pNext) (hηC_norm pNext) (hηC_norm pNext)).trans ?_
          have ha1 : cramerDistSq (ηSelf ω pNext) (ηC pNext) ≤ M ω :=
            (cramerDistSq_le_supCramerDistSq (ηSelf ω) ηC pNext).trans (le_max_left _ _)
          have ha2 : cramerDistSq (ηOther ω pNext) (ηC pNext) ≤ M ω :=
            (cramerDistSq_le_supCramerDistSq (ηOther ω) ηC pNext).trans (le_max_right _ _)
          have hlin : β ω * cramerDistSq (ηSelf ω pNext) (ηC pNext) +
              (1 - β ω) * cramerDistSq (ηOther ω pNext) (ηC pNext) ≤
              β ω * M ω + (1 - β ω) * M ω :=
            add_le_add (mul_le_mul_of_nonneg_left ha1 (hβ_bdd ω).1)
              (mul_le_mul_of_nonneg_left ha2 (sub_nonneg.mpr (hβ_bdd ω).2))
          linarith
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hγ₀))
      have hds2 : cramerDist (μTarg ω) (μStar ω) ≤ Real.sqrt (γ * M ω) := by
        rw [cramerDist_apply]; exact Real.sqrt_le_sqrt hds2_sq
      refine hcs.trans
        ((mul_le_mul hds1 hds2 (cramerDist_nonneg _ _) (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [Real.sqrt_mul hγ₀, mul_left_comm, Real.mul_self_sqrt (hM_nn ω)]
    · simp only [eq_false h, ↓reduceIte, abs_zero]
      exact mul_nonneg (Real.sqrt_nonneg γ) (hM_nn ω)
  have hterm1_int : Integrable term1 P :=
    Integrable.of_bound hterm1_meas.aestronglyMeasurable
      (Real.sqrt γ * (θ (Fin.last m) - θ 0)) (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (hterm1_bd ω).trans (mul_le_mul_of_nonneg_left (hM_bdd ω) (Real.sqrt_nonneg γ)))
  have hterm1_cond : ∀ᵐ ω ∂P, |P[term1 | mEnl] ω| ≤ Real.sqrt γ * M ω := by
    have hhi_ae : P[term1 | mEnl] ≤ᵐ[P] P[fun ω ↦ Real.sqrt γ * M ω | mEnl] :=
      condExp_mono hterm1_int hM_int (Eventually.of_forall fun ω ↦ (abs_le.mp (hterm1_bd ω)).2)
    have hlo_ae : P[fun ω ↦ -(Real.sqrt γ * M ω) | mEnl] ≤ᵐ[P] P[term1 | mEnl] :=
      condExp_mono hM_int.neg hterm1_int (Eventually.of_forall fun ω ↦ (abs_le.mp (hterm1_bd ω)).1)
    have hconst_eq : P[fun ω ↦ Real.sqrt γ * M ω | mEnl] =ᵐ[P] fun ω ↦ Real.sqrt γ * M ω :=
      EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable hmEnl (hM_measEnl.const_mul (Real.sqrt γ)) hM_int)
    have hneg_eq : P[fun ω ↦ -(Real.sqrt γ * M ω) | mEnl] =ᵐ[P]
        fun ω ↦ -(Real.sqrt γ * M ω) :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmEnl
        (hM_measEnl.const_mul (Real.sqrt γ)).neg hM_int.neg)
    filter_upwards [hhi_ae, hlo_ae, hconst_eq, hneg_eq] with ω hhi hlo hc hn
    exact abs_le.mpr ⟨hn.symm.trans_le hlo, hhi.trans_eq hc⟩
  let w_i : Fin m → Ω → ℝ := fun i ω ↦ if sa = (s ω, a ω) then
    ∫ z in θ i.castSucc..θ i.succ, (cdf (ηSelf ω sa) z - cdf (ηC sa) z) else 0
  let d_i : Fin m → Ω → ℝ := fun i ω ↦
    categoricalCramerCumWeight θ i (bootstrapPushforward (R ω) γ (ηC (S_next ω, A_next ω))) -
      categoricalCramerCumWeight θ i (distBellmanOp κ π γ ηC (s ω, a ω))
  have hw_eq : ∀ i ω, w_i i ω = if sa = (s ω, a ω) then
      cramerInner (ηSelf ω sa) (ηC sa) (Measure.dirac (θ i.castSucc)) (Measure.dirac (θ i.succ))
      else 0 := fun i ω ↦ by
    dsimp only [w_i]
    congr 1
    exact intervalIntegral_cdf_sub_eq_cramerInner_dirac θ hθ i (ηSelf ω sa) (ηC sa)
  have hw_meas : ∀ i, Measurable[m₀] (w_i i) := fun i ↦ by
    have hw_fun : w_i i = fun ω ↦ if sa = (s ω, a ω) then
        cramerInner (ηSelf ω sa) (ηC sa) (Measure.dirac (θ i.castSucc))
          (Measure.dirac (θ i.succ)) else 0 := funext (hw_eq i)
    rw [hw_fun]
    let _ : ∀ ω, IsProbabilityMeasure (ηSelf ω sa) := fun ω ↦ hSelf_prob ω sa
    let _ : IsProbabilityMeasure (ηC sa) := hηC_prob sa
    exact measurable_cramerInner_dirac_ite (m := m₀) θ hθ i hset_m0
      (fun ω ↦ hSelf_supp ω sa) (hηC_supp sa) (hSelf_meas sa)
  have hw_bdd : ∀ i ω, |w_i i ω| ≤ θ (Fin.last m) - θ 0 := fun i ω ↦ by
    dsimp only [w_i]
    split_ifs with h
    · have hle : θ i.castSucc ≤ θ i.succ := (hθ i.castSucc_lt_succ).le
      rw [intervalIntegral.integral_of_le hle]
      let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (θ i.castSucc) (θ i.succ))) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      calc |∫ z in Set.Ioc (θ i.castSucc) (θ i.succ), (cdf (ηSelf ω sa) z - cdf (ηC sa) z)|
          ≤ ∫ z in Set.Ioc (θ i.castSucc) (θ i.succ), |cdf (ηSelf ω sa) z - cdf (ηC sa) z| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _z in Set.Ioc (θ i.castSucc) (θ i.succ), (1 : ℝ) := by
            refine setIntegral_mono_on ?_
              (integrable_const (μ := volume.restrict (Set.Ioc (θ i.castSucc) (θ i.succ)))
                (1 : ℝ))
              measurableSet_Ioc fun z _ ↦ ?_
            · refine Integrable.of_bound (continuous_abs.measurable.comp
                  ((monotone_cdf _).measurable.sub
                    (monotone_cdf _).measurable)).aestronglyMeasurable
                1 (Eventually.of_forall fun z ↦ ?_)
              rw [Real.norm_eq_abs, abs_abs, abs_le]
              exact ⟨by linarith [cdf_nonneg (ηSelf ω sa) z, cdf_le_one (ηC sa) z],
                by linarith [cdf_le_one (ηSelf ω sa) z, cdf_nonneg (ηC sa) z]⟩
            · rw [abs_le]
              exact ⟨by linarith [cdf_nonneg (ηSelf ω sa) z, cdf_le_one (ηC sa) z],
                by linarith [cdf_le_one (ηSelf ω sa) z, cdf_nonneg (ηC sa) z]⟩
        _ = θ i.succ - θ i.castSucc := by
            rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc,
              max_eq_left (sub_nonneg.mpr hle)]
        _ ≤ θ (Fin.last m) - θ 0 :=
            sub_le_sub (hθ.monotone (Fin.le_last _)) (hθ.monotone (Fin.zero_le _))
    · rw [abs_zero]; exact sub_nonneg.mpr hθ_le
  have hterm2_eq : term2 = fun ω ↦ ∑ i : Fin m, w_i i ω * d_i i ω := by
    ext ω; dsimp only [term2, w_i, d_i]
    by_cases h : sa = (s ω, a ω)
    · simp only [eq_true h, ↓reduceIte]
      let _ := hSelf_prob ω sa; let _ := hStar_prob ω
      have hboot_prob : IsProbabilityMeasure
          (bootstrapPushforward (R ω) γ (ηC (S_next ω, A_next ω))) :=
        let _ := hηC_prob (S_next ω, A_next ω); inferInstance
      have hbell_prob : IsProbabilityMeasure (distBellmanOp κ π γ ηC sa) :=
        let _ := hηC_prob; isProbabilityMeasure_distBellmanOp κ π γ ηC sa
      have hci := cramerInner_categoricalCramerProj_right θ hθ (ηSelf ω sa) (ηC sa)
        (bootstrapPushforward (R ω) γ (ηC (S_next ω, A_next ω))) (distBellmanOp κ π γ ηC sa)
      rw [← hηC_eq sa] at hci
      dsimp only [μStar]
      rw [hci]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← h]
    · simp only [eq_false h, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  have hd_cond : ∀ i : Fin m, P[d_i i | mEnl] =ᵐ[P] 0 := fun i ↦ by
    let φ : ℝ → S → A → ℝ := fun r s' a' ↦
      categoricalCramerCumWeight θ i (bootstrapPushforward r γ (ηC (s', a')))
    let f : Ω → ℝ := fun ω ↦ φ (R ω) (S_next ω) (A_next ω)
    let g : Ω → ℝ := fun ω ↦
      categoricalCramerCumWeight θ i (distBellmanOp κ π γ ηC (s ω, a ω))
    have hφ_meas : ∀ s' a', Measurable fun r ↦ φ r s' a' := fun s' a' ↦ by
      have : ∀ _ : ℝ, IsProbabilityMeasure (ηC (s', a')) := fun _ ↦ hηC_prob (s', a')
      have hbp : Measurable fun r : ℝ ↦ bootstrapPushforward r γ (ηC (s', a')) :=
        measurable_bootstrapPushforward hγ₀ measurable_id measurable_const
      exact measurable_categoricalCramerCumWeight (m := inferInstance) θ hθ i hbp
    have hφ_bdd : ∀ r s' a', |φ r s' a'| ≤ 1 := fun r s' a' ↦ by
      rw [abs_of_nonneg (categoricalCramerCumWeight_nonneg hθ i _)]
      exact categoricalCramerCumWeight_le_one hθ i _
    let mRSA : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω ↦ (R ω, S_next ω, A_next ω)) inferInstance
    have hrsa_m : Measurable[mRSA] fun ω ↦ (R ω, S_next ω, A_next ω) :=
      measurable_iff_comap_le.mpr le_rfl
    have hf_mTrans : StronglyMeasurable[m₀ ⊔ mRSA] f := by
      let Φ : ℝ × S × A → ℝ := fun rsa ↦ φ rsa.1 rsa.2.1 rsa.2.2
      have hΦ : Measurable Φ := by
        have heq : Φ = fun rsa ↦ ∑ s' : S, ∑ a' : A,
            if rsa.2.1 = s' ∧ rsa.2.2 = a' then φ rsa.1 s' a' else 0 := by
          ext ⟨r, s', a'⟩
          dsimp only [Φ]
          rw [Finset.sum_eq_single s' (fun s'' _ hs'' ↦
              Finset.sum_eq_zero fun a'' _ ↦ by simp [hs''.symm])
              (fun hmem ↦ False.elim (hmem (Finset.mem_univ _))),
            Finset.sum_eq_single a' (fun a'' _ ha'' ↦ by simp [ha''.symm])
              (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))]
          simp
        rw [heq]
        refine Finset.measurable_sum _ fun s' _ ↦ Finset.measurable_sum _ fun a' _ ↦ ?_
        exact Measurable.ite
          (((measurable_fst.comp measurable_snd) (measurableSet_singleton s')).inter
            ((measurable_snd.comp measurable_snd) (measurableSet_singleton a')))
          ((hφ_meas s' a').comp measurable_fst) measurable_const
      have hf_eq : f = Φ ∘ fun ω ↦ (R ω, S_next ω, A_next ω) := rfl
      rw [hf_eq]
      exact ((hΦ.comp hrsa_m).mono (ma' := m₀ ⊔ mRSA) le_sup_right le_rfl).stronglyMeasurable
    have hmTrans : m₀ ⊔ mRSA ≤ mΩ :=
      sup_le hm₀ ((hR.prodMk (hSn.prodMk hAn)).comap_le)
    have hf_int : Integrable f P :=
      Integrable.of_bound (hf_mTrans.mono hmTrans).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bdd _ _ _)
    have hg_m0 : StronglyMeasurable[m₀] g :=
      ((measurable_of_finite (f := fun p : S × A ↦
        categoricalCramerCumWeight θ i (distBellmanOp κ π γ ηC p))).comp
        (hs.prodMk ha)).stronglyMeasurable
    have hg_int : Integrable g P :=
      Integrable.of_bound (hg_m0.mono hm₀).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (categoricalCramerCumWeight_nonneg hθ i _)]
          exact categoricalCramerCumWeight_le_one hθ i _)
    have hdrop : P[f | mEnl] =ᵐ[P] P[f | m₀] :=
      condExp_sup_eq_of_indep hcoin_indep le_sup_left hmTrans hcoin.comap_le hf_mTrans hf_int
    have hrsa : P[f | m₀] =ᵐ[P] g := by
      refine (condExp_comp_rsa_eq κ π hm₀ hs ha hR hSn hAn hlaw hφ_meas hφ_bdd).trans
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [g, φ]
      let _ := hηC_prob
      exact (categoricalCramerCumWeight_distBellmanOp θ hθ κ π γ ηC (s ω, a ω) i).symm
    have hg_cond : P[g | mEnl] =ᵐ[P] g :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmEnl (hg_m0.mono le_sup_left) hg_int)
    have hd_sub : P[d_i i | mEnl] =ᵐ[P] P[f | mEnl] - P[g | mEnl] :=
      condExp_sub hf_int hg_int mEnl
    filter_upwards [hd_sub, hdrop, hrsa, hg_cond] with ω h1 h2 h3 h4
    simp only [Pi.zero_apply, Pi.sub_apply] at h1 ⊢
    linarith
  have hdi_int : ∀ i : Fin m, Integrable (d_i i) P := fun i ↦ by
    have hmeas : Measurable[mΩ] (d_i i) := by
      have : ∀ ω, IsProbabilityMeasure (ηC (S_next ω, A_next ω)) := fun ω ↦ hηC_prob _
      have : ∀ ω, IsProbabilityMeasure (bootstrapPushforward (R ω) γ
          (ηC (S_next ω, A_next ω))) := fun ω ↦ inferInstance
      have hηC_sa_m : Measurable[mΩ] fun ω ↦ ηC (S_next ω, A_next ω) :=
        (measurable_of_finite (f := ηC)).comp hSA_meas_mΩ
      have hm1 : Measurable[mΩ] fun ω ↦ categoricalCramerCumWeight θ i
          (bootstrapPushforward (R ω) γ (ηC (S_next ω, A_next ω))) :=
        measurable_categoricalCramerCumWeight (m := mΩ) θ hθ i
          (measurable_bootstrapPushforward hγ₀ hR hηC_sa_m)
      have hm2 : Measurable[mΩ] fun ω ↦
          categoricalCramerCumWeight θ i (distBellmanOp κ π γ ηC (s ω, a ω)) :=
        ((measurable_of_finite (f := fun p : S × A ↦
          categoricalCramerCumWeight θ i (distBellmanOp κ π γ ηC p))).comp
          (hs.prodMk ha)).mono hm₀ le_rfl
      exact hm1.sub hm2
    refine Integrable.of_bound hmeas.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := categoricalCramerCumWeight_nonneg hθ i
      (bootstrapPushforward (R ω) γ (ηC (S_next ω, A_next ω)))
    have h2 := categoricalCramerCumWeight_le_one hθ i
      (bootstrapPushforward (R ω) γ (ηC (S_next ω, A_next ω)))
    have h3 := categoricalCramerCumWeight_nonneg hθ i (distBellmanOp κ π γ ηC (s ω, a ω))
    have h4 := categoricalCramerCumWeight_le_one hθ i (distBellmanOp κ π γ ηC (s ω, a ω))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hw_d_cond : ∀ i : Fin m, P[fun ω ↦ w_i i ω * d_i i ω | mEnl] =ᵐ[P] 0 := fun i ↦ by
    have hwi_mEnl : StronglyMeasurable[mEnl] (w_i i) :=
      ((hw_meas i).mono (ma' := mEnl) le_sup_left le_rfl).stronglyMeasurable
    have hwd_int : Integrable (fun ω ↦ w_i i ω * d_i i ω) P :=
      Integrable.bdd_mul (hdi_int i) (hwi_mEnl.mono hmEnl).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hw_bdd i ω)
    have hpull : P[fun ω ↦ w_i i ω * d_i i ω | mEnl] =ᵐ[P] fun ω ↦ w_i i ω * P[d_i i | mEnl] ω :=
      condExp_mul_of_stronglyMeasurable_left hwi_mEnl hwd_int (hdi_int i)
    filter_upwards [hpull, hd_cond i] with ω h1 h2
    simp only [Pi.zero_apply] at h2 ⊢
    rw [h1, h2, mul_zero]
  have hterm2_int : ∀ i : Fin m, Integrable (fun ω ↦ w_i i ω * d_i i ω) P := fun i ↦ by
    have hwi_mΩ : StronglyMeasurable[mΩ] (w_i i) :=
      ((hw_meas i).mono (ma' := mΩ) hm₀ le_rfl).stronglyMeasurable
    exact Integrable.bdd_mul (hdi_int i) hwi_mΩ.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hw_bdd i ω)
  have hterm2_cond : P[term2 | mEnl] =ᵐ[P] 0 := by
    have hsum_fn : (fun ω ↦ ∑ i : Fin m, w_i i ω * d_i i ω) =
        ∑ i : Fin m, fun ω ↦ w_i i ω * d_i i ω := by
      ext ω; simp [Finset.sum_apply]
    rw [hterm2_eq, hsum_fn]
    have hsum : P[∑ i : Fin m, fun ω ↦ w_i i ω * d_i i ω | mEnl] =ᵐ[P]
        ∑ i : Fin m, P[fun ω ↦ w_i i ω * d_i i ω | mEnl] :=
      condExp_finsetSum (s := Finset.univ) (fun i _ ↦ hterm2_int i) mEnl
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin m, P[fun ω' ↦ w_i i ω' * d_i i ω' | mEnl] ω = 0 :=
      ae_all_iff.mpr hw_d_cond
    filter_upwards [hsum, hall] with ω h1 h2
    simp only [Pi.zero_apply]
    rw [h1, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ h2 i
  have hterm2_all_int : Integrable term2 P := by
    rw [hterm2_eq]; exact integrable_finsetSum _ fun i _ ↦ hterm2_int i
  have hsum_cond :
      P[fun ω ↦ term1 ω + term2 ω | mEnl] =ᵐ[P] P[term1 | mEnl] + P[term2 | mEnl] :=
    condExp_add hterm1_int hterm2_all_int mEnl
  filter_upwards [hterm1_cond, hterm2_cond, hsum_cond] with ω h1 h2 h3
  rw [hsplit]
  simp only [Pi.add_apply, Pi.zero_apply] at h2 h3
  rw [h3, h2, add_zero]
  exact h1

end DoubleEvalBounds

end Papers.arxiv_2506_19478

end
