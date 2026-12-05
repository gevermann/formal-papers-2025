module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth O. Roberts, Jeffrey S. Rosenthal,
   "Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms",
   arXiv:2501.16506, https://arxiv.org/abs/2501.16506. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16506.RegenerativePath

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Independence and Marginal Laws of Regenerative Cycle Blocks

This module proves that under `dbdRegenMeasure ν₀ A B C`, the cycle blocks
`dbdRegenCycle n ω = (G_n, H_n, E_{n,·}, F_{n,·})` are i.i.d. (`iIndepFun_dbdRegenCycle`,
`identDistrib_dbdRegenCycle`) and derives the marginal laws and independence of the geometric
excursion waiting times `dbdRegenG` and `dbdRegenH` and conditional step rows `dbdRegenE` and
`dbdRegenF`.

## Main declarations

* `Papers.«arxiv-2501.16506».DbdCycleBlock`, `Papers.«arxiv-2501.16506».dbdRegenCycle`,
  `Papers.«arxiv-2501.16506».measurable_dbdRegenCycle`: cycle-block extraction and measurability.
* `Papers.«arxiv-2501.16506».dbdCycleBlockMeasure`,
  `Papers.«arxiv-2501.16506».hasLaw_dbdRegenCycle`,
  `Papers.«arxiv-2501.16506».iIndepFun_dbdRegenCycle`,
  `Papers.«arxiv-2501.16506».identDistrib_dbdRegenCycle`: i.i.d. structure of full cycle blocks.
* `Papers.«arxiv-2501.16506».hasLaw_dbdRegenG`, `Papers.«arxiv-2501.16506».hasLaw_dbdRegenH`,
  `Papers.«arxiv-2501.16506».iIndepFun_dbdRegenG`, `Papers.«arxiv-2501.16506».iIndepFun_dbdRegenH`:
  geometric laws and mutual independence of excursion lengths.

## Source correspondence

* `nonrevtemp.tex`, Section 6 (`\label{sec-proof}`, lines
  805–865): independence and identical distribution of `(G_n, H_n, E_{n,·}, F_{n,·})`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2501_16506

/-- Full cycle block `(G_n, H_n, E_{n,·}, F_{n,·})` on `DbdRegenOmega`. -/
abbrev DbdCycleBlock := ℕ × ℕ × (ℕ → ℤ) × (ℕ → ℤ)

/-- Extracts the `n`-th cycle block `(G_n, H_n, E_{n,·}, F_{n,·})` from `ω : DbdRegenOmega`. -/
def dbdRegenCycle (n : ℕ) (ω : DbdRegenOmega) : DbdCycleBlock :=
  (dbdRegenG ω n, dbdRegenH ω n, dbdRegenE ω n, dbdRegenF ω n)

/-- Definitional expansion of `dbdRegenCycle`. -/
theorem dbdRegenCycle_def (n : ℕ) (ω : DbdRegenOmega) :
    dbdRegenCycle n ω = (dbdRegenG ω n, dbdRegenH ω n, dbdRegenE ω n, dbdRegenF ω n) := by
  rw [dbdRegenCycle]

theorem measurable_dbdRegenCycle (n : ℕ) : Measurable (dbdRegenCycle n) := by
  refine (measurable_dbdRegenG n).prodMk ((measurable_dbdRegenH n).prodMk
    ((measurable_pi_iff.2 fun i ↦ measurable_dbdRegenE n i).prodMk
      (measurable_pi_iff.2 fun i ↦ measurable_dbdRegenF n i)))

/-- Product law of a single regenerative cycle block `DbdCycleBlock`. -/
def dbdCycleBlockMeasure (A B C : ℝ≥0) : Measure DbdCycleBlock :=
  (geometricMeasure (dbdStopProb C)).prod ((geometricMeasure (dbdStopProb C)).prod
    ((Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C).prod
      (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)))

/-- Definitional expansion of `dbdCycleBlockMeasure`. -/
theorem dbdCycleBlockMeasure_def (A B C : ℝ≥0) :
    dbdCycleBlockMeasure A B C =
      (geometricMeasure (dbdStopProb C)).prod ((geometricMeasure (dbdStopProb C)).prod
        ((Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C).prod
          (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C))) := by
  rw [dbdCycleBlockMeasure]

instance instIsProbabilityMeasureDbdCycleBlock (A B C : ℝ≥0) :
    IsProbabilityMeasure (dbdCycleBlockMeasure A B C) := by
  unfold dbdCycleBlockMeasure; infer_instance

/-- Under `dbdRegenMeasure ν₀ A B C`, each cycle block `dbdRegenCycle n` has law
`dbdCycleBlockMeasure A B C`. -/
theorem hasLaw_dbdRegenCycle (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) (n : ℕ) :
    HasLaw (dbdRegenCycle n) (dbdCycleBlockMeasure A B C) (dbdRegenMeasure ν₀ A B C) := by
  have hm : Measurable (dbdRegenCycle n) := measurable_dbdRegenCycle n
  refine ⟨hm.aemeasurable, ?_⟩
  let Q : Measure ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ)) :=
    (dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
      ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C)))
  have hQ_snd : (dbdRegenMeasure ν₀ A B C).map Prod.snd = Q := by
    rw [dbdRegenMeasure_def]
    exact Measure.snd_prod
  let proj : ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ)) → DbdCycleBlock :=
    fun q ↦ (q.1 n, q.2.1 n, q.2.2.1 n, q.2.2.2 n)
  have hproj_eq : proj = Prod.map (fun f : ℕ → ℕ ↦ f n)
      (Prod.map (fun f : ℕ → ℕ ↦ f n)
        (Prod.map (fun f : ℕ → ℕ → ℤ ↦ f n) (fun f : ℕ → ℕ → ℤ ↦ f n))) := rfl
  have hf_eq : dbdRegenCycle n = proj ∘ Prod.snd := rfl
  have hm_sub : Measurable proj :=
    ((measurable_pi_apply n).comp measurable_fst).prodMk
      (((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).prodMk
        (((measurable_pi_apply n).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          ((measurable_pi_apply n).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  rw [hf_eq, ← Measure.map_map hm_sub measurable_snd, hQ_snd]
  dsimp only [Q]
  have hm1 : Measurable (fun f : ℕ → ℕ ↦ f n) := measurable_pi_apply n
  have hm2 : Measurable (fun f : ℕ → ℕ → ℤ ↦ f n) := measurable_pi_apply n
  have hpm1 : ((dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
      ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C)))).map proj =
      ((dbdGeomSeqMeasure C).map fun f : ℕ → ℕ ↦ f n).prod
        ((((dbdGeomSeqMeasure C).prod
            ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C))).map
          (Prod.map (fun f : ℕ → ℕ ↦ f n) (Prod.map (fun f : ℕ → ℕ → ℤ ↦ f n)
            (fun f : ℕ → ℕ → ℤ ↦ f n))))) := by
    rw [hproj_eq]
    exact (Measure.map_prod_map _ _ hm1 (hm1.prodMap (hm2.prodMap hm2))).symm
  have hpm2 :
      (((dbdGeomSeqMeasure C).prod
          ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C))).map
        (Prod.map (fun f : ℕ → ℕ ↦ f n) (Prod.map (fun f : ℕ → ℕ → ℤ ↦ f n)
          (fun f : ℕ → ℕ → ℤ ↦ f n)))) =
      ((dbdGeomSeqMeasure C).map fun f : ℕ → ℕ ↦ f n).prod
        (((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C)).map
          (Prod.map (fun f : ℕ → ℕ → ℤ ↦ f n) (fun f : ℕ → ℕ → ℤ ↦ f n))) :=
    (Measure.map_prod_map _ _ hm1 (hm2.prodMap hm2)).symm
  have hpm3 : ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C)).map
        (Prod.map (fun f : ℕ → ℕ → ℤ ↦ f n) (fun f : ℕ → ℕ → ℤ ↦ f n)) =
      ((dbdStepMatMeasure A B C).map fun f : ℕ → ℕ → ℤ ↦ f n).prod
        ((dbdStepMatMeasure A B C).map fun f : ℕ → ℕ → ℤ ↦ f n) :=
    (Measure.map_prod_map _ _ hm2 hm2).symm
  rw [hpm1, hpm2, hpm3, dbdGeomSeqMeasure_def, dbdStepMatMeasure_def,
    (measurePreserving_eval_infinitePi _ n).map_eq,
    (measurePreserving_eval_infinitePi _ n).map_eq]
  rfl

private lemma map_prod_interchange {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod ν₁).prod (μ₂.prod ν₂)).map
        (fun p : (α₁ × β₁) × (α₂ × β₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) =
      (μ₁.prod μ₂).prod (ν₁.prod ν₂) := by
  let swap₂ : (α₁ × β₁) × (α₂ × β₂) → (α₁ × α₂) × (β₁ × β₂) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hswap : Measurable swap₂ := by fun_prop
  symm
  refine Measure.prod_eq fun SA SB hSA hSB ↦ ?_
  rw [Measure.map_apply hswap (hSA.prod hSB)]
  let fA : α₁ × α₂ → ℝ≥0∞ := SA.indicator 1
  let fB : β₁ × β₂ → ℝ≥0∞ := SB.indicator 1
  have hfA : Measurable fA := (measurable_indicator_const_iff 1).2 hSA
  have hfB : Measurable fB := (measurable_indicator_const_iff 1).2 hSB
  have hfn : ∀ p : (α₁ × β₁) × (α₂ × β₂),
      (swap₂ ⁻¹' (SA ×ˢ SB)).indicator (1 : (α₁ × β₁) × (α₂ × β₂) → ℝ≥0∞) p =
        fA (p.1.1, p.2.1) * fB (p.1.2, p.2.2) := fun p ↦ by
    by_cases h1 : (p.1.1, p.2.1) ∈ SA <;> by_cases h2 : (p.1.2, p.2.2) ∈ SB <;>
      simp [swap₂, fA, fB, h1, h2]
  rw [← lintegral_indicator_one ((hSA.prod hSB).preimage hswap), lintegral_congr hfn,
    lintegral_prod _ (by fun_prop)]
  have hin : ∀ p₁ : α₁ × β₁,
      (∫⁻ p₂ : α₂ × β₂, fA (p₁.1, p₂.1) * fB (p₁.2, p₂.2) ∂(μ₂.prod ν₂)) =
        (∫⁻ x₂, fA (p₁.1, x₂) ∂μ₂) * (∫⁻ y₂, fB (p₁.2, y₂) ∂ν₂) := fun p₁ ↦ by
    rw [lintegral_prod _ (by fun_prop)]
    have h₁ : ∀ x₂ : α₂, (∫⁻ y₂ : β₂, fA (p₁.1, x₂) * fB (p₁.2, y₂) ∂ν₂) =
        fA (p₁.1, x₂) * ∫⁻ y₂, fB (p₁.2, y₂) ∂ν₂ := fun x₂ ↦
      lintegral_const_mul _ (hfB.comp measurable_prodMk_left)
    simp_rw [h₁]
    exact lintegral_mul_const _ (hfA.comp measurable_prodMk_left)
  simp_rw [hin]
  let ΦA : α₁ → ℝ≥0∞ := fun x₁ ↦ ∫⁻ x₂, fA (x₁, x₂) ∂μ₂
  let ΦB : β₁ → ℝ≥0∞ := fun y₁ ↦ ∫⁻ y₂, fB (y₁, y₂) ∂ν₂
  have hΦA : Measurable ΦA := hfA.lintegral_prod_right'
  have hΦB : Measurable ΦB := hfB.lintegral_prod_right'
  change ∫⁻ x : α₁ × β₁, ΦA x.1 * ΦB x.2 ∂(μ₁.prod ν₁) = _
  rw [lintegral_prod _ (by fun_prop)]
  have hin₁ : ∀ x₁ : α₁, (∫⁻ y₁ : β₁, ΦA x₁ * ΦB y₁ ∂ν₁) = ΦA x₁ * ∫⁻ y₁, ΦB y₁ ∂ν₁ :=
    fun x₁ ↦ lintegral_const_mul _ hΦB
  simp_rw [hin₁]
  rw [lintegral_mul_const _ hΦA,
    ← lintegral_prod _ hfA.aemeasurable, ← lintegral_prod _ hfB.aemeasurable,
    lintegral_indicator_one hSA, lintegral_indicator_one hSB]

private lemma dbdRegenCycle_map_eq_infinitePi (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀]
    (A B C : ℝ≥0) :
    (dbdRegenMeasure ν₀ A B C).map (fun ω n ↦ dbdRegenCycle n ω) =
      Measure.infinitePi (fun _ : ℕ ↦ dbdCycleBlockMeasure A B C) := by
  let Ψ : DbdRegenOmega → ℕ → DbdCycleBlock := fun ω n ↦ dbdRegenCycle n ω
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun n ↦ measurable_dbdRegenCycle n
  refine Measure.eq_infinitePi _ fun s U hU ↦ ?_
  rw [Measure.map_apply hΨ (MeasurableSet.pi s.countable_toSet fun i _ ↦ hU i)]
  have hpre_eq : (Ψ ⁻¹' (Set.pi (s : Set ℕ) U)) = Set.univ ×ˢ
      {q : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) |
        ∀ n ∈ s, (q.1 n, q.2.1 n, q.2.2.1 n, q.2.2.2 n) ∈ U n} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      Set.mem_ofPred_eq, true_and]
    rfl
  rw [hpre_eq, dbdRegenMeasure_def, Measure.prod_prod, measure_univ, one_mul]
  have hind_s : ∀ t : Finset ℕ, ∀ (V : ℕ → Set DbdCycleBlock), (∀ n, MeasurableSet (V n)) →
      ((dbdGeomSeqMeasure C).prod ((dbdGeomSeqMeasure C).prod
        ((dbdStepMatMeasure A B C).prod (dbdStepMatMeasure A B C))))
        {q | ∀ n ∈ t, (q.1 n, q.2.1 n, q.2.2.1 n, q.2.2.2 n) ∈ V n} =
      ∏ n ∈ t, dbdCycleBlockMeasure A B C (V n) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      intro V _
      simp
    | @insert a t hat ih =>
      intro V hV
      have hm_U : ∀ n, Measurable (fun q : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) ↦
          (q.1 n, q.2.1 n, q.2.2.1 n, q.2.2.2 n)) := fun n ↦
        ((measurable_pi_apply n).comp measurable_fst).prodMk
          (((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).prodMk
            (((measurable_pi_apply n).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
              ((measurable_pi_apply n).comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      let Q₁ := dbdGeomSeqMeasure C
      let Q₂ := dbdGeomSeqMeasure C
      let Q₃ := dbdStepMatMeasure A B C
      let Q₄ := dbdStepMatMeasure A B C
      let Qall := Q₁.prod (Q₂.prod (Q₃.prod Q₄))
      have hsplit_g : IndepFun (fun g : ℕ → ℕ ↦ g a)
          (fun g : ℕ → ℕ ↦ ({a}ᶜ : Set ℕ).domRestrict g) (dbdGeomSeqMeasure C) := by
        rw [dbdGeomSeqMeasure_def]
        have hdisj : Disjoint ({a} : Set ℕ) ({a}ᶜ : Set ℕ) := disjoint_compl_right
        have hi := TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : ℕ ↦ geometricMeasure (dbdStopProb C)) hdisj
        exact hi.comp (measurable_pi_apply ⟨a, rfl⟩) measurable_id
      have hsplit_e : IndepFun (fun e : ℕ → ℕ → ℤ ↦ e a)
          (fun e : ℕ → ℕ → ℤ ↦ ({a}ᶜ : Set ℕ).domRestrict e) (dbdStepMatMeasure A B C) := by
        rw [dbdStepMatMeasure_def]
        have hdisj : Disjoint ({a} : Set ℕ) ({a}ᶜ : Set ℕ) := disjoint_compl_right
        have hi := TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : ℕ ↦ Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C) hdisj
        exact hi.comp (measurable_pi_apply ⟨a, rfl⟩) measurable_id
      let restMap : ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ)) →
          (({a}ᶜ : Set ℕ) → ℕ) × (({a}ᶜ : Set ℕ) → ℕ) ×
          (({a}ᶜ : Set ℕ) → ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ) :=
        fun q ↦ (({a}ᶜ : Set ℕ).domRestrict q.1, ({a}ᶜ : Set ℕ).domRestrict q.2.1,
          ({a}ᶜ : Set ℕ).domRestrict q.2.2.1, ({a}ᶜ : Set ℕ).domRestrict q.2.2.2)
      have hrest_meas : Measurable restMap := by
        refine (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.1).comp measurable_fst).prodMk ?_
        refine (measurable_pi_iff.2 fun i ↦
          (measurable_pi_apply i.1).comp (measurable_fst.comp measurable_snd)).prodMk ?_
        refine (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.1).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk ?_
        exact measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.1).comp
          (measurable_snd.comp (measurable_snd.comp measurable_snd))
      have hi1 : Q₁.map (fun g ↦ (g a, ({a}ᶜ : Set ℕ).domRestrict g)) =
          (Q₁.map (fun g ↦ g a)).prod (Q₁.map (fun g ↦ ({a}ᶜ : Set ℕ).domRestrict g)) :=
        (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
          (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).aemeasurable).1 hsplit_g
      have hi3 : Q₃.map (fun e ↦ (e a, ({a}ᶜ : Set ℕ).domRestrict e)) =
          (Q₃.map (fun e ↦ e a)).prod (Q₃.map (fun e ↦ ({a}ᶜ : Set ℕ).domRestrict e)) :=
        (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
          (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1).aemeasurable).1 hsplit_e
      have hindep_prod : IndepFun
          (fun q : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) ↦
            (q.1 a, q.2.1 a, q.2.2.1 a, q.2.2.2 a))
          restMap Qall := by
        rw [indepFun_iff_map_prod_eq_prod_map_map (hm_U a).aemeasurable hrest_meas.aemeasurable]
        let pair1 : (ℕ → ℕ) → ℕ × (({a}ᶜ : Set ℕ) → ℕ) :=
          fun g ↦ (g a, ({a}ᶜ : Set ℕ).domRestrict g)
        let pair3 : (ℕ → ℕ → ℤ) → (ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ) :=
          fun e ↦ (e a, ({a}ᶜ : Set ℕ).domRestrict e)
        let splitAll : ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ)) →
            (ℕ × (({a}ᶜ : Set ℕ) → ℕ)) × (ℕ × (({a}ᶜ : Set ℕ) → ℕ)) ×
            ((ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ)) × ((ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ)) :=
          fun q ↦ (pair1 q.1, pair1 q.2.1, pair3 q.2.2.1, pair3 q.2.2.2)
        let M1 := Q₁.map (fun g : ℕ → ℕ ↦ g a)
        let R1 := Q₁.map (({a}ᶜ : Set ℕ).domRestrict)
        let M2 := Q₂.map (fun g : ℕ → ℕ ↦ g a)
        let R2 := Q₂.map (({a}ᶜ : Set ℕ).domRestrict)
        let M3 := Q₃.map (fun e : ℕ → ℕ → ℤ ↦ e a)
        let R3 := Q₃.map (({a}ᶜ : Set ℕ).domRestrict)
        let M4 := Q₄.map (fun e : ℕ → ℕ → ℤ ↦ e a)
        let R4 := Q₄.map (({a}ᶜ : Set ℕ).domRestrict)
        have hp1m : Measurable pair1 :=
          (measurable_pi_apply a).prodMk (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
        have hp3m : Measurable pair3 :=
          (measurable_pi_apply a).prodMk (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
        have hsAm : Measurable splitAll := hp1m.prodMap (hp1m.prodMap (hp3m.prodMap hp3m))
        let s34 : ((ℕ → ℤ) × (↑({a}ᶜ : Set ℕ) → ℕ → ℤ)) ×
              ((ℕ → ℤ) × (↑({a}ᶜ : Set ℕ) → ℕ → ℤ)) →
            ((ℕ → ℤ) × (ℕ → ℤ)) ×
              ((↑({a}ᶜ : Set ℕ) → ℕ → ℤ) × (↑({a}ᶜ : Set ℕ) → ℕ → ℤ)) :=
          fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        let s234 : (ℕ × (↑({a}ᶜ : Set ℕ) → ℕ)) ×
              (((ℕ → ℤ) × (ℕ → ℤ)) ×
                ((↑({a}ᶜ : Set ℕ) → ℕ → ℤ) × (↑({a}ᶜ : Set ℕ) → ℕ → ℤ))) →
            (ℕ × (ℕ → ℤ) × (ℕ → ℤ)) ×
              ((↑({a}ᶜ : Set ℕ) → ℕ) ×
                (↑({a}ᶜ : Set ℕ) → ℕ → ℤ) × (↑({a}ᶜ : Set ℕ) → ℕ → ℤ)) :=
          fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        let s1234 : (ℕ × (↑({a}ᶜ : Set ℕ) → ℕ)) ×
              ((ℕ × (ℕ → ℤ) × (ℕ → ℤ)) ×
                ((↑({a}ᶜ : Set ℕ) → ℕ) ×
                  (↑({a}ᶜ : Set ℕ) → ℕ → ℤ) × (↑({a}ᶜ : Set ℕ) → ℕ → ℤ))) →
            DbdCycleBlock ×
              ((↑({a}ᶜ : Set ℕ) → ℕ) × (↑({a}ᶜ : Set ℕ) → ℕ) ×
                (↑({a}ᶜ : Set ℕ) → ℕ → ℤ) × (↑({a}ᶜ : Set ℕ) → ℕ → ℤ)) :=
          fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
        let combine : (ℕ × (({a}ᶜ : Set ℕ) → ℕ)) × (ℕ × (({a}ᶜ : Set ℕ) → ℕ)) ×
            ((ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ)) × ((ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ)) →
            DbdCycleBlock × ((({a}ᶜ : Set ℕ) → ℕ) × (({a}ᶜ : Set ℕ) → ℕ) ×
              (({a}ᶜ : Set ℕ) → ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ)) :=
          s1234 ∘ Prod.map id s234 ∘ Prod.map id (Prod.map id s34)
        have hs34 : Measurable s34 := by fun_prop
        have hs234 : Measurable s234 := by fun_prop
        have hs1234 : Measurable s1234 := by fun_prop
        have hcomp_eq : (fun q ↦ ((q.1 a, q.2.1 a, q.2.2.1 a, q.2.2.2 a), restMap q)) =
            combine ∘ splitAll := rfl
        have hQsplit : Qall.map splitAll =
            (M1.prod R1).prod ((M2.prod R2).prod ((M3.prod R3).prod (M4.prod R4))) := by
          dsimp only [Qall, M1, R1, M2, R2, M3, R3, M4, R4]
          change ((Q₁.prod (Q₂.prod (Q₃.prod Q₄))).map
              (Prod.map pair1 (Prod.map pair1 (Prod.map pair3 pair3)))) = _
          rw [← Measure.map_prod_map Q₁ (Q₂.prod (Q₃.prod Q₄)) hp1m
              (hp1m.prodMap (hp3m.prodMap hp3m)),
            ← Measure.map_prod_map Q₂ (Q₃.prod Q₄) hp1m (hp3m.prodMap hp3m),
            ← Measure.map_prod_map Q₃ Q₄ hp3m hp3m, hi1, hi3]
        have hmap_comb :
            ((M1.prod R1).prod ((M2.prod R2).prod ((M3.prod R3).prod (M4.prod R4)))).map
              combine =
            (M1.prod (M2.prod (M3.prod M4))).prod (R1.prod (R2.prod (R3.prod R4))) := by
          have hstep34 :
              ((M1.prod R1).prod ((M2.prod R2).prod ((M3.prod R3).prod (M4.prod R4)))).map
                (Prod.map id (Prod.map id s34)) =
              (M1.prod R1).prod ((M2.prod R2).prod ((M3.prod M4).prod (R3.prod R4))) := by
            rw [← Measure.map_prod_map (M1.prod R1)
              ((M2.prod R2).prod ((M3.prod R3).prod (M4.prod R4))) measurable_id
              (measurable_id.prodMap hs34), Measure.map_id,
              ← Measure.map_prod_map (M2.prod R2) ((M3.prod R3).prod (M4.prod R4))
              measurable_id hs34, Measure.map_id, map_prod_interchange M3 R3 M4 R4]
          have hstep234 :
              ((M1.prod R1).prod ((M2.prod R2).prod ((M3.prod M4).prod (R3.prod R4)))).map
                (Prod.map id s234) =
              (M1.prod R1).prod ((M2.prod (M3.prod M4)).prod (R2.prod (R3.prod R4))) := by
            rw [← Measure.map_prod_map (M1.prod R1)
              ((M2.prod R2).prod ((M3.prod M4).prod (R3.prod R4))) measurable_id hs234,
              Measure.map_id, map_prod_interchange M2 R2 (M3.prod M4) (R3.prod R4)]
          have hstep1234 :
              ((M1.prod R1).prod ((M2.prod (M3.prod M4)).prod (R2.prod (R3.prod R4)))).map
                s1234 =
              (M1.prod (M2.prod (M3.prod M4))).prod (R1.prod (R2.prod (R3.prod R4))) :=
            map_prod_interchange M1 R1 (M2.prod (M3.prod M4)) (R2.prod (R3.prod R4))
          have hcomb_eq : combine = s1234 ∘ Prod.map id s234 ∘ Prod.map id (Prod.map id s34) :=
            rfl
          rw [hcomb_eq, ← Measure.map_map hs1234 ((measurable_id.prodMap hs234).comp
              (measurable_id.prodMap (measurable_id.prodMap hs34))),
            ← Measure.map_map (measurable_id.prodMap hs234)
              (measurable_id.prodMap (measurable_id.prodMap hs34)),
            hstep34, hstep234, hstep1234]
        have hstep_comb :
            Qall.map (fun q ↦ ((q.1 a, q.2.1 a, q.2.2.1 a, q.2.2.2 a), restMap q)) =
              (M1.prod (M2.prod (M3.prod M4))).prod (R1.prod (R2.prod (R3.prod R4))) := by
          rw [hcomp_eq, ← Measure.map_map (hs1234.comp ((measurable_id.prodMap hs234).comp
            (measurable_id.prodMap (measurable_id.prodMap hs34)))) hsAm, hQsplit, hmap_comb]
        have hm1_eq : M1.prod (M2.prod (M3.prod M4)) =
            Qall.map (fun q ↦ (q.1 a, q.2.1 a, q.2.2.1 a, q.2.2.2 a)) := by
          have hfst := congrArg (Measure.map Prod.fst) hstep_comb
          rw [Measure.map_map measurable_fst ((hm_U a).prodMk hrest_meas)] at hfst
          change _ = ((M1.prod (M2.prod (M3.prod M4))).prod (R1.prod (R2.prod (R3.prod R4)))).fst
            at hfst
          rw [Measure.fst_prod] at hfst
          exact hfst.symm
        have hm2_eq : R1.prod (R2.prod (R3.prod R4)) = Qall.map restMap := by
          have hsnd := congrArg (Measure.map Prod.snd) hstep_comb
          rw [Measure.map_map measurable_snd ((hm_U a).prodMk hrest_meas)] at hsnd
          change _ = ((M1.prod (M2.prod (M3.prod M4))).prod (R1.prod (R2.prod (R3.prod R4)))).snd
            at hsnd
          rw [Measure.snd_prod] at hsnd
          exact hsnd.symm
        rw [hstep_comb, hm1_eq, hm2_eq]
      have hset_ins : {q : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) |
            ∀ n ∈ insert a t, (q.1 n, q.2.1 n, q.2.2.1 n, q.2.2.2 n) ∈ V n} =
          ((fun q ↦ (q.1 a, q.2.1 a, q.2.2.1 a, q.2.2.2 a)) ⁻¹' V a) ∩
            {q | ∀ n ∈ t, (q.1 n, q.2.1 n, q.2.2.1 n, q.2.2.2 n) ∈ V n} := by
        ext q; simp [Finset.mem_insert]
      let T_t : Set ((({a}ᶜ : Set ℕ) → ℕ) × (({a}ᶜ : Set ℕ) → ℕ) ×
          (({a}ᶜ : Set ℕ) → ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ)) :=
        {r | ∀ n ∈ t, ∀ hn : n ∈ ({a}ᶜ : Set ℕ),
          (r.1 ⟨n, hn⟩, r.2.1 ⟨n, hn⟩, r.2.2.1 ⟨n, hn⟩, r.2.2.2 ⟨n, hn⟩) ∈ V n}
      have hT_t_meas : MeasurableSet T_t := by
        rw [show T_t = ⋂ n ∈ t, ⋂ (hn : n ∈ ({a}ᶜ : Set ℕ)),
            (fun r : (({a}ᶜ : Set ℕ) → ℕ) × (({a}ᶜ : Set ℕ) → ℕ) ×
                (({a}ᶜ : Set ℕ) → ℕ → ℤ) × (({a}ᶜ : Set ℕ) → ℕ → ℤ) ↦
              (r.1 ⟨n, hn⟩, r.2.1 ⟨n, hn⟩, r.2.2.1 ⟨n, hn⟩, r.2.2.2 ⟨n, hn⟩)) ⁻¹' V n from by
          ext r; simp [T_t]]
        refine MeasurableSet.biInter t.countable_toSet fun n _ ↦ MeasurableSet.iInter fun hn ↦
          (hV n).preimage ?_
        exact ((measurable_pi_apply (⟨n, hn⟩ : ↑({a}ᶜ : Set ℕ))).comp measurable_fst).prodMk
          (((measurable_pi_apply (⟨n, hn⟩ : ↑({a}ᶜ : Set ℕ))).comp
            (measurable_fst.comp measurable_snd)).prodMk
            (((measurable_pi_apply (⟨n, hn⟩ : ↑({a}ᶜ : Set ℕ))).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
              ((measurable_pi_apply (⟨n, hn⟩ : ↑({a}ᶜ : Set ℕ))).comp
                (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      have hrest_pre : restMap ⁻¹' T_t =
          {q : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) |
            ∀ n ∈ t, (q.1 n, q.2.1 n, q.2.2.1 n, q.2.2.2 n) ∈ V n} := by
        ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq, T_t, restMap, Set.domRestrict_apply]
        exact ⟨fun h n hn ↦ h n hn (fun hna ↦ hat (hna ▸ hn)), fun h n hn _ ↦ h n hn⟩
      rw [hset_ins, ← hrest_pre,
        hindep_prod.measure_inter_preimage_eq_mul (V a) T_t (hV a) hT_t_meas,
        hrest_pre, ih V hV, Finset.prod_insert hat]
      congr 1
      have hlaw_a := (hasLaw_dbdRegenCycle ν₀ A B C a).map_eq
      rw [← hlaw_a, Measure.map_apply (measurable_dbdRegenCycle a) (hV a)]
      have hpre_a : dbdRegenCycle a ⁻¹' V a =
          Set.univ ×ˢ ((fun q : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ → ℤ) × (ℕ → ℕ → ℤ) ↦
            (q.1 a, q.2.1 a, q.2.2.1 a, q.2.2.2 a)) ⁻¹' V a) := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, dbdRegenCycle]
        rfl
      rw [dbdRegenMeasure_def, hpre_a, Measure.prod_prod, measure_univ, one_mul]
  exact hind_s s U hU

/-- Under `dbdRegenMeasure ν₀ A B C`, the cycle blocks `(G_n, H_n, E_{n,·}, F_{n,·})` are
mutually independent. -/
theorem iIndepFun_dbdRegenCycle (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) :
    iIndepFun dbdRegenCycle (dbdRegenMeasure ν₀ A B C) := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun n ↦ measurable_dbdRegenCycle n)).2 ?_
  rw [dbdRegenCycle_map_eq_infinitePi]
  congr 1
  funext n
  exact (hasLaw_dbdRegenCycle ν₀ A B C n).map_eq.symm

/-- Under `dbdRegenMeasure ν₀ A B C`, all cycle blocks `dbdRegenCycle n` are identically
distributed. -/
theorem identDistrib_dbdRegenCycle (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0)
    (n : ℕ) :
    IdentDistrib (dbdRegenCycle n) (dbdRegenCycle 0)
      (dbdRegenMeasure ν₀ A B C) (dbdRegenMeasure ν₀ A B C) :=
  (hasLaw_dbdRegenCycle ν₀ A B C n).identDistrib (hasLaw_dbdRegenCycle ν₀ A B C 0)

/-- Law of each `+`-excursion length `dbdRegenG · n` under `dbdRegenMeasure ν₀ A B C`. -/
theorem hasLaw_dbdRegenG (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω ↦ dbdRegenG ω n) (geometricMeasure (dbdStopProb C))
      (dbdRegenMeasure ν₀ A B C) := by
  have h1 :=
    (hasLaw_map (measurable_fst : Measurable (fun b : DbdCycleBlock ↦ b.1)).aemeasurable).comp
      (hasLaw_dbdRegenCycle ν₀ A B C n)
  have hfst : (dbdCycleBlockMeasure A B C).map Prod.fst = geometricMeasure (dbdStopProb C) := by
    change (dbdCycleBlockMeasure A B C).fst = _
    rw [dbdCycleBlockMeasure_def, Measure.fst_prod]
  rwa [hfst] at h1

/-- Law of each `-`-excursion length `dbdRegenH · n` under `dbdRegenMeasure ν₀ A B C`. -/
theorem hasLaw_dbdRegenH (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω ↦ dbdRegenH ω n) (geometricMeasure (dbdStopProb C))
      (dbdRegenMeasure ν₀ A B C) := by
  have h1 := (hasLaw_map (measurable_fst.comp measurable_snd :
    Measurable (fun b : DbdCycleBlock ↦ b.2.1)).aemeasurable).comp
    (hasLaw_dbdRegenCycle ν₀ A B C n)
  have hsnd : (dbdCycleBlockMeasure A B C).map (Prod.fst ∘ Prod.snd) =
      geometricMeasure (dbdStopProb C) := by
    rw [← Measure.map_map measurable_fst measurable_snd]
    change ((dbdCycleBlockMeasure A B C).snd).fst = _
    rw [dbdCycleBlockMeasure_def, Measure.snd_prod, Measure.fst_prod]
  rwa [hsnd] at h1

/-- Law of each `+`-excursion increment row `ω ↦ dbdRegenE ω n` under `dbdRegenMeasure ν₀ A B C`.
-/
theorem hasLaw_dbdRegenE (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω ↦ dbdRegenE ω n) (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)
      (dbdRegenMeasure ν₀ A B C) := by
  have hm_e : Measurable (fun b : DbdCycleBlock ↦ b.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have h1 := (hasLaw_map hm_e.aemeasurable).comp (hasLaw_dbdRegenCycle ν₀ A B C n)
  have he : (dbdCycleBlockMeasure A B C).map (fun b : DbdCycleBlock ↦ b.2.2.1) =
      Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C := by
    rw [show (fun b : DbdCycleBlock ↦ b.2.2.1) = Prod.fst ∘ (Prod.snd ∘ Prod.snd) from rfl,
      ← Measure.map_map measurable_fst (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd]
    change (((dbdCycleBlockMeasure A B C).snd).snd).fst = _
    rw [dbdCycleBlockMeasure_def, Measure.snd_prod, Measure.snd_prod, Measure.fst_prod]
  rwa [he] at h1

/-- Law of each `-`-excursion increment row `ω ↦ dbdRegenF ω n` under `dbdRegenMeasure ν₀ A B C`.
-/
theorem hasLaw_dbdRegenF (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) (n : ℕ) :
    HasLaw (fun ω ↦ dbdRegenF ω n) (Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C)
      (dbdRegenMeasure ν₀ A B C) := by
  have hm_f : Measurable (fun b : DbdCycleBlock ↦ b.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h1 := (hasLaw_map hm_f.aemeasurable).comp (hasLaw_dbdRegenCycle ν₀ A B C n)
  have hf : (dbdCycleBlockMeasure A B C).map (fun b : DbdCycleBlock ↦ b.2.2.2) =
      Measure.infinitePi fun _ : ℕ ↦ dbdStepLaw A B C := by
    rw [show (fun b : DbdCycleBlock ↦ b.2.2.2) = Prod.snd ∘ (Prod.snd ∘ Prod.snd) from rfl,
      ← Measure.map_map measurable_snd (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd]
    change (((dbdCycleBlockMeasure A B C).snd).snd).snd = _
    rw [dbdCycleBlockMeasure_def, Measure.snd_prod, Measure.snd_prod, Measure.snd_prod]
  rwa [hf] at h1

/-- Mutual independence of the `+`-excursion waiting times `n ↦ (ω ↦ dbdRegenG ω n)`. -/
theorem iIndepFun_dbdRegenG (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) :
    iIndepFun (fun n ω ↦ dbdRegenG ω n) (dbdRegenMeasure ν₀ A B C) :=
  (iIndepFun_dbdRegenCycle ν₀ A B C).comp (fun _ p ↦ p.1) (fun _ ↦ measurable_fst)

/-- Mutual independence of the `-`-excursion waiting times `n ↦ (ω ↦ dbdRegenH ω n)`. -/
theorem iIndepFun_dbdRegenH (ν₀ : Measure ℤ) [IsProbabilityMeasure ν₀] (A B C : ℝ≥0) :
    iIndepFun (fun n ω ↦ dbdRegenH ω n) (dbdRegenMeasure ν₀ A B C) :=
  (iIndepFun_dbdRegenCycle ν₀ A B C).comp (fun _ p ↦ p.2.1)
    (fun _ ↦ measurable_fst.comp measurable_snd)

end Papers.arxiv_2501_16506

end
