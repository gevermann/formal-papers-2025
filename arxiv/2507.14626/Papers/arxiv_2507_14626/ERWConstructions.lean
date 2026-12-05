module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moumanti Podder, Archi Roy, "Elephant
   random walks with multiple extractions and general reinforcement functions",
   arXiv:2507.14626, https://arxiv.org/abs/2507.14626, DOI:
   https://doi.org/10.1007/s10959-025-01471-4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14626.Defs

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Explicit Probability-Space Constructions for Multiple-Extraction Elephant Random Walks

Constructs genuine probability spaces via `ProbabilityTheory.Kernel.trajMeasure` on finite
step-coordinate spaces witnessing non-vacuity of both multiple-extraction elephant random walk
predicates `IsWithReplacementERW` and `IsWithoutReplacementERW`.

## Main declarations

* `Papers.arxiv_2507_14626.exists_withReplacementERW`: constructs a filtered probability space
  `(Ω, mΩ, P, ℱ, X, U)` satisfying `IsWithReplacementERW P ℱ X k U p q f` for any admissible
  sample-size schedule `k`, parameters `p, q ∈ [0, 1]`, and reinforcement function
  `f : [0, 1] → [0, 1]`.
* `Papers.arxiv_2507_14626.exists_withoutReplacementERW`: constructs a filtered probability
  space `(Ω, mΩ, P, ℱ, X, U)` satisfying `IsWithoutReplacementERW P ℱ X n₀ k U p q f` for any
  `1 ≤ n₀`, admissible schedule `k`, parameters `p, q ∈ [0, 1]`, and reinforcement function
  `f : [0, 1] → [0, 1]`.

## Source correspondence

* `Revision_first_draft.tex`:
  - `\S\ref{subsec:with}` (`\eqref{X_{n+1}_distribution}`, `\eqref{C_{n}^{+}}`, `\eqref{S_{n}}`):
    `exists_withReplacementERW`.
  - `\S\ref{subsec:without}` (`\eqref{without_replacement_distribution}`):
    `exists_withoutReplacementERW`.

## Formalization notes

None; both stochastic models are realized directly on canonical Ionescu–Tulcea trajectory spaces.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_14626

noncomputable section

/-! ### Finite-State Step Kernels and Trajectory Measure Helpers -/

private def unifPMF (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

private def bernPMF (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal r else ENNReal.ofReal (1 - r)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1), add_sub_cancel, ENNReal.ofReal_one])

private def pairPMF {α : Type} [Fintype α] [Nonempty α]
    (r : α → ℝ) (hr : ∀ a, r a ∈ Icc (0 : ℝ) 1) : PMF (α × Bool) :=
  PMF.ofFintype
    (fun p ↦ (Fintype.card α : ℝ≥0∞)⁻¹ *
      (if p.2 then ENNReal.ofReal (r p.1) else ENNReal.ofReal (1 - r p.1)))
    (by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ x : α,
          (∑ b : Bool, (Fintype.card α : ℝ≥0∞)⁻¹ *
            (if b then ENNReal.ofReal (r x) else ENNReal.ofReal (1 - r x))) =
          (Fintype.card α : ℝ≥0∞)⁻¹ := fun x ↦ by
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, ← mul_add]
        rw [← ENNReal.ofReal_add (hr x).1 (sub_nonneg.mpr (hr x).2), add_sub_cancel,
          ENNReal.ofReal_one, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))

private lemma pairPMF_map_fst {α : Type} [Fintype α] [Nonempty α]
    (r : α → ℝ) (hr : ∀ a, r a ∈ Icc (0 : ℝ) 1) :
    (pairPMF r hr).map Prod.fst = unifPMF α := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [pairPMF, unifPMF, PMF.ofFintype_apply]
  trans ∑ x : α, (if a = x then (Fintype.card α : ℝ≥0∞)⁻¹ else 0)
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxa : a = x
    · subst hxa
      simp only [ite_true, Fintype.sum_bool, Bool.false_eq_true, ite_false, ← mul_add]
      rw [← ENNReal.ofReal_add (hr a).1 (sub_nonneg.mpr (hr a).2), add_sub_cancel,
        ENNReal.ofReal_one, mul_one]
    · simp [hxa]
  · rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [Ne.symm hxa])
      (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp

private lemma pairPMF_map_snd_const {α : Type} [Fintype α] [Nonempty α]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (pairPMF (fun _ : α ↦ q) (fun _ ↦ mem_Icc.mpr ⟨hq0, hq1⟩)).map Prod.snd =
      bernPMF q hq0 hq1 := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  simp only [pairPMF, bernPMF, PMF.ofFintype_apply]
  trans ∑ _x : α, (Fintype.card α : ℝ≥0∞)⁻¹ *
      (if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q))
  · refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Fintype.sum_bool]
    cases b <;> simp
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]

private abbrev ERWCoord (S : ℕ → Type) (t : ℕ) : Type :=
  S (t - 1) × Bool

private def erwInit (S : ℕ → Type) [∀ n, Nonempty (S n)] : ERWCoord S 0 :=
  (Classical.arbitrary (S 0), true)

private def erwKernel (S : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ)
    (hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1)
    (n : ℕ) : Kernel (Π i : Finset.Iic n, ERWCoord S i) (ERWCoord S (n + 1)) where
  toFun hist := (pairPMF (prob n hist) (hprob n hist)).toMeasure
  measurable' := measurable_of_countable _

private local instance instIsMarkovKernelERW (S : ℕ → Type) [∀ n, Fintype (S n)]
    [∀ n, Nonempty (S n)] [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ)
    (hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    IsMarkovKernel (erwKernel S prob hprob n) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

private def erwX (S : ℕ → Type) : ℕ → (Π t, ERWCoord S t) → ℝ
  | 0, _ => 0
  | n + 1, ω => if (ω (n + 1)).2 then 1 else -1

private def histStepBool (S : ℕ → Type) {n : ℕ}
    (hist : Π j : Finset.Iic n, ERWCoord S j) : ℕ → Bool
  | 0 => false
  | m + 1 => if hm : m + 1 ≤ n then (hist ⟨m + 1, Finset.mem_Iic.mpr hm⟩).2 else false

private lemma histStepBool_frestrictLe (S : ℕ → Type) (n : ℕ) (ω : Π t, ERWCoord S t)
    {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    (erwX S i ω = 1 ↔ histStepBool S (Preorder.frestrictLe n ω) i = true) := by
  rcases i with _ | m
  · omega
  · dsimp only [erwX, histStepBool, Preorder.frestrictLe_apply]
    rw [dite_eq_left hin]
    cases (ω (m + 1)).2 <;> norm_num

private def histPlusCount (S : ℕ → Type) (k : ℕ → ℕ)
    (toNat : ∀ n, S n → (Fin (k n) → ℕ)) (n : ℕ)
    (hist : Π j : Finset.Iic n, ERWCoord S j) (u : S n) : ℕ :=
  ∑ j : Fin (k n), if histStepBool S hist (toNat n u j) then 1 else 0

private lemma histPlusCount_le (S : ℕ → Type) (k : ℕ → ℕ)
    (toNat : ∀ n, S n → (Fin (k n) → ℕ)) (n : ℕ)
    (hist : Π j : Finset.Iic n, ERWCoord S j) (u : S n) :
    histPlusCount S k toNat n hist u ≤ k n := by
  rw [histPlusCount]
  calc ∑ j : Fin (k n), (if histStepBool S hist (toNat n u j) then 1 else 0)
      ≤ ∑ _j : Fin (k n), 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = k n := by simp

private lemma histPlusCount_eq_samplePlusCount (S : ℕ → Type) (k : ℕ → ℕ)
    (toNat : ∀ n, S n → (Fin (k n) → ℕ)) {n : ℕ}
    (hmem : ∀ u : S n, ∀ j : Fin (k n), toNat n u j ∈ Finset.Icc 1 n)
    (ω : Π t, ERWCoord S t) (u : S n) :
    histPlusCount S k toNat n (Preorder.frestrictLe n ω) u =
      samplePlusCount (erwX S) (k n) (toNat n u) ω := by
  rw [histPlusCount, samplePlusCount_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := Finset.mem_Icc.mp (hmem u j)
  simp only [histStepBool_frestrictLe S n ω hj.1 hj.2]

private lemma erw_step_pm_one (S : ℕ → Type) (n : ℕ) (ω : Π t, ERWCoord S t) :
    erwX S (n + 1) ω = 1 ∨ erwX S (n + 1) ω = -1 := by
  dsimp only [erwX]
  cases (ω (n + 1)).2 <;> simp

private lemma erw_adapted_X (S : ℕ → Type) [∀ n, MeasurableSpace (S n)] :
    StronglyAdapted (Filtration.piLE (X := ERWCoord S)) (erwX S) := by
  intro n
  rcases n with _ | n
  · change StronglyMeasurable[Filtration.piLE 0] (fun _ ↦ (0 : ℝ))
    exact stronglyMeasurable_const
  · let stepFn : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hstep : Measurable stepFn := measurable_of_countable stepFn
    have hcoord : Measurable (fun x : Π i : Finset.Iic (n + 1), ERWCoord S i ↦
        (x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).2) :=
      measurable_snd.comp (measurable_pi_apply _)
    have hcomp : erwX S (n + 1) = (stepFn ∘ fun x ↦
        (x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).2) ∘ Preorder.frestrictLe (n + 1) := rfl
    rw [hcomp, Filtration.piLE_eq_comap_frestrictLe]
    exact ((hstep.comp hcoord).comp (comap_measurable _)).stronglyMeasurable

private lemma erw_measurable_U (S : ℕ → Type) [∀ n, Countable (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)] (k : ℕ → ℕ)
    (toNat : ∀ n, S n → (Fin (k n) → ℕ)) (n : ℕ) :
    Measurable[Filtration.piLE (X := ERWCoord S) (n + 1)]
      (fun ω ↦ toNat n (ω (n + 1)).1) := by
  have hto : Measurable (toNat n) := measurable_of_countable (toNat n)
  have hcoord : Measurable (fun x : Π i : Finset.Iic (n + 1), ERWCoord S i ↦
      (x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1) :=
    measurable_fst.comp (measurable_pi_apply _)
  have hcomp : (fun ω : Π t, ERWCoord S t ↦ toNat n (ω (n + 1)).1) =
      (toNat n ∘ fun x ↦ (x ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩).1) ∘
        Preorder.frestrictLe (n + 1) := rfl
  rw [hcomp, Filtration.piLE_eq_comap_frestrictLe]
  exact (hto.comp hcoord).comp (comap_measurable _)

private lemma erw_map_frestrictLe_snd_fst (S : ℕ → Type) [∀ n, Fintype (S n)]
    [∀ n, Nonempty (S n)] [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ)
    (hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    let P := Kernel.trajMeasure (Measure.dirac (erwInit S)) (erwKernel S prob hprob)
    P.map (fun ω ↦ (Preorder.frestrictLe n ω, (ω (n + 1)).1)) =
      (P.map (Preorder.frestrictLe n)).prod (unifPMF (S n)).toMeasure := by
  intro P
  have hprod := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := Measure.dirac (erwInit S)) (κ := erwKernel S prob hprob) (a := n)
  have hf : (fun ω : Π t, ERWCoord S t ↦ (Preorder.frestrictLe n ω, (ω (n + 1)).1)) =
      Prod.map id Prod.fst ∘ (fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))) := rfl
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), ← hprod,
    ← Measure.compProd_map measurable_fst]
  have hmap_k : (erwKernel S prob hprob n).map Prod.fst =
      Kernel.const _ (unifPMF (S n)).toMeasure := by
    ext hist : 1
    rw [Kernel.map_apply _ measurable_fst, Kernel.const_apply, erwKernel, Kernel.coe_mk,
      PMF.toMeasure_map _ _ measurable_fst, pairPMF_map_fst]
    simp only [Nat.succ_sub_one]
  rw [hmap_k, Measure.compProd_const]

private lemma erw_sample_indep (S : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ)
    (hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1)
    (k : ℕ → ℕ) (toNat : ∀ n, S n → (Fin (k n) → ℕ)) (n : ℕ) :
    let P := Kernel.trajMeasure (Measure.dirac (erwInit S)) (erwKernel S prob hprob)
    Indep (MeasurableSpace.comap (fun ω ↦ toNat n (ω (n + 1)).1) inferInstance)
      (Filtration.piLE (X := ERWCoord S) n) P := by
  intro P
  have hm := erw_map_frestrictLe_snd_fst S prob hprob n
  have hindep_raw : IndepFun (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1)
      (Preorder.frestrictLe n) P := by
    have hmeas1 : Measurable (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) :=
      measurable_fst.comp (measurable_pi_apply (n + 1))
    have hmeas2 : Measurable (Preorder.frestrictLe (π := ERWCoord S) n) :=
      Preorder.measurable_frestrictLe n
    rw [indepFun_iff_map_prod_eq_prod_map_map hmeas1.aemeasurable hmeas2.aemeasurable]
    have hswap : P.map (fun ω ↦ ((ω (n + 1)).1, Preorder.frestrictLe n ω)) =
        (P.map (fun ω ↦ (Preorder.frestrictLe n ω, (ω (n + 1)).1))).map Prod.swap := by
      rw [Measure.map_map measurable_swap (by fun_prop)]; rfl
    have hmap1 : P.map (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) =
        (unifPMF (S n)).toMeasure := by
      have hf : (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) =
          Prod.snd ∘ (fun ω ↦ (Preorder.frestrictLe n ω, (ω (n + 1)).1)) := rfl
      rw [hf, ← Measure.map_map measurable_snd (by fun_prop), hm, Measure.map_snd_prod,
        measure_univ, one_smul]
    rw [hswap, hm, hmap1, Measure.prod_swap]
  have hindep_sup : Indep (MeasurableSpace.comap (fun ω ↦ (ω (n + 1)).1) inferInstance)
      (Filtration.piLE (X := ERWCoord S) n) P := by
    rw [Filtration.piLE_eq_comap_frestrictLe, ← IndepFun_iff_Indep]
    exact hindep_raw
  have hle : MeasurableSpace.comap (fun ω : Π t, ERWCoord S t ↦ toNat n (ω (n + 1)).1)
        inferInstance ≤
      MeasurableSpace.comap (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) inferInstance := by
    have hto : Measurable (toNat n) := measurable_of_countable (toNat n)
    rw [show (fun ω : Π t, ERWCoord S t ↦ toNat n (ω (n + 1)).1) =
        toNat n ∘ (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hto.comap_le
  exact indep_of_indep_of_le_left hindep_sup hle

private lemma erw_sample_law (S : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ)
    (hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1)
    (k : ℕ → ℕ) (toNat : ∀ n, S n → (Fin (k n) → ℕ))
    (hinj : ∀ n, Function.Injective (toNat n))
    (n : ℕ) (u : Fin (k n) → ℕ) :
    let P := Kernel.trajMeasure (Measure.dirac (erwInit S)) (erwKernel S prob hprob)
    P.real {ω | toNat n (ω (n + 1)).1 = u} =
      if u ∈ Set.range (toNat n) then ((Fintype.card (S n) : ℝ))⁻¹ else 0 := by
  classical
  intro P
  have hm := erw_map_frestrictLe_snd_fst S prob hprob n
  have hmap1 : P.map (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) =
      (unifPMF (S n)).toMeasure := by
    have hf : (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) =
        Prod.snd ∘ (fun ω ↦ (Preorder.frestrictLe n ω, (ω (n + 1)).1)) := rfl
    rw [hf, ← Measure.map_map measurable_snd (by fun_prop), hm, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hmap_U : P.map (fun ω : Π t, ERWCoord S t ↦ toNat n (ω (n + 1)).1) =
      ((unifPMF (S n)).map (toNat n)).toMeasure := by
    have hf : (fun ω : Π t, ERWCoord S t ↦ toNat n (ω (n + 1)).1) =
        toNat n ∘ (fun ω ↦ (ω (n + 1)).1) := rfl
    rw [hf, ← Measure.map_map (measurable_of_countable _) (by fun_prop), hmap1,
      PMF.toMeasure_map (toNat n) (unifPMF (S n)) (measurable_of_countable _)]
  have hpre : {ω : Π t, ERWCoord S t | toNat n (ω (n + 1)).1 = u} =
      (fun ω ↦ toNat n (ω (n + 1)).1) ⁻¹' {u} := rfl
  rw [Measure.real_def, hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton u),
    hmap_U, PMF.toMeasure_apply_singleton _ u (measurableSet_singleton u), PMF.map_apply,
    tsum_fintype]
  split_ifs with hu
  · obtain ⟨v, rfl⟩ := hu
    trans (unifPMF (S n) v).toReal
    · congr 1
      rw [Finset.sum_eq_single v]
      · simp
      · intro b _ hbv
        split_ifs with h
        · exact absurd (hinj n h.symm) hbv
        · rfl
      · intro hv
        exact absurd (Finset.mem_univ v) hv
    · simp [unifPMF, ENNReal.toReal_inv]
  · trans (0 : ℝ≥0∞).toReal
    · congr 1
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with h
      · exact absurd ⟨a, h.symm⟩ hu
      · rfl
    · simp

private lemma erw_rademacher_of_const_prob (S : ℕ → Type) [∀ n, Fintype (S n)]
    [∀ n, Nonempty (S n)] [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ)
    (hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {m : ℕ} (hm_const : ∀ hist u, prob m hist u = q) :
    let P := Kernel.trajMeasure (Measure.dirac (erwInit S)) (erwKernel S prob hprob)
    P.real {ω | erwX S (m + 1) ω = 1} = q := by
  intro P
  have hprod := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := Measure.dirac (erwInit S)) (κ := erwKernel S prob hprob) (a := m)
  have hmap_k : (erwKernel S prob hprob m).map Prod.snd =
      Kernel.const _ (bernPMF q hq0 hq1).toMeasure := by
    ext hist : 1
    rw [Kernel.map_apply _ measurable_snd, Kernel.const_apply, erwKernel, Kernel.coe_mk,
      PMF.toMeasure_map _ _ measurable_snd]
    congr 1
    simp only [Nat.succ_sub_one]
    have hpeq : pairPMF (prob m hist) (hprob m hist) =
        pairPMF (fun _ : S m ↦ q) (fun _ ↦ mem_Icc.mpr ⟨hq0, hq1⟩) := by
      ext ⟨u, b⟩
      simp [pairPMF, hm_const hist u]
    rw [hpeq]
    exact pairPMF_map_snd_const hq0 hq1
  have hmap_snd : P.map (fun ω : Π t, ERWCoord S t ↦ (ω (m + 1)).2) =
      (bernPMF q hq0 hq1).toMeasure := by
    have hf : (fun ω : Π t, ERWCoord S t ↦ (ω (m + 1)).2) =
        Prod.snd ∘ (Prod.map id Prod.snd) ∘
          (fun ω ↦ (Preorder.frestrictLe m ω, ω (m + 1))) := rfl
    rw [hf, ← Measure.map_map measurable_snd (by fun_prop),
      ← Measure.map_map (by fun_prop) (by fun_prop), ← hprod,
      ← Measure.compProd_map measurable_snd, hmap_k, Measure.compProd_const,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hset : {ω : Π t, ERWCoord S t | erwX S (m + 1) ω = 1} =
      (fun ω ↦ (ω (m + 1)).2) ⁻¹' {true} := by
    ext ω
    change erwX S (m + 1) ω = 1 ↔ (ω (m + 1)).2 = true
    dsimp only [erwX]
    cases (ω (m + 1)).2 <;> norm_num
  rw [Measure.real_def, hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton true),
    hmap_snd, PMF.toMeasure_apply_singleton _ true (measurableSet_singleton true)]
  simp [bernPMF, ENNReal.toReal_ofReal hq0]

private lemma erw_cond_step_law (S : ℕ → Type) [∀ n, Fintype (S n)] [∀ n, Nonempty (S n)]
    [∀ n, MeasurableSpace (S n)] [∀ n, MeasurableSingletonClass (S n)]
    (prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ)
    (hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1)
    (k : ℕ → ℕ) (toNat : ∀ n, S n → (Fin (k n) → ℕ))
    (hinj : ∀ n, Function.Injective (toNat n)) (n : ℕ) :
    let P := Kernel.trajMeasure (Measure.dirac (erwInit S)) (erwKernel S prob hprob)
    let ℱ := Filtration.piLE (X := ERWCoord S)
    P[fun ω ↦ (erwX S (n + 1) ω + 1) / 2 |
        ℱ n ⊔ MeasurableSpace.comap (fun ω ↦ toNat n (ω (n + 1)).1) inferInstance] =ᵐ[P]
      fun ω ↦ prob n (Preorder.frestrictLe n ω) (ω (n + 1)).1 := by
  classical
  intro P ℱ
  let U_n : (Π t, ERWCoord S t) → (Fin (k n) → ℕ) := fun ω ↦ toNat n (ω (n + 1)).1
  let π_n : (Π t, ERWCoord S t) → (Π i : Finset.Iic n, ERWCoord S i) × S n :=
    fun ω ↦ (Preorder.frestrictLe n ω, (ω (n + 1)).1)
  have hℱn : ℱ n = MeasurableSpace.comap (Preorder.frestrictLe n) inferInstance :=
    Filtration.piLE_eq_comap_frestrictLe n
  have hcomap_eq : ℱ n ⊔ MeasurableSpace.comap U_n inferInstance =
      MeasurableSpace.comap π_n inferInstance := by
    refine le_antisymm ?_ ?_
    · refine sup_le ?_ ?_
      · rw [hℱn, show Preorder.frestrictLe (π := ERWCoord S) n = Prod.fst ∘ π_n from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le
      · have hto : Measurable (toNat n) := measurable_of_countable (toNat n)
        rw [show U_n = (toNat n ∘ Prod.snd) ∘ π_n from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (hto.comp measurable_snd).comap_le
    · let inv : (Fin (k n) → ℕ) → S n := Function.invFun (toNat n)
      have hinv_left : ∀ u : S n, inv (toNat n u) = u := Function.leftInverse_invFun (hinj n)
      have hπ_meas : Measurable[ℱ n ⊔ MeasurableSpace.comap U_n inferInstance] π_n := by
        refine Measurable.prodMk ?_ ?_
        · rw [hℱn]
          exact (comap_measurable _).mono le_sup_left le_rfl
        · have hinv_m : Measurable inv := measurable_of_countable inv
          have hcomp_snd : (fun ω : Π t, ERWCoord S t ↦ (ω (n + 1)).1) = inv ∘ U_n := by
            ext ω; exact (hinv_left _).symm
          rw [hcomp_snd]
          exact (hinv_m.comp (comap_measurable U_n)).mono le_sup_right le_rfl
      exact hπ_meas.comap_le
  have hπ_meas_amb : Measurable π_n :=
    Measurable.prodMk (Preorder.measurable_frestrictLe n)
      (measurable_fst.comp (measurable_pi_apply (n + 1)))
  have hm_le : ℱ n ⊔ MeasurableSpace.comap U_n inferInstance ≤
      (inferInstance : MeasurableSpace (Π t, ERWCoord S t)) :=
    sup_le (ℱ.le n) ((measurable_of_countable (toNat n)).comp
      (measurable_fst.comp (measurable_pi_apply (n + 1)))).comap_le
  let hfun : (Π t, ERWCoord S t) → ℝ := fun ω ↦ (erwX S (n + 1) ω + 1) / 2
  let g₀ : (Π i : Finset.Iic n, ERWCoord S i) × S n → ℝ := fun p ↦ prob n p.1 p.2
  have hg₀_meas : Measurable g₀ := measurable_of_countable g₀
  have hg_meas : StronglyMeasurable[ℱ n ⊔ MeasurableSpace.comap U_n inferInstance]
      (g₀ ∘ π_n) := by
    rw [hcomap_eq]
    exact (hg₀_meas.comp (comap_measurable π_n)).stronglyMeasurable
  have hh_meas : Measurable hfun := by
    have h1 : Measurable (fun ω : Π t, ERWCoord S t ↦ erwX S (n + 1) ω) :=
      (erw_adapted_X S (n + 1)).measurable.mono (ℱ.le (n + 1)) le_rfl
    exact (h1.add_const 1).div_const 2
  have hh_int : Integrable hfun P := by
    refine Integrable.of_bound hh_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    dsimp [hfun, erwX]
    cases (ω (n + 1)).2 <;> norm_num
  have hg_int : ∀ s, MeasurableSet[ℱ n ⊔ MeasurableSpace.comap U_n inferInstance] s →
      P s < ∞ → IntegrableOn (g₀ ∘ π_n) s P := by
    intro s _ _
    refine (Integrable.of_bound (hg_meas.mono hm_le).aestronglyMeasurable 1
      (ae_of_all P fun ω ↦ ?_)).integrableOn
    have hb := hprob n (Preorder.frestrictLe n ω) (ω (n + 1)).1
    dsimp only [Function.comp_def, g₀, π_n]
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hb.1], hb.2⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hh_int hg_int ?_
    hg_meas.aestronglyMeasurable).symm
  intro s hs _
  rw [hcomap_eq] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  let ψ : (Π t, ERWCoord S t) → (Π i : Finset.Iic n, ERWCoord S i) × (ERWCoord S (n + 1)) :=
    fun ω ↦ (Preorder.frestrictLe n ω, ω (n + 1))
  let φ : (Π i : Finset.Iic n, ERWCoord S i) × (ERWCoord S (n + 1)) →
      (Π i : Finset.Iic n, ERWCoord S i) × S n := fun p ↦ (p.1, p.2.1)
  have hψ_meas : Measurable ψ :=
    Measurable.prodMk (Preorder.measurable_frestrictLe n) (measurable_pi_apply (n + 1))
  have hprod := (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (μ₀ := Measure.dirac (erwInit S)) (κ := erwKernel S prob hprob) (a := n)).symm
  let F_l : (Π i : Finset.Iic n, ERWCoord S i) × (ERWCoord S (n + 1)) → ℝ :=
    fun p ↦ if φ p ∈ A then (if p.2.2 then 1 else 0) else 0
  let F_r : (Π i : Finset.Iic n, ERWCoord S i) × (ERWCoord S (n + 1)) → ℝ :=
    fun p ↦ if φ p ∈ A then g₀ (φ p) else 0
  have hh_eq : ∀ ω : Π t, ERWCoord S t,
      (π_n ⁻¹' A).indicator hfun ω = F_l (ψ ω) := by
    intro ω
    dsimp [hfun, erwX, F_l, π_n, φ, ψ, Set.indicator]
    by_cases hAω : (Preorder.frestrictLe n ω, (ω (n + 1)).1) ∈ A <;>
      cases hb : (ω (n + 1)).2 <;> simp [hAω]
  have hg_eq' : ∀ ω : Π t, ERWCoord S t,
      (π_n ⁻¹' A).indicator (g₀ ∘ π_n) ω = F_r (ψ ω) := by
    intro ω
    dsimp [F_r, π_n, φ, ψ, Set.indicator]
    by_cases hAω : (Preorder.frestrictLe n ω, (ω (n + 1)).1) ∈ A <;> simp [hAω]
  have hFl_int : Integrable F_l (P.map ψ) :=
    Integrable.of_bound (measurable_of_countable F_l).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        dsimp [F_l]
        by_cases hAp : φ p ∈ A <;> cases hb : p.2.2 <;> simp [hAp])
  have hFr_int : Integrable F_r (P.map ψ) :=
    Integrable.of_bound (measurable_of_countable F_r).aestronglyMeasurable 1
      (ae_of_all _ fun p ↦ by
        dsimp [F_r, g₀]
        by_cases hAp : φ p ∈ A
        · have hb := hprob n p.1 p.2.1
          simp only [hAp, ↓reduceIte]
          rw [abs_le]
          exact ⟨by linarith [hb.1], hb.2⟩
        · simp [hAp])
  have hFl_cp : Integrable F_l (P.map (Preorder.frestrictLe n) ⊗ₘ erwKernel S prob hprob n) := by
    dsimp only [P]
    rw [← hprod]
    exact hFl_int
  have hFr_cp : Integrable F_r (P.map (Preorder.frestrictLe n) ⊗ₘ erwKernel S prob hprob n) := by
    dsimp only [P]
    rw [← hprod]
    exact hFr_int
  have hL : ∫ ω in π_n ⁻¹' A, hfun ω ∂P =
      ∫ hist, (∫ y, F_l (hist, y) ∂(erwKernel S prob hprob n hist))
        ∂(P.map (Preorder.frestrictLe n)) := by
    rw [← integral_indicator (hπ_meas_amb hA)]
    simp_rw [hh_eq]
    rw [← integral_map hψ_meas.aemeasurable hFl_int.aestronglyMeasurable]
    dsimp only [P]
    rw [hprod, Measure.integral_compProd hFl_cp]
  have hR : ∫ ω in π_n ⁻¹' A, (g₀ ∘ π_n) ω ∂P =
      ∫ hist, (∫ y, F_r (hist, y) ∂(erwKernel S prob hprob n hist))
        ∂(P.map (Preorder.frestrictLe n)) := by
    rw [← integral_indicator (hπ_meas_amb hA)]
    simp_rw [hg_eq']
    rw [← integral_map hψ_meas.aemeasurable hFr_int.aestronglyMeasurable]
    dsimp only [P]
    rw [hprod, Measure.integral_compProd hFr_cp]
  rw [hL, hR]
  refine integral_congr_ae (ae_of_all _ fun hist ↦ ?_)
  dsimp only [erwKernel, Kernel.coe_mk]
  rw [PMF.integral_eq_sum, PMF.integral_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [pairPMF, PMF.ofFintype_apply, smul_eq_mul, F_l, F_r, φ, g₀]
  have hmul_t : ((Fintype.card (S n) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (prob n hist u)).toReal =
      (Fintype.card (S n) : ℝ)⁻¹ * prob n hist u := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (hprob n hist u).1]
  have hmul_f : ((Fintype.card (S n) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (1 - prob n hist u)).toReal =
      (Fintype.card (S n) : ℝ)⁻¹ * (1 - prob n hist u) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hprob n hist u).2)]
  by_cases hmem : (hist, u) ∈ A
  · simp only [hmem, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero]
    rw [hmul_t, hmul_f]
    ring
  · simp [hmem]

/-! ### Existence of With-Replacement and Without-Replacement ERWs -/

/-- Existence of a genuine filtered probability space (constructed via `Kernel.trajMeasure`)
realizing the with-replacement elephant random walk with multiple extractions
(`IsWithReplacementERW`). -/
theorem exists_withReplacementERW (k : ℕ → ℕ)
    (hk : ∀ n ≥ 1, 1 ≤ k n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithReplacementERW P ℱ X k U p q f := by
  let S : ℕ → Type := fun n ↦ Fin (k n) → Fin (max 1 n)
  have : ∀ n, Nonempty (S n) := fun n ↦ ⟨fun _ ↦ ⟨0, by omega⟩⟩
  let toNat : ∀ n, S n → (Fin (k n) → ℕ) := fun n u j ↦ (u j).1 + 1
  have hinj : ∀ n, Function.Injective (toNat n) := fun n u v huv ↦ by
    ext j
    have hj := congr_fun huv j
    dsimp [toNat] at hj
    omega
  let prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ := fun n hist u ↦
    if _hn : 1 ≤ n then
      reinforcementProb p f ((histPlusCount S k toNat n hist u : ℝ) / (k n))
    else q
  have hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1 := by
    intro n hist u
    dsimp [prob]
    split_ifs with hn
    · have hk1 : 1 ≤ k n := hk n hn
      have hcnt : (histPlusCount S k toNat n hist u : ℝ) / (k n) ∈ Icc (0 : ℝ) 1 := by
        have hle := histPlusCount_le S k toNat n hist u
        have hkpos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hkpos]
        exact_mod_cast hle
      have hg := reinforcementProb_mem_Icc p (hf _ hcnt).1 (hf _ hcnt).2
      exact ⟨le_trans (le_min hp0 (by linarith)) hg.1, le_trans hg.2 (max_le hp1 (by linarith))⟩
    · exact ⟨hq0, hq1⟩
  let P : Measure (Π t, ERWCoord S t) :=
    Kernel.trajMeasure (Measure.dirac (erwInit S)) (erwKernel S prob hprob)
  let ℱ : Filtration ℕ inferInstance := Filtration.piLE (X := ERWCoord S)
  let X : ℕ → (Π t, ERWCoord S t) → ℝ := erwX S
  let U : (n : ℕ) → (Π t, ERWCoord S t) → (Fin (k n) → ℕ) := fun n ω ↦ toNat n (ω (n + 1)).1
  refine ⟨Π t, ERWCoord S t, inferInstance, P, inferInstance, ℱ, X, U, ?_⟩
  refine
    { step_zero := fun _ ↦ rfl
      step_pm_one := erw_step_pm_one S
      adapted_X := erw_adapted_X S
      measurable_U := erw_measurable_U S k toNat
      init_rademacher := erw_rademacher_of_const_prob S prob hprob hq0 hq1 (m := 0)
        fun hist u ↦ by simp [prob]
      sample_indep := fun n _ ↦ erw_sample_indep S prob hprob k toNat n
      sample_law := fun n hn u ↦ ?_
      cond_step_law := fun n hn ↦ ?_ }
  · rw [erw_sample_law S prob hprob k toNat hinj n u]
    have hmax : max 1 n = n := max_eq_right hn
    have hcard : Fintype.card (S n) = n ^ (k n) := by
      dsimp [S]
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hmax]
    have hrange_iff : u ∈ Set.range (toNat n) ↔ ∀ j, u j ∈ Finset.Icc 1 n := by
      constructor
      · rintro ⟨v, rfl⟩ j
        simp only [Finset.mem_Icc, toNat]
        exact ⟨by omega, by have hv := (v j).isLt; omega⟩
      · intro hu
        refine ⟨fun j ↦ ⟨u j - 1, by have := Finset.mem_Icc.mp (hu j); omega⟩, ?_⟩
        ext j
        have := Finset.mem_Icc.mp (hu j)
        dsimp [toNat]
        omega
    by_cases h1 : u ∈ Set.range (toNat n)
    · have h2 : ∀ j, u j ∈ Finset.Icc 1 n := hrange_iff.mp h1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hcard, Nat.cast_pow, inv_pow]
    · have h2 : ¬ ∀ j, u j ∈ Finset.Icc 1 n := fun h ↦ h1 (hrange_iff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  · have hce := erw_cond_step_law S prob hprob k toNat hinj n
    refine hce.trans (ae_of_all P fun ω ↦ ?_)
    have hmem : ∀ v : S n, ∀ j : Fin (k n), toNat n v j ∈ Finset.Icc 1 n := by
      intro v j
      simp only [Finset.mem_Icc, toNat]
      have hv := (v j).isLt
      omega
    have hcnt := histPlusCount_eq_samplePlusCount S k toNat hmem ω (ω (n + 1)).1
    dsimp [prob, U, X]
    split_ifs
    · rw [hcnt]
    · contradiction

/-- Existence of a genuine filtered probability space (constructed via `Kernel.trajMeasure`)
realizing the without-replacement elephant random walk with multiple extractions
(`IsWithoutReplacementERW`). -/
theorem exists_withoutReplacementERW {n₀ : ℕ} (_hn₀ : 1 ≤ n₀) (k : ℕ → ℕ)
    (hk : ∀ n ≥ n₀, 1 ≤ k n ∧ k n ≤ n) {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (U : (n : ℕ) → Ω → (Fin (k n) → ℕ)),
      IsWithoutReplacementERW P ℱ X n₀ k U p q f := by
  let S : ℕ → Type := fun n ↦
    {u : Fin (k n) → Fin (max (k n) n) // Function.Injective u}
  have : ∀ n, Nonempty (S n) := fun n ↦
    ⟨⟨Fin.castLE (le_max_left (k n) n), fun a b h ↦ by
      simpa using Fin.castLE_injective (le_max_left (k n) n) h⟩⟩
  let toNat : ∀ n, S n → (Fin (k n) → ℕ) := fun n u j ↦ (u.1 j).1 + 1
  have hinj : ∀ n, Function.Injective (toNat n) := fun n u v huv ↦ by
    ext j
    have hj := congr_fun huv j
    dsimp [toNat] at hj
    omega
  let prob : (n : ℕ) → (Π i : Finset.Iic n, ERWCoord S i) → S n → ℝ := fun n hist u ↦
    if _hn : n₀ ≤ n then
      reinforcementProb p f ((histPlusCount S k toNat n hist u : ℝ) / (k n))
    else q
  have hprob : ∀ n hist u, prob n hist u ∈ Icc (0 : ℝ) 1 := by
    intro n hist u
    dsimp [prob]
    split_ifs with hn
    · have hk1 : 1 ≤ k n := (hk n hn).1
      have hcnt : (histPlusCount S k toNat n hist u : ℝ) / (k n) ∈ Icc (0 : ℝ) 1 := by
        have hle := histPlusCount_le S k toNat n hist u
        have hkpos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hkpos]
        exact_mod_cast hle
      have hg := reinforcementProb_mem_Icc p (hf _ hcnt).1 (hf _ hcnt).2
      exact ⟨le_trans (le_min hp0 (by linarith)) hg.1, le_trans hg.2 (max_le hp1 (by linarith))⟩
    · exact ⟨hq0, hq1⟩
  let P : Measure (Π t, ERWCoord S t) :=
    Kernel.trajMeasure (Measure.dirac (erwInit S)) (erwKernel S prob hprob)
  let ℱ : Filtration ℕ inferInstance := Filtration.piLE (X := ERWCoord S)
  let X : ℕ → (Π t, ERWCoord S t) → ℝ := erwX S
  let U : (n : ℕ) → (Π t, ERWCoord S t) → (Fin (k n) → ℕ) := fun n ω ↦ toNat n (ω (n + 1)).1
  refine ⟨Π t, ERWCoord S t, inferInstance, P, inferInstance, ℱ, X, U, ?_⟩
  refine
    { step_zero := fun _ ↦ rfl
      step_pm_one := erw_step_pm_one S
      adapted_X := erw_adapted_X S
      measurable_U := erw_measurable_U S k toNat
      init_rademacher := fun i hi ↦ ?_
      sample_indep := fun n _ ↦ erw_sample_indep S prob hprob k toNat n
      sample_law := fun n hn u ↦ ?_
      cond_step_law := fun n hn ↦ ?_ }
  · have hi_mem := Finset.mem_Icc.mp hi
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by omega)
    subst hm
    have hm_lt : m < n₀ := by omega
    exact erw_rademacher_of_const_prob S prob hprob hq0 hq1 (m := m) fun hist u ↦ by
      simp [prob, hm_lt.not_ge]
  · rw [erw_sample_law S prob hprob k toNat hinj n u]
    have hkn : k n ≤ n := (hk n hn).2
    have hmax : max (k n) n = n := max_eq_right hkn
    have hequiv : S n ≃ (Fin (k n) ↪ Fin (max (k n) n)) :=
      { toFun := fun v ↦ ⟨v.1, v.2⟩
        invFun := fun e ↦ ⟨e, e.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcard : Fintype.card (S n) = n.choose (k n) * (k n).factorial := by
      rw [Fintype.card_congr hequiv, Fintype.card_embedding_eq, Fintype.card_fin,
        Fintype.card_fin, hmax, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
    have hrange_iff : u ∈ Set.range (toNat n) ↔
        Function.Injective u ∧ ∀ j, u j ∈ Finset.Icc 1 n := by
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨fun a b h ↦ ?_, fun j ↦ ?_⟩
        · dsimp [toNat] at h
          exact v.2 (Fin.ext (by omega))
        · simp only [Finset.mem_Icc, toNat]
          have hv := (v.1 j).isLt
          omega
      · rintro ⟨hu_inj, hu_mem⟩
        have hvinj : Function.Injective (fun j : Fin (k n) ↦ (⟨u j - 1, by
            have := Finset.mem_Icc.mp (hu_mem j); omega⟩ : Fin (max (k n) n))) := by
          intro a b hab
          have := Fin.mk.inj hab
          have ha := Finset.mem_Icc.mp (hu_mem a)
          have hb := Finset.mem_Icc.mp (hu_mem b)
          exact hu_inj (by omega)
        refine ⟨⟨_, hvinj⟩, ?_⟩
        ext j
        have := Finset.mem_Icc.mp (hu_mem j)
        dsimp [toNat]
        omega
    by_cases h1 : u ∈ Set.range (toNat n)
    · have h2 : Function.Injective u ∧ ∀ j, u j ∈ Finset.Icc 1 n := hrange_iff.mp h1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), hcard, Nat.cast_mul]
    · have h2 : ¬ (Function.Injective u ∧ ∀ j, u j ∈ Finset.Icc 1 n) :=
        fun h ↦ h1 (hrange_iff.mpr h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
  · have hce := erw_cond_step_law S prob hprob k toNat hinj n
    refine hce.trans (ae_of_all P fun ω ↦ ?_)
    have hkn : k n ≤ n := (hk n hn).2
    have hmem : ∀ v : S n, ∀ j : Fin (k n), toNat n v j ∈ Finset.Icc 1 n := by
      intro v j
      simp only [Finset.mem_Icc, toNat]
      have hv := (v.1 j).isLt
      omega
    have hcnt := histPlusCount_eq_samplePlusCount S k toNat hmem ω (ω (n + 1)).1
    dsimp [prob, U, X]
    split_ifs
    · rw [hcnt]
    · contradiction

end

end Papers.arxiv_2507_14626
