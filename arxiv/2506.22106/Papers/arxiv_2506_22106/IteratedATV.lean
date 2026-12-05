module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Beiglböck, Markus Zona, "Pinsker's
   inequality for adapted total variation", arXiv:2506.22106, https://arxiv.org/abs/2506.22106.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22106.IteratedBicausal

import PaperLib.MeasureTheory.Measure.Lattice
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Iterated Adapted Total Variation Formula and Optimal Attainment

This module establishes the iterated total-variation expansion of adapted total variation (`aTV`)
via `iteratedMeetMeasure` and exact attainment by any bicausal coupling whose initial and
conditional kernels are maximal couplings almost everywhere.

## Main declarations

* `Papers.arxiv_2506_22106.iteratedMeetMeasure`,
  `Papers.arxiv_2506_22106.iteratedMeetMeasure_zero`,
  `Papers.arxiv_2506_22106.iteratedMeetMeasure_succ`,
  `Papers.arxiv_2506_22106.iteratedMeetMeasure_le_prefixLaw_left`,
  `Papers.arxiv_2506_22106.iteratedMeetMeasure_le_prefixLaw_right`,
  `Papers.arxiv_2506_22106.iteratedMeetMeasure_univ_le_one`: iterated meet measure
  `((μ₀ ⊓ ν₀) ⊗ (μ^{x₀} ⊓ ν^{x₀}) ⊗ ...)` on prefix spaces.
* `Papers.arxiv_2506_22106.aTV_eq_sum_lintegral_etvDist`,
  `Papers.arxiv_2506_22106.aTV_succ_eq_etvDist_add_sum_lintegral`,
  `Papers.arxiv_2506_22106.toReal_aTV_eq_sum_integral_tvDist`: iterated meet-measure expansion
  of `aTV` into conditional total-variation integrals.
* `Papers.arxiv_2506_22106.exists_optimal_bicausalCoupling`,
  `Papers.arxiv_2506_22106.isOptimal_of_isMaximalCoupling_iterated`,
  `Papers.arxiv_2506_22106.isOptimal_of_forall_prefix_isMaximalCoupling`: attainment of `aTV`
  and optimality of any coupling with almost-everywhere maximal conditional couplings.

## Source correspondence

From `Main.tex` (arXiv:2506.22106):
* Section 2: `iteratedMeetMeasure`, `aTV_eq_sum_lintegral_etvDist`,
  `aTV_succ_eq_etvDist_add_sum_lintegral`, `toReal_aTV_eq_sum_integral_tvDist`,
  `exists_optimal_bicausalCoupling`, `isOptimal_of_isMaximalCoupling_iterated`,
  `isOptimal_of_forall_prefix_isMaximalCoupling`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_22106

/-! ### 1. Private Disintegration and Equivalence Helpers -/

section Helpers

private lemma eq_of_le_of_measure_univ_eq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] (hle : μ ≤ ν) (huniv : μ univ = ν univ) :
    μ = ν := by
  let _ : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hle
  have hsub : (ν - μ) univ = 0 := by
    rw [Measure.sub_apply .univ hle, huniv, tsub_self]
  have h0 : ν - μ = 0 := Measure.measure_univ_eq_zero.mp hsub
  calc μ = ν - μ + μ := by rw [h0, zero_add]
    _ = ν := Measure.sub_add_cancel_of_le hle

private lemma eq_dirac_of_subsingleton {α : Type*} [MeasurableSpace α] [Subsingleton α]
    (a : α) (μ : Measure α) [IsProbabilityMeasure μ] : μ = Measure.dirac a := by
  ext s _
  by_cases ha : a ∈ s
  · have hs : s = univ := eq_univ_iff_forall.2 fun x ↦ (Subsingleton.elim x a) ▸ ha
    rw [hs, measure_univ, measure_univ]
  · have hs : s = ∅ := eq_empty_iff_forall_notMem.2 fun x hx ↦ ha ((Subsingleton.elim a x) ▸ hx)
    rw [hs, measure_empty, measure_empty]

private lemma compProd_dirac_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (κ : Kernel α β) [IsFiniteKernel κ] :
    Measure.dirac a ⊗ₘ κ = (Measure.dirac a).prod (κ a) := by
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_dirac' a (κ.measurable_kernel_prodMk_left hs),
    Measure.prod_apply hs, lintegral_dirac' a (measurable_measure_prodMk_left hs)]

private lemma condKernel_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {μ ν : Measure (α × β)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
    μ.condKernel = ν.condKernel := by
  subst h; rfl

private def finOneHeadEquiv (X : Fin 1 → Type*) [∀ i, MeasurableSpace (X i)] :
    (∀ i : Fin 1, X i) ≃ᵐ X 0 where
  toFun x := x 0
  invFun x₀ := Fin.cases x₀ (fun j ↦ j.elim0)
  left_inv _ := funext (Fin.cases rfl (fun j ↦ j.elim0))
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply 0
  measurable_invFun := measurable_pi_iff.mpr (Fin.cases measurable_id (fun j ↦ j.elim0))

private lemma etvDist_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist (μ.map e) (ν.map e) = etvDist μ ν := by
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  have hsup (ρ₁ ρ₂ : Measure α) :
      (⨆ (B : Set β) (_ : MeasurableSet B), ρ₁.map e B - ρ₂.map e B) =
        ⨆ (A : Set α) (_ : MeasurableSet A), ρ₁ A - ρ₂ A := by
    refine le_antisymm (iSup₂_le fun B hB ↦ ?_) (iSup₂_le fun A hA ↦ ?_)
    · rw [Measure.map_apply e.measurable hB, Measure.map_apply e.measurable hB]
      exact le_iSup₂ (f := fun A _ ↦ ρ₁ A - ρ₂ A) (e ⁻¹' B) (e.measurable hB)
    · have hB : MeasurableSet (e.symm ⁻¹' A) := e.symm.measurable hA
      have hpre : e ⁻¹' (e.symm ⁻¹' A) = A := by ext x; simp
      rw [← hpre, ← Measure.map_apply e.measurable hB, ← Measure.map_apply e.measurable hB]
      exact le_iSup₂ (f := fun B _ ↦ ρ₁.map e B - ρ₂.map e B) (e.symm ⁻¹' A) hB
  rw [hsup μ ν, hsup ν μ]

end Helpers

/-! ### 2. Iterated Meet Measure and Adapted Total Variation Expansion -/

section IteratedFormula

/-- The `m`-step **iterated meet measure** `((μ_0 ⊓ ν_0) ⊗ (μ^{x_0} ⊓ ν^{x_0}) ⊗ ...)` on the
prefix space `PrefixSpace X m hm`. -/
def iteratedMeetMeasure {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ ν : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (m : ℕ) → (hm : m ≤ n) → Measure (PrefixSpace X m hm)
  | 0, _ => Measure.dirac isEmptyElim
  | m + 1, hm =>
    let _ := instIsFiniteKernelCondMarginal μ ⟨m, hm⟩
    let _ := instIsFiniteKernelCondMarginal ν ⟨m, hm⟩
    (iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm) ⊗ₘ
        diagMeetKernel (condMarginal μ ⟨m, hm⟩) (condMarginal ν ⟨m, hm⟩)).map
      (prefixSnocEquiv X m hm).symm

/-- Base value of `iteratedMeetMeasure` at length `0`. -/
lemma iteratedMeetMeasure_zero {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ ν : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h0 : 0 ≤ n := Nat.zero_le n) :
    iteratedMeetMeasure μ ν 0 h0 = Measure.dirac isEmptyElim := rfl

/-- Recursive step of `iteratedMeetMeasure` at length `m + 1 ≤ n`. -/
lemma iteratedMeetMeasure_succ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ ν : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (m : ℕ) (hm : m + 1 ≤ n) :
    iteratedMeetMeasure μ ν (m + 1) hm =
      let _ := instIsFiniteKernelCondMarginal μ ⟨m, hm⟩
      let _ := instIsFiniteKernelCondMarginal ν ⟨m, hm⟩
      (iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm) ⊗ₘ
          diagMeetKernel (condMarginal μ ⟨m, hm⟩) (condMarginal ν ⟨m, hm⟩)).map
        (prefixSnocEquiv X m hm).symm := rfl

/-- Every `iteratedMeetMeasure μ ν m hm` is dominated by `prefixLaw μ m hm`. -/
lemma iteratedMeetMeasure_le_prefixLaw_left {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ (m : ℕ) (hm : m ≤ n), iteratedMeetMeasure μ ν m hm ≤ prefixLaw μ m hm
  | 0, hm => by
    let _ : Subsingleton (PrefixSpace X 0 hm) := ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
    rw [iteratedMeetMeasure_zero μ ν, eq_dirac_of_subsingleton isEmptyElim (prefixLaw μ 0 hm)]
  | m + 1, hm => by
    let _ := instIsFiniteKernelCondMarginal μ ⟨m, hm⟩
    let _ := instIsFiniteKernelCondMarginal ν ⟨m, hm⟩
    let _ : IsFiniteMeasure (iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm)) :=
      isFiniteMeasure_of_le (prefixLaw μ m (Nat.le_of_succ_le hm))
        (iteratedMeetMeasure_le_prefixLaw_left μ ν m (Nat.le_of_succ_le hm))
    rw [iteratedMeetMeasure_succ μ ν, prefixLaw_succ_eq_compProd μ m hm]
    refine Measure.map_mono ?_ (prefixSnocEquiv X m hm).symm.measurable
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
    calc ∫⁻ w, diagMeetKernel (condMarginal μ ⟨m, hm⟩) (condMarginal ν ⟨m, hm⟩) w
          (Prod.mk w ⁻¹' S) ∂(iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm))
        ≤ ∫⁻ w, condMarginal μ ⟨m, hm⟩ w (Prod.mk w ⁻¹' S)
          ∂(iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm)) := by
            refine lintegral_mono fun w ↦ ?_
            rw [diagMeetKernel_apply]
            exact inf_le_left (a := condMarginal μ ⟨m, hm⟩ w) (b := condMarginal ν ⟨m, hm⟩ w) _
      _ ≤ ∫⁻ w, condMarginal μ ⟨m, hm⟩ w (Prod.mk w ⁻¹' S)
          ∂(prefixLaw μ m (Nat.le_of_succ_le hm)) :=
            lintegral_mono' (iteratedMeetMeasure_le_prefixLaw_left μ ν m (Nat.le_of_succ_le hm))
              le_rfl

/-- Every `iteratedMeetMeasure μ ν m hm` is dominated by `prefixLaw ν m hm`. -/
lemma iteratedMeetMeasure_le_prefixLaw_right {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ (m : ℕ) (hm : m ≤ n), iteratedMeetMeasure μ ν m hm ≤ prefixLaw ν m hm
  | 0, hm => by
    let _ : Subsingleton (PrefixSpace X 0 hm) := ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
    rw [iteratedMeetMeasure_zero μ ν, eq_dirac_of_subsingleton isEmptyElim (prefixLaw ν 0 hm)]
  | m + 1, hm => by
    let _ := instIsFiniteKernelCondMarginal μ ⟨m, hm⟩
    let _ := instIsFiniteKernelCondMarginal ν ⟨m, hm⟩
    let _ : IsFiniteMeasure (iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm)) :=
      isFiniteMeasure_of_le (prefixLaw ν m (Nat.le_of_succ_le hm))
        (iteratedMeetMeasure_le_prefixLaw_right μ ν m (Nat.le_of_succ_le hm))
    rw [iteratedMeetMeasure_succ μ ν, prefixLaw_succ_eq_compProd ν m hm]
    refine Measure.map_mono ?_ (prefixSnocEquiv X m hm).symm.measurable
    refine Measure.le_iff.2 fun S hS ↦ ?_
    rw [Measure.compProd_apply hS, Measure.compProd_apply hS]
    calc ∫⁻ w, diagMeetKernel (condMarginal μ ⟨m, hm⟩) (condMarginal ν ⟨m, hm⟩) w
          (Prod.mk w ⁻¹' S) ∂(iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm))
        ≤ ∫⁻ w, condMarginal ν ⟨m, hm⟩ w (Prod.mk w ⁻¹' S)
          ∂(iteratedMeetMeasure μ ν m (Nat.le_of_succ_le hm)) := by
            refine lintegral_mono fun w ↦ ?_
            rw [diagMeetKernel_apply]
            exact inf_le_right (a := condMarginal μ ⟨m, hm⟩ w) (b := condMarginal ν ⟨m, hm⟩ w) _
      _ ≤ ∫⁻ w, condMarginal ν ⟨m, hm⟩ w (Prod.mk w ⁻¹' S)
          ∂(prefixLaw ν m (Nat.le_of_succ_le hm)) :=
            lintegral_mono' (iteratedMeetMeasure_le_prefixLaw_right μ ν m (Nat.le_of_succ_le hm))
              le_rfl

/-- Finite-measure instance for `iteratedMeetMeasure`. -/
instance instIsFiniteMeasureIteratedMeetMeasure {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : ℕ) (hm : m ≤ n) :
    IsFiniteMeasure (iteratedMeetMeasure μ ν m hm) :=
  isFiniteMeasure_of_le (prefixLaw μ m hm) (iteratedMeetMeasure_le_prefixLaw_left μ ν m hm)

/-- Every `iteratedMeetMeasure μ ν m hm` has total mass at most `1`. -/
lemma iteratedMeetMeasure_univ_le_one {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : ℕ) (hm : m ≤ n) :
    iteratedMeetMeasure μ ν m hm univ ≤ 1 :=
  (iteratedMeetMeasure_le_prefixLaw_left μ ν m hm univ).trans_eq measure_univ

private def condMarginalKernel {n : ℕ} {α : Type*} [MeasurableSpace α]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, Nonempty (X i)] (κ : Kernel α (∀ i, X i)) [IsMarkovKernel κ] (k : Fin n) :
    Kernel (α × PrefixSpace X k.1 (le_of_lt k.isLt)) (X k) :=
  Kernel.condKernel (κ.map (prefixStepProj X k))

private instance instIsMarkovKernelCondMarginalKernel {n : ℕ} {α : Type*} [MeasurableSpace α]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, Nonempty (X i)] (κ : Kernel α (∀ i, X i)) [IsMarkovKernel κ] (k : Fin n) :
    IsMarkovKernel (condMarginalKernel κ k) := by
  rw [condMarginalKernel]
  infer_instance

private lemma condMarginalKernel_ae_eq {n : ℕ} {α : Type*} [MeasurableSpace α]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, Nonempty (X i)] (κ : Kernel α (∀ i, X i)) [IsMarkovKernel κ] (k : Fin n) (a : α) :
    (fun w ↦ condMarginalKernel κ k (a, w)) =ᵐ[prefixLaw (κ a) k.1 (le_of_lt k.isLt)]
      condMarginal (κ a) k := by
  have hfst :
      Kernel.fst (κ.map (prefixStepProj X k)) a = prefixLaw (κ a) k.1 (le_of_lt k.isLt) := by
    rw [Kernel.fst_apply, Kernel.map_apply _ (measurable_prefixStepProj X k), prefixLaw_def,
      Measure.map_map measurable_fst (measurable_prefixStepProj X k)]
    rfl
  have hae := Kernel.condKernel_apply_eq_condKernel (κ.map (prefixStepProj X k)) a
  rw [hfst] at hae
  filter_upwards [hae] with w hw
  change Kernel.condKernel (κ.map (prefixStepProj X k)) (a, w) = _ at hw
  rw [condMarginalKernel, hw, condMarginal_eq_condKernel]
  exact DFunLike.congr_fun
    (condKernel_congr (Kernel.map_apply κ (measurable_prefixStepProj X k) a)) w

private def iteratedMeetKernel {n : ℕ} {α : Type*} [MeasurableSpace α]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, Nonempty (X i)] (κ₁ κ₂ : Kernel α (∀ i, X i))
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    (m : ℕ) → (hm : m ≤ n) → Kernel α (PrefixSpace X m hm)
  | 0, _ => Kernel.const α (Measure.dirac isEmptyElim)
  | m + 1, hm =>
    let _ := instIsMarkovKernelCondMarginalKernel κ₁ ⟨m, hm⟩
    let _ := instIsMarkovKernelCondMarginalKernel κ₂ ⟨m, hm⟩
    ((iteratedMeetKernel κ₁ κ₂ m (Nat.le_of_succ_le hm)) ⊗ₖ
        diagMeetKernel (condMarginalKernel κ₁ ⟨m, hm⟩) (condMarginalKernel κ₂ ⟨m, hm⟩)).map
      (prefixSnocEquiv X m hm).symm

private instance instIsFiniteKernelIteratedMeetKernel {n : ℕ} {α : Type*} [MeasurableSpace α]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, Nonempty (X i)] (κ₁ κ₂ : Kernel α (∀ i, X i))
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    ∀ (m : ℕ) (hm : m ≤ n), IsFiniteKernel (iteratedMeetKernel κ₁ κ₂ m hm)
  | 0, _ => by rw [iteratedMeetKernel]; infer_instance
  | m + 1, hm => by
    rw [iteratedMeetKernel]
    have _ := instIsFiniteKernelIteratedMeetKernel κ₁ κ₂ m (Nat.le_of_succ_le hm)
    let _ := instIsMarkovKernelCondMarginalKernel κ₁ ⟨m, hm⟩
    let _ := instIsMarkovKernelCondMarginalKernel κ₂ ⟨m, hm⟩
    infer_instance

private lemma iteratedMeetKernel_apply {n : ℕ} {α : Type*} [MeasurableSpace α]
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    [∀ i, Nonempty (X i)] (κ₁ κ₂ : Kernel α (∀ i, X i))
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (a : α) :
    ∀ (m : ℕ) (hm : m ≤ n),
      iteratedMeetKernel κ₁ κ₂ m hm a = iteratedMeetMeasure (κ₁ a) (κ₂ a) m hm
  | 0, hm => by
    rw [iteratedMeetKernel, Kernel.const_apply, iteratedMeetMeasure_zero (κ₁ a) (κ₂ a)]
  | m + 1, hm => by
    have _ := instIsFiniteKernelIteratedMeetKernel κ₁ κ₂ m (Nat.le_of_succ_le hm)
    let _ := instIsMarkovKernelCondMarginalKernel κ₁ ⟨m, hm⟩
    let _ := instIsMarkovKernelCondMarginalKernel κ₂ ⟨m, hm⟩
    let _ := instIsFiniteKernelCondMarginal (κ₁ a) ⟨m, hm⟩
    let _ := instIsFiniteKernelCondMarginal (κ₂ a) ⟨m, hm⟩
    rw [iteratedMeetKernel, Kernel.map_apply _ (prefixSnocEquiv X m hm).symm.measurable,
      Kernel.compProd_apply_eq_compProd_sectR, iteratedMeetKernel_apply κ₁ κ₂ a m
        (Nat.le_of_succ_le hm), iteratedMeetMeasure_succ (κ₁ a) (κ₂ a)]
    congr 1
    refine Measure.compProd_congr ?_
    have h1 := (condMarginalKernel_ae_eq κ₁ ⟨m, hm⟩ a).filter_mono
      (iteratedMeetMeasure_le_prefixLaw_left (κ₁ a) (κ₂ a) m
        (Nat.le_of_succ_le hm)).absolutelyContinuous.ae_le
    have h2 := (condMarginalKernel_ae_eq κ₂ ⟨m, hm⟩ a).filter_mono
      (iteratedMeetMeasure_le_prefixLaw_right (κ₁ a) (κ₂ a) m
        (Nat.le_of_succ_le hm)).absolutelyContinuous.ae_le
    filter_upwards [h1, h2] with w hw1 hw2
    rw [Kernel.sectR_apply, diagMeetKernel_apply, diagMeetKernel_apply, hw1, hw2]

private lemma iteratedMeetMeasure_head_tail_map {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∀ (m : ℕ) (hm : m + 1 ≤ n + 1),
      (iteratedMeetMeasure μ ν (m + 1) hm).map (prefixHeadTailEquiv X m hm) =
        let _ : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
        (headMeasure μ ⊓ headMeasure ν) ⊗ₘ
          iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) m
            (Nat.succ_le_succ_iff.mp hm)
  | 0, hm => by
    let _ : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    let _ := instIsFiniteKernelCondMarginal μ ⟨0, hm⟩
    let _ := instIsFiniteKernelCondMarginal ν ⟨0, hm⟩
    let _ : IsFiniteMeasure (headMeasure μ ⊓ headMeasure ν) :=
      isFiniteMeasure_of_le (headMeasure μ) inf_le_left
    let _ := instIsFiniteKernelIteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) 0
      (Nat.succ_le_succ_iff.mp hm)
    rw [iteratedMeetMeasure_succ μ ν, Measure.map_map (prefixHeadTailEquiv X 0 hm).measurable
      (prefixSnocEquiv X 0 hm).symm.measurable, iteratedMeetMeasure_zero μ ν, compProd_dirac_left,
      diagMeetKernel_apply]
    have hf₀ : Measurable (⇑(prefixHeadTailEquiv X 0 hm) ∘ ⇑(prefixSnocEquiv X 0 hm).symm) :=
      (prefixHeadTailEquiv X 0 hm).measurable.comp (prefixSnocEquiv X 0 hm).symm.measurable
    let _ : IsFiniteMeasure
        ((condMarginal μ ⟨0, hm⟩ isEmptyElim) ⊓ (condMarginal ν ⟨0, hm⟩ isEmptyElim)) :=
      isFiniteMeasure_of_le (condMarginal μ ⟨0, hm⟩ isEmptyElim) inf_le_left
    ext S hS
    rw [Measure.map_apply hf₀ hS, Measure.prod_apply (hf₀ hS),
      lintegral_dirac' isEmptyElim (measurable_measure_prodMk_left (hf₀ hS)),
      Measure.compProd_apply hS]
    have hcμ : condMarginal μ ⟨0, hm⟩ isEmptyElim = headMeasure μ :=
      condMarginal_zero_eq_headMeasure μ _
    have hcν : condMarginal ν ⟨0, hm⟩ isEmptyElim = headMeasure ν :=
      condMarginal_zero_eq_headMeasure ν _
    have hset : Prod.mk (isEmptyElim : PrefixSpace X 0 (Nat.zero_le (n + 1))) ⁻¹'
          ((⇑(prefixHeadTailEquiv X 0 hm) ∘ ⇑(prefixSnocEquiv X 0 hm).symm) ⁻¹' S) =
        {x₀ : X 0 | (x₀, (isEmptyElim : PrefixSpace (fun u : Fin n ↦ X u.succ) 0
          (Nat.zero_le n))) ∈ S} := by
      ext x₀
      have hval :
          (⇑(prefixHeadTailEquiv X 0 hm) ∘ ⇑(prefixSnocEquiv X 0 hm).symm)
            (isEmptyElim, x₀) =
          (x₀, (isEmptyElim : PrefixSpace (fun u : Fin n ↦ X u.succ) 0 (Nat.zero_le n))) := by
        refine Prod.ext ?_ (funext fun j ↦ j.elim0)
        dsimp only [Function.comp_apply, prefixHeadTailEquiv_apply, prefixSnocEquiv_symm_apply]
        exact Fin.snoc_last (α := fun k : Fin 1 ↦ X ⟨k.1, lt_of_lt_of_le k.isLt hm⟩)
          x₀ isEmptyElim
      simp only [mem_preimage, hval]
      exact Iff.rfl
    have hm_set : MeasurableSet {x₀ : X 0 |
        (x₀, (isEmptyElim : PrefixSpace (fun u : Fin n ↦ X u.succ) 0 (Nat.zero_le n))) ∈ S} :=
      (measurable_id.prodMk measurable_const) hS
    rw [hcμ, hcν, hset]
    change (headMeasure μ ⊓ headMeasure ν) {x₀ : X 0 |
        (x₀, (isEmptyElim : PrefixSpace (fun u : Fin n ↦ X u.succ) 0 (Nat.zero_le n))) ∈ S} = _
    rw [← lintegral_indicator_one hm_set]
    refine lintegral_congr fun x₀ ↦ ?_
    rw [iteratedMeetKernel, Kernel.const_apply,
      Measure.dirac_apply' _ (measurable_prodMk_left hS)]
    simp only [Set.indicator]
    rfl
  | m + 1, hm => by
    let _ : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    let Y := fun u : Fin n ↦ X u.succ
    have hm_sub : m + 1 ≤ n := Nat.succ_le_succ_iff.mp hm
    have hm_prev : m + 1 ≤ n + 1 := Nat.le_of_succ_le hm
    have hIH := iteratedMeetMeasure_head_tail_map μ ν m hm_prev
    let _ := instIsFiniteKernelCondMarginal μ ⟨m + 1, hm⟩
    let _ := instIsFiniteKernelCondMarginal ν ⟨m + 1, hm⟩
    let _ : IsFiniteMeasure (headMeasure μ ⊓ headMeasure ν) :=
      isFiniteMeasure_of_le (headMeasure μ) inf_le_left
    let _ := instIsFiniteKernelIteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) m
      (Nat.le_of_succ_le hm_sub)
    let _ := instIsFiniteKernelIteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) (m + 1)
      hm_sub
    have hcompat_μ := condMarginal_tailCondKernel_ae_eq μ ⟨m, hm_sub⟩
    have hcompat_ν := condMarginal_tailCondKernel_ae_eq ν ⟨m, hm_sub⟩
    have hcompat_μ' : ∀ᵐ x₀ ∂(headMeasure μ ⊓ headMeasure ν),
        ∀ᵐ q ∂(prefixLaw (tailCondKernel μ x₀) m (Nat.le_of_succ_le hm_sub)),
          condMarginal (tailCondKernel μ x₀) ⟨m, hm_sub⟩ q =
            condMarginal μ ⟨m + 1, hm⟩
              ((prefixHeadTailEquiv X m hm_prev).symm (x₀, q)) :=
      hcompat_μ.filter_mono (Measure.absolutelyContinuous_of_le inf_le_left).ae_le
    have hcompat_ν' : ∀ᵐ x₀ ∂(headMeasure μ ⊓ headMeasure ν),
        ∀ᵐ q ∂(prefixLaw (tailCondKernel ν x₀) m (Nat.le_of_succ_le hm_sub)),
          condMarginal (tailCondKernel ν x₀) ⟨m, hm_sub⟩ q =
            condMarginal ν ⟨m + 1, hm⟩
              ((prefixHeadTailEquiv X m hm_prev).symm (x₀, q)) :=
      hcompat_ν.filter_mono (Measure.absolutelyContinuous_of_le inf_le_right).ae_le
    ext S hS
    rw [iteratedMeetMeasure_succ μ ν,
      Measure.map_apply (prefixHeadTailEquiv X (m + 1) hm).measurable hS,
      Measure.map_apply (prefixSnocEquiv X (m + 1) hm).symm.measurable
        ((prefixHeadTailEquiv X (m + 1) hm).measurable hS),
      Measure.compProd_apply ((prefixSnocEquiv X (m + 1) hm).symm.measurable
        ((prefixHeadTailEquiv X (m + 1) hm).measurable hS)),
      Measure.compProd_apply hS]
    have hlhs_map :
        ∫⁻ p, diagMeetKernel (condMarginal μ ⟨m + 1, hm⟩) (condMarginal ν ⟨m + 1, hm⟩) p
            (Prod.mk p ⁻¹' ((prefixSnocEquiv X (m + 1) hm).symm ⁻¹'
              ((prefixHeadTailEquiv X (m + 1) hm) ⁻¹' S)))
          ∂(iteratedMeetMeasure μ ν (m + 1) hm_prev) =
        ∫⁻ r : X 0 × PrefixSpace Y m (Nat.le_of_succ_le hm_sub),
            diagMeetKernel (condMarginal μ ⟨m + 1, hm⟩) (condMarginal ν ⟨m + 1, hm⟩)
                ((prefixHeadTailEquiv X m hm_prev).symm r)
                {y : X ⟨m + 1, hm⟩ | (r.1, (prefixSnocEquiv Y m hm_sub).symm (r.2, y)) ∈ S}
              ∂((headMeasure μ ⊓ headMeasure ν) ⊗ₘ
                iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) m
                  (Nat.le_of_succ_le hm_sub)) := by
      have hmeas_int : Measurable fun p : PrefixSpace X (m + 1) hm_prev ↦
          diagMeetKernel (condMarginal μ ⟨m + 1, hm⟩) (condMarginal ν ⟨m + 1, hm⟩) p
            (Prod.mk p ⁻¹' ((prefixSnocEquiv X (m + 1) hm).symm ⁻¹'
              ((prefixHeadTailEquiv X (m + 1) hm) ⁻¹' S))) :=
        Kernel.measurable_kernel_prodMk_left ((prefixSnocEquiv X (m + 1) hm).symm.measurable
          ((prefixHeadTailEquiv X (m + 1) hm).measurable hS))
      have hid_map :
          ((iteratedMeetMeasure μ ν (m + 1) hm_prev).map (prefixHeadTailEquiv X m hm_prev)).map
            (prefixHeadTailEquiv X m hm_prev).symm =
          iteratedMeetMeasure μ ν (m + 1) hm_prev := by
        rw [Measure.map_map (prefixHeadTailEquiv X m hm_prev).symm.measurable
          (prefixHeadTailEquiv X m hm_prev).measurable,
          show (⇑(prefixHeadTailEquiv X m hm_prev).symm ∘ ⇑(prefixHeadTailEquiv X m hm_prev)) = id
            from funext (prefixHeadTailEquiv X m hm_prev).left_inv, Measure.map_id]
      nth_rw 1 [← hid_map, hIH]
      rw [lintegral_map hmeas_int (prefixHeadTailEquiv X m hm_prev).symm.measurable]
      refine lintegral_congr fun r ↦ ?_
      have hset : Prod.mk ((prefixHeadTailEquiv X m hm_prev).symm r) ⁻¹'
            ((prefixSnocEquiv X (m + 1) hm).symm ⁻¹'
              ((prefixHeadTailEquiv X (m + 1) hm) ⁻¹' S)) =
          {y : X ⟨m + 1, hm⟩ | (r.1, (prefixSnocEquiv Y m hm_sub).symm (r.2, y)) ∈ S} := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq]
        have hcomp :
            prefixHeadTailEquiv X (m + 1) hm
              ((prefixSnocEquiv X (m + 1) hm).symm
                ((prefixHeadTailEquiv X m hm_prev).symm r, y)) =
              (r.1, (prefixSnocEquiv Y m hm_sub).symm (r.2, y)) := by
          refine Prod.ext ?_ (funext fun j ↦ ?_)
          · dsimp only [prefixHeadTailEquiv_apply, prefixHeadTailEquiv_symm_apply,
              prefixSnocEquiv_symm_apply]
            exact (Fin.snoc_castSucc _ _ (0 : Fin (m + 1))).trans (Fin.cons_zero _ _)
          · refine Fin.lastCases ?_ (fun i ↦ ?_) j
            · dsimp only [prefixHeadTailEquiv_apply, prefixHeadTailEquiv_symm_apply,
                prefixSnocEquiv_symm_apply]
              refine Eq.trans (Fin.snoc_last _ _) ?_
              symm
              exact Fin.snoc_last _ _
            · dsimp only [prefixHeadTailEquiv_apply, prefixHeadTailEquiv_symm_apply,
                prefixSnocEquiv_symm_apply]
              refine Eq.trans (Fin.snoc_castSucc _ _ i.succ) (Eq.trans (Fin.cons_succ _ _ _) ?_)
              symm
              exact Fin.snoc_castSucc _ _ i
        rw [hcomp]
      rw [hset]
    rw [hlhs_map, Measure.lintegral_compProd]
    · refine lintegral_congr_ae ?_
      filter_upwards [hcompat_μ', hcompat_ν'] with x₀ hxμ hxν
      let _ := instIsFiniteKernelCondMarginal (tailCondKernel μ x₀) ⟨m, hm_sub⟩
      let _ := instIsFiniteKernelCondMarginal (tailCondKernel ν x₀) ⟨m, hm_sub⟩
      have hle_μ := iteratedMeetMeasure_le_prefixLaw_left (tailCondKernel μ x₀)
        (tailCondKernel ν x₀) m (Nat.le_of_succ_le hm_sub)
      have hle_ν := iteratedMeetMeasure_le_prefixLaw_right (tailCondKernel μ x₀)
        (tailCondKernel ν x₀) m (Nat.le_of_succ_le hm_sub)
      have hker_eq : iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) m
          (Nat.le_of_succ_le hm_sub) x₀ =
          iteratedMeetMeasure (tailCondKernel μ x₀) (tailCondKernel ν x₀) m
            (Nat.le_of_succ_le hm_sub) :=
        iteratedMeetKernel_apply (tailCondKernel μ) (tailCondKernel ν) x₀ m
          (Nat.le_of_succ_le hm_sub)
      have hcompat_q :
          ∀ᵐ q ∂(iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) m
            (Nat.le_of_succ_le hm_sub) x₀),
            diagMeetKernel (condMarginal μ ⟨m + 1, hm⟩) (condMarginal ν ⟨m + 1, hm⟩)
                ((prefixHeadTailEquiv X m hm_prev).symm (x₀, q))
                {y : X ⟨m + 1, hm⟩ | (x₀, (prefixSnocEquiv Y m hm_sub).symm (q, y)) ∈ S} =
              diagMeetKernel (condMarginal (tailCondKernel μ x₀) ⟨m, hm_sub⟩)
                (condMarginal (tailCondKernel ν x₀) ⟨m, hm_sub⟩) q
                {y : X ⟨m + 1, hm⟩ | (x₀, (prefixSnocEquiv Y m hm_sub).symm (q, y)) ∈ S} := by
        rw [hker_eq]
        have hxμ' := hxμ.filter_mono hle_μ.absolutelyContinuous.ae_le
        have hxν' := hxν.filter_mono hle_ν.absolutelyContinuous.ae_le
        filter_upwards [hxμ', hxν'] with q hq1 hq2
        rw [diagMeetKernel_apply, diagMeetKernel_apply, hq1, hq2]
      calc ∫⁻ q, diagMeetKernel (condMarginal μ ⟨m + 1, hm⟩) (condMarginal ν ⟨m + 1, hm⟩)
              ((prefixHeadTailEquiv X m hm_prev).symm (x₀, q))
              {y : X ⟨m + 1, hm⟩ | (x₀, (prefixSnocEquiv Y m hm_sub).symm (q, y)) ∈ S}
            ∂(iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) m
              (Nat.le_of_succ_le hm_sub) x₀)
          = ∫⁻ q, diagMeetKernel (condMarginal (tailCondKernel μ x₀) ⟨m, hm_sub⟩)
                (condMarginal (tailCondKernel ν x₀) ⟨m, hm_sub⟩) q
                {y : X ⟨m + 1, hm⟩ | (x₀, (prefixSnocEquiv Y m hm_sub).symm (q, y)) ∈ S}
              ∂(iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) m
                (Nat.le_of_succ_le hm_sub) x₀) :=
              lintegral_congr_ae hcompat_q
        _ = (iteratedMeetMeasure (tailCondKernel μ x₀) (tailCondKernel ν x₀) m
              (Nat.le_of_succ_le hm_sub) ⊗ₘ
              diagMeetKernel (condMarginal (tailCondKernel μ x₀) ⟨m, hm_sub⟩)
                (condMarginal (tailCondKernel ν x₀) ⟨m, hm_sub⟩))
              ((prefixSnocEquiv Y m hm_sub).symm ⁻¹' (Prod.mk x₀ ⁻¹' S)) := by
            rw [hker_eq, Measure.compProd_apply ((prefixSnocEquiv Y m hm_sub).symm.measurable
              (measurable_prodMk_left hS))]
            rfl
        _ = iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) (m + 1) hm_sub x₀
              (Prod.mk x₀ ⁻¹' S) := by
            rw [iteratedMeetKernel_apply (tailCondKernel μ) (tailCondKernel ν) x₀ (m + 1) hm_sub,
              iteratedMeetMeasure_succ,
              Measure.map_apply (prefixSnocEquiv Y m hm_sub).symm.measurable
                (measurable_prodMk_left hS)]
    · have hm_fn : Measurable fun r : X 0 × PrefixSpace Y m (Nat.le_of_succ_le hm_sub) ↦
          diagMeetKernel (condMarginal μ ⟨m + 1, hm⟩) (condMarginal ν ⟨m + 1, hm⟩)
            ((prefixHeadTailEquiv X m hm_prev).symm r)
            {y : X ⟨m + 1, hm⟩ | (r.1, (prefixSnocEquiv Y m hm_sub).symm (r.2, y)) ∈ S} := by
        let g_tot : (X 0 × PrefixSpace Y m (Nat.le_of_succ_le hm_sub)) × X ⟨m + 1, hm⟩ →
            X 0 × PrefixSpace Y (m + 1) hm_sub :=
          fun q ↦ (q.1.1, (prefixSnocEquiv Y m hm_sub).symm (q.1.2, q.2))
        have hg_meas : Measurable g_tot :=
          (measurable_fst.comp measurable_fst).prodMk
            ((prefixSnocEquiv Y m hm_sub).symm.measurable.comp
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
        let κ_comap := (diagMeetKernel (condMarginal μ ⟨m + 1, hm⟩)
          (condMarginal ν ⟨m + 1, hm⟩)).comap (prefixHeadTailEquiv X m hm_prev).symm
          (prefixHeadTailEquiv X m hm_prev).symm.measurable
        exact Kernel.measurable_kernel_prodMk_left (κ := κ_comap) (hg_meas hS)
      exact hm_fn

/-- **Iterated representation of adapted total variation** (`Fin n`):
`aTV μ ν = ∑ k : Fin n, ∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x) ∂ρ_k`
where `ρ_k := iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)`. -/
theorem aTV_eq_sum_lintegral_etvDist :
    ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
      (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      aTV μ ν = ∑ k : Fin n,
        ∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
          ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))
  | 0, _, _, _, μ, ν, _, _ => by
    rw [aTV_n0, Finset.univ_eq_empty, Finset.sum_empty]
  | n + 1, X, _, _, μ, ν, _, _ => by
    let _ : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    let _ : IsFiniteMeasure (headMeasure μ ⊓ headMeasure ν) :=
      isFiniteMeasure_of_le (headMeasure μ) inf_le_left
    rw [aTV_eq_etvDist_add_lintegral]
    have hIH : ∀ x₀ : X 0,
        aTV (tailCondKernel μ x₀) (tailCondKernel ν x₀) =
          ∑ j : Fin n,
            ∫⁻ q, etvDist (condMarginal (tailCondKernel μ x₀) j q)
              (condMarginal (tailCondKernel ν x₀) j q)
              ∂(iteratedMeetMeasure (tailCondKernel μ x₀) (tailCondKernel ν x₀)
                j.1 (le_of_lt j.isLt)) := fun x₀ ↦
      aTV_eq_sum_lintegral_etvDist (tailCondKernel μ x₀) (tailCondKernel ν x₀)
    simp_rw [hIH]
    have hterm_meas : ∀ j : Fin n, Measurable fun x₀ : X 0 ↦
        ∫⁻ q, etvDist (condMarginal (tailCondKernel μ x₀) j q)
          (condMarginal (tailCondKernel ν x₀) j q)
          ∂(iteratedMeetMeasure (tailCondKernel μ x₀) (tailCondKernel ν x₀)
            j.1 (le_of_lt j.isLt)) := by
      intro j
      let κ₁ := condMarginalKernel (tailCondKernel μ) j
      let κ₂ := condMarginalKernel (tailCondKernel ν) j
      let κm := iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) j.1 (le_of_lt j.isLt)
      let _ := instIsFiniteKernelIteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν) j.1
        (le_of_lt j.isLt)
      have heq_ae :
          (fun x₀ ↦ ∫⁻ q, etvDist (condMarginal (tailCondKernel μ x₀) j q)
              (condMarginal (tailCondKernel ν x₀) j q)
              ∂(iteratedMeetMeasure (tailCondKernel μ x₀) (tailCondKernel ν x₀)
                j.1 (le_of_lt j.isLt))) =
          (fun x₀ ↦ ∫⁻ q, etvDist (κ₁ (x₀, q)) (κ₂ (x₀, q)) ∂(κm x₀)) := by
        ext x₀
        rw [iteratedMeetKernel_apply]
        refine lintegral_congr_ae ?_
        have hle1 := (iteratedMeetMeasure_le_prefixLaw_left (tailCondKernel μ x₀)
          (tailCondKernel ν x₀) j.1 (le_of_lt j.isLt)).absolutelyContinuous.ae_le
        have hle2 := (iteratedMeetMeasure_le_prefixLaw_right (tailCondKernel μ x₀)
          (tailCondKernel ν x₀) j.1 (le_of_lt j.isLt)).absolutelyContinuous.ae_le
        filter_upwards [(condMarginalKernel_ae_eq (tailCondKernel μ) j x₀).filter_mono hle1,
          (condMarginalKernel_ae_eq (tailCondKernel ν) j x₀).filter_mono hle2] with q hq1 hq2
        rw [hq1, hq2]
      rw [heq_ae]
      have hm_etv : Measurable fun p : X 0 ×
          PrefixSpace (fun u : Fin n ↦ X u.succ) j.1 (le_of_lt j.isLt) ↦
          etvDist (κ₁ p) (κ₂ p) :=
        (measurable_etvDist_kernels κ₁ κ₂).comp (measurable_id.prodMk measurable_id)
      exact hm_etv.lintegral_kernel_prod_right' (κ := κm)
    rw [lintegral_finsetSum Finset.univ (fun j _ ↦ hterm_meas j)]
    have h0_term :
        ∫⁻ x, etvDist (condMarginal μ 0 x) (condMarginal ν 0 x)
            ∂(iteratedMeetMeasure μ ν 0 (Nat.zero_le (n + 1))) =
          etvDist (headMeasure μ) (headMeasure ν) := by
      have hc (x : PrefixSpace X 0 (Nat.zero_le (n + 1))) :
          etvDist (condMarginal μ 0 x) (condMarginal ν 0 x) =
            etvDist (headMeasure μ) (headMeasure ν) := by
        rw [condMarginal_zero_eq_headMeasure, condMarginal_zero_eq_headMeasure]
      calc ∫⁻ x, etvDist (condMarginal μ 0 x) (condMarginal ν 0 x)
              ∂(iteratedMeetMeasure μ ν 0 (Nat.zero_le (n + 1)))
          = ∫⁻ _, etvDist (headMeasure μ) (headMeasure ν)
              ∂(iteratedMeetMeasure μ ν 0 (Nat.zero_le (n + 1))) := lintegral_congr hc
        _ = etvDist (headMeasure μ) (headMeasure ν) *
              (iteratedMeetMeasure μ ν 0 (Nat.zero_le (n + 1))) univ := lintegral_const _
        _ = etvDist (headMeasure μ) (headMeasure ν) := by
            rw [iteratedMeetMeasure_zero μ ν, measure_univ, mul_one]
    have hj_term : ∀ j : Fin n,
        ∫⁻ x₀, ∫⁻ q, etvDist (condMarginal (tailCondKernel μ x₀) j q)
            (condMarginal (tailCondKernel ν x₀) j q)
            ∂(iteratedMeetMeasure (tailCondKernel μ x₀) (tailCondKernel ν x₀)
              j.1 (le_of_lt j.isLt)) ∂(headMeasure μ ⊓ headMeasure ν) =
          ∫⁻ x, etvDist (condMarginal μ j.succ x) (condMarginal ν j.succ x)
            ∂(iteratedMeetMeasure μ ν j.succ.1 (le_of_lt j.succ.isLt)) := by
      intro j
      let _ := instIsFiniteKernelCondMarginal μ j.succ
      let _ := instIsFiniteKernelCondMarginal ν j.succ
      let _ := instIsFiniteKernelIteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν)
        j.1 (le_of_lt j.isLt)
      have hcompat_μ := (condMarginal_tailCondKernel_ae_eq μ j).filter_mono
        (Measure.absolutelyContinuous_of_le
          (inf_le_left : headMeasure μ ⊓ headMeasure ν ≤ headMeasure μ)).ae_le
      have hcompat_ν := (condMarginal_tailCondKernel_ae_eq ν j).filter_mono
        (Measure.absolutelyContinuous_of_le
          (inf_le_right : headMeasure μ ⊓ headMeasure ν ≤ headMeasure ν)).ae_le
      have hlhs :
          ∫⁻ x₀, ∫⁻ q, etvDist (condMarginal (tailCondKernel μ x₀) j q)
              (condMarginal (tailCondKernel ν x₀) j q)
              ∂(iteratedMeetMeasure (tailCondKernel μ x₀) (tailCondKernel ν x₀)
                j.1 (le_of_lt j.isLt)) ∂(headMeasure μ ⊓ headMeasure ν) =
          ∫⁻ x₀, ∫⁻ q, etvDist
              (condMarginal μ j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                (x₀, q)))
              (condMarginal ν j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                (x₀, q)))
              ∂(iteratedMeetKernel (tailCondKernel μ) (tailCondKernel ν)
                j.1 (le_of_lt j.isLt) x₀) ∂(headMeasure μ ⊓ headMeasure ν) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hcompat_μ, hcompat_ν] with x₀ hxμ hxν
        rw [iteratedMeetKernel_apply]
        refine lintegral_congr_ae ?_
        have hle1 := (iteratedMeetMeasure_le_prefixLaw_left (tailCondKernel μ x₀)
          (tailCondKernel ν x₀) j.1 (le_of_lt j.isLt)).absolutelyContinuous.ae_le
        have hle2 := (iteratedMeetMeasure_le_prefixLaw_right (tailCondKernel μ x₀)
          (tailCondKernel ν x₀) j.1 (le_of_lt j.isLt)).absolutelyContinuous.ae_le
        filter_upwards [hxμ.filter_mono hle1, hxν.filter_mono hle2] with q hq1 hq2
        rw [hq1, hq2]
      have hm_etv : Measurable fun r :
          X 0 × PrefixSpace (fun u : Fin n ↦ X u.succ) j.1 (le_of_lt j.isLt) ↦
          etvDist
            (condMarginal μ j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm r))
            (condMarginal ν j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm r)) :=
        (measurable_etvDist_kernels (condMarginal μ j.succ) (condMarginal ν j.succ)).comp
          ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm.measurable.prodMk
            (prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm.measurable)
      rw [hlhs, ← Measure.lintegral_compProd hm_etv,
        ← iteratedMeetMeasure_head_tail_map μ ν j.1 (le_of_lt j.succ.isLt),
        lintegral_map hm_etv (prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).measurable]
      refine lintegral_congr fun x ↦ ?_
      simp only [MeasurableEquiv.symm_apply_apply]
    simp_rw [hj_term]
    rw [Fin.sum_univ_succ]
    congr 1
    exact h0_term.symm

/-- **Iterated representation of adapted total variation** (`Fin (n + 1)`), separating the
initial coordinate-`0` term `etvDist (headMeasure μ) (headMeasure ν)`. -/
theorem aTV_succ_eq_etvDist_add_sum_lintegral {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    aTV μ ν = etvDist (headMeasure μ) (headMeasure ν) +
      ∑ k : Fin n,
        ∫⁻ x, etvDist (condMarginal μ k.succ x) (condMarginal ν k.succ x)
          ∂(iteratedMeetMeasure μ ν k.succ.1 (le_of_lt k.succ.isLt)) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  rw [aTV_eq_sum_lintegral_etvDist μ ν, Fin.sum_univ_succ]
  congr 1
  have hc (x : PrefixSpace X 0 (Nat.zero_le (n + 1))) :
      etvDist (condMarginal μ 0 x) (condMarginal ν 0 x) =
        etvDist (headMeasure μ) (headMeasure ν) := by
    rw [condMarginal_zero_eq_headMeasure, condMarginal_zero_eq_headMeasure]
  calc ∫⁻ x, etvDist (condMarginal μ 0 x) (condMarginal ν 0 x)
          ∂(iteratedMeetMeasure μ ν 0 (Nat.zero_le (n + 1)))
      = ∫⁻ _, etvDist (headMeasure μ) (headMeasure ν)
          ∂(iteratedMeetMeasure μ ν 0 (Nat.zero_le (n + 1))) := lintegral_congr hc
    _ = etvDist (headMeasure μ) (headMeasure ν) *
          (iteratedMeetMeasure μ ν 0 (Nat.zero_le (n + 1))) univ := lintegral_const _
    _ = etvDist (headMeasure μ) (headMeasure ν) := by
        rw [iteratedMeetMeasure_zero μ ν, measure_univ, mul_one]

/-- **Real-valued iterated representation of adapted total variation** (`Fin n`):
`(aTV μ ν).toReal` equals `∑ k : Fin n, ∫ x, tvDist (condMarginal μ k x) (condMarginal ν k x) ∂ρ_k`
where `ρ_k := iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)`. -/
theorem toReal_aTV_eq_sum_integral_tvDist {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (aTV μ ν).toReal = ∑ k : Fin n,
      ∫ x, tvDist (condMarginal μ k x) (condMarginal ν k x)
        ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  have hterm_ne (k : Fin n) :
      ∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
          ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) ≠ ⊤ := by
    have hle : (∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
        ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))) ≤ 2 := by
      calc ∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
              ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))
          ≤ ∫⁻ _, (2 : ℝ≥0∞) ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) :=
            lintegral_mono fun x ↦ (etvDist_le_add).trans_eq (by norm_num)
        _ = 2 * iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt) univ := lintegral_const _
        _ ≤ 2 * 1 := mul_le_mul_right (iteratedMeetMeasure_univ_le_one μ ν k.1 _) 2
        _ = 2 := mul_one 2
    exact ne_top_of_le_ne_top (by norm_num) hle
  have hterm_eq (k : Fin n) :
      (∫⁻ x, etvDist (condMarginal μ k x) (condMarginal ν k x)
          ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt))).toReal =
        ∫ x, tvDist (condMarginal μ k x) (condMarginal ν k x)
          ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) := by
    let _ := instIsFiniteKernelCondMarginal μ k
    let _ := instIsFiniteKernelCondMarginal ν k
    have hm : AEMeasurable (fun x ↦ etvDist (condMarginal μ k x) (condMarginal ν k x))
        (iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)) :=
      (measurable_etvDist_kernels_diag (condMarginal μ k) (condMarginal ν k)).aemeasurable
    have hlt : ∀ᵐ x ∂(iteratedMeetMeasure μ ν k.1 (le_of_lt k.isLt)),
        etvDist (condMarginal μ k x) (condMarginal ν k x) < ⊤ :=
      .of_forall fun x ↦
        have h2 : etvDist (condMarginal μ k x) (condMarginal ν k x) ≤ 2 :=
          (etvDist_le_add).trans_eq (by norm_num)
        h2.trans_lt (by norm_num)
    rw [← integral_toReal hm hlt]
    rfl
  rw [aTV_eq_sum_lintegral_etvDist μ ν, ENNReal.toReal_sum (fun k _ ↦ hterm_ne k)]
  exact Finset.sum_congr rfl fun k _ ↦ hterm_eq k

end IteratedFormula

/-! ### 3. Optimal Bicausal Attainment and Iterated Maximal Coupling Criterion -/

section AttainmentAndCriterion

/-- **Attainment of adapted total variation**: for any probability measures `μ` and `ν` on a
finite product of standard Borel spaces, there exists a bicausal coupling attaining `aTV μ ν`. -/
theorem exists_optimal_bicausalCoupling {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ π : Measure ((∀ i, X i) × (∀ i, X i)),
      IsBicausalCoupling π μ ν ∧ 2 * π (diagonal (∀ i, X i))ᶜ = aTV μ ν :=
  ⟨optBicausalCoupling μ ν, isBicausalCoupling_optBicausalCoupling μ ν,
    two_mul_optBicausalCoupling_compl_diagonal μ ν⟩

private lemma compl_diagonal_eq_lintegral_head_tail' {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] :
    π (diagonal (∀ i, X i))ᶜ =
      ∫⁻ w : X 0 × X 0,
        (discMetric w.1 w.2 ⊔ pairTailCondKernel π w (diagonal (∀ j : Fin n, X j.succ))ᶜ)
        ∂(pairHeadCoupling π) := by
  let T := ∀ j : Fin n, X j.succ
  let ρ := π.map (pairHeadTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hpre : (pairHeadTailEquiv X) ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ =
      (diagonal (∀ i, X i))ᶜ := by
    rw [Set.preimage_compl, pairHeadTailEquiv_preimage_prod_diagonal]
  have hρ_eq : π (diagonal (∀ i, X i))ᶜ = ρ (diagonal (X 0) ×ˢ diagonal T)ᶜ := by
    rw [← hpre, ← (pairHeadTailEquiv X).map_apply]
  rw [hρ_eq]
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [Measure.compProd_apply (measurableSet_diagonal.prod measurableSet_diagonal_pi).compl]
  refine lintegral_congr fun w ↦ ?_
  rw [pairTailCondKernel_eq_condKernel]
  by_cases hw : w.1 = w.2
  · have hmem : w ∈ diagonal (X 0) := hw
    have hpre_w : Prod.mk w ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ = (diagonal T)ᶜ := by
      ext t; simp [hmem]
    rw [hpre_w, discMetric_eq_zero_iff.mpr hw, zero_sup]
  · have hnot : w ∉ diagonal (X 0) := hw
    have hpre_w : Prod.mk w ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ = Set.univ := by
      ext t; simp [hnot]
    rw [hpre_w, measure_univ, discMetric_of_ne hw, sup_of_le_left prob_le_one]

private lemma fst_restrict_diagonal_eq_inf_of_isMaximalCoupling {Z : Type*} [MeasurableSpace Z]
    {π₀ : Measure (Z × Z)} {μ₀ ν₀ : Measure Z} [IsFiniteMeasure μ₀]
    (hmax : IsMaximalCoupling π₀ μ₀ ν₀) :
    (π₀.restrict (diagonal Z)).fst = μ₀ ⊓ ν₀ := by
  have _ : IsFiniteMeasure (μ₀ ⊓ ν₀) := isFiniteMeasure_of_le μ₀ inf_le_left
  refine eq_of_le_of_measure_univ_eq (fst_restrict_diagonal_le_inf hmax.isCoupling) ?_
  rw [Measure.fst_univ, Measure.restrict_apply_univ, hmax.measure_diagonal]

private lemma measurableSet_condCoupling_isMaximalCoupling {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) (μ ν : Measure (∀ i, X i))
    [IsFiniteMeasure π] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : Fin (n + 1)) :
    MeasurableSet {w : PrefixSpace X k.1 (le_of_lt k.isLt) × PrefixSpace X k.1 (le_of_lt k.isLt) |
      IsMaximalCoupling (condCouplingKernel π k w) (condMarginal μ k w.1) (condMarginal ν k w.2)} :=
  let _ := instIsFiniteKernelCondCouplingKernel π k
  let _ := instIsFiniteKernelCondMarginal μ k
  let _ := instIsFiniteKernelCondMarginal ν k
  measurableSet_isMaximalCoupling_kernels (condCouplingKernel π k)
    ((condMarginal μ k).comap Prod.fst measurable_fst)
    ((condMarginal ν k).comap Prod.snd measurable_snd)

/-- **Optimality criterion for iterated maximal couplings** (`Fin (n + 1)`):
any finite measure `π` whose initial marginal `pairHeadCoupling π` is a maximal coupling of
`headMeasure μ` and `headMeasure ν` and whose conditional coupling kernels `condCouplingKernel π k`
are almost everywhere maximal couplings of `condMarginal μ k` and `condMarginal ν k` is a bicausal
coupling of `μ` and `ν` attaining `aTV μ ν`. -/
theorem isOptimal_of_isMaximalCoupling_iterated :
    ∀ {n : ℕ} {X : Fin (n + 1) → Type*}
      [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
      {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
      [IsFiniteMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      IsMaximalCoupling (pairHeadCoupling π) (headMeasure μ) (headMeasure ν) →
      (∀ k : Fin n,
        ∀ᵐ w ∂(pairPrefixLaw π k.succ.1 (le_of_lt k.succ.isLt)),
          IsMaximalCoupling (condCouplingKernel π k.succ w)
            (condMarginal μ k.succ w.1) (condMarginal ν k.succ w.2)) →
      IsBicausalCoupling π μ ν ∧ 2 * π (diagonal (∀ i, X i))ᶜ = aTV μ ν
  | 0, X, _, _, π, μ, ν, _, _, _, h0, _ => by
    have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    have hbc : IsBicausalCoupling π μ ν :=
      (isBicausalCoupling_iff_iterated).2 ⟨h0.isCoupling, fun k ↦ k.elim0⟩
    refine ⟨hbc, ?_⟩
    have hdiag_pre : (diagonal (∀ i : Fin 1, X i))ᶜ =
        (fun p : (∀ i, X i) × (∀ i, X i) ↦ (p.1 0, p.2 0)) ⁻¹' (diagonal (X 0))ᶜ := by
      ext ⟨x, y⟩
      simp [mem_diagonal_iff, funext_iff, Fin.forall_fin_one]
    have hm_head : Measurable fun p : (∀ i, X i) × (∀ i, X i) ↦ (p.1 0, p.2 0) :=
      ((measurable_pi_apply 0).comp measurable_fst).prodMk
        ((measurable_pi_apply 0).comp measurable_snd)
    have hcompl_eq : 2 * π (diagonal (∀ i : Fin 1, X i))ᶜ =
        2 * pairHeadCoupling π (diagonal (X 0))ᶜ := by
      rw [hdiag_pre, pairHeadCoupling_def, Measure.fst,
        Measure.map_map measurable_fst (pairHeadTailEquiv X).measurable]
      change 2 * π ((fun p ↦ (p.1 0, p.2 0)) ⁻¹' (diagonal (X 0))ᶜ) =
        2 * (π.map (fun p ↦ (p.1 0, p.2 0))) (diagonal (X 0))ᶜ
      rw [Measure.map_apply hm_head measurableSet_diagonal.compl]
    have hev0 : etvDist (headMeasure μ) (headMeasure ν) = etvDist μ ν := by
      let e₀ := finOneHeadEquiv X
      have hμ0 : μ.map e₀ = headMeasure μ := by rw [headMeasure_eq_map]; rfl
      have hν0 : ν.map e₀ = headMeasure ν := by rw [headMeasure_eq_map]; rfl
      rw [← hμ0, ← hν0]
      exact etvDist_map_measurableEquiv e₀ μ ν
    rw [hcompl_eq, (isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist h0.isCoupling).1 h0,
      hev0, aTV_n1]
  | n + 1, X, _, _, π, μ, ν, _, _, _, h0, hsteps => by
    have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    have hbc : IsBicausalCoupling π μ ν :=
      (isBicausalCoupling_iff_iterated).2
        ⟨h0.isCoupling, fun k ↦ (hsteps k).mono fun _ hw ↦ hw.isCoupling⟩
    refine ⟨hbc, ?_⟩
    obtain ⟨_, hae_bc⟩ := isBicausalCoupling_iff_head_tail_prob.1 hbc
    let T := ∀ j : Fin (n + 1), X j.succ
    have hall_j : ∀ j : Fin (n + 1),
        ∀ᵐ w₀ ∂(pairHeadCoupling π),
          ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j.1 (le_of_lt j.isLt)),
            IsMaximalCoupling (condCouplingKernel π j.succ
                ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q)))
              (condMarginal μ j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                (w₀.1, q.1)))
              (condMarginal ν j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                (w₀.2, q.2))) := fun j ↦
      (pairPrefixLaw_succ_ae_iff π j
        (measurableSet_condCoupling_isMaximalCoupling π μ ν j.succ)).1 (hsteps j)
    have hall_tail : ∀ᵐ w₀ ∂(pairHeadCoupling π), ∀ j : Fin (n + 1),
        (∀ᵐ q₁ ∂(prefixLaw (tailCondKernel μ w₀.1) j (le_of_lt j.isLt)),
          condMarginal (tailCondKernel μ w₀.1) j q₁ =
            condMarginal μ j.succ
              ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀.1, q₁))) ∧
        (∀ᵐ q₂ ∂(prefixLaw (tailCondKernel ν w₀.2) j (le_of_lt j.isLt)),
          condMarginal (tailCondKernel ν w₀.2) j q₂ =
            condMarginal ν j.succ
              ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀.2, q₂))) ∧
        (∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j (le_of_lt j.isLt)),
          condCouplingKernel (pairTailCondKernel π w₀) j q =
            condCouplingKernel π j.succ
              ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q))) ∧
        (∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j.1 (le_of_lt j.isLt)),
          IsMaximalCoupling (condCouplingKernel π j.succ
              ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q)))
            (condMarginal μ j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
              (w₀.1, q.1)))
            (condMarginal ν j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
              (w₀.2, q.2)))) := by
      rw [ae_all_iff]
      intro j
      filter_upwards [ae_tailCond_compat_of_pairHeadCoupling π μ ν h0.isCoupling j, hall_j j]
        with w₀ ⟨h1, h2, h3⟩ h4
      exact ⟨h1, h2, h3, h4⟩
    have hae_opt : ∀ᵐ w₀ ∂(pairHeadCoupling π),
        2 * pairTailCondKernel π w₀ (diagonal T)ᶜ =
          aTV (tailCondKernel μ w₀.1) (tailCondKernel ν w₀.2) := by
      filter_upwards [hae_bc, hall_tail] with w₀ hbc_w hw₀
      let _ : IsMarkovKernel (pairTailCondKernel π) :=
        isMarkovKernel_pairTailCondKernel_of_nonempty π
      let _ : IsProbabilityMeasure (pairTailCondKernel π w₀) := inferInstance
      have htc_cpl : TauCeti.IsCoupling (pairTailCondKernel π w₀)
          (tailCondKernel μ w₀.1) (tailCondKernel ν w₀.2) := hbc_w.1.isCoupling
      have htail_max : ∀ j : Fin (n + 1),
          ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j.1 (le_of_lt j.isLt)),
            IsMaximalCoupling (condCouplingKernel (pairTailCondKernel π w₀) j q)
              (condMarginal (tailCondKernel μ w₀.1) j q.1)
              (condMarginal (tailCondKernel ν w₀.2) j q.2) := by
        intro j
        obtain ⟨hwμ, hwν, hwπ, hwq⟩ := hw₀ j
        rw [← pairPrefixLaw_fst_eq htc_cpl j.1 (le_of_lt j.isLt), Measure.fst] at hwμ
        rw [← pairPrefixLaw_snd_eq htc_cpl j.1 (le_of_lt j.isLt), Measure.snd] at hwν
        filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hwμ,
          ae_of_ae_map measurable_snd.aemeasurable hwν, hwπ, hwq] with q hqμ hqν hqπ hqc
        rwa [hqμ, hqν, hqπ]
      have h0_sub : IsMaximalCoupling (pairHeadCoupling (pairTailCondKernel π w₀))
          (headMeasure (tailCondKernel μ w₀.1)) (headMeasure (tailCondKernel ν w₀.2)) := by
        obtain ⟨q, hq⟩ := (htail_max 0).exists
        change IsMaximalCoupling (condCouplingKernel (pairTailCondKernel π w₀) 0 q)
          (condMarginal (tailCondKernel μ w₀.1) 0 q.1)
          (condMarginal (tailCondKernel ν w₀.2) 0 q.2) at hq
        rwa [condCouplingKernel_zero_eq_pairHeadCoupling (pairTailCondKernel π w₀) q,
          condMarginal_zero_eq_headMeasure (tailCondKernel μ w₀.1) q.1,
          condMarginal_zero_eq_headMeasure (tailCondKernel ν w₀.2) q.2] at hq
      exact (isOptimal_of_isMaximalCoupling_iterated h0_sub (fun k ↦ htail_max k.succ)).2
    let φ : X 0 × X 0 → ℝ≥0∞ := fun w ↦ aTV (tailCondKernel μ w.1) (tailCondKernel ν w.2)
    have hφ_meas : Measurable φ := measurable_aTV_kernels (tailCondKernel μ) (tailCondKernel ν)
    have hφ_le : ∀ w, φ w ≤ 2 := fun w ↦ aTV_le_two _ _
    have h2π_compl :
        2 * π (diagonal (∀ i, X i))ᶜ =
          ∫⁻ w, ((diagonal (X 0))ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) w ⊔
            2 * pairTailCondKernel π w (diagonal T)ᶜ) ∂(pairHeadCoupling π) := by
      rw [compl_diagonal_eq_lintegral_head_tail' π,
        ← lintegral_const_mul (f := fun w ↦
          discMetric w.1 w.2 ⊔ pairTailCondKernel π w (diagonal T)ᶜ) 2
          (measurable_discMetric.sup
            ((pairTailCondKernel π).measurable_coe measurableSet_diagonal_pi.compl))]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : w.1 = w.2
      · have hnot : w ∉ (diagonal (X 0))ᶜ := by simpa [mem_diagonal_iff] using hw
        rw [discMetric_eq_zero_iff.mpr hw, zero_sup, indicator_of_notMem hnot, zero_sup]
      · have hmem : w ∈ (diagonal (X 0))ᶜ := by simpa [mem_diagonal_iff] using hw
        have hle1 : pairTailCondKernel π w (diagonal T)ᶜ ≤ 1 := by
          have _ : IsMarkovKernel (pairTailCondKernel π) :=
            isMarkovKernel_pairTailCondKernel_of_nonempty π
          exact prob_le_one
        rw [discMetric_of_ne hw, sup_of_le_left hle1, mul_one, indicator_of_mem hmem,
          sup_of_le_left]
        simpa using mul_le_mul_right hle1 2
    rw [h2π_compl]
    calc ∫⁻ w, ((diagonal (X 0))ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) w ⊔
            2 * pairTailCondKernel π w (diagonal T)ᶜ) ∂(pairHeadCoupling π)
        = ∫⁻ w, ((diagonal (X 0))ᶜ.indicator (fun _ ↦ (2 : ℝ≥0∞)) w ⊔ φ w)
            ∂(pairHeadCoupling π) := by
          refine lintegral_congr_ae ?_
          filter_upwards [hae_opt] with w hw
          rw [hw]
      _ = 2 * (pairHeadCoupling π) (diagonal (X 0))ᶜ +
            ∫⁻ x₀, φ (x₀, x₀) ∂((pairHeadCoupling π).restrict (diagonal (X 0))).fst :=
          lintegral_sup_compl_diagonal_eq hφ_meas hφ_le (pairHeadCoupling π)
      _ = etvDist (headMeasure μ) (headMeasure ν) +
            ∫⁻ x₀, aTV (tailCondKernel μ x₀) (tailCondKernel ν x₀)
              ∂(headMeasure μ ⊓ headMeasure ν) := by
          rw [(isMaximalCoupling_iff_two_mul_compl_diagonal_eq_etvDist h0.isCoupling).1 h0,
            fst_restrict_diagonal_eq_inf_of_isMaximalCoupling h0]
      _ = aTV μ ν := (aTV_eq_etvDist_add_lintegral μ ν).symm

/-- **Unified optimality criterion for iterated maximal couplings** (`Fin n`):
any probability coupling `π` whose conditional coupling kernels `condCouplingKernel π k` are
almost surely maximal couplings of `condMarginal μ k` and `condMarginal ν k` for every `k : Fin n`
is a bicausal coupling of `μ` and `ν` attaining `aTV μ ν`. -/
theorem isOptimal_of_forall_prefix_isMaximalCoupling {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hall : ∀ k : Fin n,
      ∀ᵐ w ∂(pairPrefixLaw π k.1 (le_of_lt k.isLt)),
        IsMaximalCoupling (condCouplingKernel π k w)
          (condMarginal μ k w.1) (condMarginal ν k w.2)) :
    IsBicausalCoupling π μ ν ∧ 2 * π (diagonal (∀ i, X i))ᶜ = aTV μ ν := by
  cases n with
  | zero =>
    have hsub : Subsingleton (∀ i : Fin Nat.zero, X i) :=
      ⟨fun x y ↦ funext fun j ↦ Fin.elim0 j⟩
    have h1 : π.fst = μ := by
      ext s _
      by_cases hs : s.Nonempty
      · obtain ⟨x, hx⟩ := hs
        have hu : s = univ := eq_univ_iff_forall.2 fun y ↦ hsub.elim y x ▸ hx
        rw [hu, measure_univ, measure_univ]
      · rw [not_nonempty_iff_eq_empty.1 hs, measure_empty, measure_empty]
    have h2 : π.snd = ν := by
      ext s _
      by_cases hs : s.Nonempty
      · obtain ⟨x, hx⟩ := hs
        have hu : s = univ := eq_univ_iff_forall.2 fun y ↦ hsub.elim y x ▸ hx
        rw [hu, measure_univ, measure_univ]
      · rw [not_nonempty_iff_eq_empty.1 hs, measure_empty, measure_empty]
    have hdiag : (diagonal (∀ i : Fin Nat.zero, X i))ᶜ = ∅ := by
      ext ⟨x, y⟩; simp [hsub.elim x y]
    refine ⟨isBicausalCoupling_n0.2 ⟨⟨h1, h2⟩, inferInstance⟩, ?_⟩
    rw [hdiag, measure_empty, mul_zero, aTV_n0]
  | succ m =>
    have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    have h0 : IsMaximalCoupling (pairHeadCoupling π) (headMeasure μ) (headMeasure ν) := by
      obtain ⟨w, hw⟩ := (hall 0).exists
      change IsMaximalCoupling (condCouplingKernel π 0 w)
        (condMarginal μ 0 w.1) (condMarginal ν 0 w.2) at hw
      rwa [condCouplingKernel_zero_eq_pairHeadCoupling π w,
        condMarginal_zero_eq_headMeasure μ w.1,
        condMarginal_zero_eq_headMeasure ν w.2] at hw
    exact isOptimal_of_isMaximalCoupling_iterated h0 (fun k ↦ hall k.succ)

end AttainmentAndCriterion

end Papers.arxiv_2506_22106
