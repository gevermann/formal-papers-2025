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

public import Papers.arxiv_2506_22106.BicausalDisintegration
public import Papers.arxiv_2506_22106.TotalVariationOT

import PaperLib.MeasureTheory.Measure.Lattice
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# One-Step Bellman Recurrence and Prefix Disintegration Building Blocks

This module develops coordinate-`0` head marginals and tail conditional kernels, constructs the
explicit recursive optimal bicausal Markov kernel `optBicausalKernel`, establishes joint
measurability of `aTV` (`measurable_aTV_kernels`) and the 1-step Bellman recurrence
`aTV_eq_etvDist_add_lintegral`, and defines the multi-step prefix laws and conditional kernels
(`prefixLaw`, `condMarginal`, `pairPrefixLaw`, `condCouplingKernel`) together with their
coordinate-`0` splitting compatibilities.

## Main declarations

* `Papers.arxiv_2506_22106.headMeasure`,
  `Papers.arxiv_2506_22106.nonempty_pi_of_isProbability`,
  `Papers.arxiv_2506_22106.tailCondKernel`,
  `Papers.arxiv_2506_22106.pairHeadCoupling`,
  `Papers.arxiv_2506_22106.pairTailCondKernel`: coordinate-`0` marginals and regular conditional
  tail kernels on heterogeneous products of standard Borel spaces without extra `[Nonempty]`
  binders, with `isBicausalCoupling_iff_head_tail_prob`.
* `Papers.arxiv_2506_22106.optBicausalKernel`,
  `Papers.arxiv_2506_22106.optBicausalCoupling`,
  `Papers.arxiv_2506_22106.two_mul_optBicausalCoupling_compl_diagonal`: explicit measurable
  Markov kernel of optimal bicausal couplings attaining `aTV`, yielding measurability of
  `aTV (κ₁ w.1) (κ₂ w.2)` (`measurable_aTV_kernels`) and the 1-step Bellman recurrence
  `aTV_eq_etvDist_add_lintegral`.
* `Papers.arxiv_2506_22106.PrefixSpace`, `Papers.arxiv_2506_22106.prefixSnocEquiv`,
  `Papers.arxiv_2506_22106.prefixHeadTailEquiv`,
  `Papers.arxiv_2506_22106.pairPrefixHeadTailEquiv`,
  `Papers.arxiv_2506_22106.prefixLaw`, `Papers.arxiv_2506_22106.condMarginal`,
  `Papers.arxiv_2506_22106.pairPrefixLaw`,
  `Papers.arxiv_2506_22106.condCouplingKernel`: multi-step prefix disintegration definitions and
  coordinate-`0` splitting compatibilities (`condMarginal_tailCondKernel_ae_eq`,
  `condCouplingKernel_tail_ae_eq`, `pairPrefixLaw_succ_ae_iff`).

## Source correspondence

From `Main.tex` (arXiv:2506.22106):
* Section 2 (iterative step of `\label{le:ATVsimple}` and attainment): `optBicausalKernel`,
  `optBicausalCoupling`, `aTV_eq_etvDist_add_lintegral`.
* Section 2 (successive disintegration notation for `\label{eq:iteratechar}`): `PrefixSpace`,
  `prefixLaw`, `condMarginal`, `pairPrefixLaw`, `condCouplingKernel`,
  `condMarginal_tailCondKernel_ae_eq`, `condCouplingKernel_tail_ae_eq`,
  `pairPrefixLaw_succ_ae_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_22106

/-! ### 1. Coordinate-0 head marginals and tail conditional kernels -/

section HeadTailMarginals

variable {n : ℕ} {X : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (X i)]

/-- Coordinate-`0` marginal measure `μ₀` of a measure `μ` on `∀ i : Fin (n + 1), X i`. -/
def headMeasure (μ : Measure (∀ i, X i)) : Measure (X 0) :=
  (μ.map (headTailEquiv X)).fst

/-- Unfolding formula for `headMeasure`. -/
lemma headMeasure_def (μ : Measure (∀ i, X i)) :
    headMeasure μ = (μ.map (headTailEquiv X)).fst := rfl

/-- `headMeasure μ` is the pushforward of `μ` along coordinate `0`. -/
lemma headMeasure_eq_map (μ : Measure (∀ i, X i)) :
    headMeasure μ = μ.map (fun x : ∀ i, X i ↦ x 0) := by
  rw [headMeasure_def, Measure.fst, Measure.map_map measurable_fst (headTailEquiv X).measurable]
  rfl

/-- Finite-measure instance for `headMeasure`. -/
instance instIsFiniteMeasureHeadMeasure (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (headMeasure μ) := by
  rw [headMeasure_def]
  infer_instance

/-- Probability-measure instance for `headMeasure`. -/
instance instIsProbabilityMeasureHeadMeasure (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (headMeasure μ) := by
  rw [headMeasure_eq_map]
  infer_instance

/-- Every factor space `Y i` is nonempty when `∀ i, Y i` supports a probability measure. -/
lemma nonempty_pi_of_isProbability {m : ℕ} {Y : Fin m → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : Measure (∀ i, Y i)) [IsProbabilityMeasure μ] : ∀ i, Nonempty (Y i) := by
  obtain ⟨x⟩ := Measure.nonempty_of_neZero μ
  exact fun i ↦ ⟨x i⟩

variable [∀ i, StandardBorelSpace (X i)]

/-- Regular conditional kernel of the tail coordinates `(j : Fin n) ↦ X j.succ` given coordinate `0`
for a finite measure `μ` on `∀ i : Fin (n + 1), X i`, guarding emptiness with `0`. -/
def tailCondKernel (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] :
    ProbabilityTheory.Kernel (X 0) (∀ j : Fin n, X j.succ) := by
  classical
  exact if h : Nonempty (∀ j : Fin n, X j.succ) then
    @Measure.condKernel (X 0) (∀ j : Fin n, X j.succ) _ _ _ h
      (μ.map (headTailEquiv X)) (Measure.isFiniteMeasure_map _ _)
  else
    0

/-- When every factor space is nonempty, `tailCondKernel μ` is literally
`(μ.map (headTailEquiv X)).condKernel`. -/
lemma tailCondKernel_eq_condKernel [∀ i, Nonempty (X i)] (μ : Measure (∀ i, X i))
    [IsFiniteMeasure μ] :
    tailCondKernel μ = (μ.map (headTailEquiv X)).condKernel := by
  classical
  have h : Nonempty (∀ j : Fin n, X j.succ) := inferInstance
  change (if h : Nonempty (∀ j : Fin n, X j.succ) then _ else 0) = _
  exact dite_eq_left h

/-- For a probability measure `μ`, `tailCondKernel μ` is a Markov kernel without requiring an
external `[Nonempty]` typeclass hypothesis. -/
instance instIsMarkovKernelTailCondKernel (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] :
    IsMarkovKernel (tailCondKernel μ) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  rw [tailCondKernel_eq_condKernel]
  infer_instance

/-- Markov-kernel instance for `tailCondKernel` when factor spaces are nonempty. -/
lemma isMarkovKernel_tailCondKernel_of_nonempty [∀ i, Nonempty (X i)] (μ : Measure (∀ i, X i))
    [IsFiniteMeasure μ] : IsMarkovKernel (tailCondKernel μ) := by
  rw [tailCondKernel_eq_condKernel]
  infer_instance

/-- Disintegration of `μ.map (headTailEquiv X)` into `headMeasure μ` and `tailCondKernel μ`. -/
lemma compProd_headMeasure_tailCondKernel (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] :
    headMeasure μ ⊗ₘ tailCondKernel μ = μ.map (headTailEquiv X) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  rw [headMeasure_def, tailCondKernel_eq_condKernel]
  exact (μ.map (headTailEquiv X)).disintegrate _

/-- Coordinate-`0` marginal coupling of a measure `π` on `(∀ i, X i) × (∀ i, X i)`. -/
def pairHeadCoupling (π : Measure ((∀ i, X i) × (∀ i, X i))) : Measure (X 0 × X 0) :=
  (π.map (pairHeadTailEquiv X)).fst

omit [∀ i, StandardBorelSpace (X i)] in
/-- Unfolding formula for `pairHeadCoupling`. -/
lemma pairHeadCoupling_def (π : Measure ((∀ i, X i) × (∀ i, X i))) :
    pairHeadCoupling π = (π.map (pairHeadTailEquiv X)).fst := rfl

/-- Finite-measure instance for `pairHeadCoupling`. -/
instance instIsFiniteMeasurePairHeadCoupling (π : Measure ((∀ i, X i) × (∀ i, X i)))
    [IsFiniteMeasure π] : IsFiniteMeasure (pairHeadCoupling π) := by
  rw [pairHeadCoupling]
  infer_instance

/-- Regular conditional tail coupling kernel given coordinate `(x₀, y₀)` for a finite measure `π`.
-/
def pairTailCondKernel (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] :
    ProbabilityTheory.Kernel (X 0 × X 0)
      ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) := by
  classical
  exact if h : Nonempty ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) then
    @Measure.condKernel (X 0 × X 0) ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))
      _ _ _ h (π.map (pairHeadTailEquiv X)) (Measure.isFiniteMeasure_map _ _)
  else
    0

/-- When every factor space is nonempty, `pairTailCondKernel π` equals
`(π.map (pairHeadTailEquiv X)).condKernel`. -/
lemma pairTailCondKernel_eq_condKernel [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] :
    pairTailCondKernel π = (π.map (pairHeadTailEquiv X)).condKernel := by
  classical
  have h : Nonempty ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) := inferInstance
  change (if h : Nonempty ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) then _ else 0) = _
  exact dite_eq_left h

/-- Markov-kernel instance for `pairTailCondKernel` when factor spaces are nonempty. -/
lemma isMarkovKernel_pairTailCondKernel_of_nonempty [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] :
    IsMarkovKernel (pairTailCondKernel π) := by
  rw [pairTailCondKernel_eq_condKernel]
  infer_instance

/-- Finite-kernel instance for `pairTailCondKernel`. -/
instance instIsFiniteKernelPairTailCondKernel (π : Measure ((∀ i, X i) × (∀ i, X i)))
    [IsFiniteMeasure π] : IsFiniteKernel (pairTailCondKernel π) := by
  classical
  by_cases h : Nonempty ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))
  · have hdef : pairTailCondKernel π =
        @Measure.condKernel (X 0 × X 0) ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ))
          _ _ _ h (π.map (pairHeadTailEquiv X)) (Measure.isFiniteMeasure_map _ _) :=
      dite_eq_left h
    rw [hdef]
    have _ : Nonempty ((∀ j : Fin n, X j.succ) × (∀ j : Fin n, X j.succ)) := h
    infer_instance
  · have hdef : pairTailCondKernel π = 0 := dite_eq_right h
    rw [hdef]
    infer_instance

/-- Iterative head-tail characterization of bicausal couplings between probability measures without
extra `[Nonempty]` binders. -/
theorem isBicausalCoupling_iff_head_tail_prob {π : Measure ((∀ i, X i) × (∀ i, X i))}
    {μ ν : Measure (∀ i, X i)} [IsFiniteMeasure π]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsBicausalCoupling π μ ν ↔
      TauCeti.IsCoupling (pairHeadCoupling π) (headMeasure μ) (headMeasure ν) ∧
        ∀ᵐ w ∂(pairHeadCoupling π),
          IsBicausalCoupling (pairTailCondKernel π w)
            (tailCondKernel μ w.1) (tailCondKernel ν w.2) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  simpa only [pairHeadCoupling, headMeasure_def, pairTailCondKernel_eq_condKernel,
    tailCondKernel_eq_condKernel] using isBicausalCoupling_iff_head_tail

private lemma compl_diagonal_eq_lintegral_head_tail [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] :
    π (diagonal (∀ i, X i))ᶜ =
      ∫⁻ w : X 0 × X 0,
        (discMetric w.1 w.2 ⊔ pairTailCondKernel π w (diagonal (∀ j : Fin n, X j.succ))ᶜ)
        ∂(pairHeadCoupling π) := by
  let T := ∀ j : Fin n, X j.succ
  let ρ := π.map (pairHeadTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hmDiagT : MeasurableSet (diagonal T) := measurableSet_diagonal_pi
  have hmDiag0 : MeasurableSet (diagonal (X 0)) := measurableSet_diagonal
  have hpre : (pairHeadTailEquiv X) ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ =
      (diagonal (∀ i, X i))ᶜ := by
    rw [Set.preimage_compl, pairHeadTailEquiv_preimage_prod_diagonal]
  have hρ_eq : π (diagonal (∀ i, X i))ᶜ = ρ (diagonal (X 0) ×ˢ diagonal T)ᶜ := by
    rw [← hpre, ← (pairHeadTailEquiv X).map_apply]
  rw [hρ_eq]
  conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
  rw [Measure.compProd_apply (hmDiag0.prod hmDiagT).compl]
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

end HeadTailMarginals

/-! ### 2. Recursive optimal bicausal coupling kernel and 1-step Bellman recurrence -/

section OptimalBicausalKernel

/-- Auxiliary universe-invariant recursive optimal bicausal Markov kernel, where source universes
dominate the coordinate universe `w` so `α × X 0` stays in the same universe as `α`. -/
def optBicausalKernelAux.{u, v, w} :
    ∀ {n : ℕ} {α : Type (max u w)} {β : Type (max v w)}
      [MeasurableSpace α] [MeasurableSpace β]
      {X : Fin n → Type w} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
      (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
      (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i))
      [IsMarkovKernel κ₁] [IsMarkovKernel κ₂],
      ProbabilityTheory.Kernel (α × β) ((∀ i, X i) × (∀ i, X i))
  | 0, _, _, _, _, _, _, _, κ₁, κ₂, _, _ => optTVCouplingKernel κ₁ κ₂
  | n + 1, α, β, _, _, X, _, _, κ₁, κ₂, _, _ => by
    classical
    exact if hX : Nonempty (∀ i, X i) then
      let _ : ∀ i, Nonempty (X i) := fun i ↦ ⟨hX.some i⟩
      let κ₁m := κ₁.map (headTailEquiv X)
      let κ₂m := κ₂.map (headTailEquiv X)
      let _ : IsMarkovKernel κ₁m := Kernel.IsMarkovKernel.map κ₁ (headTailEquiv X).measurable
      let _ : IsMarkovKernel κ₂m := Kernel.IsMarkovKernel.map κ₂ (headTailEquiv X).measurable
      let π₀ := optTVCouplingKernel (Kernel.fst κ₁m) (Kernel.fst κ₂m)
      let κtailRaw := @optBicausalKernelAux n (α × X 0) (β × X 0) _ _ (fun j ↦ X j.succ) _ _
        (Kernel.condKernel κ₁m) (Kernel.condKernel κ₂m) _ _
      let hcomap : Measurable fun p : (α × β) × (X 0 × X 0) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)) :=
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
      let κtail := κtailRaw.comap _ hcomap
      (π₀ ⊗ₖ κtail).map (pairHeadTailEquiv X).symm
    else
      0

private instance instIsMarkovKernelOptBicausalKernelAux.{u, v, w} :
    ∀ {n : ℕ} {α : Type (max u w)} {β : Type (max v w)}
      [MeasurableSpace α] [MeasurableSpace β]
      {X : Fin n → Type w} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
      (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
      (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i))
      [IsMarkovKernel κ₁] [IsMarkovKernel κ₂],
      IsMarkovKernel (optBicausalKernelAux.{u, v, w} κ₁ κ₂)
  | 0, _, _, _, _, _, _, _, κ₁, κ₂, _, _ => by
    rw [optBicausalKernelAux]; infer_instance
  | n + 1, α, β, _, _, X, _, _, κ₁, κ₂, _, _ => by
    rw [optBicausalKernelAux]
    by_cases hX : Nonempty (∀ i, X i)
    · rw [dite_eq_left hX]
      let _ : ∀ i, Nonempty (X i) := fun i ↦ ⟨hX.some i⟩
      let κ₁m := κ₁.map (headTailEquiv X)
      let κ₂m := κ₂.map (headTailEquiv X)
      let _ : IsMarkovKernel κ₁m := Kernel.IsMarkovKernel.map κ₁ (headTailEquiv X).measurable
      let _ : IsMarkovKernel κ₂m := Kernel.IsMarkovKernel.map κ₂ (headTailEquiv X).measurable
      let _ : IsMarkovKernel (Kernel.fst κ₁m) := inferInstance
      let _ : IsMarkovKernel (Kernel.fst κ₂m) := inferInstance
      let _ := @instIsMarkovKernelOptBicausalKernelAux n (α × X 0) (β × X 0) _ _
        (fun j ↦ X j.succ) _ _ (Kernel.condKernel κ₁m) (Kernel.condKernel κ₂m) _ _
      exact Kernel.IsMarkovKernel.map _ (pairHeadTailEquiv X).symm.measurable
    · rw [dite_eq_right hX]
      exact ⟨fun p ↦ False.elim (hX (Measure.nonempty_of_neZero (κ₁ p.1)))⟩

private lemma condKernel_congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {μ ν : Measure (α × β)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ = ν) :
    μ.condKernel = ν.condKernel := by
  subst h; rfl

private theorem optBicausalKernelAux_spec.{u, v, w} :
    ∀ {n : ℕ} {α : Type (max u w)} {β : Type (max v w)}
      [MeasurableSpace α] [MeasurableSpace β]
      {X : Fin n → Type w} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
      (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
      (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i))
      [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (a : α) (b : β),
      IsBicausalCoupling (optBicausalKernelAux.{u, v, w} κ₁ κ₂ (a, b)) (κ₁ a) (κ₂ b) ∧
        2 * optBicausalKernelAux.{u, v, w} κ₁ κ₂ (a, b) (diagonal (∀ i, X i))ᶜ =
          aTV (κ₁ a) (κ₂ b)
  | 0, _, _, _, _, X, _, _, κ₁, κ₂, _, _, a, b => by
    rw [optBicausalKernelAux]
    have hc : IsBicausalCoupling (optTVCouplingKernel κ₁ κ₂ (a, b)) (κ₁ a) (κ₂ b) :=
      isBicausalCoupling_n0.2 ⟨isCoupling_optTVCouplingKernel κ₁ κ₂ (a, b), inferInstance⟩
    have hdiag : (diagonal (∀ i : Fin 0, X i))ᶜ = ∅ := by
      ext ⟨x, y⟩; simp [Subsingleton.elim x y]
    refine ⟨hc, ?_⟩
    rw [hdiag, measure_empty, mul_zero, aTV_n0]
  | n + 1, α, β, _, _, X, _, _, κ₁, κ₂, _, _, a, b => by
    let T := ∀ j : Fin n, X j.succ
    have hX : Nonempty (∀ i, X i) := Measure.nonempty_of_neZero (κ₁ a)
    let _ : ∀ i, Nonempty (X i) := fun i ↦ ⟨hX.some i⟩
    let μ := κ₁ a
    let ν := κ₂ b
    let κ₁m := κ₁.map (headTailEquiv X)
    let κ₂m := κ₂.map (headTailEquiv X)
    let _ : IsMarkovKernel κ₁m := Kernel.IsMarkovKernel.map κ₁ (headTailEquiv X).measurable
    let _ : IsMarkovKernel κ₂m := Kernel.IsMarkovKernel.map κ₂ (headTailEquiv X).measurable
    let π₀ := optTVCouplingKernel (Kernel.fst κ₁m) (Kernel.fst κ₂m)
    let κtailRaw := @optBicausalKernelAux.{u, v, w} n (α × X 0) (β × X 0) _ _
      (fun j ↦ X j.succ) _ _ (Kernel.condKernel κ₁m) (Kernel.condKernel κ₂m) _ _
    let hcomap : Measurable fun p : (α × β) × (X 0 × X 0) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)) :=
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
    let κtail := κtailRaw.comap _ hcomap
    let _ : IsMarkovKernel κtailRaw := instIsMarkovKernelOptBicausalKernelAux _ _
    let _ : IsMarkovKernel κtail := Kernel.IsMarkovKernel.comap _ hcomap
    have hopt_def :
        optBicausalKernelAux.{u, v, w} κ₁ κ₂ = (π₀ ⊗ₖ κtail).map (pairHeadTailEquiv X).symm := by
      rw [optBicausalKernelAux]
      exact dite_eq_left hX
    have hπ_eq : optBicausalKernelAux.{u, v, w} κ₁ κ₂ (a, b) =
        ((π₀ (a, b)) ⊗ₘ Kernel.sectR κtail (a, b)).map (pairHeadTailEquiv X).symm := by
      rw [hopt_def, Kernel.map_apply _ (pairHeadTailEquiv X).symm.measurable,
        Kernel.compProd_apply_eq_compProd_sectR]
    have hhead₁ : Kernel.fst κ₁m a = headMeasure μ := by
      rw [Kernel.fst_apply, Kernel.map_apply _ (headTailEquiv X).measurable]; rfl
    have hhead₂ : Kernel.fst κ₂m b = headMeasure ν := by
      rw [Kernel.fst_apply, Kernel.map_apply _ (headTailEquiv X).measurable]; rfl
    have hπ₀_val : π₀ (a, b) = dobrushinCoupling (headMeasure μ) (headMeasure ν) := by
      simp only [π₀, optTVCouplingKernel_apply, hhead₁, hhead₂]
    have hπ₀_cpl : TauCeti.IsCoupling (π₀ (a, b)) (headMeasure μ) (headMeasure ν) := by
      rw [hπ₀_val]
      exact isCoupling_dobrushinCoupling (by simp)
    have hae_k1 : ∀ᵐ x₀ ∂(headMeasure μ),
        Kernel.condKernel κ₁m (a, x₀) = tailCondKernel μ x₀ := by
      rw [← hhead₁]
      filter_upwards [Kernel.condKernel_apply_eq_condKernel κ₁m a] with x₀ hx₀
      rw [tailCondKernel_eq_condKernel]
      exact hx₀.trans (DFunLike.congr_fun
        (condKernel_congr (Kernel.map_apply κ₁ (headTailEquiv X).measurable a)) x₀)
    have hae_k2 : ∀ᵐ y₀ ∂(headMeasure ν),
        Kernel.condKernel κ₂m (b, y₀) = tailCondKernel ν y₀ := by
      rw [← hhead₂]
      filter_upwards [Kernel.condKernel_apply_eq_condKernel κ₂m b] with y₀ hy₀
      rw [tailCondKernel_eq_condKernel]
      exact hy₀.trans (DFunLike.congr_fun
        (condKernel_congr (Kernel.map_apply κ₂ (headTailEquiv X).measurable b)) y₀)
    have hae_k1_π : ∀ᵐ w ∂(π₀ (a, b)),
        Kernel.condKernel κ₁m (a, w.1) = tailCondKernel μ w.1 := by
      rw [← hπ₀_cpl.fst_eq, Measure.fst] at hae_k1
      exact ae_of_ae_map measurable_fst.aemeasurable hae_k1
    have hae_k2_π : ∀ᵐ w ∂(π₀ (a, b)),
        Kernel.condKernel κ₂m (b, w.2) = tailCondKernel ν w.2 := by
      rw [← hπ₀_cpl.snd_eq, Measure.snd] at hae_k2
      exact ae_of_ae_map measurable_snd.aemeasurable hae_k2
    have hIH_raw (x₀ y₀ : X 0) :=
      @optBicausalKernelAux_spec n (α × X 0) (β × X 0) _ _ (fun j ↦ X j.succ) _ _
        (Kernel.condKernel κ₁m) (Kernel.condKernel κ₂m) _ _ (a, x₀) (b, y₀)
    have hsect_bc : ∀ᵐ w ∂(π₀ (a, b)),
        IsBicausalCoupling (Kernel.sectR κtail (a, b) w)
          ((μ.map (headTailEquiv X)).condKernel w.1)
          ((ν.map (headTailEquiv X)).condKernel w.2) := by
      filter_upwards [hae_k1_π, hae_k2_π] with w hw1 hw2
      rw [← tailCondKernel_eq_condKernel, ← hw1, ← tailCondKernel_eq_condKernel, ← hw2]
      exact (hIH_raw w.1 w.2).1
    have hbc : IsBicausalCoupling (optBicausalKernelAux.{u, v, w} κ₁ κ₂ (a, b)) μ ν := by
      rw [hπ_eq]
      exact isBicausalCoupling_of_kernel (by simpa only [headMeasure_def] using hπ₀_cpl)
        (Kernel.sectR κtail (a, b)) hsect_bc
    refine ⟨hbc, le_antisymm ?_ (aTV_le_of_isBicausal hbc)⟩
    let ψ₁ : X 0 × X 0 → ℝ≥0∞ := fun w ↦ Kernel.sectR κtail (a, b) w (diagonal T)ᶜ
    have hψ₁_meas : Measurable ψ₁ :=
      (Kernel.measurable_coe _ measurableSet_diagonal_pi.compl).comp (by fun_prop)
    have hψ₁_le : ∀ w, ψ₁ w ≤ 1 := fun _ ↦ prob_le_one
    have hπ_diag : optBicausalKernelAux.{u, v, w} κ₁ κ₂ (a, b) (diagonal (∀ i, X i))ᶜ =
        ∫⁻ w, (discMetric w.1 w.2 ⊔ ψ₁ w) ∂(π₀ (a, b)) := by
      rw [hπ_eq, ← pairHeadTailEquiv_preimage_prod_diagonal X, ← Set.preimage_compl]
      have hcomp_eq : ((π₀ (a, b) ⊗ₘ Kernel.sectR κtail (a, b)).map
          (pairHeadTailEquiv X).symm)
          ((pairHeadTailEquiv X) ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ) =
          (π₀ (a, b) ⊗ₘ Kernel.sectR κtail (a, b))
            (diagonal (X 0) ×ˢ diagonal T)ᶜ := by
        rw [Measure.map_apply (pairHeadTailEquiv X).symm.measurable
          ((pairHeadTailEquiv X).measurable (measurableSet_diagonal.prod
            measurableSet_diagonal_pi).compl)]
        congr 1
      rw [hcomp_eq, Measure.compProd_apply
        (measurableSet_diagonal.prod measurableSet_diagonal_pi).compl]
      refine lintegral_congr fun w ↦ ?_
      by_cases hw : w.1 = w.2
      · have hpre_w : Prod.mk w ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ = (diagonal T)ᶜ := by
          ext t; simp [show w ∈ diagonal (X 0) from hw]
        rw [hpre_w, discMetric_eq_zero_iff.mpr hw, zero_sup]
      · have hpre_w : Prod.mk w ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ = Set.univ := by
          ext t; simp [show w ∉ diagonal (X 0) from hw]
        rw [hpre_w, measure_univ, discMetric_of_ne hw, sup_of_le_left (hψ₁_le w)]
    have h2π_eq : 2 * optBicausalKernelAux.{u, v, w} κ₁ κ₂ (a, b) (diagonal (∀ i, X i))ᶜ =
        etvDist (headMeasure μ) (headMeasure ν) +
          ∫⁻ x₀, aTV (tailCondKernel μ x₀) (tailCondKernel ν x₀)
            ∂(headMeasure μ ⊓ headMeasure ν) := by
      rw [hπ_diag, hπ₀_val,
        two_mul_lintegral_sup_discMetric_dobrushinCoupling (headMeasure μ) (headMeasure ν)
          hψ₁_meas hψ₁_le,
        ← lintegral_const_mul (f := fun x₀ ↦ ψ₁ (x₀, x₀)) 2
          (hψ₁_meas.comp (measurable_id.prodMk measurable_id))]
      congr 1
      have hae1 : (fun x₀ ↦ Kernel.condKernel κ₁m (a, x₀)) =ᵐ[headMeasure μ ⊓ headMeasure ν]
          tailCondKernel μ :=
        hae_k1.filter_mono (Measure.absolutelyContinuous_of_le inf_le_left).ae_le
      have hae2 : (fun x₀ ↦ Kernel.condKernel κ₂m (b, x₀)) =ᵐ[headMeasure μ ⊓ headMeasure ν]
          tailCondKernel ν :=
        hae_k2.filter_mono (Measure.absolutelyContinuous_of_le inf_le_right).ae_le
      refine lintegral_congr_ae ?_
      filter_upwards [hae1, hae2] with x₀ hx1 hx2
      change 2 * κtailRaw ((a, x₀), (b, x₀)) (diagonal T)ᶜ = _
      rw [(hIH_raw x₀ x₀).2, hx1, hx2]
    let κμtail := tailCondKernel μ
    let κνtail := tailCondKernel ν
    let e₁ : ULift.{u, w} (X 0) ≃ᵐ X 0 := MeasurableEquiv.ulift
    let e₂ : ULift.{v, w} (X 0) ≃ᵐ X 0 := MeasurableEquiv.ulift
    let κμtail' := κμtail.comap e₁ e₁.measurable
    let κνtail' := κνtail.comap e₂ e₂.measurable
    have hIH_tail (w : X 0 × X 0) :=
      @optBicausalKernelAux_spec n (ULift.{u, w} (X 0)) (ULift.{v, w} (X 0)) _ _
        (fun j ↦ X j.succ) _ _ κμtail' κνtail' _ _ (e₁.symm w.1) (e₂.symm w.2)
    let ψ₂ : X 0 × X 0 → ℝ≥0∞ :=
      fun w ↦ optBicausalKernelAux κμtail' κνtail' (e₁.symm w.1, e₂.symm w.2) (diagonal T)ᶜ
    have hψ₂_meas : Measurable ψ₂ :=
      (Kernel.measurable_coe (optBicausalKernelAux κμtail' κνtail')
        measurableSet_diagonal_pi.compl).comp
        ((e₁.symm.measurable.comp measurable_fst).prodMk
          (e₂.symm.measurable.comp measurable_snd))
    have hψ₂_le : ∀ w, ψ₂ w ≤ 1 := fun _ ↦ prob_le_one
    have h2ψ₂_eq : ∀ x₀, 2 * ψ₂ (x₀, x₀) = aTV (κμtail x₀) (κνtail x₀) := by
      intro x₀
      simpa only [κμtail', κνtail', Kernel.comap_apply, e₁.apply_symm_apply, e₂.apply_symm_apply]
        using (hIH_tail (x₀, x₀)).2
    have hbellman_le : ∀ σ, IsBicausalCoupling σ μ ν →
        etvDist (headMeasure μ) (headMeasure ν) +
          ∫⁻ x₀, aTV (κμtail x₀) (κνtail x₀) ∂(headMeasure μ ⊓ headMeasure ν) ≤
          2 * σ (diagonal (∀ i, X i))ᶜ := by
      intro σ hσ
      let _ : IsFiniteMeasure σ := hσ.isFiniteMeasure
      obtain ⟨hσ₀, hae_σ⟩ := isBicausalCoupling_iff_head_tail_prob.1 hσ
      have hψ₂_ae : ∀ᵐ w ∂(pairHeadCoupling σ),
          ψ₂ w ≤ pairTailCondKernel σ w (diagonal T)ᶜ := by
        filter_upwards [hae_σ] with w hw
        rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top]
        simpa only [κμtail', κνtail', Kernel.comap_apply, e₁.apply_symm_apply,
          e₂.apply_symm_apply] using (hIH_tail w).2.trans_le (aTV_le_of_isBicausal hw)
      calc etvDist (headMeasure μ) (headMeasure ν) +
            ∫⁻ x₀, aTV (κμtail x₀) (κνtail x₀) ∂(headMeasure μ ⊓ headMeasure ν)
          = etvDist (headMeasure μ) (headMeasure ν) +
              2 * ∫⁻ x₀, ψ₂ (x₀, x₀) ∂(headMeasure μ ⊓ headMeasure ν) := by
            congr 1
            rw [← lintegral_const_mul (f := fun x₀ ↦ ψ₂ (x₀, x₀)) 2
              (hψ₂_meas.comp (measurable_id.prodMk measurable_id))]
            exact lintegral_congr fun x₀ ↦ (h2ψ₂_eq x₀).symm
        _ = 2 * ⨅ (π' : Measure (X 0 × X 0)) (_ : IsCoupling π' (headMeasure μ) (headMeasure ν)),
              ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ₂ p) ∂π' :=
            (two_mul_iInf_lintegral_sup_discMetric_eq (headMeasure μ) (headMeasure ν)
              hψ₂_meas hψ₂_le).symm
        _ ≤ 2 * ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ₂ p) ∂(pairHeadCoupling σ) :=
            mul_le_mul_right (iInf₂_le (pairHeadCoupling σ) hσ₀) 2
        _ ≤ 2 * ∫⁻ p, (discMetric p.1 p.2 ⊔ pairTailCondKernel σ p (diagonal T)ᶜ)
              ∂(pairHeadCoupling σ) := by
            refine mul_le_mul_right (lintegral_mono_ae ?_) 2
            filter_upwards [hψ₂_ae] with w hw
            exact sup_le_sup_left hw _
        _ = 2 * σ (diagonal (∀ i, X i))ᶜ := by
            rw [compl_diagonal_eq_lintegral_head_tail σ]
    rw [h2π_eq]
    exact le_aTV hbellman_le

/-- Constructive recursive **optimal bicausal Markov kernel**: for any two Markov kernels `κ₁`
and `κ₂` into `∀ i : Fin n, X i` (with each `X i` standard Borel), `optBicausalKernel κ₁ κ₂ (a, b)`
is a bicausal coupling of `κ₁ a` and `κ₂ b` attaining `aTV (κ₁ a) (κ₂ b)`. -/
def optBicausalKernel.{u, v, w} {n : ℕ} {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    {X : Fin n → Type w} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
    (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i))
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    ProbabilityTheory.Kernel (α × β) ((∀ i, X i) × (∀ i, X i)) :=
  let e₁ : ULift.{w, u} α ≃ᵐ α := MeasurableEquiv.ulift
  let e₂ : ULift.{w, v} β ≃ᵐ β := MeasurableEquiv.ulift
  (optBicausalKernelAux.{u, v, w}
    (κ₁.comap e₁ e₁.measurable) (κ₂.comap e₂ e₂.measurable)).comap
    (fun p : α × β ↦ (e₁.symm p.1, e₂.symm p.2))
    ((e₁.symm.measurable.comp measurable_fst).prodMk (e₂.symm.measurable.comp measurable_snd))

/-- `optBicausalKernel κ₁ κ₂` is always a Markov kernel. -/
instance instIsMarkovKernelOptBicausalKernel.{u, v, w} {n : ℕ} {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    {X : Fin n → Type w} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
    (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i))
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    IsMarkovKernel (optBicausalKernel.{u, v, w} κ₁ κ₂) := by
  let e₁ : ULift.{w, u} α ≃ᵐ α := MeasurableEquiv.ulift
  let e₂ : ULift.{w, v} β ≃ᵐ β := MeasurableEquiv.ulift
  let _ : IsMarkovKernel (optBicausalKernelAux.{u, v, w}
      (κ₁.comap e₁ e₁.measurable) (κ₂.comap e₂ e₂.measurable)) :=
    instIsMarkovKernelOptBicausalKernelAux _ _
  rw [optBicausalKernel]
  exact Kernel.IsMarkovKernel.comap _ _

private theorem optBicausalKernel_spec.{u, v, w} {n : ℕ} {α : Type u} {β : Type v}
    [MeasurableSpace α] [MeasurableSpace β]
    {X : Fin n → Type w} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
    (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i))
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] (a : α) (b : β) :
    IsBicausalCoupling (optBicausalKernel.{u, v, w} κ₁ κ₂ (a, b)) (κ₁ a) (κ₂ b) ∧
      2 * optBicausalKernel.{u, v, w} κ₁ κ₂ (a, b) (diagonal (∀ i, X i))ᶜ = aTV (κ₁ a) (κ₂ b) := by
  let e₁ : ULift.{w, u} α ≃ᵐ α := MeasurableEquiv.ulift
  let e₂ : ULift.{w, v} β ≃ᵐ β := MeasurableEquiv.ulift
  have hval : optBicausalKernel.{u, v, w} κ₁ κ₂ (a, b) =
      optBicausalKernelAux.{u, v, w} (κ₁.comap e₁ e₁.measurable) (κ₂.comap e₂ e₂.measurable)
        (e₁.symm a, e₂.symm b) := by
    rw [optBicausalKernel, Kernel.comap_apply]
  have h1 : (κ₁.comap e₁ e₁.measurable) (e₁.symm a) = κ₁ a := by
    rw [Kernel.comap_apply, e₁.apply_symm_apply]
  have h2 : (κ₂.comap e₂ e₂.measurable) (e₂.symm b) = κ₂ b := by
    rw [Kernel.comap_apply, e₂.apply_symm_apply]
  simpa only [hval, h1, h2] using
    optBicausalKernelAux_spec.{u, v, w}
      (κ₁.comap e₁ e₁.measurable) (κ₂.comap e₂ e₂.measurable) (e₁.symm a) (e₂.symm b)

/-- For any Markov kernels `κ₁` and `κ₂` into `∀ i : Fin n, X i`, `optBicausalKernel κ₁ κ₂ (a, b)`
is a bicausal coupling of `κ₁ a` and `κ₂ b`. -/
theorem isBicausalCoupling_optBicausalKernel {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
    (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (a : α) (b : β) :
    IsBicausalCoupling (optBicausalKernel κ₁ κ₂ (a, b)) (κ₁ a) (κ₂ b) :=
  (optBicausalKernel_spec κ₁ κ₂ a b).1

/-- For any Markov kernels `κ₁` and `κ₂` into `∀ i : Fin n, X i`, `optBicausalKernel κ₁ κ₂ (a, b)`
attains `aTV (κ₁ a) (κ₂ b)`. -/
theorem two_mul_optBicausalKernel_compl_diagonal {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
    (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (a : α) (b : β) :
    2 * optBicausalKernel κ₁ κ₂ (a, b) (diagonal (∀ i, X i))ᶜ = aTV (κ₁ a) (κ₂ b) :=
  (optBicausalKernel_spec κ₁ κ₂ a b).2

/-- Measurability of `w ↦ aTV (κ₁ w.1) (κ₂ w.2)` for Markov kernels into a standard Borel product.
-/
@[fun_prop]
theorem measurable_aTV_kernels {n : ℕ} {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (κ₁ : ProbabilityTheory.Kernel α (∀ i, X i))
    (κ₂ : ProbabilityTheory.Kernel β (∀ i, X i)) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    Measurable fun w : α × β ↦ aTV (κ₁ w.1) (κ₂ w.2) := by
  have heq : (fun w : α × β ↦ aTV (κ₁ w.1) (κ₂ w.2)) =
      fun w ↦ 2 * optBicausalKernel κ₁ κ₂ w (diagonal (∀ i, X i))ᶜ := by
    ext w
    exact (two_mul_optBicausalKernel_compl_diagonal κ₁ κ₂ w.1 w.2).symm
  rw [heq]
  exact (Kernel.measurable_coe (optBicausalKernel κ₁ κ₂)
    measurableSet_diagonal_pi.compl).const_mul 2

/-- Constructive optimal bicausal coupling of two probability measures `μ` and `ν` on
`∀ i : Fin n, X i`. -/
def optBicausalCoupling {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ ν : Measure (∀ i, X i))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measure ((∀ i, X i) × (∀ i, X i)) :=
  optBicausalKernel (Kernel.const Unit μ) (Kernel.const Unit ν) ((), ())

/-- `optBicausalCoupling μ ν` is a bicausal coupling of `μ` and `ν`. -/
lemma isBicausalCoupling_optBicausalCoupling {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsBicausalCoupling (optBicausalCoupling μ ν) μ ν :=
  isBicausalCoupling_optBicausalKernel (Kernel.const Unit μ) (Kernel.const Unit ν) () ()

/-- `optBicausalCoupling μ ν` attains the adapted total variation distance `aTV μ ν`. -/
lemma two_mul_optBicausalCoupling_compl_diagonal {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    2 * optBicausalCoupling μ ν (diagonal (∀ i, X i))ᶜ = aTV μ ν :=
  two_mul_optBicausalKernel_compl_diagonal (Kernel.const Unit μ) (Kernel.const Unit ν) () ()

/-- **One-step Bellman recurrence for adapted total variation**:
`aTV μ ν = etvDist μ₀ ν₀ + ∫⁻ x₀, aTV (κμ x₀) (κν x₀) ∂(μ₀ ⊓ ν₀)`. -/
theorem aTV_eq_etvDist_add_lintegral {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    aTV μ ν =
      etvDist (headMeasure μ) (headMeasure ν) +
        ∫⁻ x₀, aTV (tailCondKernel μ x₀) (tailCondKernel ν x₀)
          ∂(headMeasure μ ⊓ headMeasure ν) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  let T := ∀ j : Fin n, X j.succ
  let κμ := tailCondKernel μ
  let κν := tailCondKernel ν
  let ψ : X 0 × X 0 → ℝ≥0∞ := fun w ↦ optBicausalKernel κμ κν w (diagonal T)ᶜ
  have hψ_meas : Measurable ψ :=
    Kernel.measurable_coe (optBicausalKernel κμ κν) measurableSet_diagonal_pi.compl
  have hψ_le : ∀ w, ψ w ≤ 1 := fun _ ↦ prob_le_one
  have h2ψ (x₀ : X 0) : 2 * ψ (x₀, x₀) = aTV (κμ x₀) (κν x₀) :=
    two_mul_optBicausalKernel_compl_diagonal κμ κν x₀ x₀
  have hle : aTV μ ν ≤
      etvDist (headMeasure μ) (headMeasure ν) +
        ∫⁻ x₀, aTV (κμ x₀) (κν x₀) ∂(headMeasure μ ⊓ headMeasure ν) := by
    let π₀ := dobrushinCoupling (headMeasure μ) (headMeasure ν)
    let κ : Kernel (X 0 × X 0) (T × T) := optBicausalKernel κμ κν
    let π := (π₀ ⊗ₘ κ).map (pairHeadTailEquiv X).symm
    have hπ₀ : TauCeti.IsCoupling π₀ (headMeasure μ) (headMeasure ν) :=
      isCoupling_dobrushinCoupling (by simp)
    have hκ : ∀ᵐ w ∂π₀, IsBicausalCoupling (κ w)
        ((μ.map (headTailEquiv X)).condKernel w.1)
        ((ν.map (headTailEquiv X)).condKernel w.2) :=
      .of_forall fun w ↦ by
        rw [← tailCondKernel_eq_condKernel, ← tailCondKernel_eq_condKernel]
        exact isBicausalCoupling_optBicausalKernel κμ κν w.1 w.2
    have hbc : IsBicausalCoupling π μ ν :=
      isBicausalCoupling_of_kernel (by simpa only [headMeasure_def] using hπ₀) κ hκ
    have hπ_diag : 2 * π (diagonal (∀ i, X i))ᶜ =
        etvDist (headMeasure μ) (headMeasure ν) +
          ∫⁻ x₀, aTV (κμ x₀) (κν x₀) ∂(headMeasure μ ⊓ headMeasure ν) := by
      have hmap : π (diagonal (∀ i, X i))ᶜ =
          ∫⁻ w, (discMetric w.1 w.2 ⊔ ψ w) ∂π₀ := by
        rw [← pairHeadTailEquiv_preimage_prod_diagonal X, ← Set.preimage_compl]
        have hcomp_eq : π ((pairHeadTailEquiv X) ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ) =
            (π₀ ⊗ₘ κ) (diagonal (X 0) ×ˢ diagonal T)ᶜ := by
          dsimp only [π]
          rw [Measure.map_apply (pairHeadTailEquiv X).symm.measurable
            ((pairHeadTailEquiv X).measurable (measurableSet_diagonal.prod
              measurableSet_diagonal_pi).compl)]
          congr 1
        rw [hcomp_eq, Measure.compProd_apply
          (measurableSet_diagonal.prod measurableSet_diagonal_pi).compl]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : w.1 = w.2
        · have hpre_w : Prod.mk w ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ = (diagonal T)ᶜ := by
            ext t; simp [show w ∈ diagonal (X 0) from hw]
          rw [hpre_w, discMetric_eq_zero_iff.mpr hw, zero_sup]
        · have hpre_w : Prod.mk w ⁻¹' (diagonal (X 0) ×ˢ diagonal T)ᶜ = Set.univ := by
            ext t; simp [show w ∉ diagonal (X 0) from hw]
          rw [hpre_w, measure_univ, discMetric_of_ne hw, sup_of_le_left (hψ_le w)]
      rw [hmap, two_mul_lintegral_sup_discMetric_dobrushinCoupling (headMeasure μ) (headMeasure ν)
        hψ_meas hψ_le,
        ← lintegral_const_mul (f := fun x₀ ↦ ψ (x₀, x₀)) 2
          (hψ_meas.comp (measurable_id.prodMk measurable_id))]
      congr 1
      exact lintegral_congr h2ψ
    exact hπ_diag ▸ aTV_le_of_isBicausal hbc
  refine le_antisymm hle (le_aTV fun σ hσ ↦ ?_)
  let _ : IsFiniteMeasure σ := hσ.isFiniteMeasure
  obtain ⟨hσ₀, hae_σ⟩ := isBicausalCoupling_iff_head_tail_prob.1 hσ
  have hψ_ae : ∀ᵐ w ∂(pairHeadCoupling σ), ψ w ≤ pairTailCondKernel σ w (diagonal T)ᶜ := by
    filter_upwards [hae_σ] with w hw
    rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
      two_mul_optBicausalKernel_compl_diagonal κμ κν w.1 w.2]
    exact aTV_le_of_isBicausal hw
  calc etvDist (headMeasure μ) (headMeasure ν) +
        ∫⁻ x₀, aTV (κμ x₀) (κν x₀) ∂(headMeasure μ ⊓ headMeasure ν)
      = etvDist (headMeasure μ) (headMeasure ν) +
          2 * ∫⁻ x₀, ψ (x₀, x₀) ∂(headMeasure μ ⊓ headMeasure ν) := by
        congr 1
        rw [← lintegral_const_mul (f := fun x₀ ↦ ψ (x₀, x₀)) 2
          (hψ_meas.comp (measurable_id.prodMk measurable_id))]
        exact lintegral_congr fun x₀ ↦ (h2ψ x₀).symm
    _ = 2 * ⨅ (π' : Measure (X 0 × X 0)) (_ : IsCoupling π' (headMeasure μ) (headMeasure ν)),
          ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂π' :=
        (two_mul_iInf_lintegral_sup_discMetric_eq (headMeasure μ) (headMeasure ν)
          hψ_meas hψ_le).symm
    _ ≤ 2 * ∫⁻ p, (discMetric p.1 p.2 ⊔ ψ p) ∂(pairHeadCoupling σ) :=
        mul_le_mul_right (iInf₂_le (pairHeadCoupling σ) hσ₀) 2
    _ ≤ 2 * ∫⁻ p, (discMetric p.1 p.2 ⊔ pairTailCondKernel σ p (diagonal T)ᶜ)
          ∂(pairHeadCoupling σ) := by
        refine mul_le_mul_right (lintegral_mono_ae ?_) 2
        filter_upwards [hψ_ae] with w hw
        exact sup_le_sup_left hw _
    _ = 2 * σ (diagonal (∀ i, X i))ᶜ := by
        rw [compl_diagonal_eq_lintegral_head_tail σ]

end OptimalBicausalKernel

/-! ### 3. Multi-step prefix disintegration and iterated bicausal characterization -/

section PrefixDisintegration

/-- Dependent prefix coordinate space `X 0 × ... × X (m - 1)` for `m ≤ n`. -/
abbrev PrefixSpace {n : ℕ} (X : Fin n → Type*) (m : ℕ) (hm : m ≤ n := by omega) : Type _ :=
  ∀ j : Fin m, X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩

/-- Canonical measurable equivalence splitting a `(m + 1)`-prefix into a `m`-prefix and
coordinate `m`. -/
def prefixSnocEquiv {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n) :
    PrefixSpace X (m + 1) hm ≃ᵐ PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩ where
  toFun x := (fun j ↦ x j.castSucc, x (Fin.last m))
  invFun p := Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) p.1 p.2
  left_inv x := by
    ext j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · exact Fin.snoc_last _ _
    · exact Fin.snoc_castSucc _ _ _
  right_inv p := by
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · dsimp only; exact Fin.snoc_castSucc _ _ _
    · dsimp only; exact Fin.snoc_last _ _
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.castSucc).prodMk
      (measurable_pi_apply (Fin.last m))
  measurable_invFun := by
    refine measurable_pi_iff.mpr (Fin.lastCases ?_ ?_)
    · change Measurable fun p : PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩ ↦
        Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          p.1 p.2 (Fin.last m)
      have hfun : (fun p : PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩ ↦
          Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            p.1 p.2 (Fin.last m)) = Prod.snd :=
        funext fun p ↦ Fin.snoc_last _ _
      rw [hfun]
      exact measurable_snd
    · intro j
      change Measurable fun p : PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩ ↦
        Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          p.1 p.2 j.castSucc
      have hfun : (fun p : PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩ ↦
          Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            p.1 p.2 j.castSucc) = fun p ↦ p.1 j :=
        funext fun p ↦ Fin.snoc_castSucc _ _ _
      rw [hfun]
      exact (measurable_pi_apply j).comp measurable_fst

@[simp]
lemma prefixSnocEquiv_apply {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n) (x : PrefixSpace X (m + 1) hm) :
    prefixSnocEquiv X m hm x = (fun j : Fin m ↦ x j.castSucc, x (Fin.last m)) := rfl

@[simp]
lemma prefixSnocEquiv_symm_apply {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n)
    (p : PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩) :
    (prefixSnocEquiv X m hm).symm p =
      Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) p.1 p.2 := rfl

/-- Canonical measurable equivalence splitting a `(m + 1)`-prefix on `Fin (n + 1)` into
coordinate `0` and the shifted tail `m`-prefix. -/
def prefixHeadTailEquiv {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n + 1) :
    PrefixSpace X (m + 1) hm ≃ᵐ
      X 0 × PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) where
  toFun x := (x 0, fun j ↦ x j.succ)
  invFun p := Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) p.1 p.2
  left_inv x := by
    ext j
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  right_inv p := by
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · dsimp only; exact Fin.cons_zero _ _
    · dsimp only; exact Fin.cons_succ _ _ _
  measurable_toFun :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ)
  measurable_invFun := by
    refine measurable_pi_iff.mpr (Fin.cases ?_ ?_)
    · change Measurable fun p : X 0 ×
          PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ↦
        Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) p.1 p.2 0
      have hfun : (fun p : X 0 ×
          PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ↦
          Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            p.1 p.2 0) = Prod.fst :=
        funext fun p ↦ Fin.cons_zero _ _
      rw [hfun]
      exact measurable_fst
    · intro j
      change Measurable fun p : X 0 ×
          PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ↦
        Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) p.1 p.2 j.succ
      have hfun : (fun p : X 0 ×
          PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ↦
          Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            p.1 p.2 j.succ) = fun p ↦ p.2 j :=
        funext fun p ↦ Fin.cons_succ _ _ _
      rw [hfun]
      exact (measurable_pi_apply j).comp measurable_snd

@[simp]
lemma prefixHeadTailEquiv_apply {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n + 1) (x : PrefixSpace X (m + 1) hm) :
    prefixHeadTailEquiv X m hm x = (x 0, fun j : Fin m ↦ x j.succ) := rfl

@[simp]
lemma prefixHeadTailEquiv_symm_apply {n : ℕ} (X : Fin (n + 1) → Type*)
    [∀ i, MeasurableSpace (X i)] (m : ℕ) (hm : m + 1 ≤ n + 1)
    (p : X 0 × PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm)) :
    (prefixHeadTailEquiv X m hm).symm p =
      Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) p.1 p.2 := rfl

/-- Simultaneous coordinate-`0` splitting of a pair of `(m + 1)`-prefixes. -/
def pairPrefixHeadTailEquiv {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n + 1) :
    (PrefixSpace X (m + 1) hm × PrefixSpace X (m + 1) hm) ≃ᵐ
      (X 0 × X 0) ×
        (PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ×
          PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm)) where
  toFun p := ((p.1 0, p.2 0), (fun j ↦ p.1 j.succ, fun j ↦ p.2 j.succ))
  invFun q :=
    (Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) q.1.1 q.2.1,
     Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) q.1.2 q.2.2)
  left_inv p := by
    refine Prod.ext
      (funext (Fin.cases (by dsimp only; exact Fin.cons_zero _ _)
        (fun j ↦ by dsimp only; exact Fin.cons_succ _ _ _)))
      (funext (Fin.cases (by dsimp only; exact Fin.cons_zero _ _)
        (fun j ↦ by dsimp only; exact Fin.cons_succ _ _ _)))
  right_inv q := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
    · dsimp only; exact Fin.cons_zero _ _
    · dsimp only; exact Fin.cons_zero _ _
    · dsimp only; exact Fin.cons_succ _ _ _
    · dsimp only; exact Fin.cons_succ _ _ _
  measurable_toFun :=
    (((measurable_pi_apply 0).comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      ((measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.succ).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.succ).comp measurable_snd))
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_ <;> refine measurable_pi_iff.mpr (Fin.cases ?_ ?_)
    · have hfun : (fun q : (X 0 × X 0) ×
          (PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ×
            PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm)) ↦
          Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.1 q.2.1 0) = fun q ↦ q.1.1 :=
        funext fun q ↦ Fin.cons_zero _ _
      rw [hfun]
      exact measurable_fst.comp measurable_fst
    · intro j
      have hfun : (fun q : (X 0 × X 0) ×
          (PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ×
            PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm)) ↦
          Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.1 q.2.1 j.succ) = fun q ↦ q.2.1 j :=
        funext fun q ↦ Fin.cons_succ _ _ _
      rw [hfun]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
    · have hfun : (fun q : (X 0 × X 0) ×
          (PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ×
            PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm)) ↦
          Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.2 q.2.2 0) = fun q ↦ q.1.2 :=
        funext fun q ↦ Fin.cons_zero _ _
      rw [hfun]
      exact measurable_snd.comp measurable_fst
    · intro j
      have hfun : (fun q : (X 0 × X 0) ×
          (PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ×
            PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm)) ↦
          Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.2 q.2.2 j.succ) = fun q ↦ q.2.2 j :=
        funext fun q ↦ Fin.cons_succ _ _ _
      rw [hfun]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)

@[simp]
lemma pairPrefixHeadTailEquiv_apply {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n + 1)
    (p : PrefixSpace X (m + 1) hm × PrefixSpace X (m + 1) hm) :
    pairPrefixHeadTailEquiv X m hm p =
      ((p.1 0, p.2 0), (fun j : Fin m ↦ p.1 j.succ, fun j : Fin m ↦ p.2 j.succ)) := rfl

@[simp]
lemma pairPrefixHeadTailEquiv_symm_apply {n : ℕ} (X : Fin (n + 1) → Type*)
    [∀ i, MeasurableSpace (X i)] (m : ℕ) (hm : m + 1 ≤ n + 1)
    (q : (X 0 × X 0) ×
      (PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm) ×
        PrefixSpace (fun u : Fin n ↦ X u.succ) m (Nat.succ_le_succ_iff.mp hm))) :
    (pairPrefixHeadTailEquiv X m hm).symm q =
      (Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) q.1.1 q.2.1,
       Fin.cons (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) q.1.2 q.2.2) :=
  rfl

/-- Projection of a full path `∀ i : Fin n, X i` onto its prefix of length `m ≤ n`. -/
def prefixProj {n : ℕ} (X : Fin n → Type*) (m : ℕ) (hm : m ≤ n)
    (x : ∀ i, X i) : PrefixSpace X m hm :=
  fun j ↦ x ⟨j.1, lt_of_lt_of_le j.isLt hm⟩

/-- Projection onto a prefix of length `m ≤ n` is measurable. -/
@[fun_prop]
lemma measurable_prefixProj {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m ≤ n) : Measurable (prefixProj X m hm) :=
  measurable_pi_iff.mpr fun j ↦
    measurable_pi_apply (⟨j.1, lt_of_lt_of_le j.isLt hm⟩ : Fin n)

/-- Projection onto the prefix before `k : Fin n` paired with coordinate `k`. -/
def prefixStepProj {n : ℕ} (X : Fin n → Type*) (k : Fin n)
    (x : ∀ i, X i) : PrefixSpace X k.1 (le_of_lt k.isLt) × X k :=
  (prefixProj X k.1 (le_of_lt k.isLt) x, x k)

/-- Projection onto the `(k, k)`-step prefix-and-coordinate pair is measurable. -/
@[fun_prop]
lemma measurable_prefixStepProj {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (k : Fin n) : Measurable (prefixStepProj X k) :=
  (measurable_prefixProj X k.1 (le_of_lt k.isLt)).prodMk (measurable_pi_apply k)

/-- Prefix marginal law of `μ` on coordinates `< m`. -/
def prefixLaw {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Measure (∀ i, X i)) (m : ℕ) (hm : m ≤ n) : Measure (PrefixSpace X m hm) :=
  μ.map (prefixProj X m hm)

/-- Unfolding formula for `prefixLaw`. -/
lemma prefixLaw_def {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Measure (∀ i, X i)) (m : ℕ) (hm : m ≤ n) :
    prefixLaw μ m hm = μ.map (prefixProj X m hm) := rfl

/-- Finite-measure instance for `prefixLaw`. -/
instance instIsFiniteMeasurePrefixLaw {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] (m : ℕ) (hm : m ≤ n) :
    IsFiniteMeasure (prefixLaw μ m hm) := by
  rw [prefixLaw]; infer_instance

/-- Probability-measure instance for `prefixLaw`. -/
instance instIsProbabilityMeasurePrefixLaw {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : m ≤ n) :
    IsProbabilityMeasure (prefixLaw μ m hm) := by
  rw [prefixLaw]
  infer_instance

/-- Regular conditional law of coordinate `k : Fin n` given the preceding coordinates `< k` for
a finite measure `μ` on `∀ i : Fin n, X i`. -/
def condMarginal {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] (k : Fin n) :
    ProbabilityTheory.Kernel (PrefixSpace X k.1 (le_of_lt k.isLt)) (X k) := by
  classical
  exact if h : Nonempty (X k) then
    @Measure.condKernel (PrefixSpace X k.1 (le_of_lt k.isLt)) (X k) _ _ _ h
      (μ.map (prefixStepProj X k)) (Measure.isFiniteMeasure_map _ _)
  else
    0

/-- When `X k` is nonempty, `condMarginal μ k` equals `(μ.map (prefixStepProj X k)).condKernel`. -/
lemma condMarginal_eq_condKernel {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] (k : Fin n)
    [Nonempty (X k)] :
    condMarginal μ k = (μ.map (prefixStepProj X k)).condKernel := by
  classical
  have h : Nonempty (X k) := inferInstance
  change (if h : Nonempty (X k) then _ else 0) = _
  exact dite_eq_left h

/-- Markov-kernel instance for `condMarginal` of a probability measure. -/
instance instIsMarkovKernelCondMarginal {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (k : Fin n) : IsMarkovKernel (condMarginal μ k) := by
  have hne : Nonempty (X k) := nonempty_pi_of_isProbability μ k
  rw [condMarginal_eq_condKernel]
  infer_instance

/-- Disintegration of the `(k + 1)`-step projection into `prefixLaw` and `condMarginal`. -/
lemma compProd_prefixLaw_condMarginal {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (k : Fin n) :
    prefixLaw μ k.1 (le_of_lt k.isLt) ⊗ₘ condMarginal μ k = μ.map (prefixStepProj X k) := by
  have hne : Nonempty (X k) := nonempty_pi_of_isProbability μ k
  have hfst : (μ.map (prefixStepProj X k)).fst = prefixLaw μ k.1 (le_of_lt k.isLt) := by
    rw [prefixLaw, Measure.fst, Measure.map_map measurable_fst (measurable_prefixStepProj X k)]
    rfl
  rw [← hfst, condMarginal_eq_condKernel]
  exact (μ.map (prefixStepProj X k)).disintegrate _

/-- Recursive disintegration of `prefixLaw μ (m + 1) hm` along `prefixSnocEquiv`. -/
lemma prefixLaw_succ_eq_compProd {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ]
    (m : ℕ) (hm : m + 1 ≤ n) :
    prefixLaw μ (m + 1) hm =
      (prefixLaw μ m (Nat.le_of_succ_le hm) ⊗ₘ condMarginal μ ⟨m, hm⟩).map
        (prefixSnocEquiv X m hm).symm := by
  rw [compProd_prefixLaw_condMarginal μ ⟨m, hm⟩, prefixLaw,
    Measure.map_map (prefixSnocEquiv X m hm).symm.measurable (measurable_prefixStepProj X ⟨m, hm⟩)]
  congr 1
  ext x j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp [prefixSnocEquiv, prefixStepProj, prefixProj]
  · simp [prefixSnocEquiv, prefixStepProj, prefixProj]

/-- Joint projection of a path pair onto its prefixes of length `m ≤ n`. -/
def pairPrefixProj {n : ℕ} (X : Fin n → Type*) (m : ℕ) (hm : m ≤ n)
    (p : (∀ i, X i) × (∀ i, X i)) : PrefixSpace X m hm × PrefixSpace X m hm :=
  (prefixProj X m hm p.1, prefixProj X m hm p.2)

/-- Joint projection of a path pair onto prefixes of length `m ≤ n` is measurable. -/
@[fun_prop]
lemma measurable_pairPrefixProj {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m ≤ n) : Measurable (pairPrefixProj X m hm) :=
  ((measurable_prefixProj X m hm).comp measurable_fst).prodMk
    ((measurable_prefixProj X m hm).comp measurable_snd)

/-- Joint projection of a path pair onto its prefix pairs before `k` and coordinate-`k` pair. -/
def pairPrefixStepProj {n : ℕ} (X : Fin n → Type*) (k : Fin n)
    (p : (∀ i, X i) × (∀ i, X i)) :
    (PrefixSpace X k.1 (le_of_lt k.isLt) × PrefixSpace X k.1 (le_of_lt k.isLt)) × (X k × X k) :=
  (pairPrefixProj X k.1 (le_of_lt k.isLt) p, (p.1 k, p.2 k))

/-- Joint projection onto prefix pairs before `k` and coordinate-`k` pair is measurable. -/
@[fun_prop]
lemma measurable_pairPrefixStepProj {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (k : Fin n) : Measurable (pairPrefixStepProj X k) :=
  (measurable_pairPrefixProj X k.1 (le_of_lt k.isLt)).prodMk
    (((measurable_pi_apply k).comp measurable_fst).prodMk
      ((measurable_pi_apply k).comp measurable_snd))

/-- Joint prefix marginal law of a coupling `π` on coordinates `< m`. -/
def pairPrefixLaw {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) (m : ℕ) (hm : m ≤ n) :
    Measure (PrefixSpace X m hm × PrefixSpace X m hm) :=
  π.map (pairPrefixProj X m hm)

/-- Unfolding formula for `pairPrefixLaw`. -/
lemma pairPrefixLaw_def {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) (m : ℕ) (hm : m ≤ n) :
    pairPrefixLaw π m hm = π.map (pairPrefixProj X m hm) := rfl

/-- Finite-measure instance for `pairPrefixLaw`. -/
instance instIsFiniteMeasurePairPrefixLaw {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (π : Measure ((∀ i, X i) × (∀ i, X i)))
    [IsFiniteMeasure π] (m : ℕ) (hm : m ≤ n) :
    IsFiniteMeasure (pairPrefixLaw π m hm) := by
  rw [pairPrefixLaw]; infer_instance

/-- Probability-measure instance for `pairPrefixLaw`. -/
instance instIsProbabilityMeasurePairPrefixLaw {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (π : Measure ((∀ i, X i) × (∀ i, X i)))
    [IsProbabilityMeasure π] (m : ℕ) (hm : m ≤ n) :
    IsProbabilityMeasure (pairPrefixLaw π m hm) := by
  rw [pairPrefixLaw]; infer_instance

/-- Regular conditional coupling kernel at step `k : Fin n` given the joint history `< k`. -/
def condCouplingKernel {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (π : Measure ((∀ i, X i) × (∀ i, X i)))
    [IsFiniteMeasure π] (k : Fin n) :
    ProbabilityTheory.Kernel
      (PrefixSpace X k.1 (le_of_lt k.isLt) × PrefixSpace X k.1 (le_of_lt k.isLt))
      (X k × X k) := by
  classical
  exact if h : Nonempty (X k × X k) then
    @Measure.condKernel
      (PrefixSpace X k.1 (le_of_lt k.isLt) × PrefixSpace X k.1 (le_of_lt k.isLt))
      (X k × X k) _ _ _ h (π.map (pairPrefixStepProj X k)) (Measure.isFiniteMeasure_map _ _)
  else
    0

/-- When `X k` is nonempty, `condCouplingKernel π k` equals
`(π.map (pairPrefixStepProj X k)).condKernel`. -/
lemma condCouplingKernel_eq_condKernel {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, StandardBorelSpace (X i)] (π : Measure ((∀ i, X i) × (∀ i, X i)))
    [IsFiniteMeasure π] (k : Fin n) [Nonempty (X k)] :
    condCouplingKernel π k = (π.map (pairPrefixStepProj X k)).condKernel := by
  classical
  have h : Nonempty (X k × X k) := inferInstance
  change (if h : Nonempty (X k × X k) then _ else 0) = _
  exact dite_eq_left h

/-- Finite-kernel instance for `condCouplingKernel`. -/
instance instIsFiniteKernelCondCouplingKernel {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] (k : Fin n) :
    IsFiniteKernel (condCouplingKernel π k) := by
  classical
  by_cases h : Nonempty (X k × X k)
  · have hxk : Nonempty (X k) := ⟨h.some.1⟩
    rw [condCouplingKernel_eq_condKernel]
    infer_instance
  · have hdef : condCouplingKernel π k = 0 := by
      change (if h : Nonempty (X k × X k) then _ else 0) = 0
      exact dite_eq_right h
    rw [hdef]
    infer_instance

/-- Finite-kernel instance for `condMarginal`. -/
instance instIsFiniteKernelCondMarginal {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ : Measure (∀ i, X i)) [IsFiniteMeasure μ] (k : Fin n) :
    IsFiniteKernel (condMarginal μ k) := by
  classical
  by_cases h : Nonempty (X k)
  · rw [condMarginal_eq_condKernel]
    infer_instance
  · have hdef : condMarginal μ k = 0 := by
      change (if h : Nonempty (X k) then _ else 0) = 0
      exact dite_eq_right h
    rw [hdef]
    infer_instance

private lemma condKernel_map_step_compat {α β γ δ Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    [MeasurableSpace Ω] [StandardBorelSpace β] [Nonempty β]
    [StandardBorelSpace γ] [StandardBorelSpace Ω] [Nonempty Ω]
    {ρ : Measure (α × β)} [IsFiniteMeasure ρ] {f : β → γ × Ω} (hf : Measurable f)
    (e : δ ≃ᵐ α × γ) :
    let σ : Measure (δ × Ω) := ρ.map (fun p : α × β ↦ (e.symm (p.1, (f p.2).1), (f p.2).2))
    let κ : Kernel α (γ × Ω) := ρ.condKernel.map f
    (∀ a : α, (fun g ↦ Kernel.condKernel κ (a, g)) =ᵐ[Kernel.fst κ a]
        ((ρ.condKernel a).map f).condKernel) ∧
      ∀ᵐ (p : α × γ) ∂(ρ.fst ⊗ₘ Kernel.fst κ),
        Kernel.condKernel κ p = σ.condKernel (e.symm p) := by
  intro σ κ
  have h1 : ∀ a : α, (fun g ↦ Kernel.condKernel κ (a, g)) =ᵐ[Kernel.fst κ a]
      ((ρ.condKernel a).map f).condKernel := fun a ↦ by
    simpa only [κ, Kernel.map_apply _ hf] using Kernel.condKernel_apply_eq_condKernel κ a
  refine ⟨h1, ?_⟩
  let τ : Measure ((α × γ) × Ω) := ρ.map (fun p : α × β ↦ ((p.1, (f p.2).1), (f p.2).2))
  let _ : IsFiniteMeasure τ := Measure.isFiniteMeasure_map _ _
  let _ : IsFiniteMeasure σ := Measure.isFiniteMeasure_map _ _
  have hτ_fst : τ.fst = ρ.fst ⊗ₘ Kernel.fst κ := by
    ext S hS
    rw [Measure.fst_apply hS, Measure.map_apply (by fun_prop) (measurable_fst hS)]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    have hpre : (fun p : α × β ↦ ((p.1, (f p.2).1), (f p.2).2)) ⁻¹' (Prod.fst ⁻¹' S) =
        (fun p : α × β ↦ (p.1, (f p.2).1)) ⁻¹' S := rfl
    rw [hpre, Measure.compProd_apply ((by fun_prop : Measurable fun p : α × β ↦
        (p.1, (f p.2).1)) hS),
      Measure.compProd_apply hS]
    refine lintegral_congr fun a ↦ ?_
    rw [Kernel.fst_apply, Kernel.map_apply _ hf,
      Measure.map_apply measurable_fst (measurable_prodMk_left hS),
      Measure.map_apply hf (measurable_fst (measurable_prodMk_left hS))]
    rfl
  have hτ_dis : τ = τ.fst ⊗ₘ Kernel.condKernel κ := by
    ext S hS
    rw [hτ_fst, Measure.compProd_apply hS]
    change τ S = ∫⁻ p : α × γ, Kernel.condKernel κ p (Prod.mk p ⁻¹' S) ∂(ρ.fst ⊗ₘ Kernel.fst κ)
    rw [Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hS)]
    have hrhs : ∀ a : α, ∫⁻ g : γ, Kernel.condKernel κ (a, g) (Prod.mk (a, g) ⁻¹' S)
        ∂(Kernel.fst κ a) = κ a {q : γ × Ω | ((a, q.1), q.2) ∈ S} := by
      intro a
      have hmS : MeasurableSet {q : γ × Ω | ((a, q.1), q.2) ∈ S} :=
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hS
      calc ∫⁻ g : γ, Kernel.condKernel κ (a, g) (Prod.mk (a, g) ⁻¹' S) ∂(Kernel.fst κ a)
          = ∫⁻ g : γ, Kernel.condKernel κ (a, g) (Prod.mk g ⁻¹' {q : γ × Ω | ((a, q.1), q.2) ∈ S})
              ∂(Kernel.fst κ a) := rfl
        _ = (Kernel.fst κ ⊗ₖ Kernel.condKernel κ) a {q : γ × Ω | ((a, q.1), q.2) ∈ S} :=
              (Kernel.compProd_apply hmS _ _ a).symm
        _ = κ a {q : γ × Ω | ((a, q.1), q.2) ∈ S} := by rw [κ.disintegrate _]
    simp_rw [hrhs]
    dsimp only [τ]
    rw [Measure.map_apply (by fun_prop) hS]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [Measure.compProd_apply ((by fun_prop : Measurable fun p : α × β ↦
        ((p.1, (f p.2).1), (f p.2).2)) hS)]
    refine lintegral_congr fun a ↦ ?_
    rw [Kernel.map_apply _ hf, Measure.map_apply hf]
    · rfl
    · exact ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hS
  have hae_τ : Kernel.condKernel κ =ᵐ[τ.fst] τ.condKernel :=
    eq_condKernel_of_measure_eq_compProd (Kernel.condKernel κ) hτ_dis
  have hσ_eq : σ = τ.map (Prod.map e.symm id) := by
    dsimp only [σ, τ]
    rw [Measure.map_map (e.symm.measurable.prodMap measurable_id) (by fun_prop)]
    rfl
  have hσ_fst : σ.fst = τ.fst.map e.symm := by
    rw [hσ_eq, Measure.fst, Measure.fst, Measure.map_map measurable_fst
      (e.symm.measurable.prodMap measurable_id), Measure.map_map e.symm.measurable measurable_fst]
    rfl
  have hσ_dis : σ = σ.fst ⊗ₘ (τ.condKernel.comap e e.measurable) := by
    rw [hσ_fst, hσ_eq]
    conv_lhs => rw [← τ.disintegrate τ.condKernel]
    ext S hS
    rw [Measure.map_apply (e.symm.measurable.prodMap measurable_id) hS,
      Measure.compProd_apply ((e.symm.measurable.prodMap measurable_id) hS),
      Measure.compProd_apply hS,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hS) e.symm.measurable]
    refine lintegral_congr fun p ↦ ?_
    rw [Kernel.comap_apply, e.apply_symm_apply]
    rfl
  have hae_σ := eq_condKernel_of_measure_eq_compProd (τ.condKernel.comap e e.measurable) hσ_dis
  rw [hσ_fst] at hae_σ
  have hae_σ' := ae_of_ae_map e.symm.measurable.aemeasurable hae_σ
  rw [← hτ_fst]
  filter_upwards [hae_τ, hae_σ'] with p hp1 hp2
  rw [hp1]
  simpa [Kernel.comap_apply, e.apply_symm_apply] using hp2

/-- Compatibility of `condMarginal` under `headTailEquiv` splitting. -/
lemma condMarginal_tailCondKernel_ae_eq {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] (j : Fin n) :
    ∀ᵐ x₀ ∂(headMeasure μ),
      ∀ᵐ q ∂(prefixLaw (tailCondKernel μ x₀) j (le_of_lt j.isLt)),
        condMarginal (tailCondKernel μ x₀) j q =
          condMarginal μ j.succ
            ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (x₀, q)) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  let Y := fun u : Fin n ↦ X u.succ
  let ρ := μ.map (headTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let f : (∀ u, Y u) → PrefixSpace Y j.1 (le_of_lt j.isLt) × Y j := prefixStepProj Y j
  let e := prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)
  obtain ⟨h1, h2⟩ := condKernel_map_step_compat (ρ := ρ) (measurable_prefixStepProj Y j) e
  have hcomp_fn :
      ((fun p : X 0 × (∀ u, Y u) ↦ (e.symm (p.1, (f p.2).1), (f p.2).2)) ∘
        ⇑(headTailEquiv X)) = prefixStepProj X j.succ := by
    funext x
    refine Prod.ext (funext fun i ↦ ?_) rfl
    dsimp only [Function.comp_apply, e, f, prefixStepProj]
    rw [prefixHeadTailEquiv_symm_apply, headTailEquiv_apply]
    refine Fin.cases ?_ (fun u ↦ ?_) i
    · exact Fin.cons_zero _ _
    · exact Fin.cons_succ _ _ _
  have hσ_eq : ρ.map (fun p : X 0 × (∀ u, Y u) ↦ (e.symm (p.1, (f p.2).1), (f p.2).2)) =
      μ.map (prefixStepProj X j.succ) := by
    rw [Measure.map_map (by fun_prop) (headTailEquiv X).measurable, hcomp_fn]
  have hρ_fst : ρ.fst = headMeasure μ := rfl
  have h2_ae := Measure.ae_ae_of_ae_compProd h2
  rw [hρ_fst] at h2_ae
  filter_upwards [h2_ae] with x₀ hx₀
  have hκ_fst : (Kernel.fst (ρ.condKernel.map f) x₀) =
      prefixLaw (tailCondKernel μ x₀) j (le_of_lt j.isLt) := by
    rw [Kernel.fst_apply, Kernel.map_apply _ (measurable_prefixStepProj Y j),
      tailCondKernel_eq_condKernel, prefixLaw,
      Measure.map_map measurable_fst (measurable_prefixStepProj Y j)]
    rfl
  have h1' := h1 x₀
  rw [hκ_fst] at h1' hx₀
  filter_upwards [h1', hx₀] with q hq1 hq2
  have htail_eq : tailCondKernel μ x₀ = ρ.condKernel x₀ :=
    DFunLike.congr_fun (tailCondKernel_eq_condKernel μ) x₀
  rw [condMarginal_eq_condKernel, condMarginal_eq_condKernel]
  refine (DFunLike.congr_fun (condKernel_congr (congrArg (Measure.map f) htail_eq)) q).trans ?_
  exact hq1.symm.trans (hq2.trans (DFunLike.congr_fun (condKernel_congr hσ_eq) (e.symm (x₀, q))))

/-- Compatibility of `condCouplingKernel` under `pairHeadTailEquiv` splitting. -/
lemma condCouplingKernel_tail_ae_eq {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] (j : Fin n) :
    ∀ᵐ w₀ ∂(pairHeadCoupling π),
      ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j (le_of_lt j.isLt)),
        condCouplingKernel (pairTailCondKernel π w₀) j q =
          condCouplingKernel π j.succ
            ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q)) := by
  let Y := fun u : Fin n ↦ X u.succ
  let ρ := π.map (pairHeadTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let f : (∀ u, Y u) × (∀ u, Y u) →
      (PrefixSpace Y j.1 (le_of_lt j.isLt) × PrefixSpace Y j.1 (le_of_lt j.isLt)) ×
        (Y j × Y j) :=
    pairPrefixStepProj Y j
  let e := pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)
  obtain ⟨h1, h2⟩ := condKernel_map_step_compat (ρ := ρ) (measurable_pairPrefixStepProj Y j) e
  have hcomp_fn :
      ((fun p : (X 0 × X 0) × ((∀ u, Y u) × (∀ u, Y u)) ↦
        (e.symm (p.1, (f p.2).1), (f p.2).2)) ∘ ⇑(pairHeadTailEquiv X)) =
        pairPrefixStepProj X j.succ := by
    funext p
    exact Prod.ext
      (Prod.ext (funext (Fin.cases rfl fun _ ↦ rfl)) (funext (Fin.cases rfl fun _ ↦ rfl))) rfl
  have hσ_eq : ρ.map (fun p : (X 0 × X 0) × ((∀ u, Y u) × (∀ u, Y u)) ↦
      (e.symm (p.1, (f p.2).1), (f p.2).2)) = π.map (pairPrefixStepProj X j.succ) := by
    rw [Measure.map_map (by fun_prop) (pairHeadTailEquiv X).measurable, hcomp_fn]
  have hρ_fst : ρ.fst = pairHeadCoupling π := rfl
  have h2_ae := Measure.ae_ae_of_ae_compProd h2
  rw [hρ_fst] at h2_ae
  filter_upwards [h2_ae] with w₀ hw₀
  have hκ_fst : (Kernel.fst (ρ.condKernel.map f) w₀) =
      pairPrefixLaw (pairTailCondKernel π w₀) j (le_of_lt j.isLt) := by
    rw [Kernel.fst_apply, Kernel.map_apply _ (measurable_pairPrefixStepProj Y j),
      pairTailCondKernel_eq_condKernel, pairPrefixLaw,
      Measure.map_map measurable_fst (measurable_pairPrefixStepProj Y j)]
    rfl
  have h1' := h1 w₀
  rw [hκ_fst] at h1' hw₀
  filter_upwards [h1', hw₀] with q hq1 hq2
  have htail_eq : pairTailCondKernel π w₀ = ρ.condKernel w₀ :=
    DFunLike.congr_fun (pairTailCondKernel_eq_condKernel π) w₀
  rw [condCouplingKernel_eq_condKernel, condCouplingKernel_eq_condKernel]
  refine (DFunLike.congr_fun (condKernel_congr (congrArg (Measure.map f) htail_eq)) q).trans ?_
  exact hq1.symm.trans (hq2.trans (DFunLike.congr_fun (condKernel_congr hσ_eq) (e.symm (w₀, q))))

/-- Almost-everywhere transfer along `pairPrefixLaw` across coordinate-`0` splitting. -/
lemma pairPrefixLaw_succ_ae_iff {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] (j : Fin n)
    {P : PrefixSpace X j.succ.1 (le_of_lt j.succ.isLt) ×
      PrefixSpace X j.succ.1 (le_of_lt j.succ.isLt) → Prop}
    (hp : MeasurableSet {w | P w}) :
    (∀ᵐ w ∂(pairPrefixLaw π j.succ.1 (le_of_lt j.succ.isLt)), P w) ↔
      ∀ᵐ w₀ ∂(pairHeadCoupling π),
        ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j (le_of_lt j.isLt)),
          P ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q)) := by
  let _ := isMarkovKernel_pairTailCondKernel_of_nonempty π
  let Y := fun u : Fin n ↦ X u.succ
  let e := pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)
  let ρ := π.map (pairHeadTailEquiv X)
  let _ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  have hm_rhs : Measurable fun p : (X 0 × X 0) × ((∀ u, Y u) × (∀ u, Y u)) ↦
      (p.1, pairPrefixProj Y j (le_of_lt j.isLt) p.2) :=
    measurable_fst.prodMk ((measurable_pairPrefixProj Y j (le_of_lt j.isLt)).comp measurable_snd)
  have hmap_law :
      (pairPrefixLaw π j.succ.1 (le_of_lt j.succ.isLt)).map e =
        pairHeadCoupling π ⊗ₘ
          ((ρ.condKernel).map (pairPrefixProj Y j (le_of_lt j.isLt))) := by
    rw [pairPrefixLaw, Measure.map_map e.measurable
      (measurable_pairPrefixProj X j.succ.1 (le_of_lt j.succ.isLt))]
    have hcomp : (⇑e ∘ pairPrefixProj X j.succ.1 (le_of_lt j.succ.isLt)) =
        (fun p : (X 0 × X 0) × ((∀ u, Y u) × (∀ u, Y u)) ↦
          (p.1, pairPrefixProj Y j (le_of_lt j.isLt) p.2)) ∘
          ⇑(pairHeadTailEquiv X) := by
      refine funext fun p ↦
        Prod.ext (Prod.ext ?_ ?_) (Prod.ext (funext fun u ↦ ?_) (funext fun u ↦ ?_)) <;>
        dsimp only [Function.comp_apply, e, Y, pairPrefixHeadTailEquiv_apply, pairPrefixProj,
          prefixProj, pairHeadTailEquiv_apply]
      · exact eq_of_heq (congr_arg_heq p.1 (Fin.ext (Fin.val_zero _)))
      · exact eq_of_heq (congr_arg_heq p.2 (Fin.ext (Fin.val_zero _)))
      · exact eq_of_heq (congr_arg_heq p.1 (Fin.ext (by simp)))
      · exact eq_of_heq (congr_arg_heq p.2 (Fin.ext (by simp)))
    rw [hcomp, ← Measure.map_map hm_rhs (pairHeadTailEquiv X).measurable]
    change ρ.map (fun p ↦ (p.1, pairPrefixProj Y j (le_of_lt j.isLt) p.2)) = _
    ext S hS
    rw [Measure.map_apply hm_rhs hS]
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel]
    rw [Measure.compProd_apply (hm_rhs hS), Measure.compProd_apply hS]
    refine lintegral_congr fun w₀ ↦ ?_
    rw [Kernel.map_apply _ (measurable_pairPrefixProj Y j (le_of_lt j.isLt)),
      Measure.map_apply (measurable_pairPrefixProj Y j (le_of_lt j.isLt))
        (measurable_prodMk_left hS)]
    rfl
  have hp' : MeasurableSet {q | P (e.symm q)} := e.symm.measurable hp
  constructor
  · intro hP
    have hPe : ∀ᵐ q ∂((pairPrefixLaw π j.succ.1 (le_of_lt j.succ.isLt)).map e), P (e.symm q) :=
      (ae_map_iff e.measurable.aemeasurable hp').2 (by simpa [e.left_inv] using hP)
    rw [hmap_law] at hPe
    have h_ae := Measure.ae_ae_of_ae_compProd hPe
    filter_upwards [h_ae] with w₀ hw₀
    simpa only [Kernel.map_apply _ (measurable_pairPrefixProj Y j (le_of_lt j.isLt)),
      pairTailCondKernel_eq_condKernel, pairPrefixLaw] using hw₀
  · intro hP
    have hPe : ∀ᵐ q ∂((pairPrefixLaw π j.succ.1 (le_of_lt j.succ.isLt)).map e), P (e.symm q) := by
      rw [hmap_law, Measure.ae_compProd_iff hp']
      filter_upwards [hP] with w₀ hw₀
      simpa only [Kernel.map_apply _ (measurable_pairPrefixProj Y j (le_of_lt j.isLt)),
        pairTailCondKernel_eq_condKernel, pairPrefixLaw] using hw₀
    have hPe' : ∀ᵐ w ∂(pairPrefixLaw π j.succ.1 (le_of_lt j.succ.isLt)), P (e.symm (e w)) :=
      (ae_map_iff e.measurable.aemeasurable hp').1 hPe
    exact hPe'.mono fun w hw ↦ (e.left_inv w) ▸ hw

end PrefixDisintegration

end Papers.arxiv_2506_22106
