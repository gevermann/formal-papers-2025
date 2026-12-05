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

public import Papers.arxiv_2506_22106.ATVDecomposition

import PaperLib.MeasureTheory.Measure.Lattice
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Iterated Bicausal Characterization and Discrete-Metric Optimal Transport

This module establishes kernel coupling/maximality measurability, the discrete-metric
optimal-transport characterization of adapted total variation (`aTV`), and the full multi-step
iterated disintegration characterization of bicausal couplings
(`isBicausalCoupling_iff_iterated` and `isBicausalCoupling_iff_forall_prefix`).

## Main declarations

* `Papers.arxiv_2506_22106.measurableSet_isCoupling_kernels`,
  `Papers.arxiv_2506_22106.measurableSet_isMaximalCoupling_kernels`: measurability of the locus
  where a coupling kernel couples (respectively, maximally couples) two marginal kernels into a
  countably generated space.
* `Papers.arxiv_2506_22106.aTV_eq_two_mul_iInf_lintegral_discMetric`,
  `Papers.arxiv_2506_22106.toReal_aTV_eq_two_mul_iInf_integral_discMetric`: discrete-metric
  optimal-transport expressions for `aTV` over bicausal couplings.
* `Papers.arxiv_2506_22106.condMarginal_zero_eq_headMeasure`,
  `Papers.arxiv_2506_22106.condCouplingKernel_zero_eq_pairHeadCoupling`,
  `Papers.arxiv_2506_22106.ae_tailCond_compat_of_pairHeadCoupling`: prefix step-`0` and tail
  compatibility lemmas connecting `condMarginal` and `condCouplingKernel` to `headMeasure` and
  `pairHeadCoupling`.
* `Papers.arxiv_2506_22106.isBicausalCoupling_iff_iterated`,
  `Papers.arxiv_2506_22106.isBicausalCoupling_iff_forall_prefix`: full multi-step iterated
  disintegration characterization of bicausal couplings.

## Source correspondence

From `Main.tex` (arXiv:2506.22106):
* Section 1 (`ATV`): `aTV_eq_two_mul_iInf_lintegral_discMetric`,
  `toReal_aTV_eq_two_mul_iInf_integral_discMetric`.
* Section 2: `isBicausalCoupling_iff_iterated`,
  `isBicausalCoupling_iff_forall_prefix`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2506_22106

/-! ### 1. Kernel Coupling Measurability and Discrete-Metric Form of `aTV` -/

section KernelMeasurabilityAndOT

/-- For a finite kernel `κ : Kernel γ (Z × Z)` and kernels `κ₁ κ₂ : Kernel γ Z` into a countably
generated space `Z`, the locus where `κ w` couples `κ₁ w` and `κ₂ w` is measurable. -/
lemma measurableSet_isCoupling_kernels {γ Z : Type*} [MeasurableSpace γ] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] (κ : Kernel γ (Z × Z))
    (κ₁ κ₂ : Kernel γ Z) [IsFiniteKernel κ] :
    MeasurableSet {w : γ | TauCeti.IsCoupling (κ w) (κ₁ w) (κ₂ w)} := by
  obtain ⟨C, hC_cnt, hC_pi, _, hC_gen⟩ :=
    MeasurableSpace.exists_countable_isPiSystem_generateFrom (α := Z)
  have hC_meas : ∀ s ∈ C, MeasurableSet s := fun s hs ↦
    hC_gen.symm ▸ MeasurableSpace.measurableSet_generateFrom hs
  have hset_eq : {w : γ | TauCeti.IsCoupling (κ w) (κ₁ w) (κ₂ w)} =
      ((⋂ s ∈ C, {w : γ | κ w (s ×ˢ univ) = κ₁ w s}) ∩
        {w : γ | κ w univ = κ₁ w univ}) ∩
      ((⋂ s ∈ C, {w : γ | κ w (univ ×ˢ s) = κ₂ w s}) ∩
        {w : γ | κ w univ = κ₂ w univ}) := by
    ext w
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun s hs ↦ ?_, ?_⟩, ⟨fun s hs ↦ ?_, ?_⟩⟩,
      fun ⟨⟨h1C, h1u⟩, ⟨h2C, h2u⟩⟩ ↦ ⟨?_, ?_⟩⟩
    · rw [← h1, Measure.fst_apply (hC_meas s hs), prod_univ]
    · rw [← h1, Measure.fst_univ]
    · rw [← h2, Measure.snd_apply (hC_meas s hs), univ_prod]
    · rw [← h2, Measure.snd_univ]
    · refine ext_of_generate_finite C hC_gen hC_pi (fun s hs ↦ ?_) ?_
      · rw [Measure.fst_apply (hC_meas s hs), ← prod_univ]; exact h1C s hs
      · rw [Measure.fst_univ]; exact h1u
    · refine ext_of_generate_finite C hC_gen hC_pi (fun s hs ↦ ?_) ?_
      · rw [Measure.snd_apply (hC_meas s hs), ← univ_prod]; exact h2C s hs
      · rw [Measure.snd_univ]; exact h2u
  rw [hset_eq]
  refine (MeasurableSet.inter (MeasurableSet.biInter hC_cnt fun s hs ↦
      measurableSet_eq_fun (κ.measurable_coe ((hC_meas s hs).prod .univ))
        (κ₁.measurable_coe (hC_meas s hs)))
      (measurableSet_eq_fun (κ.measurable_coe .univ) (κ₁.measurable_coe .univ))).inter ?_
  exact (MeasurableSet.biInter hC_cnt fun s hs ↦
      measurableSet_eq_fun (κ.measurable_coe (MeasurableSet.univ.prod (hC_meas s hs)))
        (κ₂.measurable_coe (hC_meas s hs))).inter
    (measurableSet_eq_fun (κ.measurable_coe .univ) (κ₂.measurable_coe .univ))

/-- For finite kernels `κ : Kernel γ (Z × Z)` and `κ₁ κ₂ : Kernel γ Z` into a countably
generated space `Z` with measurable diagonal, the locus where `κ w` is a maximal coupling of
`κ₁ w` and `κ₂ w` is measurable. -/
lemma measurableSet_isMaximalCoupling_kernels {γ Z : Type*} [MeasurableSpace γ] [MeasurableSpace Z]
    [MeasurableSpace.CountablyGenerated Z] [MeasurableEq Z] (κ : Kernel γ (Z × Z))
    (κ₁ κ₂ : Kernel γ Z) [IsFiniteKernel κ] [IsFiniteKernel κ₁] [IsFiniteKernel κ₂] :
    MeasurableSet {w : γ | ProbabilityTheory.IsMaximalCoupling (κ w) (κ₁ w) (κ₂ w)} := by
  have hset : {w : γ | ProbabilityTheory.IsMaximalCoupling (κ w) (κ₁ w) (κ₂ w)} =
      {w : γ | TauCeti.IsCoupling (κ w) (κ₁ w) (κ₂ w)} ∩
        {w : γ | κ w (diagonal Z) = diagMeetKernel κ₁ κ₂ w univ} := by
    ext w
    simp [isMaximalCoupling_iff, diagMeetKernel_apply]
  rw [hset]
  exact (measurableSet_isCoupling_kernels κ κ₁ κ₂).inter
    (measurableSet_eq_fun (κ.measurable_coe measurableSet_diagonal)
      ((diagMeetKernel κ₁ κ₂).measurable_coe .univ))

private lemma lintegral_discMetric_eq_compl_diagonal {Z : Type*} [MeasurableSpace Z]
    [MeasurableEq Z] (π : Measure (Z × Z)) :
    ∫⁻ p, discMetric p.1 p.2 ∂π = π (diagonal Z)ᶜ := by
  have hfun : (fun p : Z × Z ↦ discMetric p.1 p.2) =
      (diagonal Z)ᶜ.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext p
    exact discMetric_def p.1 p.2
  rw [hfun, lintegral_indicator measurableSet_diagonal.compl, setLIntegral_const, one_mul]

/-- Extended discrete-metric optimal-transport characterization of `aTV`:
`aTV μ ν = 2 * ⨅ π, ⨅ (_ : IsBicausalCoupling π μ ν), ∫⁻ p, discMetric p.1 p.2 ∂π`. -/
theorem aTV_eq_two_mul_iInf_lintegral_discMetric {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    (μ ν : Measure (∀ i, X i)) :
    aTV μ ν = 2 * ⨅ (π : Measure ((∀ i, X i) × (∀ i, X i)))
      (_ : IsBicausalCoupling π μ ν), ∫⁻ p, discMetric p.1 p.2 ∂π := by
  let _ : MeasurableEq (∀ i, X i) := ⟨measurableSet_diagonal_pi⟩
  simp_rw [lintegral_discMetric_eq_compl_diagonal, aTV_def]

/-- Real-valued discrete-metric optimal-transport characterization of `aTV`: for probability
measures `μ` and `ν`, `(aTV μ ν).toReal` equals twice the infimum over bicausal couplings of
`∫ p, (discMetric p.1 p.2).toReal ∂π.1`. -/
theorem toReal_aTV_eq_two_mul_iInf_integral_discMetric {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableEq (X i)]
    (μ ν : Measure (∀ i, X i)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (aTV μ ν).toReal =
      2 * ⨅ π : {π : Measure ((∀ i, X i) × (∀ i, X i)) // IsBicausalCoupling π μ ν},
        ∫ p, (discMetric p.1 p.2).toReal ∂π.1 := by
  let _ : MeasurableEq (∀ i, X i) := ⟨measurableSet_diagonal_pi⟩
  let S : Set ℝ :=
    Set.range fun π : {π : Measure ((∀ i, X i) × (∀ i, X i)) // IsBicausalCoupling π μ ν} ↦
      π.1.real (diagonal (∀ i, X i))ᶜ
  have hS_ne : S.Nonempty := ⟨_, ⟨⟨μ.prod ν, IsBicausalCoupling.prod μ ν⟩, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg⟩
  have hreal_int (π : Measure ((∀ i, X i) × (∀ i, X i))) :
      ∫ p, (discMetric p.1 p.2).toReal ∂π = π.real (diagonal (∀ i, X i))ᶜ := by
    have hfun : (fun p : (∀ i, X i) × (∀ i, X i) ↦ (discMetric p.1 p.2).toReal) =
        (diagonal (∀ i, X i))ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      by_cases hp : p ∈ (diagonal (∀ i, X i))ᶜ
      · have hne : p.1 ≠ p.2 := by simpa [mem_diagonal_iff] using hp
        rw [discMetric_of_ne hne, indicator_of_mem hp]
        simp
      · have heq : p.1 = p.2 := by simpa [mem_diagonal_iff] using hp
        rw [heq, discMetric_self, indicator_of_notMem hp]
        simp
    rw [hfun, integral_indicator measurableSet_diagonal_pi.compl, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real_def]
  simp_rw [hreal_int]
  have hiInf_le_one :
      (⨅ (π : Measure ((∀ i, X i) × (∀ i, X i))) (_ : IsBicausalCoupling π μ ν),
        π (diagonal (∀ i, X i))ᶜ) ≤ 1 :=
    (iInf₂_le (μ.prod ν) (IsBicausalCoupling.prod μ ν)).trans prob_le_one
  have hiInf_eq :
      (⨅ (π : Measure ((∀ i, X i) × (∀ i, X i))) (_ : IsBicausalCoupling π μ ν),
        π (diagonal (∀ i, X i))ᶜ) = ENNReal.ofReal (sInf S) := by
    refine le_antisymm ?_ (le_iInf₂ fun π hπ ↦ ?_)
    · rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top ENNReal.one_ne_top hiInf_le_one)
        (Real.sInf_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg))]
      refine le_csInf hS_ne ?_
      rintro _ ⟨⟨π, hπ⟩, rfl⟩
      have _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      exact ENNReal.toReal_mono (measure_ne_top π _) (iInf₂_le π hπ)
    · have _ : IsFiniteMeasure π := hπ.isFiniteMeasure
      rw [← ofReal_measureReal (measure_ne_top π _)]
      exact ENNReal.ofReal_le_ofReal (csInf_le hS_bdd ⟨⟨π, hπ⟩, rfl⟩)
  rw [aTV_def, hiInf_eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Real.sInf_nonneg (by rintro _ ⟨_, rfl⟩; exact measureReal_nonneg))]
  rfl

end KernelMeasurabilityAndOT

/-! ### 2. Prefix Helpers and Multi-Step Iterated Bicausal Characterization -/

section IteratedCharacterization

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

private lemma isCoupling_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (a : α) (b : β) :
    TauCeti.IsCoupling (Measure.dirac (a, b)) (Measure.dirac a) (Measure.dirac b) :=
  ⟨by rw [Measure.fst, Measure.map_dirac' measurable_fst],
   by rw [Measure.snd, Measure.map_dirac' measurable_snd]⟩

private lemma snd_eq_of_fst_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] (a : α) {ρ : Measure (α × β)} [IsFiniteMeasure ρ]
    (hfst : ρ.fst = Measure.dirac a) : ρ.condKernel a = ρ.snd := by
  have hdis : ρ = (Measure.dirac a).prod (ρ.condKernel a) := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel, hfst, compProd_dirac_left]
  calc ρ.condKernel a = ((Measure.dirac a).prod (ρ.condKernel a)).snd := Measure.snd_prod.symm
    _ = ρ.snd := by rw [← hdis]

/-- Simultaneous coordinate-snoc measurable equivalence on pairs of `(m + 1)`-prefixes. -/
private def pairPrefixSnocEquiv {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)]
    (m : ℕ) (hm : m + 1 ≤ n) :
    (PrefixSpace X (m + 1) hm × PrefixSpace X (m + 1) hm) ≃ᵐ
      (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
        (X ⟨m, hm⟩ × X ⟨m, hm⟩) where
  toFun p :=
    ((fun j ↦ p.1 j.castSucc, fun j ↦ p.2 j.castSucc), (p.1 (Fin.last m), p.2 (Fin.last m)))
  invFun q :=
    (Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) q.1.1 q.2.1,
     Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩) q.1.2 q.2.2)
  left_inv p := by
    refine Prod.ext
      (funext (Fin.lastCases (by dsimp only; exact Fin.snoc_last _ _)
        (fun j ↦ by dsimp only; exact Fin.snoc_castSucc _ _ _)))
      (funext (Fin.lastCases (by dsimp only; exact Fin.snoc_last _ _)
        (fun j ↦ by dsimp only; exact Fin.snoc_castSucc _ _ _)))
  right_inv q := by
    refine Prod.ext (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)) (Prod.ext ?_ ?_)
    · dsimp only; exact Fin.snoc_castSucc _ _ _
    · dsimp only; exact Fin.snoc_castSucc _ _ _
    · dsimp only; exact Fin.snoc_last _ _
    · dsimp only; exact Fin.snoc_last _ _
  measurable_toFun :=
    ((measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_fst).prodMk
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j.castSucc).comp measurable_snd)).prodMk
      (((measurable_pi_apply (Fin.last m)).comp measurable_fst).prodMk
        ((measurable_pi_apply (Fin.last m)).comp measurable_snd))
  measurable_invFun := by
    refine Measurable.prodMk ?_ ?_ <;> refine measurable_pi_iff.mpr (Fin.lastCases ?_ ?_)
    · have hfun : (fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
          Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.1 q.2.1 (Fin.last m)) = fun q ↦ q.2.1 :=
        funext fun q ↦ Fin.snoc_last _ _
      change Measurable fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
        Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          q.1.1 q.2.1 (Fin.last m)
      rw [hfun]
      exact measurable_fst.comp measurable_snd
    · intro j
      have hfun : (fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
          Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.1 q.2.1 j.castSucc) = fun q ↦ q.1.1 j :=
        funext fun q ↦ Fin.snoc_castSucc _ _ _
      change Measurable fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
        Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          q.1.1 q.2.1 j.castSucc
      rw [hfun]
      exact (measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)
    · have hfun : (fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
          Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.2 q.2.2 (Fin.last m)) = fun q ↦ q.2.2 :=
        funext fun q ↦ Fin.snoc_last _ _
      change Measurable fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
        Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          q.1.2 q.2.2 (Fin.last m)
      rw [hfun]
      exact measurable_snd.comp measurable_snd
    · intro j
      have hfun : (fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
          Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
            q.1.2 q.2.2 j.castSucc) = fun q ↦ q.1.2 j :=
        funext fun q ↦ Fin.snoc_castSucc _ _ _
      change Measurable fun q :
          (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
            (X ⟨m, hm⟩ × X ⟨m, hm⟩) ↦
        Fin.snoc (α := fun j : Fin (m + 1) ↦ X ⟨j.1, lt_of_lt_of_le j.isLt hm⟩)
          q.1.2 q.2.2 j.castSucc
      rw [hfun]
      exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)

private def prefixFullEquiv {n : ℕ} (X : Fin n → Type*) [∀ i, MeasurableSpace (X i)] :
    PrefixSpace X n le_rfl ≃ᵐ (∀ i, X i) where
  toFun x i := x i
  invFun x j := x j
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i
  measurable_invFun := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j

private lemma prefixLaw_full_map {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : Measure (∀ i, X i)) :
    (prefixLaw μ n le_rfl).map (prefixFullEquiv X) = μ := by
  rw [prefixLaw_def, Measure.map_map (prefixFullEquiv X).measurable
    (measurable_prefixProj X n le_rfl)]
  exact Measure.map_id

private lemma pairPrefixLaw_full_map {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) :
    (pairPrefixLaw π n le_rfl).map
        (MeasurableEquiv.prodCongr (prefixFullEquiv X) (prefixFullEquiv X)) = π := by
  rw [pairPrefixLaw_def, Measure.map_map
    (MeasurableEquiv.prodCongr (prefixFullEquiv X) (prefixFullEquiv X)).measurable
    (measurable_pairPrefixProj X n le_rfl)]
  exact Measure.map_id

/-- At step `0`, the conditional marginal `condMarginal μ 0 w` equals `headMeasure μ` identically.
-/
lemma condMarginal_zero_eq_headMeasure {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (μ : Measure (∀ i, X i)) [IsProbabilityMeasure μ] (w : PrefixSpace X 0 (Nat.zero_le (n + 1))) :
    condMarginal μ 0 w = headMeasure μ := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  have hfin : IsFiniteMeasure (μ.map (prefixStepProj X 0)) := Measure.isFiniteMeasure_map _ _
  have _ : IsProbabilityMeasure (μ.map (prefixStepProj X 0)) :=
    ⟨by rw [Measure.map_apply (measurable_prefixStepProj X 0) .univ, preimage_univ, measure_univ]⟩
  have hfst_prob : IsProbabilityMeasure (μ.map (prefixStepProj X 0)).fst :=
    ⟨by rw [Measure.fst_univ]; exact measure_univ⟩
  have hsub : Subsingleton (PrefixSpace X 0 (Nat.zero_le (n + 1))) :=
    ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
  have hfst : (μ.map (prefixStepProj X 0)).fst = Measure.dirac w :=
    @eq_dirac_of_subsingleton _ _ hsub w (μ.map (prefixStepProj X 0)).fst hfst_prob
  have hsnd : (μ.map (prefixStepProj X 0)).snd = headMeasure μ := by
    rw [headMeasure_eq_map, Measure.snd,
      Measure.map_map measurable_snd (measurable_prefixStepProj X 0)]
    rfl
  rw [condMarginal_eq_condKernel, ← hsnd]
  exact @snd_eq_of_fst_dirac _ _ _ _ _ _ w _ hfin hfst

/-- At step `0`, the conditional coupling kernel `condCouplingKernel π 0 w` equals
`pairHeadCoupling π` identically. -/
lemma condCouplingKernel_zero_eq_pairHeadCoupling {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsProbabilityMeasure π]
    (w : PrefixSpace X 0 (Nat.zero_le (n + 1)) × PrefixSpace X 0 (Nat.zero_le (n + 1))) :
    condCouplingKernel π 0 w = pairHeadCoupling π := by
  have hfin : IsFiniteMeasure (π.map (pairPrefixStepProj X 0)) := Measure.isFiniteMeasure_map _ _
  have _ : IsProbabilityMeasure (π.map (pairPrefixStepProj X 0)) :=
    ⟨by
      rw [Measure.map_apply (measurable_pairPrefixStepProj X 0) .univ, preimage_univ, measure_univ]⟩
  have hfst_prob : IsProbabilityMeasure (π.map (pairPrefixStepProj X 0)).fst :=
    ⟨by rw [Measure.fst_univ]; exact measure_univ⟩
  have hsub : Subsingleton
      (PrefixSpace X 0 (Nat.zero_le (n + 1)) × PrefixSpace X 0 (Nat.zero_le (n + 1))) :=
    ⟨fun x y ↦ Prod.ext (funext fun j ↦ j.elim0) (funext fun j ↦ j.elim0)⟩
  have hfst : (π.map (pairPrefixStepProj X 0)).fst = Measure.dirac w :=
    @eq_dirac_of_subsingleton _ _ hsub w (π.map (pairPrefixStepProj X 0)).fst hfst_prob
  have hsnd : (π.map (pairPrefixStepProj X 0)).snd = pairHeadCoupling π := by
    rw [pairHeadCoupling_def, Measure.fst, Measure.snd,
      Measure.map_map measurable_snd (measurable_pairPrefixStepProj X 0),
      Measure.map_map measurable_fst (pairHeadTailEquiv X).measurable]
    rfl
  rw [condCouplingKernel_eq_condKernel, ← hsnd]
  exact @snd_eq_of_fst_dirac _ _ _ _ _ _ w _ hfin hfst

private lemma map_pairPrefixSnocEquiv_eq_compProd {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) [IsFiniteMeasure π] (m : ℕ) (hm : m + 1 ≤ n) :
    (pairPrefixLaw π (m + 1) hm).map (pairPrefixSnocEquiv X m hm) =
      pairPrefixLaw π m (Nat.le_of_succ_le hm) ⊗ₘ condCouplingKernel π ⟨m, hm⟩ := by
  have hcomp :
      ((pairPrefixSnocEquiv X m hm : _ → _) ∘ pairPrefixProj X (m + 1) hm) =
        pairPrefixStepProj X ⟨m, hm⟩ := by
    ext p <;> rfl
  rw [pairPrefixLaw_def, Measure.map_map (pairPrefixSnocEquiv X m hm).measurable
    (measurable_pairPrefixProj X (m + 1) hm), hcomp]
  have hfst : (π.map (pairPrefixStepProj X ⟨m, hm⟩)).fst =
      pairPrefixLaw π m (Nat.le_of_succ_le hm) := by
    rw [pairPrefixLaw_def, Measure.fst,
      Measure.map_map measurable_fst (measurable_pairPrefixStepProj X _)]
    rfl
  rw [← hfst, condCouplingKernel_eq_condKernel]
  exact ((π.map (pairPrefixStepProj X ⟨m, hm⟩)).disintegrate _).symm

private lemma isCoupling_pairPrefixLaw_succ_of_step {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    [IsFiniteMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (m : ℕ) (hm : m + 1 ≤ n)
    (hprev : TauCeti.IsCoupling (pairPrefixLaw π m (Nat.le_of_succ_le hm))
      (prefixLaw μ m (Nat.le_of_succ_le hm)) (prefixLaw ν m (Nat.le_of_succ_le hm)))
    (hstep : ∀ᵐ w ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm)),
      TauCeti.IsCoupling (condCouplingKernel π ⟨m, hm⟩ w)
        (condMarginal μ ⟨m, hm⟩ w.1) (condMarginal ν ⟨m, hm⟩ w.2)) :
    TauCeti.IsCoupling (pairPrefixLaw π (m + 1) hm)
      (prefixLaw μ (m + 1) hm) (prefixLaw ν (m + 1) hm) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  let _ := instIsFiniteKernelCondCouplingKernel π ⟨m, hm⟩
  let _ := instIsFiniteKernelCondMarginal μ ⟨m, hm⟩
  let _ := instIsFiniteKernelCondMarginal ν ⟨m, hm⟩
  have hm_map := map_pairPrefixSnocEquiv_eq_compProd π m hm
  have hm_fst : ((pairPrefixLaw π (m + 1) hm).map (pairPrefixSnocEquiv X m hm)).map
      (fun q ↦ (q.1.1, q.2.1)) =
      prefixLaw μ m (Nat.le_of_succ_le hm) ⊗ₘ condMarginal μ ⟨m, hm⟩ := by
    rw [hm_map]
    ext S hS
    let f1 :
        (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
          (X ⟨m, hm⟩ × X ⟨m, hm⟩) →
        PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩ := fun q ↦ (q.1.1, q.2.1)
    have hm1 : Measurable f1 :=
      (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
    rw [Measure.map_apply hm1 hS, Measure.compProd_apply (hm1 hS), Measure.compProd_apply hS]
    calc ∫⁻ w, condCouplingKernel π ⟨m, hm⟩ w (Prod.mk w ⁻¹' (f1 ⁻¹' S))
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm))
        = ∫⁻ w, condCouplingKernel π ⟨m, hm⟩ w (Prod.fst ⁻¹' {y | (w.1, y) ∈ S})
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm)) := rfl
      _ = ∫⁻ w, (condCouplingKernel π ⟨m, hm⟩ w).fst {y | (w.1, y) ∈ S}
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm)) := by
            refine lintegral_congr fun w ↦ ?_
            exact (Measure.fst_apply (measurable_prodMk_left hS)).symm
      _ = ∫⁻ w, condMarginal μ ⟨m, hm⟩ w.1 {y | (w.1, y) ∈ S}
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm)) := by
            refine lintegral_congr_ae (hstep.mono fun w hw ↦ ?_)
            change (condCouplingKernel π ⟨m, hm⟩ w).fst _ = _
            rw [hw.fst_eq]
      _ = ∫⁻ x, condMarginal μ ⟨m, hm⟩ x {y | (x, y) ∈ S}
          ∂(prefixLaw μ m (Nat.le_of_succ_le hm)) := by
            rw [← hprev.fst_eq, Measure.fst]
            exact (lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_fst).symm
  have hm_snd : ((pairPrefixLaw π (m + 1) hm).map (pairPrefixSnocEquiv X m hm)).map
      (fun q ↦ (q.1.2, q.2.2)) =
      prefixLaw ν m (Nat.le_of_succ_le hm) ⊗ₘ condMarginal ν ⟨m, hm⟩ := by
    rw [hm_map]
    ext S hS
    let f2 :
        (PrefixSpace X m (Nat.le_of_succ_le hm) × PrefixSpace X m (Nat.le_of_succ_le hm)) ×
          (X ⟨m, hm⟩ × X ⟨m, hm⟩) →
        PrefixSpace X m (Nat.le_of_succ_le hm) × X ⟨m, hm⟩ := fun q ↦ (q.1.2, q.2.2)
    have hm2 : Measurable f2 :=
      (measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
    rw [Measure.map_apply hm2 hS, Measure.compProd_apply (hm2 hS), Measure.compProd_apply hS]
    calc ∫⁻ w, condCouplingKernel π ⟨m, hm⟩ w (Prod.mk w ⁻¹' (f2 ⁻¹' S))
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm))
        = ∫⁻ w, condCouplingKernel π ⟨m, hm⟩ w (Prod.snd ⁻¹' {y | (w.2, y) ∈ S})
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm)) := rfl
      _ = ∫⁻ w, (condCouplingKernel π ⟨m, hm⟩ w).snd {y | (w.2, y) ∈ S}
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm)) := by
            refine lintegral_congr fun w ↦ ?_
            exact (Measure.snd_apply (measurable_prodMk_left hS)).symm
      _ = ∫⁻ w, condMarginal ν ⟨m, hm⟩ w.2 {y | (w.2, y) ∈ S}
          ∂(pairPrefixLaw π m (Nat.le_of_succ_le hm)) := by
            refine lintegral_congr_ae (hstep.mono fun w hw ↦ ?_)
            change (condCouplingKernel π ⟨m, hm⟩ w).snd _ = _
            rw [hw.snd_eq]
      _ = ∫⁻ y, condMarginal ν ⟨m, hm⟩ y {z | (y, z) ∈ S}
          ∂(prefixLaw ν m (Nat.le_of_succ_le hm)) := by
            rw [← hprev.snd_eq, Measure.snd]
            exact (lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_snd).symm
  refine ⟨?_, ?_⟩
  · have hcomp1 : ((prefixSnocEquiv X m hm : _ → _) ∘ Prod.fst) =
        (fun q ↦ (q.1.1, q.2.1)) ∘ pairPrefixSnocEquiv X m hm := by
      ext p <;> rfl
    have hmap1 : (pairPrefixLaw π (m + 1) hm).fst.map (prefixSnocEquiv X m hm) =
        (prefixLaw μ (m + 1) hm).map (prefixSnocEquiv X m hm) := by
      rw [Measure.fst, Measure.map_map (prefixSnocEquiv X m hm).measurable measurable_fst, hcomp1,
        ← Measure.map_map (by fun_prop) (pairPrefixSnocEquiv X m hm).measurable, hm_fst,
        prefixLaw_succ_eq_compProd μ m hm,
        Measure.map_map (prefixSnocEquiv X m hm).measurable
          (prefixSnocEquiv X m hm).symm.measurable,
        show (⇑(prefixSnocEquiv X m hm) ∘ ⇑(prefixSnocEquiv X m hm).symm) = id from
          funext (prefixSnocEquiv X m hm).right_inv, Measure.map_id]
    have hinv := congrArg (Measure.map (prefixSnocEquiv X m hm).symm) hmap1
    rwa [Measure.map_map (prefixSnocEquiv X m hm).symm.measurable
        (prefixSnocEquiv X m hm).measurable,
      Measure.map_map (prefixSnocEquiv X m hm).symm.measurable (prefixSnocEquiv X m hm).measurable,
      show (⇑(prefixSnocEquiv X m hm).symm ∘ ⇑(prefixSnocEquiv X m hm)) = id from
        funext (prefixSnocEquiv X m hm).left_inv, Measure.map_id, Measure.map_id] at hinv
  · have hcomp2 : ((prefixSnocEquiv X m hm : _ → _) ∘ Prod.snd) =
        (fun q ↦ (q.1.2, q.2.2)) ∘ pairPrefixSnocEquiv X m hm := by
      ext p <;> rfl
    have hmap2 : (pairPrefixLaw π (m + 1) hm).snd.map (prefixSnocEquiv X m hm) =
        (prefixLaw ν (m + 1) hm).map (prefixSnocEquiv X m hm) := by
      rw [Measure.snd, Measure.map_map (prefixSnocEquiv X m hm).measurable measurable_snd, hcomp2,
        ← Measure.map_map (by fun_prop) (pairPrefixSnocEquiv X m hm).measurable, hm_snd,
        prefixLaw_succ_eq_compProd ν m hm,
        Measure.map_map (prefixSnocEquiv X m hm).measurable
          (prefixSnocEquiv X m hm).symm.measurable,
        show (⇑(prefixSnocEquiv X m hm) ∘ ⇑(prefixSnocEquiv X m hm).symm) = id from
          funext (prefixSnocEquiv X m hm).right_inv, Measure.map_id]
    have hinv := congrArg (Measure.map (prefixSnocEquiv X m hm).symm) hmap2
    rwa [Measure.map_map (prefixSnocEquiv X m hm).symm.measurable
        (prefixSnocEquiv X m hm).measurable,
      Measure.map_map (prefixSnocEquiv X m hm).symm.measurable (prefixSnocEquiv X m hm).measurable,
      show (⇑(prefixSnocEquiv X m hm).symm ∘ ⇑(prefixSnocEquiv X m hm)) = id from
        funext (prefixSnocEquiv X m hm).left_inv, Measure.map_id, Measure.map_id] at hinv

private lemma isCoupling_of_iterated_steps {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    [IsFiniteMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h0 : TauCeti.IsCoupling (pairHeadCoupling π) (headMeasure μ) (headMeasure ν))
    (hsteps : ∀ k : Fin n,
      ∀ᵐ w ∂(pairPrefixLaw π k.succ.1 (le_of_lt k.succ.isLt)),
        TauCeti.IsCoupling (condCouplingKernel π k.succ w)
          (condMarginal μ k.succ w.1) (condMarginal ν k.succ w.2)) :
    TauCeti.IsCoupling π μ ν := by
  have hprob_π : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have hu : (pairHeadCoupling π) univ = 1 :=
      (h0.measure_univ_left).symm.trans (measure_univ (μ := headMeasure μ))
    rwa [pairHeadCoupling_def, Measure.fst_univ,
      Measure.map_apply (pairHeadTailEquiv X).measurable .univ] at hu
  have hprefix : ∀ (m : ℕ) (hm : m ≤ n + 1),
      TauCeti.IsCoupling (pairPrefixLaw π m hm) (prefixLaw μ m hm) (prefixLaw ν m hm) := by
    intro m
    induction m with
    | zero =>
      intro hm
      let _ : Subsingleton (PrefixSpace X 0 hm × PrefixSpace X 0 hm) :=
        ⟨fun x y ↦ Prod.ext (funext fun j ↦ j.elim0) (funext fun j ↦ j.elim0)⟩
      let _ : Subsingleton (PrefixSpace X 0 hm) := ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
      rw [show pairPrefixLaw π 0 hm = Measure.dirac (isEmptyElim, isEmptyElim) from
          eq_dirac_of_subsingleton _ _,
        show prefixLaw μ 0 hm = Measure.dirac isEmptyElim from eq_dirac_of_subsingleton _ _,
        show prefixLaw ν 0 hm = Measure.dirac isEmptyElim from eq_dirac_of_subsingleton _ _]
      exact isCoupling_dirac _ _
    | succ m ih =>
      intro hm
      rcases m with _ | m
      · refine isCoupling_pairPrefixLaw_succ_of_step 0 hm (ih (Nat.zero_le _)) ?_
        have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
        filter_upwards with w
        change TauCeti.IsCoupling (condCouplingKernel π 0 w)
          (condMarginal μ 0 w.1) (condMarginal ν 0 w.2)
        rw [condCouplingKernel_zero_eq_pairHeadCoupling π w,
          condMarginal_zero_eq_headMeasure μ w.1,
          condMarginal_zero_eq_headMeasure ν w.2]
        exact h0
      · have hm' : m + 1 < n + 1 := Nat.lt_of_succ_le hm
        have hk : (⟨m, Nat.succ_lt_succ_iff.mp hm'⟩ : Fin n).succ = ⟨m + 1, hm'⟩ := rfl
        have hs := hsteps ⟨m, Nat.succ_lt_succ_iff.mp hm'⟩
        rw [hk] at hs
        exact isCoupling_pairPrefixLaw_succ_of_step (m + 1) hm (ih (Nat.le_of_succ_le hm)) hs
  have hc := hprefix (n + 1) le_rfl
  let e : (PrefixSpace X (n + 1) le_rfl × PrefixSpace X (n + 1) le_rfl) ≃ᵐ
      ((∀ i, X i) × (∀ i, X i)) :=
    MeasurableEquiv.prodCongr (prefixFullEquiv X) (prefixFullEquiv X)
  have h1 : π.fst = (pairPrefixLaw π (n + 1) le_rfl).fst.map (prefixFullEquiv X) := by
    conv_lhs => rw [← pairPrefixLaw_full_map π]
    rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst e.measurable,
      Measure.map_map (prefixFullEquiv X).measurable measurable_fst]
    rfl
  have h2 : π.snd = (pairPrefixLaw π (n + 1) le_rfl).snd.map (prefixFullEquiv X) := by
    conv_lhs => rw [← pairPrefixLaw_full_map π]
    rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd e.measurable,
      Measure.map_map (prefixFullEquiv X).measurable measurable_snd]
    rfl
  exact ⟨by rw [h1, hc.fst_eq, prefixLaw_full_map], by rw [h2, hc.snd_eq, prefixLaw_full_map]⟩

/-- First marginal of the joint prefix law `pairPrefixLaw π m hm` equals `prefixLaw μ m hm` for
any coupling `π` of `μ` and `ν`. -/
lemma pairPrefixLaw_fst_eq {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    (hπ : TauCeti.IsCoupling π μ ν) (m : ℕ) (hm : m ≤ n) :
    (pairPrefixLaw π m hm).fst = prefixLaw μ m hm := by
  rw [pairPrefixLaw_def, prefixLaw_def, Measure.fst, Measure.map_map measurable_fst
    (measurable_pairPrefixProj X m hm), ← hπ.fst_eq, Measure.fst,
    Measure.map_map (measurable_prefixProj X m hm) measurable_fst]
  rfl

/-- Second marginal of the joint prefix law `pairPrefixLaw π m hm` equals `prefixLaw ν m hm` for
any coupling `π` of `μ` and `ν`. -/
lemma pairPrefixLaw_snd_eq {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    (hπ : TauCeti.IsCoupling π μ ν) (m : ℕ) (hm : m ≤ n) :
    (pairPrefixLaw π m hm).snd = prefixLaw ν m hm := by
  rw [pairPrefixLaw_def, prefixLaw_def, Measure.snd, Measure.map_map measurable_snd
    (measurable_pairPrefixProj X m hm), ← hπ.snd_eq, Measure.snd,
    Measure.map_map (measurable_prefixProj X m hm) measurable_snd]
  rfl

/-- Simultaneous coordinate-`0` compatibility of `condMarginal` and `condCouplingKernel` with
`tailCondKernel` and `pairTailCondKernel` almost surely under `pairHeadCoupling π`. -/
lemma ae_tailCond_compat_of_pairHeadCoupling {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) (μ ν : Measure (∀ i, X i))
    [IsFiniteMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h0 : TauCeti.IsCoupling (pairHeadCoupling π) (headMeasure μ) (headMeasure ν))
    (j : Fin n) :
    ∀ᵐ w₀ ∂(pairHeadCoupling π),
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
            ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q))) := by
  have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
  have hμ := condMarginal_tailCondKernel_ae_eq μ j
  have hν := condMarginal_tailCondKernel_ae_eq ν j
  rw [← h0.fst_eq, Measure.fst] at hμ
  rw [← h0.snd_eq, Measure.snd] at hν
  have hμ' := ae_of_ae_map measurable_fst.aemeasurable hμ
  have hν' := ae_of_ae_map measurable_snd.aemeasurable hν
  filter_upwards [hμ', hν', condCouplingKernel_tail_ae_eq π j] with w₀ hwμ hwν hwπ
  exact ⟨hwμ, hwν, hwπ⟩

private lemma measurableSet_condCoupling_isCoupling {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    (π : Measure ((∀ i, X i) × (∀ i, X i))) (μ ν : Measure (∀ i, X i))
    [IsFiniteMeasure π] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : Fin (n + 1)) :
    MeasurableSet {w : PrefixSpace X k.1 (le_of_lt k.isLt) × PrefixSpace X k.1 (le_of_lt k.isLt) |
      TauCeti.IsCoupling (condCouplingKernel π k w)
        (condMarginal μ k w.1) (condMarginal ν k w.2)} :=
  measurableSet_isCoupling_kernels (condCouplingKernel π k)
    ((condMarginal μ k).comap Prod.fst measurable_fst)
    ((condMarginal ν k).comap Prod.snd measurable_snd)

/-- **Iterated disintegration characterization of bicausal couplings** (`Fin (n + 1)`):
a finite measure `π` is a bicausal coupling of `μ` and `ν` if and only if its coordinate-`0`
marginal couples `μ₀` and `ν₀` and for every `k : Fin n`, its conditional coupling kernel at
step `k + 1` couples the conditional marginals of `μ` and `ν` almost surely under the joint
prefix law `pairPrefixLaw π (k + 1)`. -/
theorem isBicausalCoupling_iff_iterated :
    ∀ {n : ℕ} {X : Fin (n + 1) → Type*}
      [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
      {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
      [IsFiniteMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      IsBicausalCoupling π μ ν ↔
        TauCeti.IsCoupling (pairHeadCoupling π) (headMeasure μ) (headMeasure ν) ∧
          ∀ k : Fin n,
            ∀ᵐ w ∂(pairPrefixLaw π k.succ.1 (le_of_lt k.succ.isLt)),
              TauCeti.IsCoupling (condCouplingKernel π k.succ w)
                (condMarginal μ k.succ w.1) (condMarginal ν k.succ w.2)
  | 0, _, _, _, π, μ, ν, _, _, _ => by
    refine ⟨fun hbc ↦ ⟨(isBicausalCoupling_iff_head_tail_prob.1 hbc).1, fun k ↦ k.elim0⟩,
      fun ⟨h0, hs⟩ ↦ ?_⟩
    have hc : TauCeti.IsCoupling π μ ν := isCoupling_of_iterated_steps h0 hs
    exact isBicausalCoupling_n1.2 ⟨hc, inferInstance⟩
  | n + 1, X, _, _, π, μ, ν, _, _, _ => by
    have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    let Y := fun u : Fin (n + 1) ↦ X u.succ
    constructor
    · intro hbc
      obtain ⟨h0, hae⟩ := isBicausalCoupling_iff_head_tail_prob.1 hbc
      refine ⟨h0, fun j ↦ ?_⟩
      rw [pairPrefixLaw_succ_ae_iff π j (measurableSet_condCoupling_isCoupling π μ ν j.succ)]
      have hcompat := ae_tailCond_compat_of_pairHeadCoupling π μ ν h0 j
      filter_upwards [hae, hcompat] with w₀ hbc_w ⟨hwμ, hwν, hwπ⟩
      have _ : IsProbabilityMeasure (tailCondKernel μ w₀.1) := inferInstance
      have _ : IsProbabilityMeasure (tailCondKernel ν w₀.2) := inferInstance
      have htc_cpl : TauCeti.IsCoupling (pairTailCondKernel π w₀)
          (tailCondKernel μ w₀.1) (tailCondKernel ν w₀.2) := hbc_w.1.isCoupling
      have hprob_tc : IsProbabilityMeasure (pairTailCondKernel π w₀) :=
        htc_cpl.isProbabilityMeasure
      have ⟨hw0_cpl, hw_steps⟩ := (isBicausalCoupling_iff_iterated).1 hbc_w
      have hfst_law : (pairPrefixLaw (pairTailCondKernel π w₀) j.1 (le_of_lt j.isLt)).fst =
          prefixLaw (tailCondKernel μ w₀.1) j.1 (le_of_lt j.isLt) :=
        pairPrefixLaw_fst_eq htc_cpl j.1 (le_of_lt j.isLt)
      have hsnd_law : (pairPrefixLaw (pairTailCondKernel π w₀) j.1 (le_of_lt j.isLt)).snd =
          prefixLaw (tailCondKernel ν w₀.2) j.1 (le_of_lt j.isLt) :=
        pairPrefixLaw_snd_eq htc_cpl j.1 (le_of_lt j.isLt)
      rw [← hfst_law, Measure.fst] at hwμ
      rw [← hsnd_law, Measure.snd] at hwν
      have hwμ' := ae_of_ae_map measurable_fst.aemeasurable hwμ
      have hwν' := ae_of_ae_map measurable_snd.aemeasurable hwν
      have htail_step :
          ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j.1 (le_of_lt j.isLt)),
            TauCeti.IsCoupling (condCouplingKernel (pairTailCondKernel π w₀) j q)
              (condMarginal (tailCondKernel μ w₀.1) j q.1)
              (condMarginal (tailCondKernel ν w₀.2) j q.2) := by
        cases j using Fin.cases with
        | zero =>
          filter_upwards with q
          rw [condCouplingKernel_zero_eq_pairHeadCoupling (pairTailCondKernel π w₀) q,
            condMarginal_zero_eq_headMeasure (tailCondKernel μ w₀.1) q.1,
            condMarginal_zero_eq_headMeasure (tailCondKernel ν w₀.2) q.2]
          exact hw0_cpl
        | succ m => exact hw_steps m
      filter_upwards [hwμ', hwν', hwπ, htail_step] with q hqμ hqν hqπ hqc
      change TauCeti.IsCoupling (condCouplingKernel π j.succ
          ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q)))
        (condMarginal μ j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
          (w₀.1, q.1)))
        (condMarginal ν j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
          (w₀.2, q.2)))
      rwa [← hqπ, ← hqμ, ← hqν]
    · rintro ⟨h0, hsteps⟩
      refine isBicausalCoupling_iff_head_tail_prob.2 ⟨h0, ?_⟩
      have hall_j : ∀ j : Fin (n + 1),
          ∀ᵐ w₀ ∂(pairHeadCoupling π),
            ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) j.1 (le_of_lt j.isLt)),
              TauCeti.IsCoupling (condCouplingKernel π j.succ
                  ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q)))
                (condMarginal μ j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                  (w₀.1, q.1)))
                (condMarginal ν j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                  (w₀.2, q.2))) := fun j ↦
        (pairPrefixLaw_succ_ae_iff π j
          (measurableSet_condCoupling_isCoupling π μ ν j.succ)).1 (hsteps j)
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
            TauCeti.IsCoupling (condCouplingKernel π j.succ
                ((pairPrefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm (w₀, q)))
              (condMarginal μ j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                (w₀.1, q.1)))
              (condMarginal ν j.succ ((prefixHeadTailEquiv X j.1 (le_of_lt j.succ.isLt)).symm
                (w₀.2, q.2)))) := by
        rw [ae_all_iff]
        intro j
        filter_upwards [ae_tailCond_compat_of_pairHeadCoupling π μ ν h0 j, hall_j j]
          with w₀ ⟨h1, h2, h3⟩ h4
        exact ⟨h1, h2, h3, h4⟩
      filter_upwards [hall_tail] with w₀ hw₀
      let _ : IsMarkovKernel (pairTailCondKernel π) :=
        isMarkovKernel_pairTailCondKernel_of_nonempty π
      let _ : IsProbabilityMeasure (pairTailCondKernel π w₀) := inferInstance
      have hprefix_step : ∀ (m : ℕ) (hm : m ≤ n + 1),
          TauCeti.IsCoupling (pairPrefixLaw (pairTailCondKernel π w₀) m hm)
            (prefixLaw (tailCondKernel μ w₀.1) m hm)
            (prefixLaw (tailCondKernel ν w₀.2) m hm) ∧
          (∀ (hm_lt : m < n + 1),
            ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) m hm),
              TauCeti.IsCoupling (condCouplingKernel (pairTailCondKernel π w₀) ⟨m, hm_lt⟩ q)
                (condMarginal (tailCondKernel μ w₀.1) ⟨m, hm_lt⟩ q.1)
                (condMarginal (tailCondKernel ν w₀.2) ⟨m, hm_lt⟩ q.2)) := by
        intro m
        induction m with
        | zero =>
          intro hm
          let _ : Subsingleton
              (PrefixSpace Y 0 hm × PrefixSpace Y 0 hm) :=
            ⟨fun x y ↦ Prod.ext (funext fun j ↦ j.elim0) (funext fun j ↦ j.elim0)⟩
          let _ : Subsingleton (PrefixSpace Y 0 hm) := ⟨fun x y ↦ funext fun j ↦ j.elim0⟩
          have h0_cpl : TauCeti.IsCoupling (pairPrefixLaw (pairTailCondKernel π w₀) 0 hm)
              (prefixLaw (tailCondKernel μ w₀.1) 0 hm)
              (prefixLaw (tailCondKernel ν w₀.2) 0 hm) := by
            rw [show pairPrefixLaw (pairTailCondKernel π w₀) 0 hm =
                  Measure.dirac (isEmptyElim, isEmptyElim) from eq_dirac_of_subsingleton _ _,
              show prefixLaw (tailCondKernel μ w₀.1) 0 hm =
                  Measure.dirac isEmptyElim from eq_dirac_of_subsingleton _ _,
              show prefixLaw (tailCondKernel ν w₀.2) 0 hm =
                  Measure.dirac isEmptyElim from eq_dirac_of_subsingleton _ _]
            exact isCoupling_dirac _ _
          refine ⟨h0_cpl, fun hm_lt ↦ ?_⟩
          obtain ⟨hwμ0, hwν0, hwπ0, hwq0⟩ := hw₀ ⟨0, hm_lt⟩
          rw [← h0_cpl.fst_eq, Measure.fst] at hwμ0
          rw [← h0_cpl.snd_eq, Measure.snd] at hwν0
          have hwμ0' := ae_of_ae_map measurable_fst.aemeasurable hwμ0
          have hwν0' := ae_of_ae_map measurable_snd.aemeasurable hwν0
          filter_upwards [hwμ0', hwν0', hwπ0, hwq0] with q hqμ hqν hqπ hqc
          rwa [hqμ, hqν, hqπ]
        | succ m ih =>
          intro hm
          have hm' : m < n + 1 := Nat.lt_of_succ_le hm
          obtain ⟨hprev, hprev_step⟩ := ih (Nat.le_of_succ_le hm)
          have hsucc_cpl : TauCeti.IsCoupling (pairPrefixLaw (pairTailCondKernel π w₀) (m + 1) hm)
              (prefixLaw (tailCondKernel μ w₀.1) (m + 1) hm)
              (prefixLaw (tailCondKernel ν w₀.2) (m + 1) hm) :=
            isCoupling_pairPrefixLaw_succ_of_step m hm hprev (hprev_step hm')
          refine ⟨hsucc_cpl, fun hm_lt ↦ ?_⟩
          obtain ⟨hwμ, hwν, hwπ, hwq⟩ := hw₀ ⟨m + 1, hm_lt⟩
          rw [← hsucc_cpl.fst_eq, Measure.fst] at hwμ
          rw [← hsucc_cpl.snd_eq, Measure.snd] at hwν
          have hwμ' := ae_of_ae_map measurable_fst.aemeasurable hwμ
          have hwν' := ae_of_ae_map measurable_snd.aemeasurable hwν
          filter_upwards [hwμ', hwν', hwπ, hwq] with q hqμ hqν hqπ hqc
          rwa [hqμ, hqν, hqπ]
      have h0_sub : TauCeti.IsCoupling (pairHeadCoupling (pairTailCondKernel π w₀))
          (headMeasure (tailCondKernel μ w₀.1)) (headMeasure (tailCondKernel ν w₀.2)) := by
        have hstep0 := (hprefix_step 0 (Nat.zero_le _)).2 (Nat.zero_lt_succ n)
        obtain ⟨q, hq⟩ := hstep0.exists
        change TauCeti.IsCoupling (condCouplingKernel (pairTailCondKernel π w₀) 0 q)
          (condMarginal (tailCondKernel μ w₀.1) 0 q.1)
          (condMarginal (tailCondKernel ν w₀.2) 0 q.2) at hq
        rwa [condCouplingKernel_zero_eq_pairHeadCoupling (pairTailCondKernel π w₀) q,
          condMarginal_zero_eq_headMeasure (tailCondKernel μ w₀.1) q.1,
          condMarginal_zero_eq_headMeasure (tailCondKernel ν w₀.2) q.2] at hq
      have hk_sub : ∀ k : Fin n,
          ∀ᵐ q ∂(pairPrefixLaw (pairTailCondKernel π w₀) k.succ.1 (le_of_lt k.succ.isLt)),
            TauCeti.IsCoupling (condCouplingKernel (pairTailCondKernel π w₀) k.succ q)
              (condMarginal (tailCondKernel μ w₀.1) k.succ q.1)
              (condMarginal (tailCondKernel ν w₀.2) k.succ q.2) := fun k ↦
        (hprefix_step k.succ.1 (le_of_lt k.succ.isLt)).2 k.succ.isLt
      exact (@isBicausalCoupling_iff_iterated n Y _ _
        (pairTailCondKernel π w₀) (tailCondKernel μ w₀.1) (tailCondKernel ν w₀.2)
        inferInstance inferInstance inferInstance).2 ⟨h0_sub, hk_sub⟩

/-- **Unified iterated characterization of bicausal couplings** (`Fin n`) for probability measures:
`π` is a bicausal coupling of `μ` and `ν` iff at every step `k : Fin n`, `condCouplingKernel π k w`
is almost surely a coupling of `condMarginal μ k w.1` and `condMarginal ν k w.2`. -/
theorem isBicausalCoupling_iff_forall_prefix {n : ℕ} {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
    {π : Measure ((∀ i, X i) × (∀ i, X i))} {μ ν : Measure (∀ i, X i)}
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsBicausalCoupling π μ ν ↔
      ∀ k : Fin n,
        ∀ᵐ w ∂(pairPrefixLaw π k.1 (le_of_lt k.isLt)),
          TauCeti.IsCoupling (condCouplingKernel π k w)
            (condMarginal μ k w.1) (condMarginal ν k w.2) := by
  cases n with
  | zero =>
    refine ⟨fun _ k ↦ k.elim0, fun _ ↦ ?_⟩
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
    exact isBicausalCoupling_n0.2 ⟨⟨h1, h2⟩, inferInstance⟩
  | succ m =>
    have hne : ∀ i, Nonempty (X i) := nonempty_pi_of_isProbability μ
    rw [isBicausalCoupling_iff_iterated]
    refine ⟨fun ⟨h0, hs⟩ k ↦ ?_, fun hall ↦ ⟨?_, fun j ↦ hall j.succ⟩⟩
    · cases k using Fin.cases with
      | zero =>
        filter_upwards with w
        rw [condCouplingKernel_zero_eq_pairHeadCoupling π w,
          condMarginal_zero_eq_headMeasure μ w.1,
          condMarginal_zero_eq_headMeasure ν w.2]
        exact h0
      | succ j => exact hs j
    · obtain ⟨w, hw⟩ := (hall 0).exists
      change TauCeti.IsCoupling (condCouplingKernel π 0 w)
        (condMarginal μ 0 w.1) (condMarginal ν 0 w.2) at hw
      rwa [condCouplingKernel_zero_eq_pairHeadCoupling π w,
        condMarginal_zero_eq_headMeasure μ w.1,
        condMarginal_zero_eq_headMeasure ν w.2] at hw

end IteratedCharacterization

end Papers.arxiv_2506_22106
