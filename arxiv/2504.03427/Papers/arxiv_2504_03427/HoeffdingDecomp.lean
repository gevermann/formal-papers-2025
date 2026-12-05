module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Paul Lerch, Martin Wahl, Petr
   Zamolodtchikov, "On empirical Hodge Laplacians under the manifold hypothesis",
   arXiv:2504.03427 (v2), https://arxiv.org/abs/2504.03427. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatistic

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Exact Hoeffding Decomposition for Symmetric U-Statistics

This module defines the degenerate Hoeffding projection kernels `hoeffdingKernel` for symmetric
kernels of arbitrary order $\ell + 1$ and proves their measurability, boundedness, symmetry,
degeneracy, and the exact Hoeffding decomposition of centered empirical $U$-statistics.

## Main declarations

- `hoeffdingKernel`, `hoeffdingKernel_def`, `measurable_hoeffdingKernel`,
  `exists_bound_hoeffdingKernel`, `isSymmetricKernel_hoeffdingKernel`,
  `isDegenerate_hoeffdingKernel`, `hoeffding_decomposition`.

## Source correspondence

Formalizes `\eqref{eq:Hoeffding:decomposition}` in Section `\label{section:variance}` of
`main.tex` (`arXiv:2504.03427v2`).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2504_03427

/-! ### 1. Subset-Projection Kernels and the Exact Hoeffding Decomposition -/

section HoeffdingDecomposition

variable {α : Type*} [MeasurableSpace α]

/-- The $j$-th degenerate Hoeffding projection kernel
$h^{(j)}(x_0, \dots, x_j) = \sum_{J \subseteq \{0, \dots, j\}} (-1)^{j + 1 - |J|}
\int h(\tilde{x}_{J, y})\,\mathrm{d}\mu^{\otimes(\ell + 1)}(y)$ associated with a kernel
$h : (\mathrm{Fin}\,(\ell + 1) \to \alpha) \to \mathbb{R}$ and a measure $\mu$ on $\alpha$. -/
noncomputable def hoeffdingKernel {ℓ : ℕ} (μ : Measure α) (h : (Fin (ℓ + 1) → α) → ℝ)
    (j : ℕ) (hj : j ≤ ℓ) (x : Fin (j + 1) → α) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin (j + 1))).powerset,
    (-1 : ℝ) ^ ((j + 1) - J.card) *
      ∫ y : Fin (ℓ + 1) → α,
        h (fun i : Fin (ℓ + 1) ↦
          if hi : i.1 < j + 1 then
            (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y (Fin.castLE (Nat.succ_le_succ hj) ⟨i.1, hi⟩))
          else y i)
        ∂(Measure.pi fun _ ↦ μ)

/-- Definitional expansion of `hoeffdingKernel`. -/
lemma hoeffdingKernel_def {ℓ : ℕ} (μ : Measure α) (h : (Fin (ℓ + 1) → α) → ℝ)
    (j : ℕ) (hj : j ≤ ℓ) (x : Fin (j + 1) → α) :
    hoeffdingKernel μ h j hj x =
      ∑ J ∈ (Finset.univ : Finset (Fin (j + 1))).powerset,
        (-1 : ℝ) ^ ((j + 1) - J.card) *
          ∫ y : Fin (ℓ + 1) → α,
            h (fun i : Fin (ℓ + 1) ↦
              if hi : i.1 < j + 1 then (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y i) else y i)
            ∂(Measure.pi fun _ ↦ μ) :=
  rfl

private def hoeffdingBlend {ℓ j : ℕ} (J : Finset (Fin (j + 1))) (x : Fin (j + 1) → α)
    (y : Fin (ℓ + 1) → α) : Fin (ℓ + 1) → α :=
  fun i ↦ if hi : i.1 < j + 1 then (if ⟨i.1, hi⟩ ∈ J then x ⟨i.1, hi⟩ else y i) else y i

private lemma measurable_hoeffdingBlend {ℓ j : ℕ} (J : Finset (Fin (j + 1))) :
    Measurable (fun p : (Fin (j + 1) → α) × (Fin (ℓ + 1) → α) ↦ hoeffdingBlend J p.1 p.2) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [hoeffdingBlend]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Measurability of `hoeffdingKernel μ h j hj` for a measurable kernel `h` and a $\sigma$-finite
measure `μ`. -/
theorem measurable_hoeffdingKernel {ℓ : ℕ} {μ : Measure α} [SigmaFinite μ]
    {h : (Fin (ℓ + 1) → α) → ℝ} (hh : Measurable h) (j : ℕ) (hj : j ≤ ℓ) :
    Measurable (hoeffdingKernel μ h j hj) := by
  have hfun : hoeffdingKernel μ h j hj = fun x ↦
      ∑ J ∈ (Finset.univ : Finset (Fin (j + 1))).powerset,
        (-1 : ℝ) ^ ((j + 1) - J.card) *
          ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J x y) ∂(Measure.pi fun _ ↦ μ) :=
    funext fun _ ↦ rfl
  rw [hfun]
  refine Finset.measurable_sum _ fun J _ ↦ measurable_const.mul ?_
  have hcomp : Measurable (fun p : (Fin (j + 1) → α) × (Fin (ℓ + 1) → α) ↦
      h (hoeffdingBlend J p.1 p.2)) := hh.comp (measurable_hoeffdingBlend J)
  exact hcomp.stronglyMeasurable.integral_prod_right'.measurable

/-- Uniform bound on `hoeffdingKernel μ h j hj` when `h` is uniformly bounded under a probability
measure `μ`. -/
theorem exists_bound_hoeffdingKernel {ℓ : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]
    {h : (Fin (ℓ + 1) → α) → ℝ} (hbdd : ∃ M, ∀ y, |h y| ≤ M) (j : ℕ) (hj : j ≤ ℓ) :
    ∃ M', ∀ x, |hoeffdingKernel μ h j hj x| ≤ M' := by
  obtain ⟨M, hM⟩ := hbdd
  have hM0 : 0 ≤ M := (abs_nonneg (h (fun _ ↦ Classical.choice
    (Measure.nonempty_of_neZero μ)))).trans (hM _)
  refine ⟨(2 : ℝ) ^ (j + 1) * M, fun x ↦ ?_⟩
  rw [hoeffdingKernel_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin (j + 1))).powerset,
      |(-1 : ℝ) ^ ((j + 1) - J.card) *
        ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J x y) ∂(Measure.pi fun _ ↦ μ)| ≤ M := by
    intro J _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ y : Fin (ℓ + 1) → α, |h (hoeffdingBlend J x y)| ∂(Measure.pi fun _ ↦ μ)
        ≤ ∫ _ : Fin (ℓ + 1) → α, M ∂(Measure.pi fun _ ↦ μ) := by
          by_cases hint : Integrable (fun y : Fin (ℓ + 1) → α ↦ |h (hoeffdingBlend J x y)|)
              (Measure.pi fun _ ↦ μ)
          · exact integral_mono hint (integrable_const M) fun y ↦ hM _
          · rw [integral_undef hint, integral_const, probReal_univ, one_smul]; exact hM0
      _ = M := by rw [integral_const, probReal_univ, one_smul]
  refine (Finset.sum_le_sum fun J hJ ↦ hterm J hJ).trans_eq ?_
  simp [Finset.sum_const]

private def extendPerm {ℓ j : ℕ} (hj : j ≤ ℓ) (σ : Equiv.Perm (Fin (j + 1))) :
    Equiv.Perm (Fin (ℓ + 1)) where
  toFun i := if hi : i.1 < j + 1 then ⟨(σ ⟨i.1, hi⟩).1, by omega⟩ else i
  invFun i := if hi : i.1 < j + 1 then ⟨(σ.symm ⟨i.1, hi⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases hi : i.1 < j + 1
    · have hlt : (σ ⟨i.1, hi⟩).1 < j + 1 := (σ ⟨i.1, hi⟩).2
      ext; simp [hi, hlt]
    · simp [hi]
  right_inv i := by
    by_cases hi : i.1 < j + 1
    · have hlt : (σ.symm ⟨i.1, hi⟩).1 < j + 1 := (σ.symm ⟨i.1, hi⟩).2
      ext; simp [hi, hlt]
    · simp [hi]

/-- Symmetry of `hoeffdingKernel`: if `h` is a symmetric kernel, then `hoeffdingKernel μ h j hj`
is also a symmetric kernel. -/
theorem isSymmetricKernel_hoeffdingKernel {ℓ : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]
    {h : (Fin (ℓ + 1) → α) → ℝ} (hh_sym : ProbabilityTheory.IsSymmetricKernel h)
    (j : ℕ) (hj : j ≤ ℓ) :
    ProbabilityTheory.IsSymmetricKernel (hoeffdingKernel μ h j hj) := by
  intro σ x
  rw [hoeffdingKernel_def, hoeffdingKernel_def]
  let σ' := extendPerm hj σ
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin (ℓ + 1) ↦ α) σ')
      (Measure.pi fun _ : Fin (ℓ + 1) ↦ μ) (Measure.pi fun _ : Fin (ℓ + 1) ↦ μ) := by
    simpa using measurePreserving_piCongrLeft (fun _ : Fin (ℓ + 1) ↦ μ) σ'
  refine Finset.sum_bij (fun J _ ↦ J.map σ.toEmbedding)
    (fun J _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun J₁ _ J₂ _ hEq ↦ by
      ext r; have := Finset.ext_iff.mp hEq (σ r); simpa using this)
    (fun K _ ↦ ⟨K.map σ.symm.toEmbedding, Finset.mem_powerset.mpr (Finset.subset_univ _), by
      ext r; simp⟩)
    (fun J _ ↦ ?_)
  rw [Finset.card_map]
  congr 1
  have hstep : ∀ y : Fin (ℓ + 1) → α,
      h (hoeffdingBlend J (x ∘ σ) y) =
        h (hoeffdingBlend (J.map σ.toEmbedding) x (y ∘ σ'.symm)) := fun y ↦ by
    rw [← hh_sym σ'.symm (hoeffdingBlend J (x ∘ σ) y)]
    congr 1; funext k
    simp only [Function.comp_apply, hoeffdingBlend, σ', extendPerm, Equiv.coe_fn_symm_mk]
    by_cases hk : k.1 < j + 1
    · have hlt : (σ.symm ⟨k.1, hk⟩).1 < j + 1 := (σ.symm ⟨k.1, hk⟩).2
      simp only [hk, hlt, ↓reduceDIte, Fin.eta]
      by_cases hJ : σ.symm ⟨k.1, hk⟩ ∈ J
      · simp [hJ]
      · simp [hJ]
    · simp only [hk, ↓reduceDIte]
  change ∫ y, h (hoeffdingBlend J (x ∘ σ) y) ∂(Measure.pi fun _ ↦ μ) =
    ∫ y, h (hoeffdingBlend (J.map σ.toEmbedding) x y) ∂(Measure.pi fun _ ↦ μ)
  simp_rw [hstep]
  have hcoe : ∀ y : Fin (ℓ + 1) → α,
      y ∘ σ'.symm = MeasurableEquiv.piCongrLeft (fun _ : Fin (ℓ + 1) ↦ α) σ' y :=
    fun y ↦ funext fun k ↦ by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simp_rw [hcoe]
  exact hmp.integral_comp' (fun y ↦ h (hoeffdingBlend (J.map σ.toEmbedding) x y))

/-- Degeneracy of `hoeffdingKernel`: integrating out any single coordinate of
`hoeffdingKernel μ h j hj` with respect to `μ` yields `0`. -/
theorem isDegenerate_hoeffdingKernel {ℓ : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]
    {h : (Fin (ℓ + 1) → α) → ℝ} (hh_meas : Measurable h) (hbdd : ∃ M, ∀ y, |h y| ≤ M)
    (j : ℕ) (hj : j ≤ ℓ) (r : Fin (j + 1)) (x : Fin (j + 1) → α) :
    ∫ z, hoeffdingKernel μ h j hj (Function.update x r z) ∂μ = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  let P : Measure (Fin (ℓ + 1) → α) := Measure.pi fun _ ↦ μ
  have hupd_meas : Measurable (fun z : α ↦ Function.update x r z) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    by_cases hkr : k = r
    · subst hkr; simp only [Function.update_self]; exact measurable_id
    · simp only [Function.update_of_ne hkr]; exact measurable_const
  have hint_term : ∀ J : Finset (Fin (j + 1)),
      Integrable (fun z : α ↦ (-1 : ℝ) ^ ((j + 1) - J.card) *
        ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J (Function.update x r z) y) ∂P) μ := by
    intro J
    have hm1 : Measurable (fun p : α × (Fin (ℓ + 1) → α) ↦
        h (hoeffdingBlend J (Function.update x r p.1) p.2)) :=
      hh_meas.comp ((measurable_hoeffdingBlend J).comp
        ((hupd_meas.comp measurable_fst).prodMk measurable_snd))
    have hm2 : Measurable (fun z : α ↦ (-1 : ℝ) ^ ((j + 1) - J.card) *
        ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J (Function.update x r z) y) ∂P) :=
      measurable_const.mul hm1.stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.of_bound hm2.aestronglyMeasurable M (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    refine abs_integral_le_integral_abs.trans ?_
    have hm_y : Measurable (fun y : Fin (ℓ + 1) → α ↦
        h (hoeffdingBlend J (Function.update x r z) y)) :=
      hh_meas.comp ((measurable_hoeffdingBlend J).comp
        (measurable_prodMk_left (x := Function.update x r z)))
    have hi : Integrable
        (fun y : Fin (ℓ + 1) → α ↦ |h (hoeffdingBlend J (Function.update x r z) y)|) P :=
      Integrable.of_bound (continuous_abs.measurable.comp hm_y).aestronglyMeasurable M
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hM _)
    exact (integral_mono hi (integrable_const M) fun y ↦ hM _).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  simp only [hoeffdingKernel_def]
  change ∫ z, ∑ J ∈ (Finset.univ : Finset (Fin (j + 1))).powerset,
      (-1 : ℝ) ^ ((j + 1) - J.card) *
        ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J (Function.update x r z) y) ∂P ∂μ = 0
  rw [integral_finsetSum _ fun J _ ↦ hint_term J]
  let pow := (Finset.univ : Finset (Fin (j + 1))).powerset
  rw [← Finset.sum_filter_add_sum_filter_not pow (fun J ↦ r ∈ J)]
  have hbij : ∑ J ∈ pow.filter (fun J ↦ r ∈ J),
        ∫ z, (-1 : ℝ) ^ ((j + 1) - J.card) *
          ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J (Function.update x r z) y) ∂P ∂μ =
      -(∑ J ∈ pow.filter (fun J ↦ r ∉ J),
        ∫ z, (-1 : ℝ) ^ ((j + 1) - J.card) *
          ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J (Function.update x r z) y) ∂P ∂μ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun J _ ↦ J.erase r)
      (fun J hJ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.notMem_erase r J⟩)
      (fun J₁ hJ₁ J₂ hJ₂ hEq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hJ₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hJ₂).2, hEq])
      (fun K hK ↦ ⟨insert r K, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.mem_insert_self r K⟩,
        Finset.erase_insert (Finset.mem_filter.mp hK).2⟩)
      (fun J hJ ↦ ?_)
    have hrJ : r ∈ J := (Finset.mem_filter.mp hJ).2
    have hcard_le : J.card ≤ j + 1 := by simpa using Finset.card_le_univ J
    have hcard_pos : 1 ≤ J.card := Finset.one_le_card.mpr ⟨r, hrJ⟩
    have hcard_erase : (J.erase r).card = J.card - 1 := Finset.card_erase_of_mem hrJ
    have hsign : (-1 : ℝ) ^ ((j + 1) - (J.erase r).card) =
        -((-1 : ℝ) ^ ((j + 1) - J.card)) := by
      rw [hcard_erase, show (j + 1) - (J.card - 1) = ((j + 1) - J.card) + 1 by omega, pow_succ]
      ring
    rw [integral_const_mul, integral_const_mul, hsign, neg_mul, neg_neg]
    congr 1
    let r' : Fin (ℓ + 1) := ⟨r.1, by omega⟩
    have hupd_eq : ∀ (z : α) (y : Fin (ℓ + 1) → α),
        hoeffdingBlend J (Function.update x r z) y =
          hoeffdingBlend (J.erase r) x (Function.update y r' z) := fun z y ↦ by
      funext i
      dsimp only [hoeffdingBlend]
      by_cases hi : i.1 < j + 1
      · simp only [hi, ↓reduceDIte]
        by_cases hir : (⟨i.1, hi⟩ : Fin (j + 1)) = r
        · have hir' : i = r' := Fin.ext (congrArg (Fin.val : Fin (j + 1) → ℕ) hir)
          rw [hir, hir', Function.update_self, Function.update_self]
          simp [hrJ]
        · have hir' : i ≠ r' := fun hEq ↦ hir (Fin.ext (congrArg (Fin.val : Fin (ℓ + 1) → ℕ) hEq))
          have hmem : (⟨i.1, hi⟩ : Fin (j + 1)) ∈ J ↔ ⟨i.1, hi⟩ ∈ J.erase r := by
            simp [Finset.mem_erase, hir]
          rw [Function.update_of_ne hir, Function.update_of_ne hir']
          by_cases hJ' : (⟨i.1, hi⟩ : Fin (j + 1)) ∈ J
          · simp [hJ', hmem.mp hJ']
          · simp [hJ', mt hmem.mpr hJ']
      · have hir' : i ≠ r' := fun hEq ↦ hi (by rw [hEq]; exact r.2)
        simp [hi, Function.update_of_ne hir']
    have hno_r : ∀ (z : α) (y : Fin (ℓ + 1) → α),
        hoeffdingBlend (J.erase r) (Function.update x r z) y =
          hoeffdingBlend (J.erase r) x y := fun z y ↦ by
      funext i
      dsimp only [hoeffdingBlend]
      by_cases hi : i.1 < j + 1
      · simp only [hi, ↓reduceDIte]
        by_cases hmem : (⟨i.1, hi⟩ : Fin (j + 1)) ∈ J.erase r
        · simp [hmem, Function.update_of_ne (Finset.ne_of_mem_erase hmem)]
        · simp [hmem]
      · simp only [hi, ↓reduceDIte]
    simp_rw [hupd_eq, hno_r]
    rw [integral_const, probReal_univ, one_smul]
    have hg_meas : Measurable (fun w : Fin (ℓ + 1) → α ↦ h (hoeffdingBlend (J.erase r) x w)) :=
      hh_meas.comp ((measurable_hoeffdingBlend (J.erase r)).comp measurable_prodMk_left)
    have hg_int : Integrable (fun w : Fin (ℓ + 1) → α ↦ h (hoeffdingBlend (J.erase r) x w)) P :=
      Integrable.of_bound hg_meas.aestronglyMeasurable M
        (ae_of_all _ fun w ↦ by rw [Real.norm_eq_abs]; exact hM _)
    have hprod_int : Integrable
        (fun p : (Fin (ℓ + 1) → α) × α ↦
          h (hoeffdingBlend (J.erase r) x (Function.update p.1 r' p.2))) (P.prod μ) :=
      (TauCeti.measurePreserving_update_prod_pi (fun _ : Fin (ℓ + 1) ↦ μ) r'
        ).integrable_comp_of_integrable hg_int
    rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
    exact TauCeti.integral_integral_update_pi (fun _ : Fin (ℓ + 1) ↦ μ) r' hg_int
  linarith

private noncomputable def subsetProj {ℓ n : ℕ} (μ : Measure α) (h : (Fin (ℓ + 1) → α) → ℝ)
    (X : Fin n → α) (T : Finset (Fin n)) : ℝ :=
  ∫ y : Fin (ℓ + 1) → α,
    h (fun i : Fin (ℓ + 1) ↦ if hi : i.1 < T.card then X (T.orderEmbOfFin rfl ⟨i.1, hi⟩) else y i)
    ∂(Measure.pi fun _ ↦ μ)

private lemma orderEmb_image_injective {d n : ℕ} {e₁ e₂ : Fin d ↪o Fin n}
    (hEq : Finset.univ.image e₁ = Finset.univ.image e₂) : e₁ = e₂ := by
  have h1 : (Finset.univ.image e₁).card = d := by
    rw [Finset.card_image_of_injective _ e₁.injective, Finset.card_univ, Fintype.card_fin]
  have he1 := Finset.orderEmbOfFin_unique' h1 fun r ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have he2 := Finset.orderEmbOfFin_unique' (hEq ▸ h1) fun r ↦
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  calc e₁ = (Finset.univ.image e₁).orderEmbOfFin h1 := he1
    _ = (Finset.univ.image e₂).orderEmbOfFin (hEq ▸ h1) := by congr 1
    _ = e₂ := he2.symm

private lemma hoeffdingBlend_integral_eq_subsetProj {ℓ n j : ℕ} (hj : j ≤ ℓ)
    {μ : Measure α} [IsProbabilityMeasure μ] {h : (Fin (ℓ + 1) → α) → ℝ}
    (hh_sym : ProbabilityTheory.IsSymmetricKernel h)
    (X : Fin n → α) (e : Fin (j + 1) ↪o Fin n) (J : Finset (Fin (j + 1))) :
    ∫ y : Fin (ℓ + 1) → α, h (hoeffdingBlend J (X ∘ e) y) ∂(Measure.pi fun _ ↦ μ) =
      subsetProj μ h X (J.image e) := by
  classical
  let T : Finset (Fin n) := J.image e
  have hcard : T.card = J.card := Finset.card_image_of_injective J e.injective
  have hTle : T.card ≤ ℓ + 1 := by
    have hJle : J.card ≤ j + 1 := by simpa using Finset.card_le_univ J
    omega
  let eJ : Fin T.card ↪o Fin (j + 1) := J.orderEmbOfFin hcard.symm
  let f₁ : Fin T.card → Fin (ℓ + 1) := Fin.castLE hTle
  let f₂ : Fin T.card → Fin (ℓ + 1) := fun a ↦ Fin.castLE (Nat.succ_le_succ hj) (eJ a)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f₁ f₂ (Fin.castLE_injective hTle)
    ((Fin.castLE_injective _).comp eJ.injective)
  have he_ord : ∀ a : Fin T.card, e (eJ a) = T.orderEmbOfFin rfl a := fun a ↦ by
    have hf_eq : eJ.trans e = T.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique' rfl fun b ↦
        Finset.mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem _ _ b, rfl⟩
    exact congrArg (fun g : Fin T.card ↪o Fin n ↦ g a) hf_eq
  have hstep : ∀ y : Fin (ℓ + 1) → α,
      h (hoeffdingBlend J (X ∘ e) y) =
        h (fun i : Fin (ℓ + 1) ↦
          if hi : i.1 < T.card then X (T.orderEmbOfFin rfl ⟨i.1, hi⟩) else (y ∘ σ) i) := fun y ↦ by
    rw [← hh_sym σ (hoeffdingBlend J (X ∘ e) y)]
    congr 1; funext i; simp only [Function.comp_apply, hoeffdingBlend]
    by_cases hi : i.1 < T.card
    · have hσi : σ i = f₂ ⟨i.1, hi⟩ := hσ ⟨i.1, hi⟩
      have hlt : (σ i).1 < j + 1 := by rw [hσi]; exact (eJ ⟨i.1, hi⟩).2
      have hEqJ : (⟨(σ i).1, hlt⟩ : Fin (j + 1)) = eJ ⟨i.1, hi⟩ :=
        Fin.ext (congrArg (Fin.val : Fin (ℓ + 1) → ℕ) hσi)
      have hmem : eJ ⟨i.1, hi⟩ ∈ J := Finset.orderEmbOfFin_mem J hcard.symm ⟨i.1, hi⟩
      simp [hi, hlt, hEqJ, hmem, he_ord ⟨i.1, hi⟩]
    · simp only [hi, ↓reduceDIte]
      by_cases hlt : (σ i).1 < j + 1
      · have hnotJ : (⟨(σ i).1, hlt⟩ : Fin (j + 1)) ∉ J := fun hm ↦ by
          obtain ⟨a, ha⟩ := (J.orderIsoOfFin hcard.symm).surjective ⟨⟨(σ i).1, hlt⟩, hm⟩
          have hσa : σ (f₁ a) = σ i := (hσ a).trans (Fin.ext (congrArg (Fin.val ∘ Subtype.val) ha))
          exact hi (σ.injective hσa ▸ a.2)
        simp [hlt, hnotJ]
      · simp [hlt]
  simp_rw [hstep]
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin (ℓ + 1) ↦ α) σ.symm
  have hmp : MeasurePreserving Φ (Measure.pi fun _ : Fin (ℓ + 1) ↦ μ)
      (Measure.pi fun _ : Fin (ℓ + 1) ↦ μ) := by
    simpa using measurePreserving_piCongrLeft (fun _ : Fin (ℓ + 1) ↦ μ) σ.symm
  have hcoe : ∀ y : Fin (ℓ + 1) → α, y ∘ σ = Φ y := fun y ↦ funext fun _ ↦ by
    simp [Φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simp_rw [hcoe]
  exact hmp.integral_comp' (fun w ↦
    h (fun i : Fin (ℓ + 1) ↦ if hi : i.1 < T.card then X (T.orderEmbOfFin rfl ⟨i.1, hi⟩) else w i))

private lemma alternating_choose_sum_eq (s : ℕ) :
    ∑ r ∈ Finset.range (s + 1), (-1 : ℝ) ^ r * (s.choose r : ℝ) = if s = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℝ) 1 s
  simp only [one_pow, mul_one, neg_add_cancel] at h
  rw [← h]
  cases s with
  | zero => simp
  | succ s => simp

private lemma card_superset_powersetCard_of_le {n : ℕ} (T : Finset (Fin n)) {m : ℕ}
    (hTm : T.card ≤ m) :
    ((Finset.univ : Finset (Fin n)).powersetCard m |>.filter fun A ↦ T ⊆ A).card =
      (n - T.card).choose (m - T.card) := by
  classical
  have hcompl : (Finset.univ \ T : Finset (Fin n)).card = n - T.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
  rw [← hcompl, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun A _ ↦ A \ T) (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_)
    (fun B hB ↦ ?_)
  · obtain ⟨hAm, hTA⟩ := Finset.mem_filter.mp hA
    rw [Finset.mem_powersetCard] at hAm ⊢
    exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) Subset.rfl,
      by rw [Finset.card_sdiff_of_subset hTA, hAm.2]⟩
  · rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hA₁).2,
      ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hA₂).2, hEq]
  · rw [Finset.mem_powersetCard] at hB
    have hdisj : Disjoint B T := Finset.disjoint_left.mpr fun x hxB hxT ↦
      (Finset.mem_sdiff.mp (hB.1 hxB)).2 hxT
    refine ⟨B ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hdisj, hB.2]; omega⟩,
      Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩

private lemma choose_ratio_identity {n ℓ k m : ℕ} (hkm : k ≤ m) (hmℓ : m ≤ ℓ + 1)
    (hℓn : ℓ + 1 ≤ n) :
    (((ℓ + 1).choose m : ℝ) / (n.choose m : ℝ)) * ((n - k).choose (m - k) : ℝ) =
      (((ℓ + 1).choose k : ℝ) / (n.choose k : ℝ)) * (((ℓ + 1) - k).choose (m - k) : ℝ) := by
  have hnm : (n.choose m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hmℓ.trans hℓn)).ne'
  have hnk : (n.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos ((hkm.trans hmℓ).trans hℓn)).ne'
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hnm hnk]
  have h1 : (n.choose m) * (m.choose k) = (n.choose k) * ((n - k).choose (m - k)) :=
    Nat.choose_mul hkm
  have h2 : ((ℓ + 1).choose m) * (m.choose k) =
      ((ℓ + 1).choose k) * (((ℓ + 1) - k).choose (m - k)) :=
    Nat.choose_mul hkm
  have hnat : ((ℓ + 1).choose m) * ((n - k).choose (m - k)) * (n.choose k) =
      ((ℓ + 1).choose k) * (((ℓ + 1) - k).choose (m - k)) * (n.choose m) := by
    calc ((ℓ + 1).choose m) * ((n - k).choose (m - k)) * (n.choose k)
        = ((ℓ + 1).choose m) * ((n.choose k) * ((n - k).choose (m - k))) := by ring
      _ = ((ℓ + 1).choose m) * ((n.choose m) * (m.choose k)) := by rw [← h1]
      _ = (((ℓ + 1).choose m) * (m.choose k)) * (n.choose m) := by ring
      _ = ((ℓ + 1).choose k) * (((ℓ + 1) - k).choose (m - k)) * (n.choose m) := by rw [h2]
  exact_mod_cast hnat

private lemma hoeffding_coeff_eval {n ℓ : ℕ} (hn : ℓ + 1 ≤ n) (c : ℝ) {k : ℕ} (hk : k ≤ ℓ + 1) :
    (∑ j : Fin (ℓ + 1),
        (((ℓ + 1).choose (j.1 + 1) : ℝ) / (n.choose (j.1 + 1) : ℝ)) *
          if k ≤ j.1 + 1 then
            ((n - k).choose ((j.1 + 1) - k) : ℝ) * ((-1 : ℝ) ^ ((j.1 + 1) - k) * c)
          else 0) =
      if k = 0 then -c else if k = ℓ + 1 then ((n.choose (ℓ + 1) : ℝ)⁻¹) * c else 0 := by
  have hrew : (∑ j : Fin (ℓ + 1),
      (((ℓ + 1).choose (j.1 + 1) : ℝ) / (n.choose (j.1 + 1) : ℝ)) *
        if k ≤ j.1 + 1 then
          ((n - k).choose ((j.1 + 1) - k) : ℝ) * ((-1 : ℝ) ^ ((j.1 + 1) - k) * c)
        else 0) =
      (((ℓ + 1).choose k : ℝ) / (n.choose k : ℝ)) * c *
        ∑ j : Fin (ℓ + 1),
          if k ≤ j.1 + 1 then
            (-1 : ℝ) ^ ((j.1 + 1) - k) * (((ℓ + 1) - k).choose ((j.1 + 1) - k) : ℝ)
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hkj : k ≤ j.1 + 1
    · simp only [hkj, ↓reduceIte]
      have hcr := choose_ratio_identity hkj (Nat.succ_le_of_lt j.2) hn
      calc (((ℓ + 1).choose (j.1 + 1) : ℝ) / (n.choose (j.1 + 1) : ℝ)) *
            (((n - k).choose ((j.1 + 1) - k) : ℝ) * ((-1 : ℝ) ^ ((j.1 + 1) - k) * c))
          = ((((ℓ + 1).choose (j.1 + 1) : ℝ) / (n.choose (j.1 + 1) : ℝ)) *
              ((n - k).choose ((j.1 + 1) - k) : ℝ)) * ((-1 : ℝ) ^ ((j.1 + 1) - k) * c) := by ring
        _ = ((((ℓ + 1).choose k : ℝ) / (n.choose k : ℝ)) *
              (((ℓ + 1) - k).choose ((j.1 + 1) - k) : ℝ)) *
              ((-1 : ℝ) ^ ((j.1 + 1) - k) * c) := by rw [hcr]
        _ = (((ℓ + 1).choose k : ℝ) / (n.choose k : ℝ)) * c *
              ((-1 : ℝ) ^ ((j.1 + 1) - k) * (((ℓ + 1) - k).choose ((j.1 + 1) - k) : ℝ)) := by ring
    · simp [hkj]
  rw [hrew]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, div_one, one_mul, Nat.zero_le,
      Nat.sub_zero]
    have hsum0 : (∑ j : Fin (ℓ + 1), (-1 : ℝ) ^ (j.1 + 1) * ((ℓ + 1).choose (j.1 + 1) : ℝ)) =
        -1 := by
      have halt := alternating_choose_sum_eq (ℓ + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at halt
      rw [Finset.sum_range_succ'] at halt
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at halt
      have hfin : (∑ j : Fin (ℓ + 1), (-1 : ℝ) ^ (j.1 + 1) * ((ℓ + 1).choose (j.1 + 1) : ℝ)) =
          ∑ r ∈ Finset.range (ℓ + 1), (-1 : ℝ) ^ (r + 1) * ((ℓ + 1).choose (r + 1) : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun r ↦ (-1 : ℝ) ^ (r + 1) * ((ℓ + 1).choose (r + 1) : ℝ))
          (ℓ + 1)
      linarith
    rw [hsum0]; ring
  · simp only [hk0, ↓reduceIte]
    have hsum_ge : (∑ j : Fin (ℓ + 1),
        if k ≤ j.1 + 1 then
          (-1 : ℝ) ^ ((j.1 + 1) - k) * (((ℓ + 1) - k).choose ((j.1 + 1) - k) : ℝ)
        else 0) =
        ∑ r ∈ Finset.range ((ℓ + 1) - k + 1),
          (-1 : ℝ) ^ r * (((ℓ + 1) - k).choose r : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ (j.1 + 1) - k)
        (fun j hj ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega))
        (fun j₁ hj₁ j₂ hj₂ hEq ↦ Fin.ext (by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          omega))
        (fun r hr ↦ ⟨⟨r + k - 1, by have := Finset.mem_range.mp hr; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          by dsimp only; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_ge, alternating_choose_sum_eq]
    by_cases hktop : k = ℓ + 1
    · subst hktop
      simp only [↓reduceIte, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_div]
      ring
    · have hne : (ℓ + 1) - k ≠ 0 := by omega
      simp [hktop, hne]

private lemma subsetProj_image_orderEmb_eq {ℓ n : ℕ} {μ : Measure α} [IsProbabilityMeasure μ]
    (h : (Fin (ℓ + 1) → α) → ℝ) (X : Fin n → α) (e : Fin (ℓ + 1) ↪o Fin n) :
    subsetProj μ h X (Finset.univ.image e) = h (X ∘ e) := by
  have hcard : (Finset.univ.image e).card = ℓ + 1 := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hord : ∀ (i : Fin (ℓ + 1)) (hi : i.1 < (Finset.univ.image e).card),
      (Finset.univ.image e).orderEmbOfFin rfl ⟨i.1, hi⟩ = e i := by
    let g : Fin (Finset.univ.image e).card ↪o Fin n :=
      (Fin.castOrderIso hcard).toOrderEmbedding.trans e
    have hg : g = (Finset.univ.image e).orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique' rfl fun a ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    intro i hi
    have hval := congrArg (fun f : Fin (Finset.univ.image e).card ↪o Fin n ↦ f ⟨i.1, hi⟩) hg.symm
    exact hval
  unfold subsetProj
  have hfun : ∀ y : Fin (ℓ + 1) → α,
      h (fun i : Fin (ℓ + 1) ↦
        if hi : i.1 < (Finset.univ.image e).card then
          X ((Finset.univ.image e).orderEmbOfFin rfl ⟨i.1, hi⟩)
        else y i) = h (X ∘ e) := fun y ↦ by
    congr 1; funext i
    have hi : i.1 < (Finset.univ.image e).card := by rw [hcard]; exact i.2
    simp only [hi, ↓reduceDIte, hord i hi]; rfl
  simp_rw [hfun]
  rw [integral_const, probReal_univ, one_smul]

/-- **Exact Hoeffding Decomposition**: for a symmetric kernel
$h : (\mathrm{Fin}\,(\ell + 1) \to \alpha) \to \mathbb{R}$, a probability measure $\mu$ on $\alpha$,
and sample size $n \ge \ell + 1$, the centered empirical $U$-statistic decomposes exactly as a
linear combination of the degenerate $U$-statistics with kernels `hoeffdingKernel μ h j _`. -/
theorem hoeffding_decomposition {ℓ n : ℕ} (hn : ℓ + 1 ≤ n)
    {μ : Measure α} [IsProbabilityMeasure μ] {h : (Fin (ℓ + 1) → α) → ℝ}
    (hh_sym : ProbabilityTheory.IsSymmetricKernel h) (X : Fin n → α) :
    ((n.choose (ℓ + 1) : ℝ)⁻¹) * (∑ e : Fin (ℓ + 1) ↪o Fin n, h (X ∘ e)) -
        ∫ y, h y ∂(Measure.pi fun _ ↦ μ) =
      ∑ j : Fin (ℓ + 1),
        (((ℓ + 1).choose (j.1 + 1) : ℝ) / (n.choose (j.1 + 1) : ℝ)) *
          ∑ e : Fin (j.1 + 1) ↪o Fin n,
            hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) (X ∘ e) := by
  classical
  have hinner : ∀ j : Fin (ℓ + 1),
      ∑ e : Fin (j.1 + 1) ↪o Fin n,
          hoeffdingKernel μ h j.1 (Nat.lt_succ_iff.mp j.2) (X ∘ e) =
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (j.1 + 1),
          ∑ T ∈ A.powerset, (-1 : ℝ) ^ ((j.1 + 1) - T.card) * subsetProj μ h X T := fun j ↦ by
    refine Finset.sum_bij (s := (Finset.univ : Finset (Fin (j.1 + 1) ↪o Fin n)))
      (fun e _ ↦ Finset.univ.image e)
      (fun e _ ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]⟩)
      (fun _ _ _ _ hEq ↦ orderEmb_image_injective hEq)
      (fun A hA ↦ ⟨A.orderEmbOfFin (Finset.mem_powersetCard.mp hA).2, Finset.mem_univ _, by
        rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Finset.range_orderEmbOfFin]⟩)
      (fun e _ ↦ ?_)
    rw [hoeffdingKernel_def]
    refine Finset.sum_bij (fun J _ ↦ J.image e)
      (fun J _ ↦ Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.subset_univ J)))
      (fun J₁ _ J₂ _ hEq ↦ by
        ext r; have := Finset.ext_iff.mp hEq (e r)
        simpa [Finset.mem_image, e.injective.eq_iff] using this)
      (fun T hT ↦ ⟨Finset.univ.filter fun r ↦ e r ∈ T,
        Finset.mem_powerset.mpr (Finset.subset_univ _), by
          ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ hr, fun hu ↦ ?_⟩
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hT hu)
          exact ⟨r, hr.symm ▸ hu, hr⟩⟩)
      (fun J _ ↦ by
        rw [Finset.card_image_of_injective J e.injective]
        congr 1
        exact hoeffdingBlend_integral_eq_subsetProj (Nat.lt_succ_iff.mp j.2) hh_sym X e J)
  have hswap : ∀ j : Fin (ℓ + 1),
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (j.1 + 1),
          ∑ T ∈ A.powerset, (-1 : ℝ) ^ ((j.1 + 1) - T.card) * subsetProj μ h X T =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ≤ ℓ + 1),
          if T.card ≤ j.1 + 1 then
            ((n - T.card).choose ((j.1 + 1) - T.card) : ℝ) *
              ((-1 : ℝ) ^ ((j.1 + 1) - T.card) * subsetProj μ h X T)
          else 0 := fun j ↦ by
    have h1 : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard (j.1 + 1),
        ∑ T ∈ A.powerset, (-1 : ℝ) ^ ((j.1 + 1) - T.card) * subsetProj μ h X T =
          ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ≤ ℓ + 1),
            if T ⊆ A then (-1 : ℝ) ^ ((j.1 + 1) - T.card) * subsetProj μ h X T else 0 :=
      fun A hA ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext T
        simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hTA ↦ ⟨(Finset.card_le_card hTA).trans
          ((Finset.mem_powersetCard.mp hA).2 ▸ Nat.succ_le_of_lt j.2), hTA⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases hTj : T.card ≤ j.1 + 1
    · simp only [hTj, ↓reduceIte, card_superset_powersetCard_of_le T hTj]
    · have hempty : ((Finset.univ : Finset (Fin n)).powersetCard (j.1 + 1) |>.filter
          fun A ↦ T ⊆ A) = ∅ := Finset.filter_eq_empty_iff.mpr fun A hA hTA ↦
        hTj ((Finset.card_le_card hTA).trans_eq (Finset.mem_powersetCard.mp hA).2)
      simp [hTj, hempty]
  simp_rw [hinner, hswap, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun T hT ↦
    hoeffding_coeff_eval hn (subsetProj μ h X T) (Finset.mem_filter.mp hT).2]
  let U := Finset.univ.filter (fun T : Finset (Fin n) ↦ T.card ≤ ℓ + 1)
  have hmem_empty : (∅ : Finset (Fin n)) ∈ U := by simp [U]
  rw [← Finset.add_sum_erase U _ hmem_empty]
  have hempty_val : (if (∅ : Finset (Fin n)).card = 0 then -subsetProj μ h X ∅
      else if (∅ : Finset (Fin n)).card = ℓ + 1 then
        ((n.choose (ℓ + 1) : ℝ)⁻¹) * subsetProj μ h X ∅
      else 0) = -(∫ y, h y ∂(Measure.pi fun _ ↦ μ)) := by
    simp [subsetProj]
  have hrest : (∑ T ∈ U.erase ∅,
      if T.card = 0 then -subsetProj μ h X T
      else if T.card = ℓ + 1 then ((n.choose (ℓ + 1) : ℝ)⁻¹) * subsetProj μ h X T
      else 0) = ((n.choose (ℓ + 1) : ℝ)⁻¹) * ∑ e : Fin (ℓ + 1) ↪o Fin n, h (X ∘ e) := by
    have hsimp : ∀ T ∈ U.erase ∅,
        (if T.card = 0 then -subsetProj μ h X T
         else if T.card = ℓ + 1 then ((n.choose (ℓ + 1) : ℝ)⁻¹) * subsetProj μ h X T
         else 0) =
        if T.card = ℓ + 1 then ((n.choose (ℓ + 1) : ℝ)⁻¹) * subsetProj μ h X T else 0 :=
      fun T hT ↦ by
        have hne : T.card ≠ 0 :=
          Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hT).1)
        simp [hne]
    rw [Finset.sum_congr rfl hsimp, ← Finset.sum_filter, Finset.mul_sum]
    have hfilt : (U.erase ∅).filter (fun T : Finset (Fin n) ↦ T.card = ℓ + 1) =
        (Finset.univ : Finset (Fin n)).powersetCard (ℓ + 1) := by
      ext T
      simp only [U, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
        Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨fun h0 ↦ by rw [h0] at h; simp at h, h.le⟩, h⟩⟩
    rw [hfilt]
    refine (Finset.sum_bij (s := (Finset.univ : Finset (Fin (ℓ + 1) ↪o Fin n)))
      (fun e _ ↦ Finset.univ.image e)
      (fun e _ ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]⟩)
      (fun _ _ _ _ hEq ↦ orderEmb_image_injective hEq)
      (fun T hT ↦ ⟨T.orderEmbOfFin (Finset.mem_powersetCard.mp hT).2, Finset.mem_univ _, by
        rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Finset.range_orderEmbOfFin]⟩)
      (fun e _ ↦ by rw [subsetProj_image_orderEmb_eq])).symm
  rw [hempty_val, hrest, ← Finset.mul_sum]; ring

end HoeffdingDecomposition

end Papers.arxiv_2504_03427
