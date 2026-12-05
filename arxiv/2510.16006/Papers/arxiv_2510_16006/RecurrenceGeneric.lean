module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Kozyreva, V. V. Ryzhikov, "Generic
   extensions are recurrent for aperiodic probability automorphisms", arXiv:2510.16006,
   https://arxiv.org/abs/2510.16006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Papers.arxiv_2510_16006.CohomologyDensity
public import Papers.arxiv_2510_16006.RecurrenceGDelta

import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Density and Baire Genericity of Recurrent Skew-Product Extensions

This module formalizes Section 3 (Lemma 3, Theorem 2, and Theorem 1) and the ergodic corollary
in Section 1 of Kozyreva and Ryzhikov (`arXiv:2510.16006`, `kr.tex`):
1. **Density of recurrent extensions** (`dense_recurrentExtensionsOn`,
   `lemma_3_dense_recurrentExtensions`): for an aperiodic measure-algebra automorphism
   `S : MeasureAlgebraAut μ` on a standard probability space `(Ω, μ)` and any measurable set `A`
   with `0 < μ A`, the classes `Rec(S, A)` and `Rec(S)` are dense in `Ext(S)`.
2. **Baire genericity of recurrence** (`theorem_2_recurrentOn_generic`,
   `theorem_1_recurrent_generic`): combining density with the $G_\delta$ property from
   `Papers.«arxiv-2510.16006».RecurrenceGDelta`, both `Rec(S, A)` and `Rec(S)` are generic (contain
   a dense $G_\delta$ subset) in `Ext(S)`.
3. **Ergodic automorphisms** (`isAperiodic_of_ergodic`, `theorem_1_recurrent_generic_of_ergodic`,
   `theorem_2_recurrentOn_generic_of_ergodic`): every ergodic measure-preserving transformation on
   an atomless standard probability space induces an aperiodic measure-algebra automorphism, so
   generic extensions of ergodic automorphisms are recurrent.

## Main declarations

- `Papers.«arxiv-2510.16006».dense_recurrentExtensionsOn`: density of
  `recurrentExtensionsOn a s S A` in `↥(MeasureAlgebraAut.skewExtensions S)` for `0 < μ A`.
- `Papers.«arxiv-2510.16006».lemma_3_dense_recurrentExtensions`: Lemma 3 of the paper —
  `Dense (recurrentExtensions a s S)` in `↥(MeasureAlgebraAut.skewExtensions S)`.
- `Papers.«arxiv-2510.16006».theorem_2_recurrentOn_generic`: Theorem 2 of the paper —
  `IsGeneric (recurrentExtensionsOn a s S A)` for any measurable set `A` with `0 < μ A`.
- `Papers.«arxiv-2510.16006».theorem_1_recurrent_generic`: Theorem 1 of the paper —
  `IsGeneric (recurrentExtensions a s S)`.
- `Papers.«arxiv-2510.16006».isAperiodic_of_ergodic`: an ergodic automorphism of an atomless
  standard probability space is aperiodic.
- `Papers.«arxiv-2510.16006».theorem_1_recurrent_generic_of_ergodic`,
  `Papers.«arxiv-2510.16006».theorem_2_recurrentOn_generic_of_ergodic`: generic recurrence of
  skew-product extensions over an ergodic automorphism.

## Source correspondence

`kr.tex` (`arXiv:2510.16006`):
- Section 1 (`kr.tex:95`): `isAperiodic_of_ergodic`,
  `theorem_1_recurrent_generic_of_ergodic`, `theorem_2_recurrentOn_generic_of_ergodic`.
- Section 1, Theorem 1 (`kr.tex:103`): `theorem_1_recurrent_generic`,
  `theorem_1_recurrent_nonempty`.
- Section 3, Lemma 3 (`kr.tex:166-179`): `lemma_3_dense_recurrentExtensions`.
- Section 3, Theorem 2 (`kr.tex:190-196`): `dense_recurrentExtensionsOn`,
  `theorem_2_recurrentOn_generic`, `theorem_2_recurrentOn_nonempty`.
-/

public section

namespace Papers.arxiv_2510_16006

open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal symmDiff Topology

section RecurrenceDensityProof

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

private noncomputable def verticalConjProdHomOne (S : MeasureAlgebraAut μ)
    {σ : Ω → MeasureAlgebraAut μ} (hσ : Measurable σ) :
    ↥(MeasureAlgebraAut.skewExtensions S) :=
  ⟨(MeasureAlgebraAut.skewProdAut 1 σ hσ)⁻¹ * MeasureAlgebraAut.prodHom S 1 *
      MeasureAlgebraAut.skewProdAut 1 σ hσ,
    MeasureAlgebraAut.conj_mem_skewExtensions
      (MeasureAlgebraAut.prodHom_mem_skewExtensions S 1)
      (MeasureAlgebraAut.skewProdAut_mem_skewExtensions 1 σ hσ)⟩

private theorem verticalConjProdHomOne_coe (S : MeasureAlgebraAut μ)
    {σ : Ω → MeasureAlgebraAut μ} (hσ : Measurable σ) :
    (verticalConjProdHomOne S hσ : MeasureAlgebraAut (μ.prod μ)) =
      MeasureAlgebraAut.skewProdAut S
        (fun x ↦ (σ (baseRealization S x))⁻¹ * 1 * σ x)
        (((hσ.comp (measurePreserving_baseRealization S).measurable).inv.mul
          measurable_const).mul hσ) := by
  dsimp only [verticalConjProdHomOne]
  rw [← MeasureAlgebraAut.skewProdAut_one_eq_prodHom S]
  exact MeasureAlgebraAut.skewProdAut_conj_of_realization
    (baseRealization S) (baseRealizationInv S)
    (measurePreserving_baseRealization S) (measurePreserving_baseRealizationInv S)
    (baseRealizationInv_comp_ae S) (baseRealization_comp_inv_ae S)
    (baseRealization_alg S)

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
private lemma skewCocycle_one (s : Ω → Ω) (x : Ω) (n : ℕ) :
    MeasureAlgebraAut.skewCocycle s (1 : Ω → MeasureAlgebraAut μ) x n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MeasureAlgebraAut.skewCocycle_succ, ih]
    simp

private lemma simple_verticalConjProdHomOne_mem_recurrentExtensionsOn
    (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ} {s : Ω → Ω}
    (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    {A : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < μ A)
    (B : ℕ → Set Ω) (hB_meas : ∀ k, MeasurableSet (B k)) (hB_cov : (⋃ k, B k) = univ)
    (g : ℕ → MeasureAlgebraAut μ) {σ : Ω → MeasureAlgebraAut μ} (hσ : Measurable σ)
    (hσ_eq : ∀ k, ∀ x ∈ B k, σ x = g k) :
    verticalConjProdHomOne S hσ ∈ recurrentExtensionsOn a s S A := by
  let s₀ : Ω → Ω := baseRealization S
  have hs₀ : MeasurePreserving s₀ μ μ := measurePreserving_baseRealization S
  have hs₀_alg := baseRealization_alg S
  let τ₁ : Ω → MeasureAlgebraAut μ := fun x ↦ (σ (s₀ x))⁻¹ * 1 * σ x
  have hτ₁ : Measurable τ₁ :=
    ((hσ.comp hs₀.measurable).inv.mul measurable_const).mul hσ
  have hR_sub : verticalConjProdHomOne S hσ =
      ⟨MeasureAlgebraAut.skewProdAut S τ₁ hτ₁,
        MeasureAlgebraAut.skewProdAut_mem_skewExtensions S τ₁ hτ₁⟩ :=
    Subtype.ext (verticalConjProdHomOne_coe S hσ)
  have hex_k : ∃ k : ℕ, 0 < μ (A ∩ B k) := by
    by_contra! hzero
    have hnull : μ (⋃ k : ℕ, A ∩ B k) = 0 :=
      measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hzero k)
    rw [← inter_iUnion, hB_cov, inter_univ] at hnull
    exact hA_pos.ne' hnull
  obtain ⟨k, hk_pos⟩ := hex_k
  let E : Set Ω := A ∩ B k
  have hE : MeasurableSet E := hA.inter (hB_meas k)
  rw [mem_recurrentExtensionsOn_iff]
  intro m hm N
  simp_rw [measure_recurrenceFiberSet_congr_realization a hs hs₀ hs_alg hs₀_alg]
  obtain ⟨n, hnN, hne⟩ :=
    hs₀.conservative.exists_gt_measure_inter_ne_zero hE.nullMeasurableSet hk_pos.ne' N
  refine ⟨n, hnN, ?_⟩
  have hae : ∀ᵐ x ∂μ,
      extensionCocycle s₀ (verticalConjProdHomOne S hσ) x n = (σ (s₀^[n] x))⁻¹ * 1 * σ x := by
    rw [hR_sub]
    filter_upwards [extensionCocycle_skewProdAut_ae hs₀ τ₁ hτ₁ n] with x hx
    rw [hx, MeasureAlgebraAut.skewCocycle_coboundary]
    rw [show MeasureAlgebraAut.skewCocycle s₀ (fun _ ↦ 1) x n = 1 from skewCocycle_one s₀ x n]
  have hmono : μ (E ∩ s₀^[n] ⁻¹' E) ≤
      μ (recurrenceFiberSet a s₀ m n (verticalConjProdHomOne S hσ) A) := by
    refine measure_mono_ae ?_
    filter_upwards [hae] with x hx hmem
    rcases hmem with ⟨⟨hxA, hxB⟩, hsnE⟩
    rw [mem_recurrenceFiberSet_iff]
    refine ⟨hxA, ?_⟩
    rw [hx, hσ_eq k x hxB, hσ_eq k (s₀^[n] x) hsnE.2]
    have hid : (g k)⁻¹ * (1 : MeasureAlgebraAut μ) * g k = 1 := by group
    rw [hid, MeasureAlgebraAut.halmosDist_self]
    positivity
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hmono

private lemma inf_symmDiff_inf_le_right {α : Type*} [BooleanAlgebra α] (u v₁ v₂ : α) :
    (u ⊓ v₁) ∆ (u ⊓ v₂) ≤ v₁ ∆ v₂ := by
  rw [symmDiff_def, symmDiff_def, sup_le_iff]
  refine ⟨?_, ?_⟩
  · rw [sdiff_inf, sup_le_iff]
    refine ⟨?_, (sdiff_le_sdiff_right inf_le_right).trans le_sup_left⟩
    calc (u ⊓ v₁) \ u ≤ u \ u := sdiff_le_sdiff_right inf_le_left
      _ = ⊥ := sdiff_self
      _ ≤ v₁ ∆ v₂ := bot_le
  · rw [sdiff_inf, sup_le_iff]
    refine ⟨?_, (sdiff_le_sdiff_right inf_le_right).trans le_sup_right⟩
    calc (u ⊓ v₂) \ u ≤ u \ u := sdiff_le_sdiff_right inf_le_left
      _ = ⊥ := sdiff_self
      _ ≤ v₁ ∆ v₂ := bot_le

omit [StandardBorelSpace Ω] in
private lemma dist_sup_le_measureAlgebra {ν : Measure (Ω × Ω)} [IsFiniteMeasure ν]
    (x₁ x₂ y₁ y₂ : MeasureAlgebra ν) :
    dist (x₁ ⊔ y₁) (x₂ ⊔ y₂) ≤ dist x₁ x₂ + dist y₁ y₂ := by
  have hsub : (x₁ ⊔ y₁) ∆ (x₂ ⊔ y₂) ≤ (x₁ ∆ x₂) ⊔ (y₁ ∆ y₂) := by
    rw [symmDiff_def, sup_le_iff, sdiff_le_iff, sdiff_le_iff]
    refine ⟨sup_le ?_ ?_, sup_le ?_ ?_⟩
    · exact (le_symmDiff_sup_right x₁ x₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_right y₁ y₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
    · exact (le_symmDiff_sup_left x₁ x₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_left y₁ y₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have h1 := MeasureAlgebra.measure_mono hsub
  have h2 : ((x₁ ∆ x₂) ⊔ (y₁ ∆ y₂)).measure ≤ (x₁ ∆ x₂).measure + (y₁ ∆ y₂).measure :=
    le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (x₁ ∆ x₂) (y₁ ∆ y₂)).le
  have hf1 : (x₁ ∆ x₂).measure ≠ ∞ := by
    induction (x₁ ∆ x₂) using MeasureAlgebra.ind with | _ A _ =>
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top ν A
  have hf2 : (y₁ ∆ y₂).measure ≠ ∞ := by
    induction (y₁ ∆ y₂) using MeasureAlgebra.ind with | _ B _ =>
    rw [MeasureAlgebra.measure_mk]; exact measure_ne_top ν B
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (h1.trans h2)

private lemma tendsto_verticalConjProdHomOne_rect (S : MeasureAlgebraAut μ)
    {σ : ℕ → Ω → MeasureAlgebraAut μ} (hσ : ∀ M, Measurable (σ M))
    {τ : Ω → MeasureAlgebraAut μ} (hτ : Measurable τ)
    (hσ_tendsto : ∀ x : Ω, Tendsto (fun M ↦ σ M x) atTop (𝓝 (τ x)))
    (A₀ B₀ : Set Ω) (hA₀ : MeasurableSet A₀) (hB₀ : MeasurableSet B₀) :
    Tendsto (fun M ↦ dist
        ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (A₀ ×ˢ B₀) (hA₀.prod hB₀)))
        ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (A₀ ×ˢ B₀) (hA₀.prod hB₀))))
      atTop (𝓝 0) := by
  let s₀ : Ω → Ω := baseRealization S
  have hs₀ : MeasurePreserving s₀ μ μ := measurePreserving_baseRealization S
  let τM : ℕ → Ω → MeasureAlgebraAut μ := fun M x ↦ (σ M (s₀ x))⁻¹ * 1 * σ M x
  have hτM : ∀ M, Measurable (τM M) := fun M ↦
    (((hσ M).comp hs₀.measurable).inv.mul measurable_const).mul (hσ M)
  let τ₀ : Ω → MeasureAlgebraAut μ := fun x ↦ (τ (s₀ x))⁻¹ * 1 * τ x
  have hτ₀ : Measurable τ₀ :=
    ((hτ.comp hs₀.measurable).inv.mul measurable_const).mul hτ
  let b : MeasureAlgebra μ := MeasureAlgebra.mk μ B₀ hB₀
  have hle : ∀ M : ℕ, dist
      ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ))
        (MeasureAlgebra.mk (μ.prod μ) (A₀ ×ˢ B₀) (hA₀.prod hB₀)))
      ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ))
        (MeasureAlgebra.mk (μ.prod μ) (A₀ ×ˢ B₀) (hA₀.prod hB₀))) ≤
      ∫ x, dist (τM M x b) (τ₀ x b) ∂μ := by
    intro M
    rw [verticalConjProdHomOne_coe, verticalConjProdHomOne_coe,
      ← MeasureAlgebra.fstProd_inf_sndProd μ A₀ B₀ hA₀ hB₀,
      MeasureAlgebraAut.map_inf, MeasureAlgebraAut.map_inf,
      MeasureAlgebraAut.skewProdAut_fstProd, MeasureAlgebraAut.skewProdAut_fstProd]
    have hdist_le : dist
        (MeasureAlgebra.fstProd μ (S (MeasureAlgebra.mk μ A₀ hA₀)) ⊓
          MeasureAlgebraAut.skewProdAut S (τM M) (hτM M) (MeasureAlgebra.sndProd μ b))
        (MeasureAlgebra.fstProd μ (S (MeasureAlgebra.mk μ A₀ hA₀)) ⊓
          MeasureAlgebraAut.skewProdAut S τ₀ hτ₀ (MeasureAlgebra.sndProd μ b)) ≤
        dist (MeasureAlgebraAut.skewProdAut S (τM M) (hτM M) (MeasureAlgebra.sndProd μ b))
          (MeasureAlgebraAut.skewProdAut S τ₀ hτ₀ (MeasureAlgebra.sndProd μ b)) := by
      rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
      have hfin : (MeasureAlgebraAut.skewProdAut S (τM M) (hτM M) (MeasureAlgebra.sndProd μ b) ∆
          MeasureAlgebraAut.skewProdAut S τ₀ hτ₀ (MeasureAlgebra.sndProd μ b)).measure ≠ ∞ := by
        induction (MeasureAlgebraAut.skewProdAut S (τM M) (hτM M) (MeasureAlgebra.sndProd μ b) ∆
          MeasureAlgebraAut.skewProdAut S τ₀ hτ₀ (MeasureAlgebra.sndProd μ b)) using
          MeasureAlgebra.ind with
        | _ E _ => rw [MeasureAlgebra.measure_mk]; exact measure_ne_top (μ.prod μ) E
      exact ENNReal.toReal_mono hfin
        (MeasureAlgebra.measure_mono (inf_symmDiff_inf_le_right _ _ _))
    refine hdist_le.trans ?_
    rw [← MeasureAlgebraAut.integral_dist_skewProdAut_sndProd S (τM M) τ₀ (hτM M) hτ₀ b]
  have hint_tendsto :
      Tendsto (fun M ↦ ∫ x, dist (τM M x b) (τ₀ x b) ∂μ) atTop (𝓝 0) := by
    have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun M x ↦ dist (τM M x b) (τ₀ x b)) (f := fun _ ↦ (0 : ℝ))
      (bound := fun _ ↦ (1 : ℝ))
      (F_measurable := fun M ↦ by
        let _ : MeasurableSpace (MeasureAlgebra μ) := borel (MeasureAlgebra μ)
        have : BorelSpace (MeasureAlgebra μ) := ⟨rfl⟩
        exact (continuous_dist.measurable.comp
          (((MeasureAlgebraAut.continuous_eval b).measurable.comp (hτM M)).prodMk
            ((MeasureAlgebraAut.continuous_eval b).measurable.comp hτ₀))).aestronglyMeasurable)
      (h_bound := fun M ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg dist_nonneg, MeasureAlgebra.dist_eq]
        calc ((τM M x b ∆ τ₀ x b).measure).toReal
            ≤ (μ univ).toReal := ENNReal.toReal_mono (measure_ne_top μ univ)
                ((MeasureAlgebra.measure_mono le_top).trans MeasureAlgebra.measure_top.le)
          _ = 1 := by simp)
      (bound_integrable := integrable_const (1 : ℝ))
      (h_lim := Eventually.of_forall fun x ↦ by
        have h1 : Tendsto (fun M ↦ τM M x) atTop (𝓝 (τ₀ x)) :=
          (((hσ_tendsto (s₀ x)).inv.mul tendsto_const_nhds).mul (hσ_tendsto x))
        have h2 : Tendsto (fun M ↦ dist (τM M x b) (τ₀ x b)) atTop
            (𝓝 (dist (τ₀ x b) (τ₀ x b))) :=
          (((MeasureAlgebraAut.continuous_eval b).tendsto (τ₀ x)).comp h1).dist
            tendsto_const_nhds
        simpa using h2)
    simpa using hdom
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hint_tendsto
    (fun _ ↦ dist_nonneg) hle

private lemma tendsto_verticalConjProdHomOne_finset_rect (S : MeasureAlgebraAut μ)
    {σ : ℕ → Ω → MeasureAlgebraAut μ} (hσ : ∀ M, Measurable (σ M))
    {τ : Ω → MeasureAlgebraAut μ} (hτ : Measurable τ)
    (hσ_tendsto : ∀ x : Ω, Tendsto (fun M ↦ σ M x) atTop (𝓝 (τ x)))
    {L : ℕ} (A₀ B₀ : Fin L → Set Ω) (hA₀ : ∀ ℓ, MeasurableSet (A₀ ℓ))
    (hB₀ : ∀ ℓ, MeasurableSet (B₀ ℓ)) :
    Tendsto (fun M ↦ dist
        ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A₀ ℓ ×ˢ B₀ ℓ)
            (MeasurableSet.iUnion fun ℓ ↦ (hA₀ ℓ).prod (hB₀ ℓ))))
        ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A₀ ℓ ×ˢ B₀ ℓ)
            (MeasurableSet.iUnion fun ℓ ↦ (hA₀ ℓ).prod (hB₀ ℓ)))))
      atTop (𝓝 0) := by
  induction L with
  | zero =>
    simp only [iUnion_of_empty, MeasureAlgebra.mk_empty, MeasureAlgebraAut.map_bot, dist_self,
      tendsto_const_nhds]
  | succ L ih =>
    have hU_eq : (⋃ ℓ : Fin (L + 1), A₀ ℓ ×ˢ B₀ ℓ) =
        (⋃ ℓ : Fin L, A₀ ℓ.castSucc ×ˢ B₀ ℓ.castSucc) ∪ (A₀ (Fin.last L) ×ˢ B₀ (Fin.last L)) := by
      ext p
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
    have hU_meas1 : MeasurableSet (⋃ ℓ : Fin L, A₀ ℓ.castSucc ×ˢ B₀ ℓ.castSucc) :=
      MeasurableSet.iUnion fun ℓ ↦ (hA₀ ℓ.castSucc).prod (hB₀ ℓ.castSucc)
    have hU_meas2 : MeasurableSet (A₀ (Fin.last L) ×ˢ B₀ (Fin.last L)) :=
      (hA₀ (Fin.last L)).prod (hB₀ (Fin.last L))
    have hmk_eq : MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin (L + 1), A₀ ℓ ×ˢ B₀ ℓ)
          (MeasurableSet.iUnion fun ℓ ↦ (hA₀ ℓ).prod (hB₀ ℓ)) =
        MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A₀ ℓ.castSucc ×ˢ B₀ ℓ.castSucc) hU_meas1 ⊔
          MeasureAlgebra.mk (μ.prod μ) (A₀ (Fin.last L) ×ˢ B₀ (Fin.last L)) hU_meas2 := by
      rw [← MeasureAlgebra.mk_union, MeasureAlgebra.mk_eq_mk_iff, hU_eq, symmDiff_self]
      exact measure_empty
    have hsum_tendsto : Tendsto (fun M ↦
        dist ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A₀ ℓ.castSucc ×ˢ B₀ ℓ.castSucc) hU_meas1))
          ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A₀ ℓ.castSucc ×ˢ B₀ ℓ.castSucc) hU_meas1)) +
        dist ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (A₀ (Fin.last L) ×ˢ B₀ (Fin.last L)) hU_meas2))
          ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ))
          (MeasureAlgebra.mk (μ.prod μ) (A₀ (Fin.last L) ×ˢ B₀ (Fin.last L)) hU_meas2)))
        atTop (𝓝 0) := by
      simpa using (ih (fun ℓ ↦ A₀ ℓ.castSucc) (fun ℓ ↦ B₀ ℓ.castSucc)
        (fun ℓ ↦ hA₀ ℓ.castSucc) (fun ℓ ↦ hB₀ ℓ.castSucc)).add
        (tendsto_verticalConjProdHomOne_rect S hσ hτ hσ_tendsto
          (A₀ (Fin.last L)) (B₀ (Fin.last L)) (hA₀ (Fin.last L)) (hB₀ (Fin.last L)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tendsto
      (fun _ ↦ dist_nonneg) (fun M ↦ ?_)
    rw [hmk_eq, MeasureAlgebraAut.map_sup, MeasureAlgebraAut.map_sup]
    exact dist_sup_le_measureAlgebra _ _ _ _

private lemma tendsto_verticalConjProdHomOne_apply (S : MeasureAlgebraAut μ)
    {σ : ℕ → Ω → MeasureAlgebraAut μ} (hσ : ∀ M, Measurable (σ M))
    {τ : Ω → MeasureAlgebraAut μ} (hτ : Measurable τ)
    (hσ_tendsto : ∀ x : Ω, Tendsto (fun M ↦ σ M x) atTop (𝓝 (τ x)))
    (q : MeasureAlgebra (μ.prod μ)) :
    Tendsto (fun M ↦
        (verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) q)
      atTop (𝓝 ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨L, A₀, B₀, hA₀, hB₀, hqU⟩ :=
    exists_finset_rect_dist_lt q (show 0 < ε / 3 by positivity)
  let U := MeasureAlgebra.mk (μ.prod μ) (⋃ ℓ : Fin L, A₀ ℓ ×ˢ B₀ ℓ)
    (MeasurableSet.iUnion fun ℓ ↦ (hA₀ ℓ).prod (hB₀ ℓ))
  have hev : ∀ᶠ M in atTop,
      dist ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) U)
        ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) U) < ε / 3 :=
    (tendsto_verticalConjProdHomOne_finset_rect S hσ hτ hσ_tendsto A₀ B₀ hA₀ hB₀).eventually
      (gt_mem_nhds (by positivity))
  filter_upwards [hev] with M hM
  have h1 : dist ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) q)
      ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) U) < ε / 3 := by
    rw [(verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)).dist_apply]
    exact hqU
  have h3 : dist ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) U)
      ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) q) < ε / 3 := by
    rw [(verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)).dist_apply, dist_comm]
    exact hqU
  calc dist ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) q)
        ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) q)
      ≤ dist ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) q)
          ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) U) +
        dist ((verticalConjProdHomOne S (hσ M) : MeasureAlgebraAut (μ.prod μ)) U)
          ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) U) +
        dist ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) U)
          ((verticalConjProdHomOne S hτ : MeasureAlgebraAut (μ.prod μ)) q) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 hM) h3
    _ = ε := by ring

omit [StandardBorelSpace Ω] in
private lemma isOpen_halmosDist_lt (b_alg : ℕ → MeasureAlgebra μ) (hb_alg : DenseRange b_alg)
    (Φ₀ : MeasureAlgebraAut μ) (r : ℝ) :
    IsOpen {Ψ : MeasureAlgebraAut μ | MeasureAlgebraAut.halmosDist b_alg Ψ Φ₀ < r} := by
  have hcont : Continuous (fun Ψ : MeasureAlgebraAut μ ↦
      MeasureAlgebraAut.halmosDist b_alg Ψ Φ₀) :=
    Continuous.comp
      (f := fun Ψ : MeasureAlgebraAut μ ↦ (Ψ, Φ₀))
      (g := fun p : MeasureAlgebraAut μ × MeasureAlgebraAut μ ↦
        MeasureAlgebraAut.halmosDist b_alg p.1 p.2)
      (MeasureAlgebraAut.continuous_halmosDist hb_alg)
      (continuous_id.prodMk continuous_const)
  exact isOpen_lt hcont continuous_const

private lemma trivialCohomologyClass_subset_closure_recurrentExtensionsOn_of_denseSeq
    (a b_alg : ℕ → MeasureAlgebra μ) (hb_alg : DenseRange b_alg)
    {S : MeasureAlgebraAut μ} {s : Ω → Ω}
    (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    {A : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    trivialCohomologyClass S ⊆ closure (recurrentExtensionsOn a s S A) := by
  intro R₀ hR₀
  rw [mem_trivialCohomologyClass_iff, isCohomologous_iff_inv_conj] at hR₀
  rcases hR₀ with ⟨J₀, hJ₀, hR₀_eq⟩
  obtain ⟨τ, hτ, rfl⟩ := MeasureAlgebraAut.exists_fiberAut_of_mem_skewExtensions hJ₀
  have hR₀_sub : R₀ = verticalConjProdHomOne S hτ := Subtype.ext hR₀_eq
  have : Nonempty (MeasureAlgebraAut μ) := ⟨1⟩
  obtain ⟨g, hg⟩ := TopologicalSpace.exists_dense_seq (MeasureAlgebraAut μ)
  let V : ℕ → ℕ → Set (MeasureAlgebraAut μ) := fun M k ↦
    {Ψ : MeasureAlgebraAut μ | MeasureAlgebraAut.halmosDist b_alg Ψ (g k) < (1 : ℝ) / (M + 1)}
  have hV_open : ∀ M k, IsOpen (V M k) := fun M k ↦
    isOpen_halmosDist_lt b_alg hb_alg (g k) ((1 : ℝ) / (M + 1))
  let U : ℕ → ℕ → Set Ω := fun M k ↦ τ ⁻¹' (V M k)
  have hU_meas : ∀ M k, MeasurableSet (U M k) := fun M k ↦ hτ (hV_open M k).measurableSet
  have hU_cov : ∀ M, (⋃ k : ℕ, U M k) = univ := fun M ↦ by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, U, V, mem_preimage, mem_ofPred_eq]
    have hopen : IsOpen {Ψ : MeasureAlgebraAut μ |
        MeasureAlgebraAut.halmosDist b_alg Ψ (τ x) < (1 : ℝ) / (M + 1)} :=
      isOpen_halmosDist_lt b_alg hb_alg (τ x) ((1 : ℝ) / (M + 1))
    have hne : ({Ψ : MeasureAlgebraAut μ |
        MeasureAlgebraAut.halmosDist b_alg Ψ (τ x) < (1 : ℝ) / (M + 1)}).Nonempty :=
      ⟨τ x, by simp only [mem_ofPred_eq, MeasureAlgebraAut.halmosDist_self]; positivity⟩
    obtain ⟨k, hk⟩ := hg.exists_mem_open hopen hne
    refine ⟨k, ?_⟩
    rw [MeasureAlgebraAut.halmosDist_comm]
    exact hk
  let B : ℕ → ℕ → Set Ω := fun M ↦ disjointed (U M)
  have hB_meas : ∀ M k, MeasurableSet (B M k) := fun M k ↦ MeasurableSet.disjointed (hU_meas M) k
  have hB_disj : ∀ M, Pairwise (Disjoint on B M) := fun M ↦ disjoint_disjointed (U M)
  have hB_cov : ∀ M, (⋃ k : ℕ, B M k) = univ := fun M ↦ iUnion_disjointed.trans (hU_cov M)
  classical
  let idx : ℕ → Ω → ℕ := fun M x ↦ Nat.find (mem_iUnion.mp ((hB_cov M).symm ▸ mem_univ x))
  let σ : ℕ → Ω → MeasureAlgebraAut μ := fun M x ↦ g (idx M x)
  have hσ_mem : ∀ M x, x ∈ B M (idx M x) := fun M x ↦
    Nat.find_spec (mem_iUnion.mp ((hB_cov M).symm ▸ mem_univ x))
  have hσ_eq : ∀ M k, ∀ x ∈ B M k, σ M x = g k := by
    intro M k x hx
    have hidx : idx M x = k := by
      by_contra hne
      exact (hB_disj M hne).le_bot ⟨hσ_mem M x, hx⟩
    simp only [σ, hidx]
  have hσ_meas : ∀ M, Measurable (σ M) := by
    intro M V hV
    have hpre : σ M ⁻¹' V = ⋃ k : ℕ, (B M k ∩ {x : Ω | g k ∈ V}) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun hx ↦ ⟨idx M x, hσ_mem M x, hx⟩, fun ⟨k, hxk, hgk⟩ ↦ ?_⟩
      rwa [hσ_eq M k x hxk]
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ (hB_meas M k).inter ?_
    by_cases hgk : g k ∈ V <;> simp [hgk]
  have hσ_tendsto : ∀ x : Ω, Tendsto (fun M ↦ σ M x) atTop (𝓝 (τ x)) := by
    intro x
    rw [MeasureAlgebraAut.tendsto_iff_tendsto_halmosDist hb_alg]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun M ↦ MeasureAlgebraAut.halmosDist_nonneg b_alg _ _) (fun M ↦ ?_)
    have hsub : x ∈ U M (idx M x) := disjointed_subset (U M) (idx M x) (hσ_mem M x)
    rw [MeasureAlgebraAut.halmosDist_comm]
    exact le_of_lt hsub
  have hR_tendsto : Tendsto (fun M ↦ verticalConjProdHomOne S (hσ_meas M)) atTop (𝓝 R₀) := by
    rw [hR₀_sub, tendsto_subtype_rng, MeasureAlgebraAut.isInducing_coeFn.tendsto_nhds_iff,
      tendsto_pi_nhds]
    exact tendsto_verticalConjProdHomOne_apply S hσ_meas hτ hσ_tendsto
  refine mem_closure_of_tendsto hR_tendsto (Eventually.of_forall fun M ↦ ?_)
  exact simple_verticalConjProdHomOne_mem_recurrentExtensionsOn a hs hs_alg hA hA_pos
    (B M) (hB_meas M) (hB_cov M) g (hσ_meas M) (hσ_eq M)

/-- Relative density of recurrent skew-product extensions (`arXiv:2510.16006`, Section 3,
proof of Theorem 2): for an aperiodic measure-algebra automorphism `S : MeasureAlgebraAut μ` on a
standard probability space `(Ω, μ)` and any measurable set `A` with `0 < μ A`, the class
`recurrentExtensionsOn a s S A` (`Rec(S, A)`) is dense in `skewExtensions S`. -/
theorem dense_recurrentExtensionsOn (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    [MeasureAlgebraAut.IsAperiodic S]
    {A : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    Dense (recurrentExtensionsOn a s S A) := by
  rw [dense_iff_closure_eq]
  refine Subset.antisymm (subset_univ _) ?_
  rw [← (lemma_1_dense_trivialCohomologyClass S).closure_eq]
  exact closure_minimal
    (trivialCohomologyClass_subset_closure_recurrentExtensionsOn_of_denseSeq
      a (denseSeq (MeasureAlgebra μ)) (denseRange_denseSeq (MeasureAlgebra μ))
      hs hs_alg hA hA_pos)
    isClosed_closure

/-- **Lemma 3** (`arXiv:2510.16006`, Section 3): For an aperiodic measure-algebra automorphism
`S : MeasureAlgebraAut μ` on a standard probability space `(Ω, μ)`, the class
`recurrentExtensions a s S` (`Rec(S)`) of recurrent skew-product extensions of `S` is dense in
`skewExtensions S`. -/
theorem lemma_3_dense_recurrentExtensions (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    [MeasureAlgebraAut.IsAperiodic S] :
    Dense (recurrentExtensions a s S) :=
  recurrentExtensions_eq_recurrentExtensionsOn_univ a s S ▸
    dense_recurrentExtensionsOn a hs hs_alg MeasurableSet.univ (by simp)

/-- **Theorem 2** (`arXiv:2510.16006`, Section 3): For an aperiodic measure-algebra automorphism
`S : MeasureAlgebraAut μ` on a standard probability space `(Ω, μ)` and any measurable set `A` of
positive measure, the class `recurrentExtensionsOn a s S A` (`Rec(S, A)`) of extensions of `S`
recurrent on `A` is generic (contains a dense $G_\delta$ subset) in `skewExtensions S`. -/
theorem theorem_2_recurrentOn_generic (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    [MeasureAlgebraAut.IsAperiodic S]
    {A : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    IsGeneric (recurrentExtensionsOn a s S A) :=
  isGeneric_of_isGδ_of_dense
    (isGδ_recurrentExtensionsOn a hs hs_alg hA)
    (dense_recurrentExtensionsOn a hs hs_alg hA hA_pos)

/-- **Theorem 1** (`arXiv:2510.16006`, Section 1): For an aperiodic measure-algebra automorphism
`S : MeasureAlgebraAut μ` on a standard probability space `(Ω, μ)`, the class
`recurrentExtensions a s S` (`Rec(S)`) of recurrent skew-product extensions of `S` is generic
(contains a dense $G_\delta$ subset) in `skewExtensions S`. -/
theorem theorem_1_recurrent_generic (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    [MeasureAlgebraAut.IsAperiodic S] :
    IsGeneric (recurrentExtensions a s S) :=
  isGeneric_of_isGδ_of_dense
    (lemma_2_isGδ_recurrentExtensions a hs hs_alg)
    (lemma_3_dense_recurrentExtensions a hs hs_alg)

/-- Nonemptiness of `Rec(S, A)` for an aperiodic automorphism `S` and a positive-measure set `A`,
deduced from Baire genericity in the Polish space `skewExtensions S`. -/
theorem theorem_2_recurrentOn_nonempty (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    [MeasureAlgebraAut.IsAperiodic S]
    {A : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    (recurrentExtensionsOn a s S A).Nonempty := by
  have : Nonempty ↥(MeasureAlgebraAut.skewExtensions S) :=
    ⟨⟨MeasureAlgebraAut.prodHom S 1, MeasureAlgebraAut.prodHom_mem_skewExtensions S 1⟩⟩
  exact (theorem_2_recurrentOn_generic a hs hs_alg hA hA_pos).nonempty

/-- Nonemptiness of `Rec(S)` for an aperiodic automorphism `S`, deduced from Baire genericity in
the Polish space `skewExtensions S`. -/
theorem theorem_1_recurrent_nonempty (a : ℕ → MeasureAlgebra μ) {S : MeasureAlgebraAut μ}
    {s : Ω → Ω} (hs : MeasurePreserving s μ μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    [MeasureAlgebraAut.IsAperiodic S] :
    (recurrentExtensions a s S).Nonempty := by
  have : Nonempty ↥(MeasureAlgebraAut.skewExtensions S) :=
    ⟨⟨MeasureAlgebraAut.prodHom S 1, MeasureAlgebraAut.prodHom_mem_skewExtensions S 1⟩⟩
  exact (theorem_1_recurrent_generic a hs hs_alg).nonempty

private lemma isAperiodic_point_of_ergodic [NullSingletonClass μ] {s : Ω → Ω}
    (hs : Ergodic s μ) : MeasureTheory.IsAperiodic s μ := by
  refine (MeasureTheory.isAperiodic_iff).mpr ?_
  have hunion : {x : Ω | ∃ n : ℕ, 1 ≤ n ∧ s^[n] x = x} =
      ⋃ n : ℕ, {x : Ω | 1 ≤ n ∧ s^[n] x = x} := by
    ext x
    simp
  rw [hunion]
  refine measure_iUnion_null fun n ↦ ?_
  by_cases hn : 1 ≤ n
  · have hset : {x : Ω | 1 ≤ n ∧ s^[n] x = x} = {x : Ω | s^[n] x = x} := by
      ext x
      simp [hn]
    rw [hset]
    let P : Set Ω := {x : Ω | s^[n] x = x}
    have hP : MeasurableSet P := measurableSet_eq_fun (hs.measurable.iterate n) measurable_id
    have hP_sub : P ⊆ s ⁻¹' P := fun x hx ↦ by
      simp only [P, mem_preimage, mem_ofPred_eq] at hx ⊢
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx]
    rcases hs.ae_empty_or_univ_of_ae_le_preimage hP.nullMeasurableSet
        (Eventually.of_forall fun x hx ↦ hP_sub hx) with h0 | huniv
    · exact (measure_congr h0).trans measure_empty
    · exfalso
      let t : ℝ≥0∞ := (1 : ℝ≥0∞) / (2 * (n : ℝ≥0∞))
      have h2n_ne_top : (2 : ℝ≥0∞) * (n : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)
      have ht_pos : 0 < t := ENNReal.div_pos one_ne_zero h2n_ne_top
      have h1_le_2n : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) * (n : ℝ≥0∞) := by
        have hn' : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := Nat.one_le_cast.mpr hn
        calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul 1).symm
          _ ≤ 2 * (n : ℝ≥0∞) := mul_le_mul' (by norm_num) hn'
      have ht_le : t ≤ μ univ := by
        rw [measure_univ]
        exact ENNReal.div_le_of_le_mul (by simpa using h1_le_2n)
      obtain ⟨B, _, hB, hμB⟩ := MeasureTheory.Measure.exists_subset_measure_eq_of_nullSingleton
        μ MeasurableSet.univ (measure_ne_top μ univ) ht_le
      let U : Set Ω := ⋃ k : Fin n, s^[k.1] ⁻¹' B
      have hU : MeasurableSet U :=
        MeasurableSet.iUnion fun k : Fin n ↦ (hs.measurable.iterate k.1) hB
      have hU_inv : s ⁻¹' U =ᵐ[μ] U := by
        filter_upwards [huniv] with x hx
        have hxn : s^[n] x = x := by simpa [P] using hx
        simp only [U, mem_preimage, mem_iUnion]
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
        · rw [← Function.iterate_succ_apply] at hk
          by_cases hkn : k.1 + 1 < n
          · exact ⟨⟨k.1 + 1, hkn⟩, hk⟩
          · have hkeq : k.1 + 1 = n := by omega
            refine ⟨⟨0, hn⟩, ?_⟩
            simpa [hxn, hkeq] using hk
        · by_cases hj0 : j.1 = 0
          · refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ?_⟩
            rw [← Function.iterate_succ_apply]
            dsimp only [Nat.succ_eq_add_one]
            rw [Nat.sub_add_cancel hn, hxn]
            simpa [hj0] using hj
          · refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
            rw [← Function.iterate_succ_apply]
            dsimp only [Nat.succ_eq_add_one]
            rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
            exact hj
      rcases hs.toPreErgodic.prob_eq_zero_or_one hU.nullMeasurableSet hU_inv with hU0 | hU1
      · have hBU : B ⊆ U := subset_iUnion_of_subset ⟨0, hn⟩ (by simp)
        have hle0 : t ≤ 0 := hμB ▸ hU0 ▸ measure_mono hBU
        exact (not_lt_of_ge hle0) ht_pos
      · have hU_le : μ U ≤ ∑ k : Fin n, μ (s^[k.1] ⁻¹' B) :=
          measure_iUnion_fintype_le μ _
        have hterm : ∀ k : Fin n, μ (s^[k.1] ⁻¹' B) = t := fun k ↦ by
          rw [(hs.toMeasurePreserving.iterate k.1).measure_preimage hB.nullMeasurableSet, hμB]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hU_le
        rw [hU1] at hU_le
        have h2le1 : (2 : ℝ≥0∞) ≤ 1 := by
          calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one 2).symm
            _ ≤ 2 * ((n : ℝ≥0∞) * t) := mul_le_mul_right hU_le 2
            _ = (2 * (n : ℝ≥0∞)) * t := by ring
            _ = 1 := ENNReal.mul_div_cancel'
                (fun h ↦ absurd h (by positivity)) (fun h ↦ absurd h h2n_ne_top)
        exact absurd h2le1 (by norm_num)
  · have hempty : {x : Ω | 1 ≤ n ∧ s^[n] x = x} = ∅ := by
      ext x
      simp [hn]
    rw [hempty, measure_empty]

/-- An ergodic measure-preserving transformation `s` on an atomless standard probability space
induces an aperiodic measure-algebra automorphism `S` (`arXiv:2510.16006`, Section 1). -/
theorem isAperiodic_of_ergodic [NullSingletonClass μ] {S : MeasureAlgebraAut μ} {s : Ω → Ω}
    (hs : Ergodic s μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB)) :
    MeasureAlgebraAut.IsAperiodic S := by
  have : MeasureTheory.IsAperiodic s μ := isAperiodic_point_of_ergodic hs
  have hs_eq : s =ᵐ[μ] baseRealization S := by
    refine ae_eq_of_forall_preimage_ae_eq fun B hB ↦ ?_
    rw [← measure_symmDiff_eq_zero_iff,
      ← MeasureAlgebra.mk_eq_mk_iff (hA := hs.measurable hB)
        (hB := (measurePreserving_baseRealization S).measurable hB),
      hs_alg B hB, baseRealization_alg S B hB]
  have hs_inv_eq : baseRealizationInv S ∘ s =ᵐ[μ] baseRealizationInv S ∘ baseRealization S :=
    hs_eq.mono fun x hx ↦ congrArg (baseRealizationInv S) hx
  have hST : baseRealizationInv S ∘ s =ᵐ[μ] id :=
    hs_inv_eq.trans (baseRealizationInv_comp_ae S)
  have hTS : s ∘ baseRealizationInv S =ᵐ[μ] id :=
    ((measurePreserving_baseRealizationInv S).quasiMeasurePreserving.ae_eq_comp hs_eq).trans
      (baseRealization_comp_inv_ae S)
  exact MeasureTheory.MeasureAlgebraAut.IsAperiodic.of_realization S
    hs.toMeasurePreserving (measurePreserving_baseRealizationInv S) hST hTS hs_alg

/-- Corollary of **Theorem 1** (`arXiv:2510.16006`, Section 1): For an ergodic measure-algebra
automorphism `S : MeasureAlgebraAut μ` on an atomless standard probability space `(Ω, μ)`, the
class `recurrentExtensions a s S` (`Rec(S)`) of recurrent skew-product extensions of `S` is
generic in `skewExtensions S`. -/
theorem theorem_1_recurrent_generic_of_ergodic [NullSingletonClass μ] (a : ℕ → MeasureAlgebra μ)
    {S : MeasureAlgebraAut μ} {s : Ω → Ω} (hs : Ergodic s μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB)) :
    IsGeneric (recurrentExtensions a s S) := by
  have : MeasureAlgebraAut.IsAperiodic S := isAperiodic_of_ergodic hs hs_alg
  exact theorem_1_recurrent_generic a hs.toMeasurePreserving hs_alg

/-- Corollary of **Theorem 2** (`arXiv:2510.16006`, Section 1 and Section 3): For an ergodic
measure-algebra automorphism `S : MeasureAlgebraAut μ` on an atomless standard probability space
`(Ω, μ)` and any measurable set `A` with `0 < μ A`, the class `recurrentExtensionsOn a s S A`
(`Rec(S, A)`) is generic in `skewExtensions S`. -/
theorem theorem_2_recurrentOn_generic_of_ergodic [NullSingletonClass μ] (a : ℕ → MeasureAlgebra μ)
    {S : MeasureAlgebraAut μ} {s : Ω → Ω} (hs : Ergodic s μ)
    (hs_alg : ∀ (B : Set Ω) (hB : MeasurableSet B),
      MeasureAlgebra.mk μ (s ⁻¹' B) (hs.measurable hB) = S (MeasureAlgebra.mk μ B hB))
    {A : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    IsGeneric (recurrentExtensionsOn a s S A) := by
  have : MeasureAlgebraAut.IsAperiodic S := isAperiodic_of_ergodic hs hs_alg
  exact theorem_2_recurrentOn_generic a hs.toMeasurePreserving hs_alg hA hA_pos

end RecurrenceDensityProof

end Papers.arxiv_2510_16006

end
