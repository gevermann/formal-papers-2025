module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2511_02123.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Posterior Sampling Disintegration, Kernel Measurability, and Regret Decomposition

Measure-theoretic posterior-sampling disintegration (`HasCondDistrib`), regular conditional
distribution bridge (`ProbabilityTheory.condDistrib`), joint measurability of the `FGTS-VA`
exponential-weights posterior kernel (`fgtsVaPosterior`), and pointwise and expected Bellman-error
minus feel-good trajectory regret decompositions (Section 6 and Appendix B, Eq. (B.3)) from Xuheng
Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.hasCondDistrib_condDistrib`: bridge from Mathlib's regular
  conditional distribution `ProbabilityTheory.condDistrib` to `HasCondDistrib`.
* `Papers.arxiv_2511_02123.integral_eq_integral_of_hasCondDistrib`: double-expectation
  disintegration identity $\mathbb{E}[g(\omega, Y(\omega))] =
  \mathbb{E}[\int g(\omega, y)\,\kappa(\omega)(\mathrm{d}y)]$ and integrability under
  `HasCondDistrib`.
* `Papers.arxiv_2511_02123.measurable_prod_of_fintype`,
  `Papers.arxiv_2511_02123.measurable_fgtsVaCenteredPotential_uncurry`,
  `Papers.arxiv_2511_02123.measurable_fgtsVaPosterior_apply`: joint product measurability on
  finite classes and history-filtration measurability of the `FGTS-VA` posterior kernel.
* `Papers.arxiv_2511_02123.banditRegret_eq_sum_bellman_sub_feelGood`,
  `Papers.arxiv_2511_02123.banditRegret_le_of_genDecouplingCoeff`,
  `Papers.arxiv_2511_02123.integral_banditRegret_le_of_hasCondDistrib`,
  `Papers.arxiv_2511_02123.banditRegret_eq_zero_of_genDecouplingCoeff_le_zero`: pointwise and
  expected trajectory regret decompositions via Bellman error, feel-good exploration, and the
  generalized decoupling coefficient.

## Source correspondence

* `camera_ready.tex`:
  * Section 4, Algorithm 1 & Eq. (4.1) (`\label{alg:FGTSVA}`,
    lines 297–315): `hasCondDistrib_condDistrib`, `measurable_fgtsVaPosterior_apply`.
  * Section 6 (lines 398–403): `banditRegret_eq_sum_bellman_sub_feelGood`.
  * Appendix B, Eq. (B.3) (`\label{eq:regret_decomp}`, lines 631–641):
    `integral_eq_integral_of_hasCondDistrib`, `banditRegret_le_of_genDecouplingCoeff`,
    `integral_banditRegret_le_of_hasCondDistrib`,
    `banditRegret_eq_zero_of_genDecouplingCoeff_le_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Sub-Sigma-Algebra Carrier and Finite-Sum Helpers -/

section Helpers

private structure HistCarrier {Ω : Type*} (_H : MeasurableSpace Ω) where
  val : Ω

private instance instMeasurableSpaceHistCarrier {Ω : Type*} (H : MeasurableSpace Ω) :
    MeasurableSpace (HistCarrier H) :=
  MeasurableSpace.map HistCarrier.mk H

private def toHist {Ω : Type*} (H : MeasurableSpace Ω) (ω : Ω) : HistCarrier H := ⟨ω⟩

private def ofHist {Ω : Type*} {H : MeasurableSpace Ω} (x : HistCarrier H) : Ω := x.val

private lemma measurable_toHist {Ω : Type*} {mΩ H : MeasurableSpace Ω} (hH : H ≤ mΩ) :
    @Measurable Ω (HistCarrier H) mΩ inferInstance (toHist H) :=
  fun _ hs ↦ hH _ hs

private lemma prodMk_measurable_aux {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ (f x, g x)) :=
  hf.prodMk hg

private lemma map_apply_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f) s = μ (f ⁻¹' s) :=
  Measure.map_apply hf hs

private lemma measurable_hist_mono {Ω : Type*} {M₁ M₂ : MeasurableSpace Ω} (hM : M₁ ≤ M₂) :
    Measurable (fun u : HistCarrier M₂ ↦ toHist M₁ (ofHist u)) :=
  fun _ hs ↦ hM _ hs

private lemma measurable_ofHist_prod {Ω β : Type*} (H : MeasurableSpace Ω)
    [mβ : MeasurableSpace β] :
    @Measurable (HistCarrier H × β) (Ω × β) inferInstance (H.prod mβ)
      (fun p ↦ (ofHist p.1, p.2)) :=
  @prodMk_measurable_aux (HistCarrier H × β) Ω β inferInstance H mβ
    (fun p ↦ ofHist p.1) (fun p ↦ p.2)
    (fun s hs ↦ show MeasurableSet (Prod.fst ⁻¹' (ofHist ⁻¹' s)) from measurable_fst hs)
    measurable_snd

private lemma measurable_toHist_prod {Ω β : Type*} (H : MeasurableSpace Ω)
    [mβ : MeasurableSpace β] :
    @Measurable (Ω × β) (HistCarrier H × β) (H.prod mβ) inferInstance
      (fun p ↦ (toHist H p.1, p.2)) :=
  @prodMk_measurable_aux (Ω × β) (HistCarrier H) β (H.prod mβ) inferInstance mβ
    (fun p ↦ toHist H p.1) (fun p ↦ p.2)
    (fun s hs ↦ @measurable_fst Ω β H mβ (toHist H ⁻¹' s) hs) (@measurable_snd Ω β H mβ)

private lemma measurable_hist_prod_iff {Ω β γ : Type*} (M : MeasurableSpace Ω)
    [mβ : MeasurableSpace β] [MeasurableSpace γ] {f : Ω × β → γ} :
    @Measurable (Ω × β) γ (M.prod mβ) _ f ↔
      Measurable (fun p : HistCarrier M × β ↦ f (ofHist p.1, p.2)) :=
  ⟨fun hf ↦ @Measurable.comp _ (Ω × β) γ inferInstance (M.prod mβ) _
      f _ hf (measurable_ofHist_prod M),
   fun hf ↦ @Measurable.comp (Ω × β) (HistCarrier M × β) γ (M.prod mβ) inferInstance _
      (fun p ↦ f (ofHist p.1, p.2)) (fun p ↦ (toHist M p.1, p.2)) hf (measurable_toHist_prod M)⟩

private lemma integrable_and_integral_finset_sum {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P ∧
      ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨hint_s, heq_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hint_a : Integrable (g a) P := hg a (Finset.mem_insert_self a s)
    have hfn : (fun ω ↦ ∑ i ∈ insert a s, g i ω) = fun ω ↦ g a ω + ∑ i ∈ s, g i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact ⟨hint_a.add hint_s, (integral_add hint_a hint_s).trans (by rw [heq_s])⟩

private lemma integrable_and_integral_map_aux {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} {φ : Ω → β} (hφ : Measurable φ) {f : β → ℝ}
    (hf : Integrable f (P.map φ)) :
    Integrable (f ∘ φ) P ∧ ∫ ω, f (φ ω) ∂P = ∫ y, f y ∂(P.map φ) :=
  ⟨(integrable_map_measure hf.aestronglyMeasurable hφ.aemeasurable).mp hf,
   (integral_map hφ.aemeasurable hf.aestronglyMeasurable).symm⟩

end Helpers

/-! ### Double-Expectation Disintegration for `HasCondDistrib` and `condDistrib` Bridge -/

section Disintegration

/-- Regular conditional probability distributions constructed via `ProbabilityTheory.condDistrib`
satisfy `HasCondDistrib` with respect to the pullback `σ`-algebra `MeasurableSpace.comap X mγ`. -/
theorem hasCondDistrib_condDistrib {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [mγ : MeasurableSpace γ]
    (μ : Measure α) [IsFiniteMeasure μ] {X : α → γ} (hX : Measurable X)
    {Y : α → β} (hY : Measurable Y) :
    HasCondDistrib (MeasurableSpace.comap X mγ) Y
      (fun a ↦ ProbabilityTheory.condDistrib Y X μ (X a)) μ := by
  rw [hasCondDistrib_iff]
  refine ⟨hY, fun A hA B hB ↦ ?_⟩
  exact (ProbabilityTheory.setLIntegral_condDistrib_of_measurableSet
    hX hY.aemeasurable hB hA).symm

/-- **Double-Expectation Disintegration for `HasCondDistrib`**: if `Y : Ω → β` has conditional
distribution `κ : Ω → Measure β` given a sub-`σ`-algebra `H ≤ mΩ` under a probability measure `P`,
where `κ` is a pointwise probability measure with `H`-measurable evaluations, then for every
bounded `(H.prod mβ)`-measurable function `g : Ω → β → ℝ`, both `ω ↦ g ω (Y ω)` and
`ω ↦ ∫ y, g ω y ∂(κ ω)` are `P`-integrable and their `P`-expectations coincide. -/
theorem integral_eq_integral_of_hasCondDistrib {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    (H : MeasurableSpace Ω) (hH : H ≤ mΩ) {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    [mβ : MeasurableSpace β] {Y : Ω → β} {κ : Ω → Measure β}
    (hprob : ∀ ω, IsProbabilityMeasure (κ ω))
    (hcond : HasCondDistrib H Y κ P)
    (hκ_meas : ∀ B : Set β, MeasurableSet B → Measurable[H] (fun ω ↦ κ ω B))
    {g : Ω → β → ℝ}
    (hg_meas : @Measurable (Ω × β) ℝ (H.prod mβ) _ (Function.uncurry g))
    (hg_bd : ∃ M : ℝ, ∀ ω y, |g ω y| ≤ M) :
    Integrable (fun ω ↦ g ω (Y ω)) P ∧
      Integrable (fun ω ↦ ∫ y, g ω y ∂(κ ω)) P ∧
      ∫ ω, g ω (Y ω) ∂P = ∫ ω, (∫ y, g ω y ∂(κ ω)) ∂P := by
  rw [hasCondDistrib_iff] at hcond
  obtain ⟨hY, hcond_eq⟩ := hcond
  obtain ⟨M, hM⟩ := hg_bd
  have h_toHist : @Measurable Ω (HistCarrier H) mΩ inferInstance (toHist H) :=
    measurable_toHist hH
  let P_H : Measure (HistCarrier H) := @Measure.map Ω (HistCarrier H) mΩ inferInstance (toHist H) P
  have hP_H_prob : IsProbabilityMeasure P_H :=
    (@Measure.isProbabilityMeasure_map_iff Ω (HistCarrier H) mΩ inferInstance P (toHist H)
      h_toHist.aemeasurable).mpr inferInstance
  let κ_H : Kernel (HistCarrier H) β :=
    ⟨fun x ↦ κ (ofHist x), Measure.measurable_of_measurable_coe _ fun B hB ↦ hκ_meas B hB⟩
  have hκ_H_markov : IsMarkovKernel κ_H := ⟨fun x ↦ hprob (ofHist x)⟩
  let φ : Ω → HistCarrier H × β := fun ω ↦ (toHist H ω, Y ω)
  have hφ : @Measurable Ω (HistCarrier H × β) mΩ inferInstance φ :=
    @prodMk_measurable_aux Ω (HistCarrier H) β mΩ inferInstance mβ _ _ h_toHist hY
  let P_φ : Measure (HistCarrier H × β) :=
    @Measure.map Ω (HistCarrier H × β) mΩ inferInstance φ P
  have hφ_prob : IsProbabilityMeasure P_φ :=
    (@Measure.isProbabilityMeasure_map_iff Ω (HistCarrier H × β) mΩ inferInstance P φ
      hφ.aemeasurable).mpr inferInstance
  have hmap_eq : P_φ = P_H ⊗ₘ κ_H := by
    refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
    rw [show P_φ (s ×ˢ t) = P (φ ⁻¹' (s ×ˢ t)) from
        @map_apply_aux Ω (HistCarrier H × β) mΩ inferInstance P φ hφ _ (hs.prod ht),
      Measure.compProd_apply_prod hs ht,
      @setLIntegral_map Ω (HistCarrier H) mΩ inferInstance P _ (toHist H) s hs
        (Kernel.measurable_coe κ_H ht) h_toHist]
    exact hcond_eq hs ht
  let g_H : HistCarrier H × β → ℝ := fun p ↦ g (ofHist p.1) p.2
  have hg_H_sm : StronglyMeasurable g_H :=
    ((measurable_hist_prod_iff H).mp hg_meas).stronglyMeasurable
  have hint_prod : Integrable g_H (P_H ⊗ₘ κ_H) := by
    refine (integrable_const (max M 0)).mono' hg_H_sm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (hM (ofHist p.1) p.2).trans (le_max_left M 0)
  obtain ⟨hint_comp, h1⟩ :=
    integrable_and_integral_map_aux (mΩ := mΩ) (P := P) hφ (hmap_eq ▸ hint_prod)
  let F_H : HistCarrier H → ℝ := fun x ↦ ∫ y, g_H (x, y) ∂(κ_H x)
  have hint_inner_H : Integrable F_H P_H := by
    simpa [F_H] using hint_prod.integral_compProd
  obtain ⟨hint_outer, h2⟩ :=
    integrable_and_integral_map_aux (mΩ := mΩ) (P := P) h_toHist hint_inner_H
  refine ⟨hint_comp, hint_outer, ?_⟩
  exact h1.trans ((congrArg (fun ν ↦ ∫ y, g_H y ∂ν) hmap_eq).trans
    ((Measure.integral_compProd hint_prod).trans h2.symm))

end Disintegration

/-! ### Product Measurability and `fgtsVaPosterior` Kernel Measurability -/

section PosteriorMeasurability

/-- Monotonicity of product measurability in the first factor: if `M₁ ≤ M₂`, then any function
measurable with respect to `M₁.prod mβ` is measurable with respect to `M₂.prod mβ`. -/
theorem measurable_prod_mono_left {Ω β γ : Type*} {M₁ M₂ : MeasurableSpace Ω} (hM : M₁ ≤ M₂)
    [mβ : MeasurableSpace β] [MeasurableSpace γ] {f : Ω × β → γ}
    (hf : @Measurable (Ω × β) γ (M₁.prod mβ) _ f) :
    @Measurable (Ω × β) γ (M₂.prod mβ) _ f := by
  rw [measurable_hist_prod_iff] at hf ⊢
  exact hf.comp (((measurable_hist_mono hM).comp measurable_fst).prodMk measurable_snd)

/-- On a finite second factor `[Finite β] [MeasurableSingletonClass β]`, coordinatewise
`M`-measurability of `ω ↦ g ω b` for every `b : β` implies joint `(M.prod mβ)`-measurability of
`Function.uncurry g`. -/
theorem measurable_prod_of_fintype {Ω β : Type*} (M : MeasurableSpace Ω)
    [mβ : MeasurableSpace β] [Finite β] [MeasurableSingletonClass β] {g : Ω → β → ℝ}
    (hg : ∀ b : β, Measurable[M] (fun ω ↦ g ω b)) :
    @Measurable (Ω × β) ℝ (M.prod mβ) _ (Function.uncurry g) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rw [measurable_hist_prod_iff]
  dsimp only [Function.uncurry]
  have heq : (fun p : HistCarrier M × β ↦ g (ofHist p.1) p.2) =
      fun p ↦ ∑ b : β, ({b} : Set β).indicator (fun _ ↦ (1 : ℝ)) p.2 * g (ofHist p.1) b := by
    ext p; simp [Set.indicator_apply]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun b _ ↦ ?_
  exact ((measurable_const.indicator (measurableSet_singleton b)).comp measurable_snd).mul
    ((show Measurable (fun x : HistCarrier M ↦ g (ofHist x) b) from hg b).comp measurable_fst)

/-- Evaluation slice measurability: if `(ω, f) ↦ f.1 (x ω, a ω)` is `(M.prod mℱ)`-measurable, then
`ω ↦ f.1 (x ω, a ω)` is `M`-measurable for each fixed `f : ℱ`. -/
theorem measurable_eval_of_prod {𝒳 𝒜 Ω : Type*} (M : MeasurableSpace Ω)
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] {x : Ω → 𝒳} {a : Ω → 𝒜}
    (hf_M : @Measurable (Ω × ℱ) ℝ (M.prod mℱ) _ (fun p ↦ p.2.1 (x p.1, a p.1))) (f : ℱ) :
    Measurable[M] (fun ω ↦ f.1 (x ω, a ω)) :=
  ((measurable_hist_prod_iff M).mp hf_M).comp (measurable_id.prodMk measurable_const)

/-- Supremum-reward slice measurability: if `(ω, f) ↦ maxActReward (actSet (x ω)) f.1 (x ω)` is
`(M.prod mℱ)`-measurable, then `ω ↦ maxActReward (actSet (x ω)) f.1 (x ω)` is `M`-measurable for
each fixed `f : ℱ`. -/
theorem measurable_maxActReward_of_prod {𝒳 𝒜 Ω : Type*} (M : MeasurableSpace Ω)
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ] {actSet : 𝒳 → Set 𝒜} {x : Ω → 𝒳}
    (hmax_M : @Measurable (Ω × ℱ) ℝ (M.prod mℱ) _
      (fun p ↦ maxActReward (actSet (x p.1)) p.2.1 (x p.1))) (f : ℱ) :
    Measurable[M] (fun ω ↦ maxActReward (actSet (x ω)) f.1 (x ω)) :=
  ((measurable_hist_prod_iff M).mp hmax_M).comp (measurable_id.prodMk measurable_const)

/-- Joint `(H_t.prod mℱ)`-measurability of `fgtsVaCenteredPotential` from `H_t`-measurability of
past rewards and `(H_t.prod mℱ)`-measurability of past evaluations and step-`t` action-set
suprema. -/
theorem measurable_fgtsVaCenteredPotential_uncurry {𝒳 𝒜 Ω : Type*}
    (H_t : MeasurableSpace Ω) {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T)
    (hr_H : ∀ s : Fin t.1, Measurable[H_t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_H : ∀ s : Fin t.1, @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_H : @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1))) :
    @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (Function.uncurry (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t)) := by
  rw [measurable_hist_prod_iff]
  simp_rw [Function.uncurry, fgtsVaCenteredPotential_def, sqLossDiff_def, feelGoodTerm_def]
  have hsum : Measurable (fun p : HistCarrier H_t × ℱ ↦
      ∑ s : Fin t.1, invVarWeight alpha sigma s.1 *
        ((r ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1) -
            p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1),
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1))) ^ 2 -
          (r ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1) -
            f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1),
              a ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1))) ^ 2)) := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    let idx : Fin T := ⟨s.1, Nat.lt_trans s.2 t.2⟩
    have hr_s : Measurable (fun p : HistCarrier H_t × ℱ ↦ r idx (ofHist p.1)) :=
      (show Measurable (fun u : HistCarrier H_t ↦ r idx (ofHist u)) from hr_H s).comp
        measurable_fst
    have hf_s := (measurable_hist_prod_iff H_t).mp (hf_H s)
    have hfs_s := hf_s.comp
      (measurable_fst.prodMk (measurable_const : Measurable fun _ : HistCarrier H_t × ℱ ↦ f_star))
    exact (((hr_s.sub hf_s).pow_const 2).sub ((hr_s.sub hfs_s).pow_const 2)).const_mul _
  have hmax_p := (measurable_hist_prod_iff H_t).mp hmax_H
  have hmax_s := hmax_p.comp
    (measurable_fst.prodMk (measurable_const : Measurable fun _ : HistCarrier H_t × ℱ ↦ f_star))
  exact hsum.sub ((hmax_p.sub hmax_s).const_mul _)

/-- Ambient `(mΩ.prod mℱ)`-measurability of `fgtsVaCenteredPotential` deduced from `H_t ≤ mΩ`. -/
theorem measurable_fgtsVaCenteredPotential_uncurry_of_le {𝒳 𝒜 Ω : Type*}
    [mΩ : MeasurableSpace Ω] {H_t : MeasurableSpace Ω} (hH : H_t ≤ mΩ)
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T)
    (hr_H : ∀ s : Fin t.1, Measurable[H_t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_H : ∀ s : Fin t.1, @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_H : @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1))) :
    @Measurable (Ω × ℱ) ℝ (mΩ.prod mℱ) _
      (Function.uncurry (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t)) :=
  measurable_prod_mono_left hH
    (measurable_fgtsVaCenteredPotential_uncurry H_t f_star alpha c sigma actSet x a r t
      hr_H hf_H hmax_H)

/-- Pointwise `mℱ`-measurability of `f ↦ fgtsVaCenteredPotential ... ω f` for every `ω : Ω`. -/
theorem measurable_fgtsVaCenteredPotential_apply {𝒳 𝒜 Ω : Type*}
    (H_t : MeasurableSpace Ω) {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T)
    (hr_H : ∀ s : Fin t.1, Measurable[H_t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_H : ∀ s : Fin t.1, @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_H : @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (ω : Ω) :
    Measurable (fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω) :=
  ((measurable_hist_prod_iff H_t).mp
    (measurable_fgtsVaCenteredPotential_uncurry H_t f_star alpha c sigma actSet x a r t
      hr_H hf_H hmax_H)).comp ((measurable_const (a := toHist H_t ω)).prodMk measurable_id)

/-- `H_t`-measurability of the partition integral
`ω ↦ ∫ f : ℱ, exp (-fgtsVaCenteredPotential ... ω f) ∂p₀`. -/
theorem measurable_integral_exp_neg_centeredPotential {𝒳 𝒜 Ω : Type*}
    (H_t : MeasurableSpace Ω) {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    (p₀ : Measure ℱ) [IsProbabilityMeasure p₀]
    (f_star : ℱ) (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T)
    (hr_H : ∀ s : Fin t.1, Measurable[H_t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_H : ∀ s : Fin t.1, @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_H : @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1))) :
    Measurable[H_t] (fun ω ↦ ∫ f : ℱ,
      Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t ω f) ∂p₀) := by
  let k : HistCarrier H_t → ℱ → ℝ := fun u f ↦
    Real.exp (-fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t (ofHist u) f)
  have hk_sm : StronglyMeasurable (Function.uncurry k) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_hist_prod_iff H_t).mp
        (measurable_fgtsVaCenteredPotential_uncurry H_t f_star alpha c sigma actSet x a r t
          hr_H hf_H hmax_H)).neg).stronglyMeasurable
  exact (hk_sm.integral_prod_right (ν := p₀)).measurable

/-- **Kernel Measurability of `fgtsVaPosterior`**: if past rewards `r_s` (`s < t`) are
`H_t`-measurable and past evaluations `(ω, f) ↦ f(x_s(ω), a_s(ω))` together with the current
supremum reward `(ω, f) ↦ maxActReward (actSet t (x_t(ω))) f (x_t(ω))` are
`(H_t.prod mℱ)`-measurable, then `ω ↦ fgtsVaPosterior ... t ω B` is `H_t`-measurable for every
measurable subset `B ⊆ ℱ`. -/
theorem measurable_fgtsVaPosterior_apply {𝒳 𝒜 Ω : Type*} (H_t : MeasurableSpace Ω)
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    {p₀ : Measure ℱ} [IsProbabilityMeasure p₀]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    (alpha c : ℝ) (sigma : ℕ → ℝ) {T : ℕ}
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (r : Fin T → Ω → ℝ)
    (t : Fin T) (hact_ne : ∀ ω, (actSet t (x t ω)).Nonempty)
    (hr_H : ∀ s : Fin t.1, Measurable[H_t] (r ⟨s.1, Nat.lt_trans s.2 t.2⟩))
    (hf_H : ∀ s : Fin t.1, @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_H : @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    {B : Set ℱ} (hB : MeasurableSet B) :
    Measurable[H_t] (fun ω ↦ fgtsVaPosterior p₀ alpha c sigma actSet x a r t ω B) := by
  let U : Ω → ℱ → ℝ := fgtsVaCenteredPotential f_star alpha c sigma actSet x a r t
  have hU_ω : ∀ ω, Measurable (U ω) :=
    measurable_fgtsVaCenteredPotential_apply H_t f_star alpha c sigma actSet x a r t
      hr_H hf_H hmax_H
  let k : HistCarrier H_t → ℱ → ℝ := fun u f ↦ Real.exp (-1 * U (ofHist u) f)
  have hk_sm : StronglyMeasurable (Function.uncurry k) :=
    (Real.continuous_exp.measurable.comp
      (((measurable_hist_prod_iff H_t).mp
        (measurable_fgtsVaCenteredPotential_uncurry H_t f_star alpha c sigma actSet x a r t
          hr_H hf_H hmax_H)).const_mul (-1))).stronglyMeasurable
  have hnum : Measurable (fun u : HistCarrier H_t ↦ ∫ f in B, k u f ∂p₀) :=
    (hk_sm.integral_prod_right (ν := p₀.restrict B)).measurable
  have hden : Measurable (fun u : HistCarrier H_t ↦ ∫ f, k u f ∂p₀) :=
    (hk_sm.integral_prod_right (ν := p₀)).measurable
  have hquot : Measurable (fun u : HistCarrier H_t ↦
      ENNReal.ofReal ((∫ f in B, k u f ∂p₀) / (∫ f, k u f ∂p₀))) :=
    ENNReal.measurable_ofReal.comp (hnum.div hden)
  have heq : (fun u : HistCarrier H_t ↦
      fgtsVaPosterior p₀ alpha c sigma actSet x a r t (ofHist u) B) =
      fun u : HistCarrier H_t ↦
        ENNReal.ofReal ((∫ f in B, k u f ∂p₀) / (∫ f, k u f ∂p₀)) := by
    ext u
    rw [fgtsVaPosterior_eq_centered hℱ f_star alpha c sigma actSet x a r t (ofHist u)
      (hact_ne (ofHist u)) (hU_ω (ofHist u)).aemeasurable,
      InformationTheory.expWeightsUpdate_def,
      MeasureTheory.tilted_apply_eq_ofReal_integral' _ hB, integral_div]
  change Measurable (fun u : HistCarrier H_t ↦
    fgtsVaPosterior p₀ alpha c sigma actSet x a r t (ofHist u) B)
  rwa [heq]

/-- Joint `(H_t.prod mℱ)`-measurability of the step-`t` decoupled Bellman surrogate
`(ω, f) ↦ (γ / β_t) * ∑_{s < t} β_s * leastSqErr f f_star x_s(ω) a_s(ω) - feelGoodTerm_t(ω, f)`. -/
theorem measurable_leastSqErr_sub_feelGoodTerm_uncurry {𝒳 𝒜 Ω : Type*}
    (H_t : MeasurableSpace Ω) {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    (f_star : ℱ) (γ : ℝ) {T : ℕ} (β : Fin T → ℝ)
    (actSet : Fin T → 𝒳 → Set 𝒜) (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (t : Fin T)
    (hf_H : ∀ s : Fin t.1, @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_H : @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1))) :
    @Measurable (Ω × ℱ) ℝ (H_t.prod mℱ) _ (fun p ↦
      (γ / β t) * (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        leastSqErr p.2.1 f_star.1
          (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)
          (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)) -
      feelGoodTerm (actSet t (x t p.1)) p.2.1 f_star.1 (x t p.1)) := by
  rw [measurable_hist_prod_iff]
  simp_rw [leastSqErr_def, feelGoodTerm_def]
  have hsum : Measurable (fun p : HistCarrier H_t × ℱ ↦
      ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        (p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1),
            a ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1)) -
          f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1),
            a ⟨s.1, Nat.lt_trans s.2 t.2⟩ (ofHist p.1))) ^ 2) := by
    refine Finset.measurable_sum Finset.univ fun s _ ↦ ?_
    have hf_s := (measurable_hist_prod_iff H_t).mp (hf_H s)
    have hfs_s := hf_s.comp
      (measurable_fst.prodMk (measurable_const : Measurable fun _ : HistCarrier H_t × ℱ ↦ f_star))
    exact ((hf_s.sub hfs_s).pow_const 2).const_mul _
  have hmax_p := (measurable_hist_prod_iff H_t).mp hmax_H
  have hmax_s := hmax_p.comp
    (measurable_fst.prodMk (measurable_const : Measurable fun _ : HistCarrier H_t × ℱ ↦ f_star))
  exact (hsum.const_mul (γ / β t)).sub (hmax_p.sub hmax_s)

end PosteriorMeasurability

/-! ### Trajectory Regret Decomposition via Bellman Error and Decoupling Coefficient -/

section RegretDecomposition

variable {𝒳 𝒜 Ω : Type*}

/-- **Bellman-Minus-Feel-Good Regret Identity**: when each selected action
`a t ω ∈ actSet t (x t ω)` maximizes `b ↦ (f_samp t ω).1 (x t ω, b)` over `actSet t (x t ω)`,
cumulative regret decomposes as the sum of prediction (Bellman) errors
`(f_samp t ω)(x_t, a_t) - f_star(x_t, a_t)` minus centered feel-good exploration terms
`feelGoodTerm`. -/
theorem banditRegret_eq_sum_bellman_sub_feelGood {ℱ : Set (𝒳 × 𝒜 → ℝ)} (f_star : ℱ)
    {T : ℕ} (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (f_samp : Fin T → Ω → ℱ) (ω : Ω)
    (hopt : ∀ t : Fin T, a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω)) :
    banditRegret actSet f_star.1 x a ω =
      ∑ t : Fin T, (((f_samp t ω).1 (x t ω, a t ω) - f_star.1 (x t ω, a t ω)) -
        feelGoodTerm (actSet t (x t ω)) (f_samp t ω).1 f_star.1 (x t ω)) := by
  rw [banditRegret_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmax := maxActReward_eq_of_isMaxOn (hopt t).1 (hopt t).2
  rw [feelGoodTerm_def, hmax]
  ring

/-- **Trajectory Regret Upper Bound via Generalized Decoupling Coefficient**: for any
`[0, 1]`-bounded class `ℱ`, parameters `lam > 0`, `eps : ℝ`, `γ > 0`, weights `0 < β t ≤ eps`,
and greedy actions `a t ω` maximizing `f_samp t ω` on `actSet t (x t ω)`, cumulative trajectory
regret is bounded by the weighted historical squared errors minus `feelGoodTerm`, plus
`γ * lam * ∑ (1 / β t)` and `(1 + 1 / (4 * γ)) * genDecouplingCoeff ℱ lam eps T`. -/
theorem banditRegret_le_of_genDecouplingCoeff {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {T : ℕ} (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (f_samp : Fin T → Ω → ℱ)
    {lam eps γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {β : Fin T → ℝ} (hβ_pos : ∀ t, 0 < β t) (hβ_le : ∀ t, β t ≤ eps) (ω : Ω)
    (hopt : ∀ t : Fin T, a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω)) :
    banditRegret actSet f_star.1 x a ω ≤
      (∑ t : Fin T, ((γ / β t) *
        (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          leastSqErr (f_samp t ω).1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodTerm (actSet t (x t ω)) (f_samp t ω).1 f_star.1 (x t ω))) +
      γ * lam * (∑ t : Fin T, 1 / β t) +
      (1 + 1 / (4 * γ)) * genDecouplingCoeff ℱ lam eps T := by
  let Z : Fin T → 𝒳 × 𝒜 := fun t ↦ (x t ω, a t ω)
  have hdec := (isDecouplingBound_genDecouplingCoeffSeq hℱ hlam.le Z hβ_pos).2
    f_star.1 f_star.2 (fun t ↦ (f_samp t ω).1) (fun t ↦ (f_samp t ω).2) γ hγ
  have hdc_le := genDecouplingCoeffSeq_le_genDecouplingCoeff
    (Z := Z) hℱ hlam.le hβ_pos hβ_le
  have hfac_pos : 0 ≤ 1 + 1 / (4 * γ) := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left hdc_le hfac_pos
  rw [banditRegret_eq_sum_bellman_sub_feelGood f_star actSet x a f_samp ω hopt]
  conv_lhs => rw [Finset.sum_sub_distrib]
  conv_rhs => enter [1, 1]; rw [Finset.sum_sub_distrib]
  simp_rw [leastSqErr_def]
  change ∑ t : Fin T, ((f_samp t ω).1 (x t ω, a t ω) - f_star.1 (x t ω, a t ω)) ≤
    (∑ t : Fin T, (γ / β t) *
      ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        ((f_samp t ω).1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) -
          f_star.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) ^ 2) +
    γ * lam * (∑ t : Fin T, 1 / β t) +
    (1 + 1 / (4 * γ)) * genDecouplingCoeffSeq ℱ lam Z β at hdec
  linarith

/-- **Zero-Coefficient Regret Vanishing**: when `0 < T` and `genDecouplingCoeff ℱ lam eps T ≤ 0`
(`0 ≤ lam`, `0 < eps`), every function in `ℱ` agrees pointwise with `f_star`, so greedy actions
achieve identically zero cumulative regret. -/
theorem banditRegret_eq_zero_of_genDecouplingCoeff_le_zero {ℱ : Set (𝒳 × 𝒜 → ℝ)}
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {T : ℕ} (hT : 0 < T) (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜) (f_samp : Fin T → Ω → ℱ)
    {lam eps : ℝ} (hlam : 0 ≤ lam) (heps : 0 < eps)
    (hdc : genDecouplingCoeff ℱ lam eps T ≤ 0) (ω : Ω)
    (hopt : ∀ t : Fin T, a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω)) :
    banditRegret actSet f_star.1 x a ω = 0 := by
  rw [banditRegret_eq_sum_bellman_sub_feelGood f_star actSet x a f_samp ω hopt]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have hfn_eq : (f_samp t ω).1 = f_star.1 := by
    ext z
    exact eq_of_genDecouplingCoeff_le_zero hℱ hlam heps hT hdc (f_samp t ω).2 f_star.2 z
  rw [hfn_eq, sub_self, feelGoodTerm_self, sub_zero]

/-- **Expected Regret Decomposition under Posterior Sampling**: combining the trajectory decoupling
bound with `integral_eq_integral_of_hasCondDistrib` replaces each sampled function `f_samp t ω`
inside the decoupled Bellman-minus-feel-good sum by an inner integral over the posterior kernel
`κ t ω`. -/
theorem integral_banditRegret_le_of_hasCondDistrib [mΩ : MeasurableSpace Ω]
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {ℱ : Set (𝒳 × 𝒜 → ℝ)} [mℱ : MeasurableSpace ℱ]
    (hℱ : IsUnitIntervalBoundedClass ℱ) (f_star : ℱ)
    {T : ℕ} (H : Fin T → MeasurableSpace Ω) (hH : ∀ t, H t ≤ mΩ)
    (actSet : Fin T → 𝒳 → Set 𝒜)
    (x : Fin T → Ω → 𝒳) (a : Fin T → Ω → 𝒜)
    (f_samp : Fin T → Ω → ℱ) (κ : Fin T → Ω → Measure ℱ)
    (hact_ne : ∀ t ω, (actSet t (x t ω)).Nonempty)
    (hprob : ∀ t ω, IsProbabilityMeasure (κ t ω))
    (hcond : ∀ t, HasCondDistrib (H t) (f_samp t) (κ t) P)
    (hκ_meas : ∀ t (B : Set ℱ), MeasurableSet B → Measurable[H t] (fun ω ↦ κ t ω B))
    (hf_H : ∀ (t : Fin T) (s : Fin t.1), @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ p.2.1 (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1, a ⟨s.1, Nat.lt_trans s.2 t.2⟩ p.1)))
    (hmax_H : ∀ t : Fin T, @Measurable (Ω × ℱ) ℝ ((H t).prod mℱ) _
      (fun p ↦ maxActReward (actSet t (x t p.1)) p.2.1 (x t p.1)))
    (hreg_int : Integrable (banditRegret actSet f_star.1 x a) P)
    {lam eps γ : ℝ} (hlam : 0 < lam) (hγ : 0 < γ)
    {β : Fin T → ℝ} (hβ_pos : ∀ t, 0 < β t) (hβ_le : ∀ t, β t ≤ eps)
    (hopt : ∀ ω (t : Fin T), a t ω ∈ actSet t (x t ω) ∧
      IsMaxOn (fun b ↦ (f_samp t ω).1 (x t ω, b)) (actSet t (x t ω)) (a t ω)) :
    ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      (∑ t : Fin T, ∫ ω, (∫ f : ℱ, ((γ / β t) *
        (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
        feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)) ∂(κ t ω)) ∂P) +
      γ * lam * (∑ t : Fin T, 1 / β t) +
      (1 + 1 / (4 * γ)) * genDecouplingCoeff ℱ lam eps T := by
  let g : Fin T → Ω → ℱ → ℝ := fun t ω f ↦
    (γ / β t) * (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
      leastSqErr f.1 f_star.1
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
        (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)) -
    feelGoodTerm (actSet t (x t ω)) f.1 f_star.1 (x t ω)
  have hdis : ∀ t : Fin T,
      Integrable (fun ω ↦ g t ω (f_samp t ω)) P ∧
      Integrable (fun ω ↦ ∫ f, g t ω f ∂(κ t ω)) P ∧
      ∫ ω, g t ω (f_samp t ω) ∂P = ∫ ω, (∫ f, g t ω f ∂(κ t ω)) ∂P := by
    intro t
    refine integral_eq_integral_of_hasCondDistrib (P := P) (Y := f_samp t) (g := g t)
      (H t) (hH t) (hprob t) (hcond t) (hκ_meas t)
      (measurable_leastSqErr_sub_feelGoodTerm_uncurry (H t) f_star γ β actSet x a t
        (hf_H t) (hmax_H t)) ?_
    refine ⟨(γ / β t) * (∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩) + 1, fun ω f ↦ ?_⟩
    have h1 : |(γ / β t) * ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
        leastSqErr f.1 f_star.1
          (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
          (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)| ≤
        (γ / β t) * ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ := by
      have hnonneg : 0 ≤ (γ / β t) * ∑ s : Fin t.1, β ⟨s.1, Nat.lt_trans s.2 t.2⟩ *
          leastSqErr f.1 f_star.1
            (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
            (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) :=
        mul_nonneg (div_nonneg hγ.le (hβ_pos t).le)
          (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ_pos _).le (leastSqErr_nonneg _ _ _ _))
      rw [abs_of_nonneg hnonneg]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
        (div_nonneg hγ.le (hβ_pos t).le)
      have hls := leastSqErr_le_one hℱ f.2 f_star.2
        (x ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω) (a ⟨s.1, Nat.lt_trans s.2 t.2⟩ ω)
      nlinarith [hβ_pos ⟨s.1, Nat.lt_trans s.2 t.2⟩]
    have h2 := abs_feelGoodTerm_le_one (hact_ne t ω) hℱ f.2 f_star.2 (x t ω)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  set C_const : ℝ := γ * lam * (∑ t : Fin T, 1 / β t) +
    (1 + 1 / (4 * γ)) * genDecouplingCoeff ℱ lam eps T
  obtain ⟨hsum_int, hsum_int_eq⟩ := integrable_and_integral_finset_sum Finset.univ
    (g := fun t ω ↦ g t ω (f_samp t ω)) (fun t _ ↦ (hdis t).1)
  have hrhs_int : Integrable (fun ω ↦ (∑ t : Fin T, g t ω (f_samp t ω)) + C_const) P :=
    hsum_int.add (integrable_const C_const)
  have hmono : ∫ ω, banditRegret actSet f_star.1 x a ω ∂P ≤
      ∫ ω, ((∑ t : Fin T, g t ω (f_samp t ω)) + C_const) ∂P := by
    refine integral_mono hreg_int hrhs_int fun ω ↦ ?_
    have hpt := banditRegret_le_of_genDecouplingCoeff hℱ f_star actSet x a f_samp
      hlam hγ hβ_pos hβ_le ω (hopt ω)
    simpa only [g, C_const, add_assoc] using hpt
  rw [integral_add hsum_int (integrable_const C_const), hsum_int_eq,
    integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
    one_mul] at hmono
  have hsum_eq : ∑ t : Fin T, ∫ ω, g t ω (f_samp t ω) ∂P =
      ∑ t : Fin T, ∫ ω, (∫ f, g t ω f ∂(κ t ω)) ∂P :=
    Finset.sum_congr rfl fun t _ ↦ (hdis t).2.2
  rw [hsum_eq] at hmono
  linarith

end RegretDecomposition

end Papers.arxiv_2511_02123
